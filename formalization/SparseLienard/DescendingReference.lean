import SparseLienard.OrdinaryLaunchCap
import SparseLienard.ReturningLeg

/-! A finite descending reference shot at prescribed negative lower
height. A radius barrier on the reflected field constructs the flight,
and the upper envelope estimates its actual upper-axis hit. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial

private theorem flip_to {P Q : ℝ[X]} {ε σ h b : ℝ} (G : HalfFlight (field P ε) σ h b) (eq : -P=Q) :
    ∃ F : HalfFlight (field Q ε) σ (-b) (-h), F.time=G.time ∧ ∀ s, F.path s 0=G.path (G.time-s) 0 := by
  subst Q; exact G.exists_flip

/-- The negative terminal height is prescribed exactly. A strict buffer
before the crest forces the shot to pass the crest. The radial ceiling on
the compact interval then bounds the upper intercept to order √ε. -/
theorem descending_reference_flight {P : ℝ[X]} {ε σ H p R K M : ℝ}
    (dvd : X^2∣P) (ep : 0<ε) (unit : σ*σ=1) (hp : 0<H) (pp : 0<p) (pR : p<R)
    (barrier : P.eval (σ*R)< -H) (early : ∀ x∈Icc 0 p, -P.eval (σ*x)≤K)
    (room : K+Real.sqrt ε*p<H) (crest : P.eval (σ*p)=M) (ceiling : ∀ x∈Icc 0 R, P.eval (σ*x)≤M) :
    ∃ u : ℝ, ∃ F : HalfFlight (field P ε) σ u (-H),
      (∃ t∈Ioo 0 F.time, p<σ*F.path t 0) ∧ (∀ t∈Icc 0 F.time, σ*F.path t 0≤R) ∧
      M≤u ∧ u≤M+Real.sqrt ε*R := by
  have rp := pp.trans pR
  have zero := ((double_zero_iff P).mp dvd).1
  have nz : (-P).eval 0=0 := by simp [zero]
  have ba : H<(-P).eval (σ*R) := by rw [eval_neg]; linarith only [barrier]
  obtain ⟨lo,⟨G⟩⟩ := halfFlight_of_radius_barrier (P := -P) (dvd_neg.mpr dvd) ep unit hp rp ba
  obtain ⟨t,tm,turn,_⟩ := G.unique_turn nz ep
  have bound (s : ℝ) (hs : s∈Icc 0 G.time) : σ*G.path s 0≤R := by
    by_contra! far
    exact ba.not_ge (passed_value_le_upper_hit G ep.le unit rp ⟨s,hs,far⟩)
  have beyond : p<σ*G.path t 0 := by
    by_contra! tooSmall
    obtain ⟨x,hx,_,_,cost⟩ := G.prefix_max_at_launch ep unit nz tm (sub_eq_zero.mp turn)
    have cap := early x ⟨hx.1,hx.2.trans tooSmall⟩
    change H-(-P).eval (σ*x) ≤ _ at cost
    rw [eval_neg] at cost
    linarith only [room,cap,cost,mul_le_mul_of_nonneg_left tooSmall (Real.sqrt_nonneg ε)]
  obtain ⟨F,time,mirror⟩ := flip_to G (neg_neg P)
  have passed : ∃ s∈Ioo 0 F.time, p<σ*F.path s 0 := by
    refine ⟨G.time-t,⟨sub_pos.mpr tm.2,time ▸ sub_lt_self _ tm.1⟩,?_⟩
    simpa only [mirror,sub_sub_cancel] using beyond
  have within (s : ℝ) (hs : s∈Icc 0 F.time) : σ*F.path s 0≤R := by
    rw [mirror]
    exact bound _ ⟨sub_nonneg.mpr (time ▸ hs.2),sub_le_self _ hs.1⟩
  obtain ⟨tr,rt,atR,_⟩ := F.unique_turn zero ep
  obtain ⟨x,hx,_,_,cost⟩ := F.prefix_max_at_launch ep unit zero rt (sub_eq_zero.mp atR)
  obtain ⟨s,hs,past⟩ := passed
  have reached := passed_value_le_upper_hit F ep.le unit pp ⟨s,⟨hs.1.le,hs.2.le⟩,past⟩
  have rad := within tr ⟨rt.1.le,rt.2.le⟩
  exact ⟨-lo,F,⟨s,hs,past⟩,within,crest ▸ reached,by
    linarith only [cost,ceiling x ⟨hx.1,hx.2.trans rad⟩,mul_le_mul_of_nonneg_left rad (Real.sqrt_nonneg ε)]⟩

end SparseLienard
