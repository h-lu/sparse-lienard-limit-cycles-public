module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialReciprocal
public import SparseLienard.OrdinaryBalance

public section

/-! In the small-restoring-strength limit the ordinary intercept tends
to the global radial minimum. An equal-depth pair pins the unique actual
balance by testing the two fixed, oppositely perturbed coefficients. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem ordinaryLimit_tendsto_minimum {P : ℝ[X]} {σ c d K s : ℝ}
    (dvd : X^2∣P) (unit : σ*σ=1) (cp : 0<c) (dp : 2<d)
    (tail : ∀ r≥K, c*r^d≤P.eval (σ*r)) (sp : 0 ≤ s)
    (mn : P.eval (σ*s)≤0) (least : ∀ r≥0, P.eval (σ*s)≤P.eval (σ*r)) :
    Tendsto (fun ε => ordinaryLimit P ε σ) (𝓝[>] 0) (𝓝 (P.eval (σ*s))) := by
  let μ := P.eval (σ*s)
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨k,uk,km⟩ := exists_between hu
    have below (r : ℝ) (rp : 0≤r) : k<P.eval (σ*r) := km.trans_le (least r rp)
    have qc : Continuous (fun r : ℝ => P.eval (σ*r)) := P.continuous.comp (continuous_const.mul continuous_id)
    have int := radialMass_integrable qc (km.le.trans mn) below cp dp tail
    let J := radialMass (fun r => P.eval (σ*r)) k
    have tend : Tendsto (fun ε : ℝ => k-ε*J) (𝓝[>] 0) (𝓝 k) := by
      simpa using (tendsto_const_nhds (x := k)).sub (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).mul_const J)
    filter_upwards [tend.eventually_const_lt uk,self_mem_nhdsWithin] with ε close ep
    obtain ⟨y,Y⟩ := incoming_graph_exists dvd ep unit cp dp tail (-(-k))
    have Y' : IncomingGraph (fun r => P.eval (σ*r)) ε k y := by simpa using Y
    have est := Y.negative_depth_error (H := -k) (m := μ-k) ep.le (sub_pos.mpr km)
      (fun r hr => by dsimp only [μ]; linarith only [least r hr]) (by simpa only [sub_eq_add_neg,add_comm] using int)
    have lower := Y'.intercept_lt_ordinary dvd ep unit cp dp tail
    have val : 0≤y 0-k+ε*J := by simpa only [J,radialMass,sub_eq_add_neg,add_comm (-k)] using est.1
    linarith only [val,close,lower]
  · intro u hu
    filter_upwards [self_mem_nhdsWithin] with ε ep
    exact (ordinaryLimit_le_profile dvd ep unit cp dp tail sp).trans_lt hu

theorem balance_tendsto_equal_minima {P : ℝ[X]} {m : ℕ} {a u v μ c d K : ℝ}
    (dvd : X^2∣P) (hm : 2 ≤ m) (odd : Odd m) (sub : (m:ℝ)<d) (cp : 0<c) (dp : 2<d)
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ r≥K, c*r^d≤P.eval (σ*r))
    (up : 0<u) (vp : 0<v) (mn : μ≤0)
    (right : (P+C a*X^m).eval u=μ) (left : (P+C a*X^m).eval (-v)=μ)
    (least : ∀ x : ℝ, μ≤(P+C a*X^m).eval x) :
    Tendsto (fun ε => balanceCoefficient P ε m) (𝓝[>] 0) (𝓝 a) := by
  let W := fun b : ℝ => P+C b*X^m
  have dbl (b : ℝ) : X^2∣W b := add_monomial_double_zero dvd hm _
  have grow (b σ : ℝ) (side : σ=1 ∨ σ= -1) : ∃ R : ℝ, ∀ r≥R, c/2*r^d≤(W b).eval (σ*r) := by
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    obtain ⟨R,hR⟩ := power_tail_add_monomial un cp sub (tail σ side) |b|
    exact ⟨R,fun r hr => hR r hr b le_rfl⟩
  have lim (σ s : ℝ) (side : σ=1 ∨ σ= -1) (pos : 0 ≤ s) (eq : (W a).eval (σ*s)=μ) :
      Tendsto (fun ε => ordinaryLimit (W a) ε σ) (𝓝[>] 0) (𝓝 μ) := by
    obtain ⟨K',tail'⟩ := grow a σ side
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    rw [← eq]
    exact ordinaryLimit_tendsto_minimum (dbl a) un (half_pos cp) dp tail' pos (eq.trans_le mn)
      (fun r _ => eq.trans_le (least _))
  have rlim := lim 1 u (.inl rfl) up.le (by simpa [W] using right)
  have llim := lim (-1) v (.inr rfl) vp.le (by simpa [W] using left)
  have mono {ε : ℝ} (ep : 0<ε) := unique_ordinary_balance dvd ep cp dp hm sub odd
    (by simpa using tail 1 (.inl rfl)) (by simpa using tail (-1) (.inr rfl))
  have bound (b σ s : ℝ) (side : σ=1 ∨ σ= -1) (pos : 0 ≤ s) {ε : ℝ} (ep : 0<ε) :
      ordinaryLimit (W b) ε σ≤(W b).eval (σ*s) := by
    obtain ⟨K',tail'⟩ := grow b σ side
    have un : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    exact ordinaryLimit_le_profile (dbl b) ep un (half_pos cp) dp tail' pos
  apply tendsto_order.mpr
  constructor
  · intro b ba
    have low : (W b).eval u<μ := by
      rw [← right]; simp only [W,eval_add,eval_C_mul,eval_pow,eval_X,add_lt_add_iff_left]
      exact mul_lt_mul_of_pos_right ba (pow_pos up _)
    filter_upwards [llim.eventually_const_lt low,self_mem_nhdsWithin] with ε below ep
    have l := ordinaryLimit_add_monomial_lt (a := a) (b := b) dvd ep (by norm_num : (-1:ℝ)*(-1)=1) cp dp hm sub
      (tail (-1) (.inr rfl)) (by simpa [odd.neg_one_pow] using ba)
    have r := bound b 1 u (.inl rfl) up.le ep
    rw [one_mul] at r
    exact (mono ep).2.1.lt_iff_lt.mp ((sub_neg.mpr (r.trans_lt (below.trans l))).trans_eq (mono ep).2.2.1.symm)
  · intro b ab
    have low : (W b).eval (-v)<μ := by
      rw [← left]; simp only [W,eval_add,eval_C_mul,eval_pow,eval_X,add_lt_add_iff_left,odd.neg_pow,mul_neg,neg_lt_neg_iff]
      exact mul_lt_mul_of_pos_right ab (pow_pos vp _)
    filter_upwards [rlim.eventually_const_lt low,self_mem_nhdsWithin] with ε below ep
    have r := ordinaryLimit_add_monomial_lt (a := a) (b := b) dvd ep (by norm_num : (1:ℝ)*1=1) cp dp hm sub
      (tail 1 (.inl rfl)) (by simpa using ab)
    have l := bound b (-1) v (.inr rfl) vp.le ep
    rw [neg_one_mul] at l
    exact (mono ep).2.1.lt_iff_lt.mp ((mono ep).2.2.1.trans_lt (sub_pos.mpr (l.trans_lt (below.trans r))))

end SparseLienard
