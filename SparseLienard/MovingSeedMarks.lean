module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.BalanceFamily

public section

/-! Physical marks when both the profile parameter and its lower-degree
coefficient move. Compact convergence and one uniform exterior barrier
control the incoming ray. The finite hit uses transverse ODE dependence. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter Set Hilbert16Target
open scoped Topology ContDiff
set_option maxHeartbeats 720000
attribute [local irreducible] lowerHit incomingHit polynomialIncomingFamily field ordinaryLimit

theorem uniform_monomial_tail {ι : Type*} {W : ι → ℝ[X]} {σ c K : ℝ} {d m : ℕ}
    (side : σ*σ=1) (cp : 0<c) (sub : m<d)
    (tail : ∀ i, ∀ x≥K, c*x^d≤(W i).eval (σ*x)) (B : ℝ) :
    ∃ R, ∀ i, ∀ x≥R, ∀ a : ℝ, |a|≤B → c/2*x^d≤(W i+C a*X^m).eval (σ*x) := by
  have ratio := polynomial_remainder_on_tail (P := C B*X^m) ((natDegree_C_mul_X_pow_le ..).trans_lt sub) (half_pos cp)
  obtain ⟨R,all⟩ := ((eventually_ge_atTop K).and ((eventually_gt_atTop (0:ℝ)).and ratio)).exists_forall_of_atTop
  have unit : |σ|=1 := by rcases mul_self_eq_one_iff.mp side with eq|eq <;> simp [eq]
  refine ⟨R,fun i x rx a bound => ?_⟩
  obtain ⟨kx,xp,small⟩ := all x rx
  have low := neg_abs_le (a*(σ*x)^m)
  rw [abs_mul,abs_pow,abs_mul,unit,one_mul,abs_of_pos xp] at low
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at small ⊢
  linarith only [tail i x kx,low,mul_le_mul_of_nonneg_right bound (pow_pos xp m).le,(le_abs_self _).trans small]

/-- Smooth parameter dependence on bounded radial intervals plus the shared
tail gives convergence of both actual marks along any parameter path. -/
theorem moving_physical_marks {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {ι : Type*} {l : Filter ι} [NeBot l] (P : A → ℝ[X])
    (sm : ContDiff ℝ ∞ (fun z : A × ℝ => (P z.1).eval z.2)) {u : ι → A} {a : A} (ul : Tendsto u l (𝓝 a))
    {σ c K : ℝ} {d : ℕ} (unit : σ*σ=1) (cp : 0<c) (dp : 2<d)
    (base2 : X^2∣P a) (dbl : ∀ i, X^2∣P (u i)) (tail : ∀ i, ∀ x≥K, c*x^d≤(P (u i)).eval (σ*x))
    {h : ℝ} (hp : 0<h) (v : ℝ) :
    (∀ i, Nonempty (HalfFlight (field (P (u i)) 1) σ h (lowerHit (field (P (u i)) 1) σ h)) ∧
      PhysicalIncomingMark (P (u i)) σ v (incomingHit (P (u i)) 1 σ v)) ∧
    Tendsto (fun i => lowerHit (field (P (u i)) 1) σ h) l (𝓝 (lowerHit (field (P a) 1) σ h)) ∧
    Tendsto (fun i => incomingHit (P (u i)) 1 σ v) l (𝓝 (incomingHit (P a) 1 σ v)) := by
  have dt : 2<(d:ℝ) := by exact_mod_cast dp
  have tail' (i : ι) (x : ℝ) (kx : K≤x) : c*x^(d:ℝ)≤(P (u i)).eval (σ*x) := by
    simpa only [Real.rpow_natCast] using tail i x kx
  have base (x : ℝ) (kx : K≤x) : c*x^(d:ℝ)≤(P a).eval (σ*x) := by
    have fixed : Continuous (fun z : A => (P z).eval (σ*x)) :=
      sm.continuous.comp (continuous_id.prodMk (continuous_const (y := σ*x)))
    have value := (fixed.tendsto a).comp ul
    exact ge_of_tendsto value (Eventually.of_forall fun i => tail' i x kx)
  let X := fun t => field (P t) 1
  have vf : ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (X z.1) z.2) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2 0)
      simp only [field_x]
      exact (show ContDiff ℝ ∞ (fun z : A × Plane => z.2 1) by fun_prop).sub
        (sm.comp (show ContDiff ℝ ∞ (fun z : A × Plane => (z.1,z.2 0)) by fun_prop))
    · change ContDiff ℝ ∞ (fun z : A × Plane => fieldValue (field (P z.1) 1) z.2 1)
      simp only [field_y]
      fun_prop
  have H : HalfFlight (X a) σ h (lowerHit (X a) σ h) := ((ordinary_return_limit base2 zero_lt_one unit cp dt.le base).1 h hp).some
  have axis0 := ((double_zero_iff _).mp base2).1
  have finite := continuous_lowerHit_parameter (p := a) (h := h) (σ := σ) X vf H (fun eq => by simp [eq] at unit)
    (by simpa only [X,field_x,axis_x,axis_y,axis0,sub_zero] using H.upper_pos.ne')
    (by simpa only [X,field_x,axis_x,axis_y,axis0,sub_zero] using H.lower_neg.ne)
  let G := polynomialIncomingFamily base2 zero_lt_one unit cp dt base
  let G' := fun i => polynomialIncomingFamily (dbl i) zero_lt_one unit cp dt (tail' i)
  have conv (R : ℝ) : TendstoUniformlyOn (fun i x => (P (u i)).eval (σ*x)) (fun x => (P a).eval (σ*x)) l (Icc 0 R) := by
    have value : Continuous (fun z : A × ℝ => (P z.1).eval (σ*z.2)) :=
      sm.continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
    have fixed : Continuous (fun z : A × ℝ => (P a).eval (σ*z.2)) := (P a).continuous.comp (continuous_const.mul continuous_snd)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ ep
    have near : ∀ᶠ t in 𝓝 a, ∀ x∈Icc (0:ℝ) R, dist ((P a).eval (σ*x)) ((P t).eval (σ*x))<δ := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro x _
      exact (fixed.dist value).continuousAt.eventually_lt continuousAt_const (by simpa using ep)
    exact ul.eventually near
  have inc := incoming_intercepts_tendstoUniformlyOn (H := v) G G' zero_le_one cp dt base (Eventually.of_forall tail') (fun R _ => conv R)
  refine ⟨fun i => ⟨(ordinary_return_limit (dbl i) zero_lt_one unit cp dt.le (tail' i)).1 h hp,?_⟩,finite.tendsto.comp ul,?_⟩
  · rw [((G' i).solves v).incomingHit_eq zero_le_one]
    exact ((G' i).solves v).unit_physical_mark unit cp (by linarith) (tail' i)
  · simpa only [IncomingFamily.intercept,(G.solves v).incomingHit_eq zero_le_one,fun i => ((G' i).solves v).incomingHit_eq zero_le_one] using
      inc.tendsto_at (Set.self_mem_Iic (a := v))

/-- At the unique balance of each family member, both physical ordinates
converge to the corresponding ordinates of the uniquely balanced limit. -/
theorem balanced_physical_marks {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [NeBot l] (F : ℝ[X][X])
    {u : ι → ℝ} (ul : Tendsto u l (𝓝 0)) {c K : ℝ} {d m : ℕ} (cp : 0<c) (dp : 2<d)
    (hm : 2 ≤ m) (sub : m<d) (odd : Odd m) (base2 : X^2∣specialize F 0) (double : ∀ i, X^2∣specialize F (u i))
    (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ i, ∀ x≥K, c*x^d≤(specialize F (u i)).eval (σ*x))
    {σ h : ℝ} (side : σ=1 ∨ σ= -1) (hp : 0<h) (v : ℝ) :
    let W := fun t => specialize F t+C (balanceCoefficient (specialize F t) 1 m)*X^m
    ordinaryGap (W 0) 1=0 ∧ (∀ i, ordinaryGap (W (u i)) 1=0) ∧
    (∀ᶠ i in l, Nonempty (HalfFlight (field (W (u i)) 1) σ h (lowerHit (field (W (u i)) 1) σ h)) ∧
      PhysicalIncomingMark (W (u i)) σ v (incomingHit (W (u i)) 1 σ v)) ∧
    Tendsto (fun i => lowerHit (field (W (u i)) 1) σ h) l (𝓝 (lowerHit (field (W 0) 1) σ h)) ∧
    Tendsto (fun i => incomingHit (W (u i)) 1 σ v) l (𝓝 (incomingHit (W 0) 1 σ v)) := by
  let a := fun t => balanceCoefficient (specialize F t) 1 m
  obtain ⟨roots,z,lim,B,bp,bound⟩ := family_balance F ul zero_lt_one cp dp hm sub odd base2 double tail
  let A := fun i => max (-B) (min B (a (u i)))
  have clip : A =ᶠ[l] (fun i => a (u i)) := bound.mono fun i hi => by
    obtain ⟨x,y⟩ := abs_le.mp hi
    exact (show max (-B) (min B (a (u i)))=_ by rw [min_eq_right y,max_eq_right x])
  have absA (i : ι) : |A i|≤B := abs_le.mpr ⟨le_max_left ..,max_le (by linarith only [bp]) (min_le_left ..)⟩
  let P := fun z : ℝ × ℝ => specialize F z.1+C z.2*X^m
  have sm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => (P z.1).eval z.2) := by
    simp only [P,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    exact ((specialize_contDiff F ∞).comp (contDiff_fst.fst.prodMk contDiff_snd)).add (contDiff_fst.snd.mul (contDiff_snd.pow m))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨R,both⟩ := uniform_monomial_tail (m := m) unit cp sub (tail σ side) B
  have marks := moving_physical_marks P sm (ul.prodMk_nhds (lim.congr' clip.symm)) unit (half_pos cp) dp
    (add_monomial_double_zero base2 hm _) (fun i => add_monomial_double_zero (double i) hm (A i))
    (fun i x hx => both i x hx (A i) (absA i)) hp v
  dsimp only
  refine ⟨(z _).mpr rfl,fun i => (roots i _).mpr rfl,?_,?_,?_⟩
  · filter_upwards [clip] with i eq
    simpa only [P,eq,a] using marks.1 i
  · exact marks.2.1.congr' (clip.mono fun i eq => by dsimp only [P]; rw [eq])
  · exact marks.2.2.congr' (clip.mono fun i eq => by dsimp only [P]; rw [eq])

end SparseLienard
