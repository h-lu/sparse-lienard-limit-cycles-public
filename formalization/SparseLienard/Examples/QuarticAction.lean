import SparseLienard.IncomingGap

/-! The exterior action estimate for the quartic primitive at zero
terminal height. The cap is zero on the entire cut of radius one. -/
noncomputable section
namespace SparseLienard.Examples
open Set Filter Polynomial
open scoped Topology

private theorem zero_quartic_cap (x : ℝ) (hx : x ∈ Icc 0 1) :
    min 0 (suffixMin (fun r : ℝ => r^4) 1 x)=0 := by
  have cont : Continuous (fun r : ℝ => r^4) := by fun_prop
  obtain ⟨v,_,eq,_⟩ := suffixMin_attained hx.2 cont.continuousOn
  exact min_eq_left ((show 0 ≤ v^4 by positivity).trans eq.le)

theorem quartic_zero_cap_energy {ε : ℝ} (positive : 0<ε) :
    ∃ F : IncomingFamily (fun r => r^4) ε,
      |-ε*Real.log (deriv F.intercept 0)| ≤
        (2/3:ℝ)*ε^2+ε*|Real.log (1-F.curve 0 1)-Real.log (-F.curve 0 0)|+
        8*(Real.sqrt ε+ε) := by
  let P := (X^4 : ℝ[X])
  have div : X^2∣P := pow_dvd_pow X (by decide)
  have growth : ∀ x≥(1:ℝ), 1*x^(4:ℝ) ≤ P.eval (1*x) := by intro x _; norm_num [P]
  let G := polynomialIncomingFamily div positive (by norm_num) zero_lt_one (by norm_num) growth
  let F : IncomingFamily (fun x => x^4) ε := ⟨G.curve,fun h => by simpa [P] using G.solves h⟩
  let g := C (4:ℝ)*X^2
  have gval (x : ℝ) : g.eval x=4*x^2 := by simp [g]
  have gd (x : ℝ) : g.derivative.eval x=8*x := by simp [g]; ring
  have action : cappedInwardAction (fun r : ℝ => r^4) g 0 1=0 := by
    unfold cappedInwardAction inwardWeightedAction
    dsimp only
    rw [zero_quartic_cap 1 (right_mem_Icc.mpr zero_le_one),zero_quartic_cap 0 (left_mem_Icc.mpr zero_le_one)]
    have zero := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := 0) (b := 1)
      (f := fun x : ℝ => min 0 (suffixMin (fun r : ℝ => r^4) 1 x)*g.derivative.eval x)
      (g := fun _ => 0) (by rw [uIcc_of_le zero_le_one]; intro x hx; simp [zero_quartic_cap x hx])
    simp [zero]
  have mass : (∫ x in (0:ℝ)..1, |g.derivative.eval x|)=4 := by
    have eq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := 0) (b := 1)
      (f := fun x : ℝ => |g.derivative.eval x|) (g := fun x => 8*x)
      (by rw [uIcc_of_le zero_le_one]; intro x hx; dsimp only; rw [gd x,abs_of_nonneg (mul_nonneg (by norm_num) hx.1)])
    rw [eq,intervalIntegral.integral_const_mul,integral_id]; norm_num
  refine ⟨F,?_⟩
  have estimate := F.log_deriv_capped_action g (contDiff_id.pow 4) (by
    intro x; rw [gval]; convert! hasDerivAt_pow 4 x using 1; ring) positive.le
    (c := 1) zero_lt_one (d := 4) (by norm_num) (K := 1) (by intro x _; norm_num)
    (R := 1) le_rfl zero_lt_one (h := 0) (H := 0) le_rfl (by norm_num)
  unfold cappedActionError at estimate
  rw [action,sub_zero,mass,gval 1,gval 0] at estimate
  norm_num [inwardTailBound] at estimate
  norm_num [abs_mul]
  linarith only [estimate]

/-- For the actual quartic field the strip from radius one to two gives
the explicit upper cutoff error `ε/2 · exp(-6/ε)` at the axis. -/
theorem quartic_incoming_gap :
    ∃ H>(1:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ F : IncomingFamily (fun x => x^4) ε,
      ε*deriv F.intercept ε ≤ ordinaryLimit (X^4) ε 1-F.intercept 0 ∧
      ordinaryLimit (X^4) ε 1-F.intercept 0 ≤ H*deriv F.intercept 0+
        ε/2*Real.exp (-6/ε) := by
  let P := (X^4 : ℝ[X])
  have div : X^2∣P := pow_dvd_pow X (by decide)
  have tail : ∀ x≥(1:ℝ), 1*x^(4:ℝ)≤P.eval (1*x) := by intro x _; norm_num [P]
  obtain ⟨H,high,cuts⟩ := exterior_incoming_gap_at_small_strength div (σ := 1) (by norm_num)
    zero_lt_one (by norm_num) tail (κ := 4) (by norm_num) (a := 1) zero_le_one
    (s := 2) (by norm_num) (R := 3) (by norm_num) (by
      intro x hx
      have xp : 1<x := hx.1
      have sq : 1≤x^2 := one_le_pow₀ xp.le
      norm_num [P]
      nlinarith [mul_le_mul_of_nonneg_right sq (by linarith : 0≤x)])
    (by intro x hx; simp only [P,eval_pow,eval_X,one_mul]; exact pow_le_pow_left₀ (by norm_num) hx _) 1
  refine ⟨H,high,?_⟩
  filter_upwards [cuts,self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with ε data pos small
  have he : 0<ε := pos
  let G := polynomialIncomingFamily div he (by norm_num) zero_lt_one (by norm_num) tail
  let F : IncomingFamily (fun x => x^4) ε := ⟨G.curve,fun h => by simpa [P] using G.solves h⟩
  refine ⟨F,?_⟩
  have bounds := data G 0 ε he (by linarith [small.2])
  change ε*deriv G.intercept ε ≤ ordinaryLimit P ε 1-G.intercept 0 ∧
    ordinaryLimit P ε 1-G.intercept 0 ≤ H*deriv G.intercept 0+ε/2*Real.exp (-6/ε)
  have exponent : -((4:ℝ)^2*(2^2-1^2)/(8*ε)) = -6/ε := by ring
  simpa only [zero_add,sub_zero,exponent,show 2*ε/4=ε/2 by ring] using bounds

end SparseLienard.Examples
