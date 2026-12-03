import SparseLienard.InwardClock
import SparseLienard.TailCoefficient
import SparseLienard.IncomingDerivative

/-! Reuse on a quartic even primitive and its odd cubic perturbation. -/
noncomputable section
namespace SparseLienard.Examples
open Set Filter Polynomial Hilbert16Target
open scoped Topology

private theorem quartic_div : X^2 ∣ (X^4 : ℝ[X]) := pow_dvd_pow X (by decide)
private theorem quartic_tail : ∀ x ≥ (1:ℝ), (1:ℝ)*x^(4:ℝ) ≤ (X^4 : ℝ[X]).eval (1*x) := by
  intro x _; norm_num

/-- All incoming heights of the quartic example produce genuine physical
trajectories ending on the lower axis. The tail error is at most `1/R²`. -/
theorem quartic_incoming (h : ℝ) :
    ∃ y : ℝ → ℝ, IncomingGraph (fun x => x^4) 1 h y ∧
      (∀ R>0, 2*h≤R^4 → 0≤h-y R ∧ h-y R≤1/R^2) ∧
      ∀ R>0, ∃ T>0, ∃ γ : ℝ → Plane,
        IsIntegralCurveOn γ (fun _ => fieldValue (field (X^4) 1)) (Icc 0 T) ∧
        γ 0=![R,y R] ∧ γ T=axis (y 0) ∧ StrictAntiOn (fun t => γ t 0) (Icc 0 T) := by
  let F := polynomialIncomingFamily quartic_div (by norm_num : (0:ℝ)<1) (by norm_num)
    zero_lt_one (by norm_num) quartic_tail
  let y := F.curve h
  have Y := F.solves h
  have simple : IncomingGraph (fun x => x^4) 1 h y := by simpa [y] using Y
  refine ⟨y,simple,?_,?_⟩
  · intro R rp tall
    have est := simple.tail_height (c := 1) (d := 4) zero_le_one zero_lt_one (by norm_num) rp
      (h := h) le_rfl (by norm_num at ⊢; exact tall) (by intro x _; norm_num)
    norm_num [inwardTailBound,Real.rpow_neg rp.le,one_div] at est ⊢
    exact est
  · intro R rp
    obtain ⟨T,tp,γ,_,ode,start,stop,dec,_⟩ := (Y.graph.mono Icc_subset_Ici_self).physical_segment
      (by norm_num) rp
    exact ⟨T,tp,γ,by simpa using ode,by simpa using start,stop,by simpa using dec⟩

/-- The right-minus-left ordinary gap for `X⁴+aX³` is a continuous,
strictly increasing real function of the actual cubic coefficient. -/
theorem quartic_cubic_tail_gap :
    let Δ := fun a : ℝ => ordinaryLimit (X^4+C a*X^3) 1 1 - ordinaryLimit (X^4+C a*X^3) 1 (-1)
    Continuous Δ ∧ StrictMono Δ := by
  apply odd_ordinary_gap_continuous_strictMono (K := 1) (c := 1) (d := 4) quartic_div
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by decide)
  · intro x _; norm_num
  · intro x _; norm_num

end SparseLienard.Examples
