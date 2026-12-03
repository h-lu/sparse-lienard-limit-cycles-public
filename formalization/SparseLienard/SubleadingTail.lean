import SparseLienard.ScaleInsertion

/-! A common physical power barrier when a positive leading shape dominates
a lower odd power and the two shapes have a common scale-dependent weight. -/
noncomputable section
namespace SparseLienard
open Filter Polynomial

theorem subleading_shape_tail {P : ℝ[X]} {p d : ℕ} (low : P.natDegree<d) (sub : p<d)
    {a m b : ℝ} (ap : 0<a) (mp : 0 < m) (γ : ℝ) {A B w : ℝ → ℝ}
    (one : ∀ x≥0, 1≤w x) (floor : ∀ x≥0, m*w x≤A x) (odd : ∀ x≥0, |B x|≤b*w x) :
    ∀ᶠ r : ℝ in atTop, ∀ S>0, a*m/4*r^d ≤ P.eval r+a*r^d*A (r/S)+γ*r^p*B (r/S) := by
  have small := polynomial_remainder_on_tail (P := C (|γ| *b)*X^p) ((natDegree_C_mul_X_pow_le ..).trans_lt sub)
    (show 0<a*m/2 by positivity)
  filter_upwards [polynomial_remainder_on_tail low (show 0<a*m/4 by positivity),small,eventually_gt_atTop (0:ℝ)]
    with r lp bound rp
  intro S sp
  let z := r/S
  have zp : 0≤z := (div_pos rp sp).le
  have wp := (zero_le_one.trans (one z zp))
  have lower := mul_le_mul_of_nonneg_left (floor z zp) (mul_nonneg ap.le (pow_nonneg rp.le d))
  have large := mul_le_mul_of_nonneg_left (one z zp) (show 0≤a*m/2*r^d by positivity)
  have upper₁ := mul_le_mul_of_nonneg_left (odd z zp) (mul_nonneg (abs_nonneg γ) (pow_nonneg rp.le p))
  have coeff : |γ| *b*r^p≤a*m/2*r^d := by
    simp only [eval_mul,eval_C,eval_pow,eval_X] at bound
    exact (le_abs_self _).trans bound
  have upper := mul_le_mul_of_nonneg_right coeff wp
  have absval := neg_abs_le (γ*r^p*B z)
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos rp] at absval
  change _≤P.eval r+a*r^d*A z+γ*r^p*B z
  linarith only [(abs_le.mp lp).1,lower,large,upper₁,upper,absval]

end SparseLienard
