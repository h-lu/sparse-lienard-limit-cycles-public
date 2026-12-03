import SparseLienard.SparsePolynomial

/-! Coefficient bounds for the variation of the polynomial radial slope. -/

namespace SparseLienard.Certificate.Terms
open Polynomial Set MeasureTheory
variable {ι : Type}

/-- Coefficients of q'(r)/r when q vanishes to order at least two. -/
def radialSlope (ts : Terms ι) : Terms ι := ts.map fun (j,a) => (j-2,Expr.const j*a)

theorem radialSlope_identity (ts : Terms ι) (v : ι → ℝ) (r : ℝ)
    (order : ∀ p ∈ ts, 2 ≤ p.1) :
    r*((radialSlope ts).polynomial v).eval r=(ts.polynomial v).derivative.eval r := by
  induction ts with
  | nil => simp [radialSlope,polynomial]
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    have large := order (j,a) (by simp)
    change 2 ≤ j at large
    have pow : r*r^(j-2)=r^(j-1) := by rw [← pow_succ']; congr 1; omega
    have tail := ih (fun p hp => order p (by simp [hp]))
    simp only [radialSlope,List.map_cons,polynomial,eval_add,eval_monomial,derivative_add,
      derivative_monomial,Expr.value_mul,Expr.value_const,Rat.cast_natCast,mul_add]
    change _ + r*((radialSlope ts).polynomial v).eval r = _
    rw [tail]
    linear_combination (j:ℝ)*(a.value v)*pow

noncomputable def coefficientNorm (ts : Terms ι) (v : ι → ℝ) (R : ℝ) : ℝ :=
  (ts.map (fun p => |p.2.value v| *R^p.1)).sum

theorem abs_eval_le_coefficientNorm (ts : Terms ι) (v : ι → ℝ) {r : ℝ} (lo : 0 ≤ r) :
    |(ts.polynomial v).eval r| ≤ coefficientNorm ts v r := by
  induction ts with
  | nil => simp [polynomial,coefficientNorm]
  | cons p ts ih =>
    simp only [polynomial,eval_add,eval_monomial]
    exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul,abs_of_nonneg (pow_nonneg lo _)]) ih)

theorem coefficientNorm_mono (ts : Terms ι) (v : ι → ℝ) {r R : ℝ} (low : 0 ≤ r) (high : r ≤ R) :
    coefficientNorm ts v r ≤ coefficientNorm ts v R := by
  induction ts with
  | nil => simp [coefficientNorm]
  | cons p ts ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ low high p.1) (abs_nonneg _)) ih

def normUpper (ts : Terms ι) (B : ι → Box) (R : ℚ) : ℚ :=
  (ts.map fun p => let a := p.2.enclose B; max |a.lo| |a.hi| * R^p.1).sum

theorem normUpper_sound (ts : Terms ι) {v : ι → ℝ} {B : ι → Box} (hv : ∀ i, (B i).Contains (v i))
    {R : ℚ} (pos : 0 ≤ R) : coefficientNorm ts v R ≤ (normUpper ts B R:ℝ) := by
  induction ts with
  | nil => simp [coefficientNorm,normUpper]
  | cons p ts ih =>
    obtain ⟨l,h⟩ := Expr.sound p.2 hv
    have bound := abs_le.mpr ⟨(neg_le_neg (le_max_left |((p.2.enclose B).lo:ℝ)| |((p.2.enclose B).hi:ℝ)|)).trans
      ((neg_abs_le _).trans l),h.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    simp only [coefficientNorm,normUpper,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_max,
      Rat.cast_abs,Rat.cast_pow] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_right bound (pow_nonneg (Rat.cast_nonneg.mpr pos) _)) ih

/-- Total variation plus the axis boundary term is bounded by the
absolute coefficient sum. Each monomial is integrated exactly. -/
theorem endpoint_variation (ts : Terms ι) (v : ι → ℝ) {R : ℝ} (pos : 0 ≤ R) :
    |(ts.polynomial v).eval 0| + (∫ x in (0:ℝ)..R, |(ts.polynomial v).derivative.eval x|) ≤
      coefficientNorm ts v R := by
  induction ts with
  | nil => simp [polynomial,coefficientNorm]
  | cons p ts ih =>
    obtain ⟨j,a⟩ := p
    let c := a.value v
    let M : ℝ[X] := monomial j c
    let A : ℝ[X] := monomial j |c|
    let Q := polynomial v ts
    have mono : (∫ x in (0:ℝ)..R, |M.derivative.eval x|) = A.eval R-A.eval 0 := by
      have point : ∀ x ∈ Icc 0 R, |M.derivative.eval x|=A.derivative.eval x := by
        intro x hx
        simp [M,A,derivative_monomial,abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
      rw [intervalIntegral.integral_congr (by rw [uIcc_of_le pos]; exact point)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => A.hasDerivAt x)
        (A.derivative.continuous.intervalIntegrable _ _)
    have y0 : |M.eval 0|=A.eval 0 := by simp [M,A,abs_mul,abs_of_nonneg (pow_nonneg (le_refl (0:ℝ)) j)]
    have whole : (∫ x in (0:ℝ)..R, |(M+Q).derivative.eval x|) ≤
        (∫ x in (0:ℝ)..R, |M.derivative.eval x|)+(∫ x in (0:ℝ)..R, |Q.derivative.eval x|) := by
      rw [← intervalIntegral.integral_add (M.derivative.continuous.abs.intervalIntegrable _ _)
        (Q.derivative.continuous.abs.intervalIntegrable _ _)]
      apply intervalIntegral.integral_mono_on pos ((M+Q).derivative.continuous.abs.intervalIntegrable _ _)
        ((M.derivative.continuous.abs.add Q.derivative.continuous.abs).intervalIntegrable _ _)
      intro x _; simp only [derivative_add,eval_add]; exact abs_add_le ..
    change |(M+Q).eval 0| + (∫ x in (0:ℝ)..R, |(M+Q).derivative.eval x|) ≤ |c| *R^j+coefficientNorm ts v R
    rw [eval_add]
    have axisBound := abs_add_le (M.eval 0) (Q.eval 0)
    rw [y0] at axisBound
    rw [mono] at whole
    rw [show A.eval R = |c| *R^j by simp [A]] at whole
    change |Q.eval 0|+(∫ x in (0:ℝ)..R, |Q.derivative.eval x|) ≤ coefficientNorm ts v R at ih
    linarith only [axisBound,whole,ih]

end SparseLienard.Certificate.Terms
