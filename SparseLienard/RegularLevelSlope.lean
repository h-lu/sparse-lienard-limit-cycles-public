module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.UniformPolynomialDescent
public import SparseLienard.ScalarIntervalBounds

public section

/-! A first-order radius and slope estimate at small levels of a compact
polynomial perturbation of a fixed regular descending zero. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

private theorem polynomial_secant (P : ℝ[X]) {l r x y : ℝ} (hx : x∈Icc l r) (hy : y∈Icc l r) :
    ∃ s∈Icc l r, P.eval x-P.eval y=P.derivative.eval s*(x-y) := by
  have ordered {a b : ℝ} (ha : a∈Icc l r) (hb : b∈Icc l r) (lt : a<b) :
      ∃ s∈Icc l r, P.eval b-P.eval a=P.derivative.eval s*(b-a) := by
    obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope P.eval P.derivative.eval lt P.continuous.continuousOn
      (fun q _ => P.hasDerivAt q)
    exact ⟨s,⟨ha.1.trans hs.1.le,hs.2.le.trans hb.2⟩,((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq).symm⟩
  rcases lt_trichotomy x y with lt|eq|gt
  · obtain ⟨s,hs,slope⟩ := ordered hx hy lt
    exact ⟨s,hs,by linarith only [slope]⟩
  · subst x; exact ⟨y,hy,by simp⟩
  · exact ordered hy hx gt

/-- Both estimates are uniform over all coefficients and all marked
levels with absolute size bounded by A times the perturbation scale. -/
theorem regular_small_level_slope {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {J : ℝ × U → ℝ[X]} (smooth : SmoothPoly J) {K : Set U} (compact : IsCompact K)
    (E : ℝ[X]) {l r z A : ℝ} (hz : z∈Icc l r) (zero : E.eval z=0)
    (fall : ∀ x∈Icc l r, E.derivative.eval x<0) (ap : 0≤A) :
    ∃ C≥(0:ℝ), ∀ t∈Icc (0:ℝ) 1, ∀ w∈K, ∀ x∈Icc l r,
      let Q := E+Polynomial.C t*J (t,w)
      |Q.eval x|≤A*t → |x-z|≤C*t ∧ |Q.derivative.divX.eval x-E.derivative.divX.eval z|≤C*t := by
  let box := Icc (0:ℝ) 1 ×ˢ K
  have bv : IsCompact box := isCompact_Icc.prod compact
  obtain ⟨B,bp,bnd⟩ := smooth.compact_eval_bound bv l r
  obtain ⟨V,vp,vb⟩ := smooth.derivPoly.divXPoly.compact_eval_bound bv l r
  obtain ⟨W,wb⟩ := ((isCompact_Icc (a := l) (b := r)).image E.derivative.divX.derivative.continuous.abs).bddAbove
  obtain ⟨p,hp,minimal⟩ := isCompact_Icc.exists_isMinOn ⟨z,hz⟩ E.derivative.continuous.neg.continuousOn
  let N := -E.derivative.eval p
  have np : 0<N := neg_pos.mpr (fall p hp)
  let D := (A+B)/N
  let C := max D (max 0 W*D+V)
  have dp : 0≤D := div_nonneg (add_nonneg ap bp) np.le
  refine ⟨C,dp.trans (le_max_left ..),?_⟩
  intro t ht w hw x hx Q small
  have mem : (t,w)∈box := ⟨ht,hw⟩
  have first : |E.eval x|≤(A+B)*t := by
    have eq : E.eval x=Q.eval x-t*(J (t,w)).eval x := by simp [Q]
    calc
      |E.eval x| = |Q.eval x-t*(J (t,w)).eval x| := congrArg abs eq
      _ ≤ |Q.eval x|+|t*(J (t,w)).eval x| := abs_sub ..
      _ ≤ (A+B)*t := by rw [abs_mul,abs_of_nonneg ht.1]; linarith only [small,mul_le_mul_of_nonneg_left (bnd _ mem x hx) ht.1]
  obtain ⟨s,hs,eq⟩ := polynomial_secant E hx hz
  rw [zero,sub_zero] at eq
  have mon : N≤|E.derivative.eval s| := (isMinOn_iff.mp minimal s hs).trans (neg_le_abs _)
  have dist : |x-z|≤D*t := by
    rw [show D*t=(A+B)*t/N by unfold D; ring,le_div_iff₀ np]
    calc
      |x-z| *N ≤ |E.derivative.eval s| *|x-z| := by simpa [mul_comm] using mul_le_mul_of_nonneg_right mon (abs_nonneg (x-z))
      _ = |E.eval x| := by rw [eq,abs_mul]
      _ ≤ _ := first
  have toC : D≤C := le_max_left ..
  refine ⟨dist.trans (mul_le_mul_of_nonneg_right toC ht.1),?_⟩
  obtain ⟨s',hs',slope⟩ := polynomial_secant E.derivative.divX hx hz
  have eb : |E.derivative.divX.derivative.eval s'|≤ max 0 W :=
    (wb (mem_image_of_mem _ hs')).trans (le_max_right ..)
  have shape := mul_le_mul eb dist (abs_nonneg _) (le_max_left 0 W)
  have size := vb (t,w) mem x hx
  have eqder : Q.derivative.divX.eval x-E.derivative.divX.eval z=
      E.derivative.divX.derivative.eval s'*(x-z)+t*(J (t,w)).derivative.divX.eval x := by
    simp only [Q,derivative_add,derivative_C_mul,divX_add,divX_C_mul,eval_add,eval_C_mul]; linarith only [slope]
  rw [eqder]
  calc
    _ ≤ |E.derivative.divX.derivative.eval s'*(x-z)|+|t*(J (t,w)).derivative.divX.eval x| := abs_add_le ..
    _ ≤ (max 0 W*D+V)*t := by simp only [abs_mul,abs_of_nonneg ht.1]; linarith only [shape,mul_le_mul_of_nonneg_left size ht.1]
    _ ≤ C*t := mul_le_mul_of_nonneg_right (le_max_right ..) ht.1

end SparseLienard
