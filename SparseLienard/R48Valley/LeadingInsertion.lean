module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.InsertionArcs

public section

/-! Leading coefficient and low coefficients of the odd member of the
four-power insertion. The odd leading sign is carried to the next scale. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial
set_option maxRecDepth 12000

theorem inserted_odd_leading {n j : ℕ} {P : ℝ[X]} {β S : ℝ}
    (hj : j≤3) (deg : P.natDegree<e n+(1+2*j)) (bn : β≠0) (sp : 0<S) :
    let F := insertedOddPoly P β n j S
    F.natDegree=e n+775 ∧ F.leadingCoeff=β*(1/8)/S^(774-2*j) := by
  let p := e n+(1+2*j)
  let t := β*(1/8)/S^(774-2*j)
  let a := β*(-(9/8+q n))/S^258
  let low := P+C β*X^p+C a*X^(p+258)
  have tn : t≠0 := div_ne_zero (mul_ne_zero bn (by norm_num)) (pow_ne_zero _ sp.ne')
  have lowdeg : low.natDegree≤p+258 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply (Polynomial.natDegree_add_le ..).trans
      exact max_le (deg.le.trans (by omega : p≤p+258)) ((natDegree_C_mul_X_pow_le ..).trans (by omega))
    · exact natDegree_C_mul_X_pow_le ..
  have top := natDegree_C_mul_X_pow (p+(774-2*j)) t tn
  have apart : low.natDegree<(C t*X^(p+(774-2*j))).natDegree := by rw [top]; omega
  rw [inserted_odd_expansion]
  change (low+C t*X^(p+(774-2*j))).natDegree=_ ∧ (low+C t*X^(p+(774-2*j))).leadingCoeff=_
  refine ⟨(natDegree_add_eq_right_of_natDegree_lt apart).trans (top.trans ?_),?_⟩
  · dsimp [p]; omega
  · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree apart),leadingCoeff_C_mul_X_pow]

theorem inserted_odd_old_coeff {n j : ℕ} {Q : ℝ[X]} (hj : j≤3)
    (deg : Q.natDegree=e n+(1+2*j)) (S : ℝ) {k : ℕ} (low : k≤Q.natDegree) :
    (insertedOddPoly Q.eraseLead Q.leadingCoeff n j S).coeff k=Q.coeff k := by
  rw [inserted_odd_expansion]
  simp only [perturbedPolynomial,← deg,eraseLead_add_C_mul_X_pow]
  simp only [coeff_add,C_mul_X_pow_eq_monomial,coeff_monomial_apply,show Q.natDegree+258≠k by omega,show Q.natDegree+(774-2*j)≠k by omega,ite_false,add_zero]

theorem inserted_even_old_coeff {n : ℕ} {E : ℝ[X]} (deg : E.natDegree=e n+2) (S : ℝ)
    {k : ℕ} (low : k≤E.natDegree) :
    (insertedEvenPoly E.eraseLead E.leadingCoeff n S).coeff k=E.coeff k := by
  rw [inserted_even_expansion]
  simp only [perturbedPolynomial,← deg,eraseLead_add_C_mul_X_pow]
  simp only [coeff_add,C_mul_X_pow_eq_monomial,coeff_monomial_apply,show E.natDegree+516≠k by omega,show E.natDegree+774≠k by omega,ite_false,add_zero]

end SparseLienard.R48Valley
