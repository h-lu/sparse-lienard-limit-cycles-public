import SparseLienard.PolynomialInsertion
import SparseLienard.PreparationFamily

/-! A change of radial and ordinate units commutes with insertion of a
finite shape into the leading monomial. The physical insertion radius
is multiplied by the radial dilation. -/
noncomputable section
namespace SparseLienard
open Polynomial

theorem rescaled_eraseLead (P : ℝ[X]) {T V : ℝ} (tn : T≠0) (vn : V≠0) :
    rescaled P.eraseLead T V=(rescaled P T V).eraseLead := by
  ext i
  by_cases eq : i=P.natDegree <;>
    simp only [coeff_rescaled,eraseLead_coeff,natDegree_rescaled _ tn vn,eq,ite_true,ite_false,mul_zero,zero_mul]

theorem rescaled_scaledBlock {ι : Type*} [Fintype ι] (P : ℝ[X]) (k : ι → ℕ) (a : ι → ℝ)
    {T V : ℝ} (tn : T≠0) (vn : V≠0) (S : ℝ) :
    let W := rescaled P T V
    rescaled (scaledBlock P.eraseLead P.leadingCoeff P.natDegree k a S) T V =
      scaledBlock W.eraseLead W.leadingCoeff W.natDegree k a (T*S) := by
  let W := rescaled P T V
  have lead : W.leadingCoeff=V*(P.leadingCoeff*T⁻¹^P.natDegree) := by
    change (rescaled P T V).coeff (rescaled P T V).natDegree=_
    rw [natDegree_rescaled _ tn vn,coeff_rescaled,leadingCoeff]
  apply Polynomial.funext
  intro x
  simp only [eval_rescaled,scaledBlock_eval,insertedProfile,← rescaled_eraseLead P tn vn,natDegree_rescaled _ tn vn,
    show (rescaled P T V).leadingCoeff=_ from lead]
  rw [show x/T/S=x/(T*S) by ring,div_pow]
  simp only [div_eq_mul_inv,inv_pow]
  ring

end SparseLienard
