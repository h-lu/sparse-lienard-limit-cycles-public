module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedValleyTests

public section

/-! Preparing the two leading monomials is an exact identity on the
physical polynomial for every positive dilation. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial

theorem monomial_preparation_profile {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) :
    PreparationProfile (X^(2*m)) (X^(2*m-1)) m := by
  have even := even_two_mul m
  have od : Odd (2*m-1) := ⟨m-1,by omega⟩
  refine ⟨hm,odd,?_,?_,by simp,fun x xp => by simpa using pow_pos xp (2*m),by simp; omega,
    by simp,fun x => by simp [even.neg_pow],fun x => by simp [od.neg_pow]⟩
  · intro i hi; simp only [support_X_pow,Finset.mem_singleton] at hi; exact hi.ge
  · intro i hi; simp only [support_X_pow,Finset.mem_singleton] at hi; exact hi.ge

theorem monomial_preparation_eq (m : ℕ) {A : ℝ} (ap : 0<A) (b lam : ℝ) :
    preparedPolynomial (X^(2*m)) (X^(2*m-1)) m A b lam=X^(2*m)+C b*X^(2*m-1)+C lam*X^m := by
  apply Polynomial.funext; intro x
  simp only [preparedPolynomial,eval_add,eval_rescaled,eval_pow,eval_X,eval_C_mul,div_pow]
  field_simp

end SparseLienard
