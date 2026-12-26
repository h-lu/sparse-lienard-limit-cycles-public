module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedValleyTests
public import SparseLienard.R48Valley.InsertedPortrait

public section

/-! The four new coefficients preserve the low seed data of a preparation.
The old leading monomials are retained once, at their original powers. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 450000

theorem next_preparation_profile {E Q : ℝ[X]} {m n : ℕ} (old : PreparationProfile E Q m)
    (hn : 0<n) (de : E.natDegree=e n+2) (dq : Q.natDegree=e n+1) {S : ℝ} (sp : 0<S)
    (positive : ∀ x>0, 0<(insertedEvenPoly E.eraseLead E.leadingCoeff n S).eval x) :
    PreparationProfile (insertedEvenPoly E.eraseLead E.leadingCoeff n S)
      (insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S) m := by
  let d := e n+2
  let p := e n+1
  let F := insertedEvenPoly E.eraseLead E.leadingCoeff n S
  let G := insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S
  have ep : E.eraseLead.natDegree<d := by have := E.eraseLead_natDegree_le; dsimp [d]; omega
  have qp : Q.eraseLead.natDegree<p := by have := Q.eraseLead_natDegree_le; dsimp [p]; omega
  have nz : Q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (fun zero => by simp [zero] at dq)
  have low := le_natDegree_of_ne_zero old.coefficient.ne'
  have dform : d=258*n := by dsimp [d,e]; omega
  have pform : p=258*n-1 := by dsimp [p,e]; omega
  obtain ⟨es,qs⟩ := inserted_pair_support hn (j := 0) (by decide) ep qp old.leading.ne' nz sp.ne'
  have top := inserted_even_leading ep old.leading sp
  have esub : E.eraseLead.support ⊆ E.support := by rw [eraseLead_support]; apply Finset.erase_subset
  have qsub : Q.eraseLead.support ⊆ Q.support := by rw [eraseLead_support]; apply Finset.erase_subset
  have deq : E.eraseLead+C E.leadingCoeff*X^d=E := by simpa only [de,d] using E.eraseLead_add_C_mul_X_pow
  have qeq : Q.eraseLead+C Q.leadingCoeff*X^p=Q := by simpa only [dq,p] using Q.eraseLead_add_C_mul_X_pow
  have ef : F=E+C (E.leadingCoeff*(η n-3)/S^516)*X^(d+516)+C (E.leadingCoeff*2/S^774)*X^(d+774) := by
    change insertedEvenPoly _ _ _ _=_
    rw [inserted_even_expansion]
    simp only [perturbedPolynomial,show e n+2=d from rfl,deq]
  have qf : G=Q+C (Q.leadingCoeff*(-(9/8+q n))/S^258)*X^(p+258)+C (Q.leadingCoeff*(1/8)/S^774)*X^(p+774) := by
    change insertedOddPoly _ _ _ _ _=_
    rw [inserted_odd_expansion]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero,perturbedPolynomial]
    rw [show e n+1=p from rfl,qeq]
  have even : Even d := ⟨129*n,by omega⟩
  have odd : Odd p := ⟨129*n-1,by omega⟩
  have lp : 0<F.leadingCoeff := top.2.1 ▸ (div_pos (mul_pos old.leading (by norm_num)) (pow_pos sp _))
  refine ⟨old.seed_min,old.seed_odd,?_,?_,?_,positive,?_,lp,?_,?_⟩
  · intro i hi
    rw [es,Finset.mem_union] at hi
    rcases hi with oldi|newi
    · exact old.even_low i (esub oldi)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at newi
      omega
  · intro i hi
    rw [qs,Finset.mem_union] at hi
    rcases hi with oldi|newi
    · exact old.odd_low i (qsub oldi)
    · simp only [Nat.mul_zero,Nat.add_zero,Finset.mem_insert,Finset.mem_singleton] at newi
      omega
  · change 0<F.coeff (2*m)
    rw [ef]
    simpa [coeff_add,C_mul_X_pow_eq_monomial,coeff_monomial,show d+516≠2*m by omega,show d+774≠2*m by omega] using old.coefficient
  · rw [top.1]
    have bound : G.natDegree ≤ e n+2+774-1 := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro k hk
      by_contra ne
      have mem : k∈G.support := mem_support_iff.mpr ne
      rw [show G.support=_ from qs,Finset.mem_union] at mem
      rcases mem with prev|newi
      · have := le_natDegree_of_mem_supp k (qsub prev); omega
      · simp only [Nat.mul_zero,Nat.add_zero,Finset.mem_insert,Finset.mem_singleton] at newi
        omega)
    change G.natDegree<_
    omega
  · intro x
    change F.eval (-x)=F.eval x
    rw [ef]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,old.even_eval,
      (even.add (by decide : Even 516)).neg_pow,(even.add (by decide : Even 774)).neg_pow]
  · intro x
    change G.eval (-x)= -G.eval x
    rw [qf]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,old.odd_eval,
      (odd.add_even (by decide : Even 258)).neg_pow,(odd.add_even (by decide : Even 774)).neg_pow]
    ring

end SparseLienard.R48Valley
