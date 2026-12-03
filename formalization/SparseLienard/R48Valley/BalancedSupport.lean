import SparseLienard.R48Valley.BalancedIsolated
import SparseLienard.SeedBalanceSign
import SparseLienard.PreparedSupport

/-! For the unshifted isolated block the bounded balancing coefficient
lies in a negative interval, so all seven physical coefficients survive. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Finset Set
open scoped Topology
set_option maxRecDepth 10000

theorem isolated_unshifted_low_odd {n : ℕ} (hn : 0<n) : (oddPoly n 0).coeff (258*n-1)=1 := by
  have poweq : e n+1=258*n-1 := by dsimp [e]; omega
  simp [oddPoly,shiftedProfile,oddCoeff,oddOffset,Fin.sum_univ_three,C_mul_X_pow_eq_monomial,coeff_monomial,poweq]

attribute [local irreducible] evenPoly oddPoly preparedPolynomial preparedBalance

theorem balanced_unshifted_support {n : ℕ} (hn : 0<n) (on : Odd n) {b : ℝ} (bp : 0<b) :
    let d := 258*n
    let m := 129*n
    ∃ l u : ℝ, l<u ∧ u<0 ∧ ∀ᶠ A : ℝ in atTop,
      let a := preparedBalance (evenPoly n) (oddPoly n 0) m A b
      let P := preparedPolynomial (evenPoly n) (oddPoly n 0) m A b a
      a∈Ioo l u ∧ ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) ∧
        P.support={m,d-1,d,d+257,d+516,d+773,d+774} ∧ P.support.card=7 ∧ P.natDegree=d+774 := by
  let d := 258*n
  let m := 129*n
  let E := evenPoly n
  let Q := oddPoly n 0
  have hd : 2*m=d := by dsimp [m,d]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have om : Odd m := (by decide : Odd 129).mul on
  obtain ⟨se,so⟩ := isolated_support (j := 0) (by decide) hn
  obtain ⟨el,ql,ec⟩ := isolated_low_data hn 0
  obtain ⟨even,odd⟩ := isolated_parity hn (j := 0) (by decide)
  have dq := (isolated_depth_data hn (j := 0) (by decide)).1.trans_eq (isolated_even_degree_leading hn).1.symm
  have cp : 0<E.coeff (2*m) := ec.symm ▸ zero_lt_one
  have qc : 0<Q.coeff (2*m-1) := by rw [hd]; exact (isolated_unshifted_low_odd hn).symm ▸ zero_lt_one
  obtain ⟨l,u,lu,un,window⟩ := prepared_balance_negative_interval hm om el ql cp qc (fun _ => evenPoly_pos n) dq even odd bp
  obtain ⟨_,_,_,_,bal⟩ := prepared_balance_limit hm om el ql cp (fun _ => evenPoly_pos n) dq even odd b
  dsimp only
  refine ⟨l,u,lu,un,?_⟩
  filter_upwards [window,bal,eventually_gt_atTop (0:ℝ)] with A inside zero ap
  let a := preparedBalance E Q m A b
  let P := preparedPolynomial E Q m A b a
  have nz : a≠0 := (inside.2.trans un).ne
  have edata : E.support={d,d+516,d+774} := se
  have qdata : Q.support={d-1,d+257,d+773} := by
    simpa only [Nat.mul_zero,Nat.add_zero,show 258*n-1+258=d+257 by dsimp [d]; omega,
      show 258*n+774-1=d+773 by rfl] using so
  have mainpow : m<d-1 := by dsimp [m,d]; omega
  have dis : Disjoint E.support Q.support := by
    rw [edata,qdata,Finset.disjoint_left]
    intro k e q
    simp only [Finset.mem_insert,Finset.mem_singleton] at e q
    omega
  have out : m∉E.support∪Q.support := by
    rw [edata,qdata]; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; omega
  have exactSupp : P.support={m,d-1,d,d+257,d+516,d+773,d+774} := by
    rw [show P.support=_ from preparedPolynomial_support ap.ne' bp.ne' nz dis out,edata,qdata]
    ext k; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
  refine ⟨inside,(zero.2 _).mpr rfl,exactSupp,?_,?_⟩
  · rw [exactSupp]
    simp only [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega : m∉({d-1,d,d+257,d+516,d+773,d+774}:Finset ℕ)),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega : d-1∉({d,d+257,d+516,d+773,d+774}:Finset ℕ))]
    simp [Finset.card_insert_of_notMem]
  · apply eq_natDegree_of_le_mem_support
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk; by_contra ne
      have mem := mem_support_iff.mpr ne
      rw [exactSupp] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega
    · rw [exactSupp]; simp [d]

end SparseLienard.R48Valley
