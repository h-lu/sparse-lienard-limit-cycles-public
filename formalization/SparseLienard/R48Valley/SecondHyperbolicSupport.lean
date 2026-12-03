import SparseLienard.R48Valley.SecondNewCycles

/-! The nearby open family furnished by the second insertion has eleven
nonzero powers. Only the six new ordinary brackets enter this count. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 650000
attribute [local irreducible] evenPoly oddPoly preparedPolynomial preparedBalance

def secondInsertionSupport (n j : ℕ) : Finset ℕ :=
  let d := 258*n
  {129*n,d,d+516,d+774,d+1290,d+1548,d-1+2*j,d-1+2*j+258,d+773,d+1031,d+1547}

theorem secondInsertionSupport_card {n : ℕ} (hn : 0<n) (j : Fin 4) :
    (secondInsertionSupport n j).card=11 := by
  have hj := j.isLt
  simp (disch := (simp only [Finset.mem_insert,Finset.mem_singleton]; omega))
    [secondInsertionSupport,Finset.card_insert_of_notMem]

theorem secondInsertionSupport_degree {P : ℝ[X]} {n : ℕ} (j : Fin 4)
    (support : P.support=secondInsertionSupport n j) : P.natDegree=258*n+1548 := by
  have hj := j.isLt
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i large
    apply notMem_support_iff.mp
    rw [support]
    simp only [secondInsertionSupport,Finset.mem_insert,Finset.mem_singleton]
    omega
  · apply le_natDegree_of_ne_zero
    apply mem_support_iff.mp
    rw [support]; simp [secondInsertionSupport]

theorem second_prepared_support {n : ℕ} (hn : 0<n) (on : Odd n) (j : Fin 4) {S T : ℝ} (sp : 0<S) (tp : 0<T)
    {b : ℝ} (bp : 0<b) (lam : ℝ) :
    let E := evenPoly n
    let Q := oddPoly n j
    let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
    let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
    insert (129*n) (preparedPolynomial F G (129*n) T b lam).support=secondInsertionSupport n j := by
  let d := 258*n
  let E := evenPoly n
  let Q := oddPoly n j
  let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
  let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
  have hj : j.val ≤ 3 := by omega
  obtain ⟨data,de,dq⟩ := isolated_preparation_profile hn on j
  have ch : e (n+3)+2=d+774 := by dsimp [e,d]; omega
  have co : e (n+3)+1=d+773 := by dsimp [e,d]; omega
  have nz : Q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (fun zero => by
    have dz : Q.natDegree=e (n+3)+1 := dq
    simp [zero] at dz)
  have er : E.eraseLead.natDegree<e (n+3)+2 := by have := E.eraseLead_natDegree_le; change E.natDegree=_ at de; omega
  have qr : Q.eraseLead.natDegree<e (n+3)+1 := by have := Q.eraseLead_natDegree_le; change Q.natDegree=_ at dq; omega
  obtain ⟨es,qs⟩ := inserted_pair_support (by omega : 0<n+3) (j := 0) (by decide) er qr data.leading.ne' nz sp.ne'
  obtain ⟨eS,qS⟩ := isolated_support hj hn
  change E.support={d,d+516,d+774} at eS
  change Q.support={d-1+2*j.val,d-1+2*j.val+258,d+774-1} at qS
  have d' : 258*(n+3)=d+774 := by dsimp [d]; omega
  have eD : E.natDegree=d+774 := de.trans ch
  have qD : Q.natDegree=d+773 := dq.trans co
  have ev : F.support={d,d+516,d+774,d+1290,d+1548} := by
    ext i
    rw [show F.support=_ from es,eraseLead_support,eS,eD]
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_erase,d']
    omega
  have od : G.support={d-1+2*j.val,d-1+2*j.val+258,d+773,d+1031,d+1547} := by
    ext i
    rw [show G.support=_ from qs,eraseLead_support,qS,qD]
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_erase,d',Nat.mul_zero,Nat.add_zero]
    omega
  have apart : Disjoint F.support G.support := by
    rw [ev,od,Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hx'
    dsimp only [d] at hx hx'
    omega
  dsimp only
  rw [prepared_rotation_support tp.ne' bp.ne' apart]
  change insert (129*n) (F.support∪G.support)=_
  rw [ev,od]
  ext i
  simp only [secondInsertionSupport,d,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
  tauto

/-- An explicit eleven-term support with a nonempty open set realizing
six hyperbolic cycles, derived from the new ordinary windows on the
two-valley preparation. -/
theorem second_insertion_open_six :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, openRealization (secondInsertionSupport n j) 6 := by
  filter_upwards [second_insertion_new_cycles,eventually_gt_atTop (0:ℕ)] with n block hn
  intro on j
  have actual := block on j 1 1 zero_lt_one zero_lt_one
  have id (U : ℝ[X]) : rescaled U 1 1=U := by
    apply Polynomial.funext; intro x; simp
  simp only [one_pow,one_mul,id] at actual
  obtain ⟨_,_,_,scales⟩ := actual
  obtain ⟨S,present,sp⟩ := (scales.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨T,marks,tp⟩ := ((present 1 zero_lt_one).and (eventually_gt_atTop (0:ℝ))).exists
  have result := marks.2.2.1
  rwa [second_prepared_support hn on j sp tp zero_lt_one] at result

end SparseLienard.R48Valley
