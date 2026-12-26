module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalInsertion
public import SparseLienard.R48Valley.InsertionScale
public import SparseLienard.R48Valley.InsertionArcs

@[expose] public section

/-! The old extrema and the two new extrema belong to one actual polynomial.
The support of its derivative bounds the number of positive roots with multiplicity. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly

abbrev InsertionBranches {n N : ℕ} (D : Landing n) (P : ℝ[X]) (α : ℝ)
    (O : CriticalPortrait (P+C α*X^(e n+2)) N) :=
  CriticalBranches O (insertedEvenPoly P α n) (fun S => α*S^(e n+2)) D.p
    ((evenPoly n).eval D.p) ((evenPoly n).derivative.derivative.eval D.p) D.c
    ((evenPoly n).eval D.c) ((evenPoly n).derivative.derivative.eval D.c)

theorem Landing.insertion_branches {n N : ℕ} (D : Landing n) (hn : 0<n) {P : ℝ[X]} {α : ℝ}
    (deg : P.natDegree<e n+2) (ap : 0<α) (O : CriticalPortrait (P+C α*X^(e n+2)) N) :
    Nonempty (InsertionBranches D P α O) := by
  let z := fun S : ℝ => (α*(η n-3)/S^516,α*2/S^774)
  have zl : Tendsto z atTop (𝓝 0) := (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 516≠0))).prodMk_nhds
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 774≠0)))
  obtain ⟨⟨peak⟩,⟨floor⟩⟩ := D.inserted_extrema hn deg ap
  refine ⟨⟨fun i => ?_,peak,floor⟩⟩
  have family := funext (inserted_even_expansion P α n)
  rw [family]
  exact (continued_critical_of_perturbation zl (O.critical i) (O.simple i)).some

theorem inserted_even_leading {n : ℕ} {P : ℝ[X]} {α S : ℝ} (deg : P.natDegree<e n+2) (ap : 0<α) (sp : 0<S) :
    let F := insertedEvenPoly P α n S
    F.natDegree=e n+2+774 ∧ F.leadingCoeff=α*2/S^774 ∧ F.eval 0=P.eval 0 := by
  let d := e n+2
  let b := α*(η n-3)/S^516
  let t := α*2/S^774
  have tp : 0<t := by dsimp [t]; positivity
  let low := P+C α*X^d+C b*X^(d+516)
  have lowdeg : low.natDegree≤d+516 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply (Polynomial.natDegree_add_le ..).trans
      exact max_le ((deg.le.trans (by omega : d≤d+516))) ((natDegree_C_mul_X_pow_le ..).trans (by omega))
    · exact natDegree_C_mul_X_pow_le ..
  have high := natDegree_C_mul_X_pow (d+774) t tp.ne'
  have apart : low.natDegree<(C t*X^(d+774)).natDegree := by rw [high]; omega
  rw [inserted_even_expansion]
  change (low+C t*X^(d+774)).natDegree=_ ∧ (low+C t*X^(d+774)).leadingCoeff=_ ∧ _
  refine ⟨(natDegree_add_eq_right_of_natDegree_lt apart).trans high,?_,?_⟩
  · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree apart),leadingCoeff_C_mul_X_pow]
  · simp [perturbedPolynomial,zero_pow]

theorem InsertionBranches.portrait {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O) :
    ∀ᶠ S in atTop, let F := insertedEvenPoly P α n S
      ∃ T : CriticalPortrait F (N+2),
        T.radius=Fin.snoc (Fin.snoc (fun i => (B.old i).point S) (B.peak.point S)) (B.floor.point S) ∧
        F.derivative.roots.countP (0<·)=N+2 ∧
        (∀ x>0, F.derivative.eval x=0 ↔ ∃ i, T.radius i=x) ∧
        ∀ i, F.eval ((B.old i).point S)<F.eval (B.floor.point S) := by
  apply O.insert_pair B.old B.peak B.floor D.shape.crest_lt_floor
  apply Eventually.of_forall
  intro S
  rw [inserted_even_expansion,perturbedPolynomial]
  apply (add_monomial_card_le ..).trans
  apply Nat.add_le_add_right
  exact (add_monomial_card_le ..).trans (Nat.add_le_add_right O.terms 1)

end SparseLienard.R48Valley
