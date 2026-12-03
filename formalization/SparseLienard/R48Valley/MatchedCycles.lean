import SparseLienard.R48Valley.MatchedSupport
import SparseLienard.ClassicalRealization

/-! Integer counts attained after the three matches. The two exterior
marks are isolated on the calibrated field; the ordinary windows also
admit simultaneous regularization throughout an open coefficient family. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target R48Fold
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 850000

theorem PhysicalOuterPortrait.isolated_cycles {n m : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {R H s l a b : ℝ} (D : PhysicalOuterPortrait P m y R H s l a b) (order : StrictMono y) :
    ∃ O : Fin (n+2) → Set Plane, Function.Injective O ∧ ∀ i,
      PeriodicOrbit (field P 1) (O i) ∧ IsolatedOrbit (field P 1) (O i) := by
  obtain ⟨A,_,_,S,_,_,_,_,_,_,_,_,above₁,above₂,A₁,A₂,distinct,first,second⟩ := D.marks
  obtain ⟨old,inj,entry⟩ := D.windows.isolated
  let outer : Fin 2 → Set Plane := ![A₁,A₂]
  have outerInj : Function.Injective outer := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [outer]
  have different (i : Fin n) {z : ℝ} {C : Set Plane} (above : y (Fin.last n)<z)
      (hit : C∩upperAxis={axis z}) : old i≠C := by
    obtain ⟨_,u,loc,sectionHit⟩ := entry i
    intro eq
    have mark := sectionHit.symm.trans ((congrArg (·∩upperAxis) eq).trans hit)
    have same : u=z := axis_injective (singleton_injective mark)
    exact (loc.2.trans ((order.monotone (Fin.le_last _)).trans_lt above)).ne same
  have apart (i : Fin n) (j : Fin 2) : old i≠outer j := by
    fin_cases j
    · exact different i above₁ first.2.2
    · exact different i above₂ second.2.2
  let orbit := Sum.elim old outer
  have allInj : Function.Injective orbit := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inj eq)
    · exact False.elim (apart i j eq)
    · exact False.elim (apart j i eq.symm)
    · exact congrArg Sum.inr (outerInj eq)
  have prop (i : Fin n ⊕ Fin 2) : PeriodicOrbit (field P 1) (orbit i) ∧ IsolatedOrbit (field P 1) (orbit i) := by
    rcases i with i|i
    · exact (entry i).1
    · fin_cases i
      · exact ⟨first.1,first.2.1⟩
      · exact ⟨second.1,second.2.1⟩
  exact ⟨orbit ∘ finSumFinEquiv.symm,allInj.comp finSumFinEquiv.symm.injective,fun i => prop _⟩

namespace R48Valley

/-- Attained on the full terminal support: a single calibrated polynomial
has 6L+j+2 isolated images, and a nearby open set preserves 6L+j ordinary
windows as distinct hyperbolic classical cycles. -/
theorem iterated_matched_cycles : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    K.card=4*L+6+j.val ∧
      (∃ W : ℝ[X], W.support=K ∧ W.natDegree=blockDegree n L+8 ∧
        ∃ O : Fin (6*L+j.val+2) → Set Plane, Function.Injective O ∧ ∀ i,
          PeriodicOrbit (field W 1) (O i) ∧ IsolatedOrbit (field W 1) (O i)) ∧
      ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
        let P := primitive K c
        P.support=K ∧ (∀ i, c i≠0) ∧ ∃ O : Fin (6*L+j.val) → Set Plane,
          Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  filter_upwards [iterated_matched_support,eventually_ge_atTop 1] with n prepared hn
  intro on j L hl
  obtain ⟨E,Q,h,D,S,inc,_,scales⟩ := prepared on j L hl
  obtain ⟨T,runs,tp⟩ := ((scales 1 zero_lt_one).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨R,w,_,support,degree,portrait⟩ := (runs.2 1 0 (1/4) (1/2) 1 zero_lt_one
    (by norm_num) (by norm_num) (by norm_num) le_rfl).exists
  have images := portrait.isolated_cycles (fun i j lt => mul_lt_mul_of_pos_left (inc lt) (pow_pos tp _))
  have family := portrait.windows.open_family
  have seed : 129*n∈(preparedDegrees n j L).toFinset := S.support ▸ Finset.mem_insert_self _ _
  have mem : 129*n∈(allDegrees n j L).toFinset := by simp only [allDegrees,List.toFinset_append]; exact Finset.mem_union_left _ seed
  rw [support,Finset.insert_eq_of_mem mem,Nat.add_comm j.val] at family
  refine ⟨(general_support hn hl (show j.val≤3 by omega)).2.1,⟨_,support,degree,?_⟩,family.classical_family⟩
  rw [show j.val+6*L+2=6*L+j.val+2 by omega] at images
  exact images

end R48Valley
end SparseLienard
