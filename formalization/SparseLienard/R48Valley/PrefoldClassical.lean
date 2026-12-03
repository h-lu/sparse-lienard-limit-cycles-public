import SparseLienard.R48Valley.PreparedSignLists
import SparseLienard.ClassicalRealization

/-! Exact cardinality and degree of the full pre-fold family. Its ordinary
brackets yield a single open coefficient family in classical coordinates. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial Hilbert16Target
open scoped Topology

theorem prepared_support_data {n L j : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ L) (hj : j≤3) :
    (preparedDegrees n j L).toFinset.card=4*L+3+j ∧
    (∀ i∈(preparedDegrees n j L).toFinset, i≤blockDegree n L) ∧
    blockDegree n L∈(preparedDegrees n j L).toFinset := by
  obtain ⟨ordered,card,_,_⟩ := general_support hn hl hj
  have nd := ordered.imp (fun {a b} lt => Nat.ne_of_lt lt)
  rw [List.toFinset_card_of_nodup nd] at card
  obtain ⟨pre,_,cross⟩ := List.pairwise_append.mp ordered
  refine ⟨?_,?_,?_⟩
  · rw [List.toFinset_card_of_nodup (pre.imp (fun {a b} lt => Nat.ne_of_lt lt))]
    simp only [allDegrees,List.length_append,List.length_cons,List.length_nil] at card
    omega
  · intro i mem
    exact Nat.le_of_lt_succ (cross i (List.mem_toFinset.mp mem) (blockDegree n L+1) (by simp))
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L≠0 by omega)
    have eq : blockDegree n (t+1)=blockDegree n t+774 := by dsimp [blockDegree]; omega
    simp [preparedDegrees,eq]

theorem iterated_prefold_classical : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let S := (preparedDegrees n j L).toFinset
    S.card=4*L+3+j.val ∧ ∃ U : Set (S → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive S c
      P.support=S ∧ (∀ i, c i≠0) ∧ P.natDegree=258*n+774*L ∧
      ∃ O : Fin (6*L+j.val) → Set Plane, Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  filter_upwards [iterated_prefold_open_cycles,eventually_ge_atTop 1] with n openSet hn
  intro on j L hl
  obtain ⟨card,bound,top⟩ := prepared_support_data hn hl (show j.val≤3 by omega)
  obtain ⟨U,op,inh,all⟩ := (openSet on j L hl).classical_family
  refine ⟨card,U,op,inh,fun c inside => ?_⟩
  obtain ⟨sp,nz,cycles⟩ := all c inside
  refine ⟨sp,nz,?_,cycles⟩
  have deg : (primitive _ c).natDegree=blockDegree n L := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_mem_supp _ (sp.symm ▸ top))
    intro k large
    by_contra ne
    exact large.not_ge (bound k (sp ▸ mem_support_iff.mpr ne))
  exact deg.trans (by dsimp [blockDegree]; omega)

end SparseLienard.R48Valley

