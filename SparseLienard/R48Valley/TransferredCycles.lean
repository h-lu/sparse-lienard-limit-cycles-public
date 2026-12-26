module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.FiniteHeightTests
public import SparseLienard.TransferredWindows
public import SparseLienard.ClassicalRealization

public section

/-! Simultaneous window counts on the full support (4.1). The two
calibrated exterior images are counted on the isolated side. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Hilbert16Target R48Fold
open scoped Topology
set_option maxHeartbeats 850000

/-- On a single calibrated polynomial the three groups contribute
6L+j, 6L+j and 4L+j, with two additional isolated exterior images.
One common perturbation regularizes the three groups on their exact support. -/
theorem iterated_transferred_cycles : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    K.card=4*L+6+j.val ∧
      (∃ W : ℝ[X], W.support=K ∧ W.natDegree=blockDegree n L+8 ∧
        ∃ O : Fin (16*L+3*j.val+2) → Set Plane, Function.Injective O ∧ ∀ i,
          PeriodicOrbit (field W 1) (O i) ∧ IsolatedOrbit (field W 1) (O i)) ∧
      openRealization K (16*L+3*j.val) := by
  filter_upwards [iterated_finite_height_tests,eventually_ge_atTop 1] with n stages hn
  intro odd j L hl
  obtain ⟨E,Q,h,D,S,inc,hp,dinc,dp,stages⟩ := stages odd j L hl
  obtain ⟨T,⟨A,_,bound,shifts⟩,tp⟩ := ((stages 1 zero_lt_one).and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨s,scales⟩ := shifts.exists
  obtain ⟨R,⟨w,_,support,degree,portrait,tests⟩,rp⟩ :=
    ((scales 1 (1/4) (1/2) 1 1 zero_lt_one (by norm_num) (by norm_num) (by norm_num) le_rfl zero_lt_one).and
      (eventually_gt_atTop (0:ℝ))).exists
  have power := pow_pos tp (2*(129*n))
  obtain ⟨images,family⟩ := portrait.transferred_cycles tests
    (fun i j lt => mul_lt_mul_of_pos_left (inc lt) power) (fun i => mul_pos power (hp i))
    (fun i j lt => neg_lt_neg (mul_lt_mul_of_pos_left (dinc lt) power))
    (fun i => neg_lt_zero.mpr (mul_pos power (dp i))) bound rp (by norm_num) S.profile.seed_min S.profile.seed_odd
  have seed : 129*n∈(preparedDegrees n j L).toFinset := S.support ▸ Finset.mem_insert_self _ _
  have mem : 129*n∈(allDegrees n j L).toFinset := by
    simp only [allDegrees,List.toFinset_append]
    exact Finset.mem_union_left _ seed
  have number : j.val+6*L+(j.val+6*L+(j.val+4*L))=16*L+3*j.val := by omega
  rw [number] at images family
  rw [support,Finset.insert_eq_of_mem mem] at family
  exact ⟨(general_support hn hl (show j.val≤3 by omega)).2.1,⟨_,support,degree,images⟩,family⟩

theorem transferred_classical_family : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    let K := (allDegrees n j L).toFinset
    ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
      let P := primitive K c
      P.support=K ∧ (∀ i, c i≠0) ∧
        ∃ O : Fin (16*L+3*j.val) → Set Plane, Function.Injective O ∧ ∀ i, ClassicalHyperbolicOrbit P (O i) := by
  filter_upwards [iterated_transferred_cycles] with n result
  exact fun odd j L hL => (result odd j L hL).2.2.classical_family

end SparseLienard.R48Valley
