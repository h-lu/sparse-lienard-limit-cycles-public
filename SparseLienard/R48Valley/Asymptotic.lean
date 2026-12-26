module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.TransferredCycles
public import SparseLienard.LinearCountLiminf

public section

/-! The three physically transferred windows already suffice for the
published lower-limit corollary, independently of the ten finite additions. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter
open scoped ENNReal Topology

theorem transferred_count {L j : ℕ} (hl : 1≤L) (hj : j≤3) :
    ((16*L+3*j : ℕ) : ℝ≥0∞)≤cycleSup (4*L+6+j) true := by
  obtain ⟨N,ready⟩ := eventually_atTop.mp iterated_transferred_cycles
  let n := 2*N+1
  have large : N≤n := by dsimp [n]; omega
  have odd : Odd n := ⟨N,rfl⟩
  obtain ⟨card,_,family⟩ := ready n large odd ⟨j,by omega⟩ L hl
  have zero : 0∉(allDegrees n j L).toFinset := by
    intro h
    have bad := ((general_support (n := n) (by dsimp [n]; omega) hl hj).2.2.1 0 (List.mem_toFinset.mp h)).1
    omega
  exact card ▸ family.le_cycleSup zero

theorem transferred_linear_bound {k : ℕ} (hk : 10≤k) : ((4*k-27 : ℕ) : ℝ≥0∞)≤cycleSup k true := by
  let L := (k-6)/4
  let j := (k-6)%4
  have split : k=4*L+6+j := by dsimp [L,j]; omega
  have hl : 1≤L := by dsimp [L]; omega
  have hj : j≤3 := by dsimp [j]; omega
  have bound := transferred_count hl hj
  rw [← split] at bound
  exact le_trans (by exact_mod_cast (show 4*k-27≤16*L+3*j by omega)) bound

/-- Both lower-limit inequalities of Theorem 1.1 for the physical cycle
suprema. The constant loss in the finite estimate vanishes in this limit. -/
theorem asymptotic_bounds :
    (4 : ℝ≥0∞) ≤ liminf (fun k : ℕ => cycleSup k true / k) atTop ∧
      liminf (fun k : ℕ => cycleSup k true / k) atTop ≤ liminf (fun k : ℕ => cycleSup k false / k) atTop := by
  refine ⟨linear_count_liminf (b := 27) (by decide : 1≤4) ?_,liminf_le_liminf (.of_forall fun k =>
    ENNReal.div_le_div_right (hyper_le_isolated k) _)⟩
  filter_upwards [eventually_ge_atTop 10] with k hk
  exact transferred_linear_bound hk

end SparseLienard.R48Valley
