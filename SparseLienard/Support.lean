module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Coefficients

@[expose] public section

noncomputable section
namespace SparseLienard
open Polynomial Set

def support48 : Finset ℕ :=
  {5,9,10,11,20,21,22,23,30,31,32,33,40,41,42,46,47,48}

theorem support48_size : support48.card = 18 := by decide +kernel

theorem support48_degree (c : support48 → ℝ) (hc : ∀ i, c i ≠ 0) :
    (primitive support48 c).natDegree = 48 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_primitive, dite_eq_right]
    intro h
    have : ∀ k ∈ support48, k ≤ 48 := by decide +kernel
    exact (this n h).not_gt hn
  · apply le_natDegree_of_ne_zero
    rw [coeff_primitive, dite_eq_left (by decide : 48 ∈ support48)]
    exact hc _

end SparseLienard
