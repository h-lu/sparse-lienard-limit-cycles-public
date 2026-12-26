module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.LocalBlock

public section

/-! Exact support consequences, parity and power growth of the isolated
block used by both positive- and negative-height transfers. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly

theorem isolated_parity {n j : ℕ} (hn : 0<n) (hj : j≤3) :
    (∀ r, (evenPoly n).eval (-r)=(evenPoly n).eval r) ∧
    ∀ r, (oddPoly n j).eval (-r)= -(oddPoly n j).eval r := by
  have d : Even (e n+2) := ⟨129*n,by dsimp [e]; omega⟩
  have p : Odd (e n+(1+2*j)) := ⟨129*n-1+j,by dsimp [e]; omega⟩
  have k : Even (774-2*j) := ⟨387-j,by omega⟩
  have e258 : Even 258 := by decide
  constructor
  · intro r; simp only [evenPoly_eval,d.neg_pow,e258.neg_pow]
  · intro r; simp only [oddPoly_eval,oddShape,p.neg_pow,e258.neg_pow,k.neg_pow,neg_mul]

theorem isolated_tail {n : ℕ} (hn : 0<n) (r : ℝ) (hr : 1≤r) :
    η n/36*r^(258*n+774)≤(evenPoly n).eval r := by
  have rp := zero_le_one.trans hr
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have bound := evenShape_lower (η_pos n) η1 (pow_nonneg rp 258)
  rw [← pow_mul] at bound
  rw [evenPoly_eval,show e n+2=258*n by dsimp [e]; omega,pow_add]
  linarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg rp (258*n)),
    mul_nonneg (div_nonneg (η_pos n).le (by norm_num : (0:ℝ)≤36)) (pow_nonneg rp (258*n))]

theorem isolated_depth_data {n j : ℕ} (hn : 0<n) (hj : j≤3) :
    (oddPoly n j).natDegree<258*n+774 ∧ X^2∣evenPoly n ∧ X^2∣oddPoly n j ∧
      ∀ r≥0, 0≤(evenPoly n).eval r := by
  obtain ⟨se,so⟩ := isolated_support hj hn
  have dQ : (oddPoly n j).natDegree<258*n+774 := by
    have le : (oddPoly n j).natDegree≤258*n+774-1 := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro k h; by_contra nz; have mem := mem_support_iff.mpr nz
      rw [so] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega)
    omega
  have ed : X^2∣evenPoly n := X_pow_dvd_iff.mpr (by
    intro k h; by_contra nz; have mem := mem_support_iff.mpr nz
    rw [se] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega)
  have qd : X^2∣oddPoly n j := X_pow_dvd_iff.mpr (by
    intro k h; by_contra nz; have mem := mem_support_iff.mpr nz
    rw [so] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega)
  have nonneg (r : ℝ) (rp : 0≤r) : 0≤(evenPoly n).eval r := by
    rw [evenPoly_eval]; exact mul_nonneg (pow_nonneg rp _) (evenShape_pos (η_pos n) (pow_nonneg rp _)).le
  exact ⟨dQ,ed,qd,nonneg⟩

end SparseLienard.R48Valley
