module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedIncomingRate
public import SparseLienard.R48Valley.PolynomialData
public import SparseLienard.R48Valley.PositiveLists

public section

/-! The two actual incoming rays of the prepared isolated block, on the
whole positive-height window and at the seven regular positive tests. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

theorem isolated_even_degree_leading {n : ℕ} (hn : 0 < n) :
    (evenPoly n).natDegree=258*n+774 ∧ 0 < (evenPoly n).leadingCoeff := by
  have supp := (isolated_support (j := 0) (by decide) hn).1
  have degree : (evenPoly n).natDegree=258*n+774 := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk; by_contra nz; have mem := mem_support_iff.mpr nz
      rw [supp] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega
    · exact le_natDegree_of_mem_supp _ (by rw [supp]; simp)
  have tail := (tendsto_pow_atTop (α := ℝ) (show 258*n+774≠0 by omega)).const_mul_atTop
    (div_pos (η_pos n) (by norm_num : (0:ℝ)<36))
  have grow : Tendsto (evenPoly n).eval atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop (1:ℝ)).mono fun r hr => isolated_tail hn r hr) tail
  have nn := (tendsto_atTop_iff_leadingCoeff_nonneg.mp grow).2
  have nz : evenPoly n≠0 := fun eq => by rw [eq,natDegree_zero] at degree; omega
  exact ⟨degree,lt_of_le_of_ne nn (Ne.symm (leadingCoeff_ne_zero.mpr nz))⟩

/-- The same seven heights carrying the two alternating first variations
have genuine physical incoming marks on both sides. The logarithmic
distance to each side's ordinary limit has a single O(S⁻²) bound for
the full seed interval. -/
theorem prepared_isolated_positive_rates : ∀ᶠ n : ℕ in atTop, Odd n → ∃ D : Landing n, ∀ j : Fin 4,
    let E := evenPoly n
    let Q := oddPoly n j
    let m := 129*n
    ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      (∀ i, let U := oneValleyVariations E (slopePoly n) Q D.p D.c (H i)
            0<(-1:ℝ)^i.val*U.1 ∧ 0<(-1:ℝ)^i.val*U.2) ∧
      ∀ b B : ℝ, ∃ (g k w : ℝ[X]), (∀ x, x*g.eval x=E.derivative.eval x) ∧
        (∀ x, x*k.eval x=Q.derivative.eval x) ∧ (∀ x, x*w.eval x=(X^m : ℝ[X]).derivative.eval x) ∧
        ∃ A>0, AboveHeightCut E Q (X^m) (H (Fin.last 6)) A ∧ ∃ C>0, ∀ᶠ S : ℝ in atTop, ∀ lam : ℝ, |lam| ≤ B →
          ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ h∈Icc 0 (H (Fin.last 6)),
          let P := preparedPolynomial E Q m S b lam
          let V := S^(258*n)
          let z := (σ*(b/S),σ*(lam/S^m))
          ∃ y : ℝ, PhysicalIncomingMark P σ (V*h) y ∧ y < ordinaryLimit P 1 σ ∧
            |-(S/V)^2*Real.log ((ordinaryLimit P 1 σ-y)/V)-cappedInwardAction
              (perturbedProfile E Q (X^m) z) (perturbedPolynomial g k w z) h A| ≤ C/S^2 := by
  filter_upwards [six_six_regular_variation_changes,eventually_gt_atTop (0:ℕ)] with n lists hn
  intro no
  obtain ⟨D,tests⟩ := lists
  refine ⟨D,fun j => ?_⟩
  obtain ⟨H,inc,hp,_,sign⟩ := tests j
  refine ⟨H,inc,hp,sign,fun b B => ?_⟩
  obtain ⟨de,lp⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,e2,q2,_⟩ := isolated_depth_data hn (show j.val≤3 by omega)
  obtain ⟨ee,oq⟩ := isolated_parity hn (show j.val≤3 by omega)
  simpa only [show 2*(129*n)=258*n by omega] using
    (prepared_positive_incoming_rate (b := b) (B := B) (m := 129*n) (hp (Fin.last 6)).le
      (by omega) ((by decide : Odd 129).mul no) lp (by omega) (dq.trans_eq de.symm) (by omega) e2 q2 ee oq)

end SparseLienard.R48Valley
