module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedIncomingSigns
public import SparseLienard.R48Valley.PositiveRate

public section

/-! The six changes of sign in the physical incoming gaps for one frozen
isolated block. At any balanced coefficient in the full interval the
same seven marks give the six changes in the raw physical intercepts. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 16000
attribute [local irreducible] evenPoly oddPoly slopePoly

theorem prepared_isolated_incoming_signs :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ D : Landing n, ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
        (∀ i, let U := oneValleyVariations E (slopePoly n) Q D.p D.c (H i)
              0<(-1:ℝ)^i.val*U.1 ∧ 0<(-1:ℝ)^i.val*U.2) ∧
        ∀ b B : ℝ, 0<b → 0≤B → ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
          let P := preparedPolynomial E Q (129*n) T b lam
          ∃ yp ym : Fin 7 → ℝ, ∀ i,
            PhysicalIncomingMark P 1 (T^(258*n)*H i) (yp i) ∧
            PhysicalIncomingMark P (-1) (T^(258*n)*H i) (ym i) ∧
            0<(-1:ℝ)^i.val*((yp i-ordinaryLimit P 1 1)-(ym i-ordinaryLimit P 1 (-1))) ∧
            (ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) → 0<(-1:ℝ)^i.val*(yp i-ym i)) := by
  filter_upwards [six_six_regular_variation_changes,eventually_gt_atTop (0:ℕ)] with n lists hn
  intro odd
  obtain ⟨D,tests⟩ := lists
  refine ⟨D,fun j => ?_⟩
  obtain ⟨H,inc,pos,regular,signed⟩ := tests j
  refine ⟨H,inc,pos,signed,fun b B bp bn => ?_⟩
  have hj : j.val≤3 := by omega
  obtain ⟨de,lp⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,e2,q2,_⟩ := isolated_depth_data hn hj
  obtain ⟨ee,oq⟩ := isolated_parity hn hj
  obtain ⟨crit,_,_⟩ := D.simple_extrema hn
  have dc := (crit D.c (D.shape.crest_pos.trans D.shape.crest_lt_floor)).mpr (.inr rfl)
  have each (i : Fin 7) := D.shape.prepared_incoming_sign (m := 129*n) ⟨D.a_pos,D.a_lt_p⟩ D.attained
    (slopePoly_spec n) dc (by omega) ((by decide : Odd 129).mul odd) lp (by omega) (dq.trans_eq de.symm)
    (by omega) e2 q2 ee oq (pos i) (regular i).1 (signed i).2 bp bn
  filter_upwards [eventually_all.mpr each] with T bound
  intro lam small
  choose yp ym actual using fun i => bound i lam small
  refine ⟨yp,ym,fun i => ?_⟩
  obtain ⟨left,right,sgn⟩ := actual i
  rw [show 2*(129*n)=258*n by omega] at left right
  refine ⟨left,right,sgn,fun balance => ?_⟩
  rw [balance] at sgn
  simpa only [sub_sub_sub_cancel_right] using sgn

end SparseLienard.R48Valley
