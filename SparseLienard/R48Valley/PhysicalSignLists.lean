module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedOrdinarySigns
public import SparseLienard.R48Valley.PositiveIncoming
public import SparseLienard.R48Valley.PhysicalDepth

public section

/-! The two positive-height sign lists and the negative-depth list for
one isolated block, simultaneously on the same classical field for each
scale and bounded seed coefficient. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 16000
attribute [local irreducible] evenPoly oddPoly slopePoly

/-- At positive heights the ordinary left-minus-right and incoming
right-minus-left relative gaps have the same six sign changes. At equal
ordinary limits these are raw lower-axis comparisons. The negative
depths have four changes in the raw incoming intercept difference. -/
theorem prepared_isolated_six_six_four :
    ∀ᶠ n : ℕ in atTop, Odd n → ∃ D : Landing n, ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
        (∀ i, let U := oneValleyVariations E (slopePoly n) Q D.p D.c (H i)
              0<(-1:ℝ)^i.val*U.1 ∧ 0<(-1:ℝ)^i.val*U.2) ∧
        StrictMono (fun i => (depthNode i)^n) ∧ (∀ i, 0<(depthNode i)^n) ∧
        ∀ b B : ℝ, 0<b → 0≤B → ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
          let P := preparedPolynomial E Q (129*n) T b lam
          let V := T^(258*n)
          (∀ i : Fin 7, ∃ op om ip im : ℝ,
            Nonempty (HalfFlight (field P 1) 1 (V*H i) op) ∧ Nonempty (HalfFlight (field P 1) (-1) (V*H i) om) ∧
            PhysicalIncomingMark P 1 (V*H i) ip ∧ PhysicalIncomingMark P (-1) (V*H i) im ∧
            0<(-1:ℝ)^i.val*((om-ordinaryLimit P 1 (-1))-(op-ordinaryLimit P 1 1)) ∧
            0<(-1:ℝ)^i.val*((ip-ordinaryLimit P 1 1)-(im-ordinaryLimit P 1 (-1))) ∧
            (ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) → 0<(-1:ℝ)^i.val*(om-op) ∧ 0<(-1:ℝ)^i.val*(ip-im))) ∧
          ∀ i : Fin 5, ∃ ip im : ℝ, PhysicalIncomingMark P 1 (-(V*(depthNode i)^n)) ip ∧
            PhysicalIncomingMark P (-1) (-(V*(depthNode i)^n)) im ∧ 0<(-1:ℝ)^i.val*(ip-im) := by
  filter_upwards [six_six_regular_variation_changes,prepared_isolated_depth_signs,eventually_gt_atTop (0:ℕ)] with n signs depth hn
  intro odd
  obtain ⟨D,tests⟩ := signs
  refine ⟨D,fun j => ?_⟩
  obtain ⟨H,inc,pos,avoid,signed⟩ := tests j
  refine ⟨H,inc,pos,signed,depthNodes_ordered hn,fun i => pow_pos (depthNode_positive i) n,fun b B bp bn => ?_⟩
  have hj : j.val≤3 := by omega
  obtain ⟨de,lp⟩ := isolated_even_degree_leading hn
  obtain ⟨dq,e2,q2,_⟩ := isolated_depth_data hn hj
  obtain ⟨ee,oq⟩ := isolated_parity hn hj
  obtain ⟨crit,_,_⟩ := D.simple_extrema hn
  have dc := (crit D.c (D.shape.crest_pos.trans D.shape.crest_lt_floor)).mpr (.inr rfl)
  have ordinary (i : Fin 7) := D.shape.prepared_ordinary_sign (m := 129*n) ⟨D.a_pos,D.a_lt_p⟩ D.attained
    (slopePoly_spec n) crit (by omega) ((by decide : Odd 129).mul odd) lp (by omega) (dq.trans_eq de.symm)
    (by omega) e2 q2 ee oq (pos i) (avoid i).1 (avoid i).2 (signed i).1 bp bn
  have incoming (i : Fin 7) := D.shape.prepared_incoming_sign (m := 129*n) ⟨D.a_pos,D.a_lt_p⟩ D.attained
    (slopePoly_spec n) dc (by omega) ((by decide : Odd 129).mul odd) lp (by omega) (dq.trans_eq de.symm)
    (by omega) e2 q2 ee oq (pos i) (avoid i).1 (signed i).2 bp bn
  filter_upwards [eventually_all.mpr ordinary,eventually_all.mpr incoming,depth odd j b B bp bn] with T finite rays negative
  intro lam l
  refine ⟨fun i => ?_,negative lam l⟩
  obtain ⟨op,om,OP,OM,o⟩ := finite i lam l
  obtain ⟨ip,im,IP,IM,iSign⟩ := rays i lam l
  rw [show 2*(129*n)=258*n by omega] at OP OM IP IM
  refine ⟨op,om,ip,im,OP,OM,IP,IM,o,iSign,fun bal => ?_⟩
  rw [bal] at o iSign
  simpa only [sub_sub_sub_cancel_right] using And.intro o iSign

end SparseLienard.R48Valley
