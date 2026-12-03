import SparseLienard.Portrait26.ShapeGeometry
import SparseLienard.Portrait26.ReachedTurns

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate

/-- The least later action on a finite radial interval passing the floor.
All representatives in the statement are radii, including both endpoints. -/
theorem least_shape_cost (right : Bool) {a t d : ℝ} (ha : parameterBox.Contains a)
    (g : Shape (halfSign right) a (shapeBoxes right)) (outside : Bool)
    (branch : if outside then g.c ≤ t else t ∈ Icc g.ρ g.p)
    (td : t ≤ d) (cd : g.c ≤ d) (dR : d ≤ (R:ℝ)) :
    let I := inwardAction (profile (halfSign right) false a).eval (outerSlope right a)
    IsLeast (I '' Icc t d) (shapeCost g outside t) := by
  let q := profile (halfSign right) false a
  let S := outerSlope right a
  let I := inwardAction q.eval S
  let A := quantity .action (halfSign right) false a
  let K := A g.a-A g.ρ
  have ⟨minimum,rise,fall,outer⟩ := shape_geometry right ha g
  have ⟨r0,ra,ap,pc,c2⟩ := g.ordered
  have rp := ra.trans ap
  have ac := ap.trans pc
  have c0 := r0.trans (rp.trans pc)
  have cR := cd.trans dR
  have monoA {l r : ℝ} (pos : 0 < l) (lr : l ≤ r) : A l ≤ A r := by
    apply sub_nonneg.mp
    rw [← action_difference pos lr]
    apply intervalIntegral.integral_nonneg lr
    intro z hz; exact div_nonneg (sq_nonneg _) (pos.le.trans hz.1)
  have ir : I g.ρ=0 := inwardAction_at_minimum q S r0.le minimum
  have first (x : ℝ) (hx : x ∈ Icc g.ρ g.p) : I x=A x-A g.ρ := by
    have gain := gain_on_rise right a r0 hx.1 (rise.mono (Icc_subset_Icc_right hx.2))
    change I x-I g.ρ=A x-A g.ρ at gain
    simpa only [ir,sub_zero] using gain
  have plateau {y z : ℝ} (hy : y ∈ Icc g.a g.p) (hz : z ∈ Icc g.p g.c)
      (eq : q.eval z=q.eval y) : I z=I y := by
    apply inwardAction_level q S ((r0.trans ra).le.trans hy.1) (hy.2.trans hz.1) eq
    intro v hv
    rcases le_total v g.p with before|after
    · exact rise ⟨ra.le.trans hy.1,hy.2⟩ ⟨(ra.le.trans hy.1).trans hv.1,before⟩ hv.1
    · rw [← eq]; exact fall ⟨after,hv.2.trans hz.2⟩ hz hv.2
  have ic : I g.c=K := (plateau (left_mem_Icc.mpr ap.le) (right_mem_Icc.mpr pc.le) g.a_level.symm).trans
    (first g.a ⟨ra.le,ap.le⟩)
  have descent (x : ℝ) (hx : x ∈ Icc g.p g.c) : K ≤ I x := by
    have ge : q.eval g.a ≤ q.eval x := g.a_level.le.trans (fall hx (right_mem_Icc.mpr pc.le) hx.2)
    have le := fall (left_mem_Icc.mpr pc.le) hx hx.1
    obtain ⟨w,hw,hit⟩ := intermediate_value_Icc ap.le q.continuous.continuousOn ⟨ge,le⟩
    rw [plateau hw hx hit.symm,first w ⟨ra.le.trans hw.1,hw.2⟩]
    exact sub_le_sub_right (monoA (r0.trans ra) hw.1) _
  have last (x : ℝ) (hx : x ∈ Icc g.c (R:ℝ)) : I x=K+(A x-A g.c) := by
    have gain := gain_on_rise right a c0 hx.1 (outer.mono (Icc_subset_Icc_right hx.2))
    change I x-I g.c=A x-A g.c at gain
    linarith only [gain,ic]
  cases outside with
  | false =>
    change t ∈ Icc g.ρ g.p at branch
    change IsLeast (I '' Icc t d) (min (A t-A g.ρ) K)
    constructor
    · rcases le_total (A t-A g.ρ) K with h|h
      · exact ⟨t,left_mem_Icc.mpr td,(first t branch).trans (min_eq_left h).symm⟩
      · exact ⟨g.c,⟨branch.2.trans pc.le,cd⟩,ic.trans (min_eq_right h).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      rcases le_total x g.p with early|later
      · rw [first x ⟨branch.1.trans hx.1,early⟩]
        exact (min_le_left ..).trans (sub_le_sub_right (monoA (r0.trans_le branch.1) hx.1) _)
      rcases le_total x g.c with slope|out
      · exact (min_le_right ..).trans (descent x ⟨later,slope⟩)
      · rw [last x ⟨out,hx.2.trans dR⟩]
        exact (min_le_right ..).trans (le_add_of_nonneg_right (sub_nonneg.mpr (monoA c0 out)))
  | true =>
    change g.c ≤ t at branch
    have val := last t ⟨branch,td.trans dR⟩
    change IsLeast (I '' Icc t d) (K+A t-A g.c)
    constructor
    · exact ⟨t,left_mem_Icc.mpr td,val.trans (by ring)⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [last x ⟨branch.trans hx.1,hx.2.trans dR⟩]
      linarith only [monoA (c0.trans_le branch) hx.1]

end SparseLienard.Portrait26
