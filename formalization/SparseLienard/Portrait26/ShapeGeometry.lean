import SparseLienard.Portrait26.Critical
import SparseLienard.ValleyAction

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate

/-- Geometric data of the single outer valley, including the full prefix at the seed floor. -/
theorem shape_geometry (right : Bool) {a : ℝ} (ha : parameterBox.Contains a)
    (g : Shape (halfSign right) a (shapeBoxes right)) :
    let q := (profile (halfSign right) false a).eval
    (∀ x ∈ Icc 0 g.ρ, q g.ρ ≤ q x) ∧ MonotoneOn q (Icc g.ρ g.p) ∧ AntitoneOn q (Icc g.p g.c) ∧
      MonotoneOn q (Icc g.c (R:ℝ)) := by
  let p := profile (halfSign right) false a
  let G := shapeBoxes right
  let V := evaluate .value (halfSign right) false parameterBox
  obtain ⟨z,zinfo,all⟩ := critical_exhaustion right ha g
  obtain ⟨r0,ra,ap,pc,c2⟩ := g.ordered
  have rp := ra.trans ap
  have rc := rp.trans pc
  have cR := c2.trans (show (2:ℝ)<R by norm_num [R])
  have checks : (V G.seedMin).hi < 0 ∧ (V G.seedMin).hi < (V G.crest).lo ∧
      (V G.floorRadius).hi < (V G.crest).lo ∧ (V G.floorRadius).hi < (V (.point R)).lo ∧
      (right=false → 0 < (V innerCrest).lo) := by cases right <;> decide +kernel
  have evalAt {z : ℝ} {S : Box} (hz : S.Contains z) : (V S).Contains (p.eval z) :=
    evaluate_sound ha hz .value (halfSign right) false
  have cmp {z y : ℝ} {S T : Box} (hz : S.Contains z) (hy : T.Contains y) (ok : (V S).hi < (V T).lo) :
      p.eval z < p.eval y := ((evalAt hz).2.trans_lt (Rat.cast_lt.mpr ok)).trans_le (evalAt hy).1
  have valrp := cmp g.ρ_mem g.p_mem checks.2.1
  have valcp := cmp g.c_mem g.p_mem checks.2.2.1
  have valcR := cmp g.c_mem (Box.mem_point R) checks.2.2.2.1
  have reg {x : ℝ} (hx : g.ρ < x) (rneq : x ≠ g.p) (cneq : x ≠ g.c) : p.derivative.eval x ≠ 0 := by
    intro zero
    rcases all x (r0.trans hx) zero with r|v|c|⟨left,ez⟩
    · exact hx.ne' r
    · exact rneq v
    · exact cneq c
    · exact (lt_asymm hx) (ez ▸ (zinfo left).2.2.1)
  dsimp only
  refine ⟨?_,(ContinuousOn.strictMonoOn_of_injOn_Icc rp.le valrp.le p.continuous.continuousOn
    (injOn_of_no_critical p (fun x hx => reg hx.1 hx.2.ne (hx.2.trans pc).ne))).monotoneOn,
    (ContinuousOn.strictAntiOn_of_injOn_Icc pc.le valcp.le p.continuous.continuousOn
    (injOn_of_no_critical p (fun x hx => reg (rp.trans hx.1) hx.1.ne' hx.2.ne))).antitoneOn,
    (ContinuousOn.strictMonoOn_of_injOn_Icc cR.le valcR.le p.continuous.continuousOn
    (injOn_of_no_critical p (fun x hx => reg (rc.trans hx.1) (pc.trans hx.1).ne' hx.1.ne'))).monotoneOn⟩
  have neg : p.eval g.ρ < 0 := (evalAt g.ρ_mem).2.trans_lt ((Rat.cast_lt_zero (K := ℝ)).mpr checks.1)
  obtain ⟨v,hv,best⟩ := (isCompact_Icc (a := 0) (b := g.ρ)).exists_isMinOn
    (nonempty_Icc.mpr r0.le) p.continuous.continuousOn
  intro x hx
  apply le_trans _ (isMinOn_iff.mp best x hx)
  rcases hv.1.eq_or_lt with eq|v0
  · subst v; simpa [p,literal_profile] using neg.le
  rcases hv.2.eq_or_lt with eq|vρ
  · rw [eq]
  have st : p.derivative.eval v=0 :=
    (p.hasDerivAt v).deriv.symm.trans (best.isLocalMin (Icc_mem_nhds v0 vρ)).deriv_eq_zero
  rcases all v v0 st with r|e|c|⟨left,eq⟩
  · exact le_of_eq (congrArg p.eval r.symm)
  · exact False.elim ((vρ.trans rp).ne e)
  · exact False.elim ((vρ.trans rc).ne c)
  · have pos := ((Rat.cast_pos (K := ℝ)).mpr (checks.2.2.2.2 left)).trans_le (evalAt (zinfo left).1).1
    exact neg.le.trans (eq ▸ pos.le)

/-- Integral gained on a particular increasing interval, in the supplement's
polynomial primitive A. All intervals used here start at a positive radius. -/
theorem gain_on_rise (right : Bool) (a : ℝ) {l r : ℝ} (l0 : 0 < l) (lr : l ≤ r)
    (inc : MonotoneOn (profile (halfSign right) false a).eval (Icc l r)) :
    let p := profile (halfSign right) false a
    let g := outerSlope right a
    inwardAction p.eval g r-inwardAction p.eval g l =
      quantity .action (halfSign right) false a r-quantity .action (halfSign right) false a l := by
  let p := profile (halfSign right) false a
  let g := outerSlope right a
  have slope (x : ℝ) : x*g.eval x=p.derivative.eval x := by
    apply Terms.radialSlope_identity
    intro v hv
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have eq := inwardAction_rise p g l0.le lr inc
  apply eq.trans
  apply Eq.trans _ (action_difference l0 lr (halfSign right) false)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le lr]
  intro x hx
  change p.derivative.eval x*g.eval x=p.derivative.eval x^2/x
  apply (eq_div_iff (l0.trans_le hx.1).ne').mpr
  linear_combination p.derivative.eval x*slope x

end SparseLienard.Portrait26
