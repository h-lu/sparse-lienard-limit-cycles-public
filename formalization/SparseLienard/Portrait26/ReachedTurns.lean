import SparseLienard.Portrait26.TableAction
import SparseLienard.Portrait26.Critical

noncomputable section
namespace SparseLienard.Portrait26
open Certificate Polynomial Set

def endpointTurnBox (e : Endpoint) (right : Bool) : Box := if right then e.rightTurn else e.leftTurn

/-- A critical radius either lies after the rounded lower turn or has value below
the entire height interval admitted by the physical envelope. -/
private def criticalBelow (sign h r : ℚ) (G : Box) : Bool :=
  decide (r < G.lo ∨ (evaluate .value sign false parameterBox G).hi < (levelBox h).lo)

private theorem criticalBelow_sound {sign h r : ℚ} {a z : ℝ} {G : Box} (ha : parameterBox.Contains a)
    (hz : G.Contains z) (le : z ≤ (r:ℝ)) (check : criticalBelow sign h r G = true) :
    (profile sign false a).eval z < ((levelBox h).lo:ℝ) := by
  rcases of_decide_eq_true check with far|small
  · exact False.elim ((Rat.cast_lt.mpr far).not_ge (hz.1.trans le))
  · exact (evaluate_sound ha hz .value sign false).2.trans_lt (by exact_mod_cast small)

def turnCheck (e : Endpoint) (right : Bool) : Bool :=
  let T := endpointTurnBox e right
  let σ := halfSign right
  let g := shapeBoxes right
  let ok := criticalBelow σ e.height T.lo
  decide (0 < T.lo ∧ T.lo < T.hi ∧ T.hi ≤ R ∧ 0 < (levelBox e.height).lo ∧ e.height ≤ 3000000) &&
    decide (e.height < (evaluate .value σ false parameterBox (.point T.hi)).lo ∧
      (evaluate .value σ false parameterBox (.point T.lo)).hi < (levelBox e.height).lo) &&
    (ok g.seedMin && ok g.crest && ok g.floorRadius && ok innerCrest)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem turns_checked : endpoints.all (fun e => turnCheck e true && turnCheck e false) = true := by
  decide +kernel

private theorem prefix_below (right : Bool) {a : ℝ} {h : ℚ} {T : Box} (ha : parameterBox.Contains a)
    (pos : 0 < T.lo) (start : 0 < (levelBox h).lo)
    (endBound : (evaluate .value (halfSign right) false parameterBox (.point T.lo)).hi < (levelBox h).lo)
    (checks : let ok := criticalBelow (halfSign right) h T.lo
      let g := shapeBoxes right
      ok g.seedMin=true ∧ ok g.crest=true ∧ ok g.floorRadius=true ∧ ok innerCrest=true)
    {x : ℝ} (hx : x ∈ Icc 0 (T.lo:ℝ)) : (profile (halfSign right) false a).eval x < ((levelBox h).lo:ℝ) := by
  let p := profile (halfSign right) false a
  have lp := (Rat.cast_pos (K := ℝ)).mpr pos
  obtain ⟨v,hv,best⟩ := (isCompact_Icc (a := 0) (b := (T.lo:ℝ))).exists_isMaxOn (nonempty_Icc.mpr lp.le) p.continuous.continuousOn
  apply (isMaxOn_iff.mp best x hx).trans_lt
  rcases hv.1.eq_or_lt with eq|v0
  · subst v; simpa [p,literal_profile] using (Rat.cast_pos (K := ℝ)).mpr start
  rcases hv.2.eq_or_lt with eq|vTop
  · subst v; exact (evaluate_sound ha (Box.mem_point T.lo) .value (halfSign right) false).2.trans_lt (by exact_mod_cast endBound)
  have st : p.derivative.eval v=0 := ((p.hasDerivAt v).deriv.symm.trans (best.isLocalMax (Icc_mem_nhds v0 vTop)).deriv_eq_zero)
  have shape := checkShape_sound (σ := halfSign right) (G := shapeBoxes right)
    (by cases right; exact left_shape_checked; exact right_shape_checked) ha
  let g := shape.some
  obtain ⟨z,inner,all⟩ := critical_exhaustion right ha g
  obtain ⟨cr,cp,cc,cz⟩ := checks
  rcases all v v0 st with eq|eq|eq|⟨left,eq⟩
  · exact criticalBelow_sound ha (eq ▸ g.ρ_mem) hv.2 cr
  · exact criticalBelow_sound ha (eq ▸ g.p_mem) hv.2 cp
  · exact criticalBelow_sound ha (eq ▸ g.c_mem) hv.2 cc
  · exact criticalBelow_sound ha (eq ▸ (inner left).1) hv.2 cz

/-- The prefix maximum test and the right barrier locate the actual turn. -/
theorem reached_turn_of_check (e : Endpoint) (right : Bool) (cert : turnCheck e right = true)
    {a b t : ℝ} (ha : parameterBox.Contains a)
    (H : HalfFlight (field (profile 1 false a) ε) (halfSign right) e.height b) (ht : t ∈ Ioo 0 H.time)
    (turn : H.path t 1=(profile 1 false a).eval (H.path t 0)) :
    (endpointTurnBox e right).Contains ((halfSign right:ℝ)*H.path t 0) := by
  let σ : ℝ := halfSign right
  let T := endpointTurnBox e right
  let r := σ*H.path t 0
  simp only [turnCheck,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨lo,ord,hi,start,_⟩,rise,endBound⟩,⟨⟨cr,cp⟩,cc⟩,cz⟩ := cert
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have unit : σ*σ=1 := by cases right <;> norm_num [σ,halfSign]
  have rng : r ≤ (T.hi:ℝ) := by
    apply (H.radial_range_of_barrier he.le unit (Rat.cast_pos.mpr (lo.trans ord)) _ t ⟨ht.1.le,ht.2.le⟩).2
    have val := (evaluate_sound ha (Box.mem_point T.hi) .value (halfSign right) false).1
    change _ ≤ (profile (halfSign right) false a).eval _ at val
    rw [outer_profile_eval] at val
    exact ((Rat.cast_lt (K := ℝ)).mpr rise).trans_le val
  refine ⟨?_,rng⟩
  by_contra! earlier
  obtain ⟨v,hv,_,zero,env⟩ := H.outward_suffix he unit (by simp [literal_profile]) ht turn (left_mem_Icc.mpr ht.1.le)
  simp only [H.start,axis_x,axis_y,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hv zero env
  have below := prefix_below right ha lo start endBound ⟨cr,cp,cc,cz⟩ ⟨hv.1,hv.2.trans earlier.le⟩
  rw [outer_profile_eval] at below
  let s : ℝ := 1/((C:ℝ)*(N:ℝ)^13)
  have s0 : 0 ≤ s := by norm_num [s,C,N]
  have e2 : (ε:ℝ)=s^2 := by unfold ε s; push_cast; ring
  have rlo : 0 ≤ r := (H.side t ht).le
  have cap : r ≤ (R:ℝ) := rng.trans (by exact_mod_cast hi)
  have R0 := rlo.trans cap
  have err : (e.height:ℝ)-(profile 1 false a).eval (σ*v) ≤ s*(R:ℝ) := by
    apply (sq_le_sq₀ zero (mul_nonneg s0 R0)).mp
    rw [mul_pow,← e2]
    exact env.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rlo cap 2) he.le)
  change _ < ((e.height-R/(C*N^13):ℚ):ℝ) at below
  push_cast at below
  have equal : (R:ℝ)/((C:ℝ)*(N:ℝ)^13)=s*R := by unfold s; ring
  rw [equal] at below
  linarith

/-- The physical turning radius at each of the 24 Table S1 half-launches belongs to its stored box. -/
theorem reached_endpoint_turn (e : Endpoint) (mem : e ∈ endpoints) (right : Bool)
    {a b t : ℝ} (ha : parameterBox.Contains a)
    (H : HalfFlight (field (profile 1 false a) ε) (halfSign right) e.height b) (ht : t ∈ Ioo 0 H.time)
    (turn : H.path t 1=(profile 1 false a).eval (H.path t 0)) :
    (endpointTurnBox e right).Contains ((halfSign right:ℝ)*H.path t 0) := by
  have check := List.all_eq_true.mp turns_checked _ mem
  simp only [Bool.and_eq_true] at check
  exact reached_turn_of_check e right (by cases right; exact check.2; exact check.1) ha H ht turn

end SparseLienard.Portrait26
