import SparseLienard.ContinuedValleyHistory

/-! Continuation of regular old tests across an escaping second valley.
The polynomial families are arbitrary. The landing is continued at the
moving first floor height, while the tested inverse stays at its fixed height. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- An old signed one-valley test gives an ordinary-prefix and a capped
incoming derivative on every sufficiently distant two-valley member. -/
theorem retained_first_action_test {ι : Type*} {l : Filter ι} (F Q : ℝ[X][X])
    {t p c b d : ι → ℝ} {p₀ c₀ a₀ h so si : ℝ}
    (tl : Tendsto t l (𝓝 0)) (pl : Tendsto p l (𝓝 p₀)) (cl : Tendsto c l (𝓝 c₀))
    (crest_top : Tendsto b l atTop) (floor_top : Tendsto (fun i => (specialize F (t i)).eval (d i)) l atTop)
    (shape : ∀ᶠ i in l, TwoValleys (specialize F (t i)) (p i) (c i) (b i) (d i) ∧
      ∀ x∈Ioo 0 (p i), (specialize F (t i)).derivative.eval x≠0)
    (old : OneValley (specialize F 0).eval p₀ c₀) (axis : (specialize F 0).eval 0=0)
    (grow : Tendsto (specialize F 0).eval atTop atTop)
    (roots : ∀ x>0, (specialize F 0).derivative.eval x=0 → x=p₀ ∨ x=c₀)
    (ap : a₀∈Ioo 0 p₀) (level : (specialize F 0).eval a₀=(specialize F 0).eval c₀)
    (pos : 0<h) (hc : h≠(specialize F 0).eval c₀) (hp : h≠(specialize F 0).eval p₀)
    (signs : let E := specialize F 0
      let V := oneValleyVariations E E.derivative.divX (specialize Q 0) p₀ c₀ h
      0<so*V.1 ∧ 0<si*V.2) :
    ∀ᶠ i in l, let E := specialize F (t i)
      let W := specialize Q (t i)
      E.derivative.eval 0=0 → W.eval 0=0 →
        ∃ vo vi : ℝ, Nonempty (PositiveActionTest E W E.derivative.divX h vo vi) ∧ 0<so*vo ∧ 0<si*vi := by
  obtain ⟨v,vp,hit,low,high⟩ := old.positive_test_radius pos axis hc grow
  have vr : (specialize F 0).derivative.eval v≠0 := by
    intro zero
    rcases roots v vp zero with rfl|rfl
    · exact hp hit.symm
    · exact hc hit.symm
  let E := specialize F 0
  let cut := max c₀ v+1
  have cb : c₀<cut := (le_max_left ..).trans_lt (lt_add_one _)
  have vb : v<cut := (le_max_right ..).trans_lt (lt_add_one _)
  have floorHigh : E.eval c₀<E.eval cut := old.lastRise (Set.mem_Ici.mpr (le_refl c₀)) cb.le cb
  have capHigh : h<E.eval cut := by
    by_cases lo : h<E.eval c₀
    · exact lo.trans floorHigh
    · exact hit.symm.trans_lt (old.lastRise (high lo).le cb.le vb)
  have er (x : ℝ) (hx : x∈Ioo 0 p₀) : E.derivative.eval x≠0 := fun eq =>
    (roots x hx.1 eq).elim hx.2.ne (hx.2.trans old.crest_lt_floor).ne
  have crit : E.derivative.eval c₀=0 := by
    have localMin : IsLocalMin E.eval c₀ := by
      filter_upwards [lt_mem_nhds old.crest_lt_floor] with x xp
      rcases le_total x c₀ with xc|cx
      · exact old.descent.antitoneOn ⟨xp.le,xc⟩ (right_mem_Icc.mpr old.crest_lt_floor.le) xc
      · exact old.lastRise.monotoneOn (Set.mem_Ici.mpr (le_refl c₀)) cx cx
    exact (E.hasDerivAt c₀).deriv ▸ localMin.deriv_eq_zero
  let bend : ValleyBend E 0 p₀ c₀ := ⟨old.crest_pos,old.crest_lt_floor,old.firstRise,old.descent,crit,er⟩
  let C := ContinuedValleyHistory.axis l F Q t
  have floorLim := specialize_limit F tl cl
  have boundLim := specialize_limit F tl (tendsto_const_nhds (x := cut))
  have geometry : ∀ᶠ i in l, let W := specialize F (t i)
      ValleyBend W 0 (p i) (c i) ∧ StrictMonoOn W.eval (Icc (c i) cut) ∧
      (∀ x∈Ioo (c i) cut, W.derivative.eval x≠0) ∧ ∀ y>cut, max h (W.eval (c i))<W.eval y := by
    filter_upwards [shape,cl.eventually_lt_const cb,crest_top.eventually_gt_atTop cut,
      floorLim.eventually_lt boundLim floorHigh,boundLim.eventually_const_lt capHigh,
      floorLim.eventually_lt_const (lt_add_one _),floor_top.eventually_gt_atTop (E.eval c₀+1),
      floor_top.eventually_gt_atTop h] with i sh left right highC highH bounded tall deep
    obtain ⟨S,reg⟩ := sh
    refine ⟨⟨S.first_pos,S.first_lt,S.first_rise,S.first_fall,S.first_critical,reg⟩,
      S.outer.rise.mono (Icc_subset_Icc_right right.le),fun x hx => S.outer.first_regular x ⟨hx.1,hx.2.trans right⟩,?_⟩
    intro y cy
    rcases le_total y (b i) with inside|after
    · exact (max_lt highH highC).trans (S.outer.rise ⟨left.le,right.le⟩ ⟨(left.trans cy).le,inside⟩ cy)
    · exact (max_lt deep (bounded.trans tall)).trans_le (S.after_second_crest after)
  have values := old.last_values (g := E.derivative.divX) (Q := specialize Q 0)
    ⟨ap.1.le,ap.2.le⟩ level hit low (fun no => (high no).le)
  apply C.terminal_test tl pl cl bend ap level hit vr
    (fun x hx => (le_antisymm hx.2 hx.1) ▸ axis.trans_lt pos) hc hp
    (fun lo => ⟨vp,lt_of_le_of_ne (low lo).2 (fun eq => hp (hit ▸ congrArg E.eval eq))⟩) high cb vb geometry
  dsimp only [ValleyHistory.offset]
  rwa [values]

end SparseLienard
