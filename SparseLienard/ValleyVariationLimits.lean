module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TwoValleyActions
public import SparseLienard.TrackedValleyArcs
public import SparseLienard.ScaleLevelInverse
public import SparseLienard.ScaledRadialAction

public section

/-! Limits of the two action coefficients under polynomial specialization,
including the change of chamber at regular test heights. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem eventually_same_height_chamber {ι : Type*} {l : Filter ι} {f : ι → ℝ} {h z : ℝ}
    (lim : Tendsto f l (𝓝 z)) (away : h≠z) : ∀ᶠ i in l, (h<f i ↔ h<z) ∧ h≠f i := by
  rcases lt_or_gt_of_ne away with lt|gt
  · exact (lim.eventually_const_lt lt).mono fun _ ord => ⟨iff_of_true ord lt,ord.ne⟩
  · exact (lim.eventually_lt_const gt).mono fun _ ord => ⟨iff_of_false ord.not_gt gt.not_gt,ord.ne'⟩

/-- A shared exterior cutoff and compact convergence preserve a strict
moving cap on the whole ray from a specified *earlier* radius. -/
theorem specialized_ray_above_cap {ι : Type*} {l : Filter ι} (F : ℝ[X][X]) {t z : ι → ℝ} {b h : ℝ}
    (tl : Tendsto t l (𝓝 0)) (zl : Tendsto z l (𝓝 h)) (above : ∀ x≥b, h<(specialize F 0).eval x)
    (far : ∃ R : ℝ, ∀ᶠ i in l, ∀ x≥R, h+1<(specialize F (t i)).eval x) :
    ∀ᶠ i in l, ∀ x≥b, z i<(specialize F (t i)).eval x := by
  obtain ⟨R,tail⟩ := far
  have compact : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,h), ∀ x∈Icc b R, w.2<(specialize F w.1).eval x := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have val : Continuous (fun w : (ℝ × ℝ) × ℝ => (specialize F w.1.1).eval w.2) :=
      (specialize_smooth F).continuous.comp (show Continuous (fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) by fun_prop)
    exact (continuous_snd.comp continuous_fst).continuousAt.eventually_lt val.continuousAt (above x hx.1)
  filter_upwards [(tl.prodMk_nhds zl).eventually compact,tail,zl.eventually_lt_const (lt_add_one h)] with i left right zlt
  intro x bx
  rcases le_total x R with near|out
  · exact left x ⟨bx,near⟩
  · exact zlt.trans (right x out)

/-- At a regular height of a single valley the branch-inverse values are
the two first variations in the actual prefix and capped functionals. -/
theorem OneValley.action_test_at_height {E Q g : ℝ[X]} {a p c h : ℝ} (S : OneValley E.eval p c)
    (zero : E.eval 0=0) (grow : Tendsto E.eval atTop atTop)
    (roots : ∀ x>0, E.derivative.eval x=0 ↔ x=p ∨ x=c)
    (ap : a∈Ioo 0 p) (land : E.eval a=E.eval c) (pos : 0<h) (hc : h≠E.eval c) (hp : h≠E.eval p)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    let V := oneValleyVariations E g Q p c h
    Nonempty (PositiveActionTest E Q g h V.1 V.2) := by
  obtain ⟨v,vp,hit,low,high⟩ := S.positive_test_radius pos zero hc grow
  have pc := S.crest_lt_floor
  let L : LastValley E 0 p c := ⟨S.crest_pos,pc,S.firstRise,S.descent,S.lastRise,
    (roots c (S.crest_pos.trans pc)).mpr (.inr rfl),
    fun x hx eq => ((roots x hx.1).mp eq).elim hx.2.ne (hx.2.trans pc).ne,
    fun x cx eq => ((roots x (S.crest_pos.trans (pc.trans cx))).mp eq).elim (pc.trans cx).ne' cx.ne'⟩
  have tested := L.action_test (Q := Q) ValleyHistory.axis ap land hit
    (fun x hx => (le_antisymm hx.2 hx.1) ▸ zero.trans_lt pos) hc hp
    (fun small => ⟨vp,lt_of_le_of_ne (low small).2 (fun eq => hp (hit ▸ congrArg E.eval eq))⟩) high qz gd
  dsimp only [ValleyHistory.offset] at tested
  rwa [S.last_values ⟨ap.1.le,ap.2.le⟩ land hit low (fun no => (high no).le)] at tested

/-- Continuity of both first variations at regular heights, including a
previously completed offset and the moving landing contribution. -/
theorem specialized_valley_values_limit {ι : Type*} {l : Filter ι} (F Q : ℝ[X][X])
    {t p c a v offset : ι → ℝ} {p₀ c₀ a₀ v₀ o h : ℝ}
    (tl : Tendsto t l (𝓝 0)) (pl : Tendsto p l (𝓝 p₀)) (cl : Tendsto c l (𝓝 c₀))
    (al : Tendsto a l (𝓝 a₀)) (vl : Tendsto v l (𝓝 v₀)) (ol : Tendsto offset l (𝓝 o))
    (hc : h≠(specialize F 0).eval c₀) (hp : h≠(specialize F 0).eval p₀) :
    let values := fun z p c a v off =>
      let E := specialize F z
      let W := specialize Q z
      let g := E.derivative.divX
      let U := radialVariation g W
      lastValleyValues h (E.eval c) (E.eval p) off (U v) (U a+g.eval a*W.eval c) (U c)
    Tendsto (fun i => values (t i) (p i) (c i) (a i) (v i) (offset i)) l
      (𝓝 (values 0 p₀ c₀ a₀ v₀ o)) := by
  dsimp only
  let G := F.derivative.divX
  simp only [specialize_derivative,specialize_divX]
  exact lastValleyValues_limit hc hp (specialize_limit F tl cl) (specialize_limit F tl pl) ol
    (specialized_radialVariation_limit G Q tl vl)
    ((specialized_radialVariation_limit G Q tl al).add ((specialize_limit G tl al).mul (specialize_limit Q tl cl)))
    (specialized_radialVariation_limit G Q tl cl)

end SparseLienard
