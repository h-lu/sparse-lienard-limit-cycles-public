import SparseLienard.ValleyVariationLimits

/-! Completed prefixes for coefficient families of arbitrary length.
Each added landing is solved at the actual moving critical value. The
resulting offset has its original limit in the unscaled radial coordinate. -/
noncomputable section
namespace SparseLienard
open Filter Set Polynomial
open scoped Topology

structure ContinuedValleyHistory {ι : Type*} (l : Filter ι) (F Q : ℝ[X][X]) (t u : ι → ℝ)
    {u₀ : ℝ} (H : ValleyHistory (specialize F 0) u₀) where
  offset : ι → ℝ
  radius_limit : Tendsto u l (𝓝 u₀)
  offset_limit : Tendsto offset l (𝓝 (H.offset (specialize F 0).derivative.divX (specialize Q 0)))
  realized : ∀ᶠ i in l, ∃ K : ValleyHistory (specialize F (t i)) (u i),
    K.offset (specialize F (t i)).derivative.divX (specialize Q (t i))=offset i

namespace ContinuedValleyHistory
variable {ι : Type*} {l : Filter ι} {F Q : ℝ[X][X]} {t u p c : ι → ℝ} {u₀ a₀ p₀ c₀ : ℝ}
variable {H : ValleyHistory (specialize F 0) u₀}

def axis (l : Filter ι) (F Q : ℝ[X][X]) (t : ι → ℝ) :
    ContinuedValleyHistory l F Q t (fun _ => 0) ValleyHistory.axis where
  offset := fun _ => 0
  radius_limit := tendsto_const_nhds
  offset_limit := tendsto_const_nhds
  realized := .of_forall (fun _ => ⟨ValleyHistory.axis,rfl⟩)

/-- Extend a continued history by an actual geometric bend. The new
offset contains both Wronskian endpoints and the odd value at the floor. -/
theorem snoc (K : ContinuedValleyHistory l F Q t u H) (tl : Tendsto t l (𝓝 0))
    (pl : Tendsto p l (𝓝 p₀)) (cl : Tendsto c l (𝓝 c₀))
    (bend : ValleyBend (specialize F 0) u₀ p₀ c₀) (ap : a₀∈Ioo u₀ p₀)
    (land : (specialize F 0).eval a₀=(specialize F 0).eval c₀)
    (shapes : ∀ᶠ i in l, ValleyBend (specialize F (t i)) (u i) (p i) (c i)) :
    Nonempty (ContinuedValleyHistory l F Q t c (bend.complete H ap land)) := by
  obtain ⟨a,al,levels⟩ := regular_inverse_along F land (bend.first_regular a₀ ap) tl (specialize_limit F tl cl)
  let G := F.derivative.divX
  let U := fun i => radialVariation (specialize G (t i)) (specialize Q (t i))
  let step := fun i => U i (a i)-U i (c i)+(specialize G (t i)).eval (a i)*(specialize Q (t i)).eval (c i)
  have limit := ((specialized_radialVariation_limit G Q tl al).sub (specialized_radialVariation_limit G Q tl cl)).add
    ((specialize_limit G tl al).mul (specialize_limit Q tl cl))
  refine ⟨⟨fun i => K.offset i+step i,cl,?_,?_⟩⟩
  · simpa only [ValleyBend.complete,ValleyHistory.offset,G,U,step,specialize_derivative,specialize_divX] using
      K.offset_limit.add limit
  · filter_upwards [K.realized,shapes,levels,K.radius_limit.eventually_lt al ap.1,al.eventually_lt pl ap.2]
      with i hist shape hit left right
    obtain ⟨prior,eq⟩ := hist
    simp only [specialize_derivative,specialize_divX] at eq
    exact ⟨shape.complete prior ⟨left,right⟩ hit,by
      simp only [ValleyBend.complete,ValleyHistory.offset,eq,step,U,G,specialize_derivative,specialize_divX]⟩

/-- A strict prefix-height gap remains strict on a moving radial interval.
Parametrizing the interval by [0,1] also handles a zero-length prefix. -/
theorem before_height (K : ContinuedValleyHistory l F Q t u H) (tl : Tendsto t l (𝓝 0))
    {h : ℝ} (early : ∀ x∈Icc 0 u₀, (specialize F 0).eval x<h) :
    ∀ᶠ i in l, ∀ x∈Icc 0 (u i), (specialize F (t i)).eval x<h := by
  have cont : Continuous (fun z : (ℝ × ℝ) × ℝ => (specialize F z.1.1).eval (z.1.2*z.2)) :=
    (specialize_smooth F).continuous.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) by fun_prop)
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,u₀), ∀ x∈Icc (0:ℝ) 1, (specialize F z.1).eval (z.2*x)<h := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    exact cont.continuousAt.eventually_lt continuousAt_const (early _ ⟨mul_nonneg H.nonneg hx.1,
      mul_le_of_le_one_right H.nonneg hx.2⟩)
  filter_upwards [(tl.prodMk_nhds K.radius_limit).eventually near] with i good
  intro x hx
  rcases (hx.1.trans hx.2).eq_or_lt with zero|pos
  · have xz := le_antisymm (hx.2.trans zero.ge) hx.1
    simpa only [xz,mul_zero] using good 0 (left_mem_Icc.mpr zero_le_one)
  · simpa only [mul_div_cancel₀ _ pos.ne'] using good (x/u i) ⟨div_nonneg hx.1 pos.le,(div_le_one pos).mpr hx.2⟩

/-- Finish a continued prefix at an arbitrary one of its regular
height chambers. It suffices to verify the local rises up to a fixed cut
and a geometric height bound on the rest of the ray. -/
theorem terminal_test (K : ContinuedValleyHistory l F Q t u H) (tl : Tendsto t l (𝓝 0))
    (pl : Tendsto p l (𝓝 p₀)) (cl : Tendsto c l (𝓝 c₀)) (bend : ValleyBend (specialize F 0) u₀ p₀ c₀)
    {v₀ h b so si : ℝ} (ap : a₀∈Ioo u₀ p₀) (land : (specialize F 0).eval a₀=(specialize F 0).eval c₀)
    (hit : (specialize F 0).eval v₀=h) (vr : (specialize F 0).derivative.eval v₀≠0)
    (early : ∀ x∈Icc 0 u₀, (specialize F 0).eval x<h)
    (hc : h≠(specialize F 0).eval c₀) (hp : h≠(specialize F 0).eval p₀)
    (low : h<(specialize F 0).eval c₀ → v₀∈Ioo u₀ p₀) (high : ¬h<(specialize F 0).eval c₀ → c₀<v₀)
    (cb : c₀<b) (vb : v₀<b)
    (shape : ∀ᶠ i in l, let E := specialize F (t i)
      ValleyBend E (u i) (p i) (c i) ∧ StrictMonoOn E.eval (Icc (c i) b) ∧
      (∀ x∈Ioo (c i) b, E.derivative.eval x≠0) ∧ ∀ y>b, max h (E.eval (c i))<E.eval y)
    (signed : let E := specialize F 0
      let W := specialize Q 0
      let g := E.derivative.divX
      let U := radialVariation g W
      let V := lastValleyValues h (E.eval c₀) (E.eval p₀) (H.offset g W) (U v₀) (U a₀+g.eval a₀*W.eval c₀) (U c₀)
      0<so*V.1 ∧ 0<si*V.2) :
    ∀ᶠ i in l, let E := specialize F (t i)
      let W := specialize Q (t i)
      E.derivative.eval 0=0 → W.eval 0=0 → ∃ vo vi : ℝ,
        Nonempty (PositiveActionTest E W E.derivative.divX h vo vi) ∧ 0<so*vo ∧ 0<si*vi := by
  obtain ⟨a,al,level⟩ := regular_inverse_along F land (bend.first_regular a₀ ap) tl (specialize_limit F tl cl)
  obtain ⟨v,vl,test⟩ := regular_inverse_along F hit vr tl (tendsto_const_nhds (x := h))
  have limit := specialized_valley_values_limit F Q tl pl cl al vl K.offset_limit hc hp
  have os := (((continuous_fst.tendsto _).comp limit).const_mul so).eventually_const_lt signed.1
  have ins := (((continuous_snd.tendsto _).comp limit).const_mul si).eventually_const_lt signed.2
  have located : ∀ᶠ i in l, (h<(specialize F 0).eval c₀ → v i∈Ioo (u i) (p i)) ∧
      (¬h<(specialize F 0).eval c₀ → c i<v i) := by
    by_cases small : h<(specialize F 0).eval c₀
    · have loc := low small
      filter_upwards [K.radius_limit.eventually_lt vl loc.1,vl.eventually_lt pl loc.2] with i a b
      exact ⟨fun _ => ⟨a,b⟩,fun no => (no small).elim⟩
    · exact (cl.eventually_lt vl (high small)).mono fun _ lt => ⟨fun yes => (small yes).elim,fun _ => lt⟩
  filter_upwards [K.realized,shape,K.before_height tl early,level,test,located,
    K.radius_limit.eventually_lt al ap.1,al.eventually_lt pl ap.2,cl.eventually_lt_const cb,vl.eventually_lt_const vb,
    eventually_same_height_chamber (specialize_limit F tl cl) hc,
    eventually_same_height_chamber (specialize_limit F tl pl) hp,os,ins]
      with i hist geom before landHere hitHere sides left right cb' vb' floorTest peakTest s₁ s₂
  obtain ⟨H',off⟩ := hist
  dsimp only
  intro ez qz
  let E := specialize F (t i)
  change E.derivative.eval 0=0 at ez
  have gd (x : ℝ) : E.derivative.eval x=x*E.derivative.divX.eval x := by
    simpa only [ez,sub_zero] using (divX_eval_sub_axis E.derivative x).symm
  have actual := geom.1.action_test_before cb' vb' geom.2.1 geom.2.2.1 geom.2.2.2 H' ⟨left,right⟩
    landHere hitHere before floorTest.2 peakTest.2 (fun lo => sides.1 (floorTest.1.mp lo))
    (fun no => sides.2 (fun lo => no (floorTest.1.mpr lo))) qz gd
  dsimp only at actual
  rw [off] at actual
  exact ⟨_,_,actual,s₁,s₂⟩

end ContinuedValleyHistory
end SparseLienard
