module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedHistoryMotion

@[expose] public section

/-! Old tests are transported as geometric witnesses at the original height.
The transported witness can serve as input to a further insertion. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

def RetainsRadialCuts {ι : Type*} (l : Filter ι) (E : ℝ[X]) (F : ι → ℝ[X]) : Prop :=
  ∀ (b h : ℝ) (z : ι → ℝ), Tendsto z l (𝓝 h) → (∀ x≥b, h<E.eval x) →
    ∀ᶠ i in l, ∀ x≥b, z i<(F i).eval x

namespace RegularRadiusMotion
variable {ι : Type*} {l : Filter ι} {F Q : ℝ[X][X]} {t : ι → ℝ}
variable (M : RegularRadiusMotion l (specialize F 0) (fun i => specialize F (t i))) (tl : Tendsto t l (𝓝 0))
variable (cuts : RetainsRadialCuts l (specialize F 0) (fun i => specialize F (t i)))
include M tl cuts

theorem initial_mark {h s : ℝ} (A : InitialRiseMark (specialize F 0) h)
    (sign : 0<s*radialVariation (specialize F 0).derivative.divX (specialize Q 0) A.radius) :
    ∀ᶠ i in l, SignedArcMark (specialize F (t i)) (specialize Q (t i)) h s := by
  obtain ⟨v,vl,hit⟩ := regular_inverse_along F A.hit (A.regular _ ⟨A.positive,A.before_cut⟩) tl (tendsto_const_nhds (x := h))
  have up := M.rise tl le_rfl (A.positive.trans A.before_cut) A.rise A.regular
  rw [M.zero,M.fixed _ A.cut_regular] at up
  have signed := (specialized_radialVariation_limit F.derivative.divX Q tl vl).const_mul s
  simp only [specialize_derivative,specialize_divX] at sign
  have atCut := (specialize_limit F.derivative tl (tendsto_const_nhds (x := A.cut))).eventually
    (eventually_ne_nhds (specialize_derivative F 0 ▸ A.cut_regular))
  filter_upwards [hit,vl.eventually_const_lt A.positive,vl.eventually_lt_const A.before_cut,up,atCut,
    cuts A.cut h (fun _ => h) tendsto_const_nhds A.after_cut,signed.eventually_const_lt sign]
    with i eq vp vb rise reg past strict
  let B : InitialRiseMark (specialize F (t i)) h := ⟨v i,A.cut,vp,vb,eq,rise.1,rise.2,
    specialize_derivative F (t i) ▸ reg,past⟩
  exact .inl ⟨B,by simpa only [B,specialize_derivative,specialize_divX] using strict⟩

theorem terminal_mark {h s : ℝ} (A : TerminalValleyMark (specialize F 0) h)
    (sign : 0<s*(A.values (specialize Q 0)).1 ∧ 0<s*(A.values (specialize Q 0)).2) :
    ∀ᶠ i in l, SignedArcMark (specialize F (t i)) (specialize Q (t i)) h s := by
  let E := specialize F 0
  obtain ⟨off,ol,history⟩ := M.history tl Q A.prior
  obtain ⟨a,al,land⟩ := regular_inverse_along F A.level (A.bend.first_regular _ A.landing_loc) tl
    (specialize_limit F tl (M.limit A.floor))
  have vr : E.derivative.eval A.radius≠0 := by
    by_cases lo : h<E.eval A.floor
    · exact A.bend.first_regular _ (A.low lo)
    · exact A.regular _ ⟨A.high lo,A.radius_cut⟩
  obtain ⟨v,vl,hit⟩ := regular_inverse_along F A.hit vr tl (tendsto_const_nhds (x := h))
  have values := specialized_valley_values_limit F Q tl (M.limit A.peak) (M.limit A.floor) al vl ol A.away_floor A.away_peak
  have os := (((continuous_fst.tendsto _).comp values).const_mul s).eventually_const_lt sign.1
  have ins := (((continuous_snd.tendsto _).comp values).const_mul s).eventually_const_lt sign.2
  have floorPos := A.prior.actual.nonneg.trans_lt (A.bend.start_lt.trans A.bend.peak_lt)
  have up := M.rise tl floorPos.le A.floor_cut A.rise A.regular
  rw [M.fixed _ A.cut_regular] at up
  have locations : ∀ᶠ i in l, (h<E.eval A.floor → v i∈Ioo (M.radius A.start i) (M.radius A.peak i)) ∧
      (¬h<E.eval A.floor → M.radius A.floor i<v i) := by
    by_cases lo : h<E.eval A.floor
    · obtain ⟨left,right⟩ := A.low lo
      filter_upwards [(M.limit A.start).eventually_lt vl left,vl.eventually_lt (M.limit A.peak) right] with i below above
      exact ⟨fun _ => ⟨below,above⟩,fun no => (no lo).elim⟩
    · exact ((M.limit A.floor).eventually_lt vl (A.high lo)).mono fun _ lt => ⟨fun yes => (lo yes).elim,fun _ => lt⟩
  have floors := specialize_limit F tl (M.limit A.floor)
  have atCut := (specialize_limit F.derivative tl (tendsto_const_nhds (x := A.cut))).eventually
    (eventually_ne_nhds (specialize_derivative F 0 ▸ A.cut_regular))
  filter_upwards [history,M.bend tl A.prior.actual.nonneg A.bend A.descent,up,atCut,land,hit,
    (M.limit A.start).eventually_lt al A.landing_loc.1,al.eventually_lt (M.limit A.peak) A.landing_loc.2,
    moving_prefix_below F tl (M.limit A.start) A.prior.actual.nonneg A.early,
    eventually_same_height_chamber floors A.away_floor,
    eventually_same_height_chamber (specialize_limit F tl (M.limit A.peak)) A.away_peak,locations,
    (M.limit A.floor).eventually_lt_const A.floor_cut,vl.eventually_lt_const A.radius_cut,
    cuts A.cut _ _ (tendsto_const_nhds.max floors) A.after_cut,os,ins]
    with i hist bend rising cutReg landed found start peak early floorTest peakTest sides fc vc past ordinary incoming
  obtain ⟨K,offset⟩ := hist
  let B : TerminalValleyMark (specialize F (t i)) h :=
    ⟨_,_,_,a i,v i,A.cut,K,bend.1,bend.2,⟨start,peak⟩,landed,found,early,
      floorTest.2,peakTest.2,fun lo => sides.1 (floorTest.1.mp lo),fun hi => sides.2 (fun lo => hi (floorTest.1.mpr lo)),
      fc,vc,rising.1,rising.2,specialize_derivative F (t i) ▸ cutReg,past⟩
  refine .inr ⟨B,?_⟩
  simpa only [B,TerminalValleyMark.values,offset,Function.comp_def] using And.intro ordinary incoming

theorem signed_mark {h s : ℝ} (mark : SignedArcMark (specialize F 0) (specialize Q 0) h s) :
    ∀ᶠ i in l, SignedArcMark (specialize F (t i)) (specialize Q (t i)) h s := by
  rcases mark with ⟨A,sign⟩|⟨A,so,si⟩
  · exact M.initial_mark tl cuts A sign
  · exact M.terminal_mark tl cuts A ⟨so,si⟩

end RegularRadiusMotion
end SparseLienard
