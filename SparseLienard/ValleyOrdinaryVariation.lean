module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FirstCrossingWindow
public import SparseLienard.FixedCutAction

public section

/-! First variation of the ordinary cost up to an interior cut after
the first rising height crossing. At a launch between floor and crest
the envelope up to this cut includes the full moving landing term. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

private theorem one_valley_prefix_middle {E Q R g k w : ℝ[X]} {p c a h d A : ℝ}
    (S : OneValley E.eval p c) (aa : a∈Ioo 0 p) (land : E.eval a=E.eval c)
    (ez : E.eval 0=0) (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x)
    (kd : ∀ x, Q.derivative.eval x=x*k.eval x) (hp : 0<h) (low : E.eval c<h) (high : h<E.eval p)
    (ad : a<d) (dp : d<p) (cA : c≤A) {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A)
      (perturbedPolynomial g k w (t,s t)) d) (oneValleyVariations E g Q p c h).1 0 := by
  let χ := valleyCapJet E Q a c h
  let m := profileCap E Q R 0 h A
  have d0 := aa.1.trans ad
  have dc := dp.trans S.crest_lt_floor
  have dA := dc.le.trans cA
  have zeroFoot : valleyFoot a c 0=0 := by simp [valleyFoot,aa.1]
  have endFoot : valleyFoot a c d=c := by simp [valleyFoot,ad.not_gt,dc.not_ge]
  have der := profileCap_prefix_variation (E := E) (Q := Q) (R := R) g k w d0.le dA sd sz
    (S.cap_deriv_at_radius aa land cA ⟨d0.le,dA⟩ ad.ne' (by rw [endFoot]; exact low.ne) sd sz)
    (S.cap_deriv_at_radius aa land cA (left_mem_Icc.mpr (d0.le.trans dA)) aa.1.ne (by rw [zeroFoot,ez]; exact hp.ne) sd sz)
    ((S.cap_deriv_ae (Q := Q) (R := R) (h := h) aa land cA low.ne sd sz).filter_mono
       (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc_right dA))))
  have evalAt (x : ℝ) (hx : x∈Icc 0 A) :
      χ x=(if E.eval (valleyFoot a c x)<h then Q.eval (valleyFoot a c x) else 0) ∧
      m x=min h (E.eval (valleyFoot a c x)) := ⟨rfl,S.cap_at_radius aa land cA hx⟩
  have ac := aa.2.trans S.crest_lt_floor
  have am : a∈Icc 0 p := ⟨aa.1.le,aa.2.le⟩
  have first := VariationIntegral.rise (χ := χ) (m := m) aa.1.le gd kd (by
    intro x hx
    have past : E.eval x<h := (S.firstRise ⟨hx.1.le,(hx.2.trans aa.2).le⟩ am hx.2).trans (land.trans_lt low)
    simpa only [valleyFoot,hx.2,true_or,ite_true,ite_eq_left past,min_eq_right past.le] using
      evalAt x ⟨hx.1.le,(hx.2.trans ac).le.trans cA⟩)
  have flat := VariationIntegral.flat g k (χ := χ) (m := m) ad.le (u := Q.eval c) (v := E.eval c) (by
    intro x hx
    simpa only [valleyFoot,hx.1.not_gt,(hx.2.trans dc).not_ge,or_self,ite_false,ite_eq_left low,min_eq_right low.le] using
      evalAt x ⟨(aa.1.trans hx.1).le,hx.2.le.trans dA⟩)
  have total := (first.append flat).weighted
  have z := evalAt 0 (left_mem_Icc.mpr (d0.le.trans dA))
  have e := evalAt d ⟨d0.le,dA⟩
  simp only [zeroFoot,ez,hp,ite_true,min_eq_right hp.le,qz] at z
  simp only [endFoot,low,ite_true,min_eq_right low.le] at e
  have U0 : radialVariation g Q 0=0 := by simp [radialVariation]
  rw [z.1,z.2,e.1,e.2,U0,ez,land] at total
  have ia := branchInverse_at S.firstRise.injOn am
  rw [land] at ia
  apply der.congr_deriv
  simp only [oneValleyVariations,low.not_gt,high,ite_true,ite_false,ia]
  dsimp only [χ,m] at total
  linarith only [total]

/-- First variation of the entire relevant ordinary action for a
one-valley polynomial at any positive regular height. The crossing
window and both coefficient perturbations are internal to the proof. -/
theorem OneValley.ordinary_prefix_variation {E Q R g k w : ℝ[X]} {p c a h A : ℝ}
    (S : OneValley E.eval p c) (W : FirstCrossingWindow E h)
    (position : (h<E.eval p → W.right<p ∧ (E.eval c<h → a<W.right)) ∧ (E.eval p<h → c<W.left))
    (aa : a∈Ioo 0 p) (land : E.eval a=E.eval c) (ez : E.eval 0=0) (qz : Q.eval 0=0)
    (cz : g.eval c=0) (tail : Tendsto E.eval atTop atTop)
    (hp : 0<h) (hc : h≠E.eval c) (hm : h≠E.eval p)
    (cut : AboveHeightCut E Q R h A) (cA : c≤A) (dA : W.right≤A)
    (gd : ∀ x, E.derivative.eval x=x*g.eval x) (kd : ∀ x, Q.derivative.eval x=x*k.eval x)
    {s : ℝ → ℝ} (sd : HasDerivAt s 0 0) (sz : s 0=0) :
    HasDerivAt (fun t => inwardWeightedAction (profileCap E Q R (t,s t) h A)
      (perturbedPolynomial g k w (t,s t)) W.right) (oneValleyVariations E g Q p c h).1 0 := by
  by_cases mid : E.eval c<h ∧ h<E.eval p
  · exact one_valley_prefix_middle S aa land ez qz gd kd hp mid.1 mid.2 ((position.1 mid.2).2 mid.1)
      (position.1 mid.2).1 cA sd sz
  have outside (x : ℝ) (dx : W.right≤x) : h<E.eval x := by
    rcases lt_or_gt_of_ne hm with pre|post
    · have low : h<E.eval c := lt_of_le_of_ne (le_of_not_gt (fun hh => mid ⟨hh,pre⟩)) hc
      rcases le_total x p with xp|px
      · have dp := (position.1 pre).1
        have d0 := W.left_nonneg.trans W.lt_right.le
        exact W.above.trans_le (S.firstRise.monotoneOn ⟨d0,dp.le⟩ ⟨d0.trans dx,xp⟩ dx)
      · rcases le_total x c with xc|cx
        · exact low.trans_le (S.descent.antitoneOn ⟨px,xc⟩ (right_mem_Icc.mpr S.crest_lt_floor.le) xc)
        · exact low.trans_le (S.lastRise.monotoneOn (Set.mem_Ici.mpr (le_refl c)) cx cx)
    · have cd := (position.2 post).trans W.lt_right
      exact W.above.trans_le (S.lastRise.monotoneOn cd.le (cd.le.trans dx) dx)
  have same : (oneValleyVariations E g Q p c h).1=(oneValleyVariations E g Q p c h).2 := by
    by_cases hh : h<E.eval c
    · simp [oneValleyVariations,hh]
    · have top : ¬h<E.eval p := fun lower => mid ⟨lt_of_le_of_ne (le_of_not_gt hh) hc.symm,lower⟩
      simp [oneValleyVariations,hh,top]
  rw [same]
  apply (S.incoming_action_variation aa land ez qz cz tail hp hc le_rfl cut gd kd sd sz).congr_of_eventuallyEq
  have sc : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [sz] using sd.continuousAt.tendsto
  have zlim : Tendsto (fun t : ℝ => (t,s t)) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds sc
  have good := (perturbed_compact_comparison (E := E) (Q := Q) (R := R) isCompact_Icc (h := h)).2
    (fun x (hx : x∈Icc W.right A) => outside x hx.1)
  filter_upwards [zlim.eventually good,(continuousAt_id (x := (0:ℝ))).abs.eventually_lt continuousAt_const (by norm_num : |(0:ℝ)|<1),
    sc.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1)] with t compact t1 s1
  let z := (t,s t)
  let q := perturbedProfile E Q R z
  let G := perturbedPolynomial g k w z
  have beyond (x : ℝ) (ax : A≤x) : h≤q x := (cut.2 z t1.le s1.le x ax).le
  have high (x : ℝ) (dx : W.right≤x) : h≤q x := by
    rcases le_total x A with xa|ax
    · exact (compact x ⟨dx,xa⟩).le
    · exact beyond x ax
  have dp := W.left_nonneg.trans W.lt_right.le
  have smooth : ContDiff ℝ 1 q := by
    rw [show q=(perturbedPolynomial E Q R z).eval from (funext (perturbedPolynomial_eval E Q R z)).symm]
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) (perturbedPolynomial E Q R z) 1
  have cap : cappedTailMinimum q h W.right=h := min_eq_left (le_csInf (nonempty_Ici.image q)
    (by rintro _ ⟨x,hx,rfl⟩; exact high x hx))
  have identity := capped_action_prefix smooth.continuous G dp dA h beyond
  rw [cap] at identity
  exact identity.symm.trans (capped_action_cut G smooth dp dA high).symm

end SparseLienard
