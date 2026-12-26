module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.LastValleyGeometry
public import SparseLienard.Descartes

@[expose] public section

/-! Reconstruction of two consecutive valleys from an exhaustive
four-critical-point portrait. The landing in the first valley is
allowed to move with a polynomial family. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem rising_on_regular_interval {E : ℝ[X]} {a b : ℝ} (ab : a≤b) (ord : E.eval a≤E.eval b)
    (reg : ∀ x∈Ioo a b, E.derivative.eval x≠0) : StrictMonoOn E.eval (Icc a b) :=
  ContinuousOn.strictMonoOn_of_injOn_Icc ab ord E.continuous.continuousOn (Certificate.injOn_of_no_critical E reg)

theorem falling_on_regular_interval {E : ℝ[X]} {a b : ℝ} (ab : a≤b) (ord : E.eval b≤E.eval a)
    (reg : ∀ x∈Ioo a b, E.derivative.eval x≠0) : StrictAntiOn E.eval (Icc a b) :=
  ContinuousOn.strictAntiOn_of_injOn_Icc ab ord E.continuous.continuousOn (Certificate.injOn_of_no_critical E reg)

theorem rising_on_regular_tail {E : ℝ[X]} {c : ℝ} (grow : Tendsto E.eval atTop atTop)
    (reg : ∀ x>c, E.derivative.eval x≠0) : StrictMonoOn E.eval (Ici c) := by
  intro x hx y hy xy
  obtain ⟨z,yz,high⟩ := ((eventually_gt_atTop y).and (grow.eventually_gt_atTop (E.eval c))).exists
  exact rising_on_regular_interval ((show c≤y from hy).trans yz.le) high.le (fun x hx => reg x hx.1)
    ⟨hx,(xy.trans yz).le⟩ ⟨hy,yz.le⟩ xy

structure TwoValleys (E : ℝ[X]) (p₁ c₁ p₂ c₂ : ℝ) : Prop where
  first_pos : 0<p₁
  first_lt : p₁<c₁
  first_rise : StrictMonoOn E.eval (Icc 0 p₁)
  first_fall : StrictAntiOn E.eval (Icc p₁ c₁)
  first_critical : E.derivative.eval c₁=0
  outer : LastValley E c₁ p₂ c₂

theorem twoValleys_of_critical_data {E : ℝ[X]} {p₁ c₁ p₂ c₂ : ℝ}
    (pp : 0<p₁) (pc : p₁<c₁) (cp : c₁<p₂) (pc' : p₂<c₂)
    (up : E.eval 0<E.eval p₁) (dn : E.eval c₁<E.eval p₁)
    (up' : E.eval c₁<E.eval p₂) (dn' : E.eval c₂<E.eval p₂)
    (grow : Tendsto E.eval atTop atTop)
    (roots : ∀ x>0, E.derivative.eval x=0 ↔ x=p₁ ∨ x=c₁ ∨ x=p₂ ∨ x=c₂) : TwoValleys E p₁ c₁ p₂ c₂ := by
  have reg (x : ℝ) (xp : 0<x) (a : x≠p₁) (b : x≠c₁) (c : x≠p₂) (d : x≠c₂) : E.derivative.eval x≠0 :=
    fun zero => (roots x xp |>.mp zero).elim a (fun other => other.elim b (fun pair => pair.elim c d))
  have mid (x : ℝ) (hx : x∈Ioo c₁ p₂) := reg x ((pp.trans pc).trans hx.1) (pc.trans hx.1).ne' hx.1.ne'
    hx.2.ne (hx.2.trans pc').ne
  have tail (x : ℝ) (cx : c₂<x) := reg x ((((pp.trans pc).trans cp).trans pc').trans cx)
    (((pc.trans cp).trans pc').trans cx).ne' ((cp.trans pc').trans cx).ne' (pc'.trans cx).ne' cx.ne'
  refine ⟨pp,pc,rising_on_regular_interval pp.le up.le ?_,falling_on_regular_interval pc.le dn.le ?_,
    (roots _ (pp.trans pc)).mpr (.inr (.inl rfl)),cp,pc',rising_on_regular_interval cp.le up'.le mid,
    falling_on_regular_interval pc'.le dn'.le ?_,rising_on_regular_tail grow tail,
    (roots _ (((pp.trans pc).trans cp).trans pc')).mpr (.inr (.inr (.inr rfl))),mid,tail⟩
  · intro x hx
    exact reg x hx.1 hx.2.ne (hx.2.trans pc).ne ((hx.2.trans pc).trans cp).ne (((hx.2.trans pc).trans cp).trans pc').ne
  · intro x hx
    exact reg x (pp.trans hx.1) hx.1.ne' hx.2.ne (hx.2.trans cp).ne ((hx.2.trans cp).trans pc').ne
  · intro x hx
    exact reg x (((pp.trans pc).trans cp).trans hx.1) ((pc.trans cp).trans hx.1).ne'
      (cp.trans hx.1).ne' hx.1.ne' hx.2.ne

namespace TwoValleys
variable {E : ℝ[X]} {p₁ c₁ p₂ c₂ : ℝ} (S : TwoValleys E p₁ c₁ p₂ c₂)

def history {a : ℝ} (loc : a∈Ioo 0 p₁) (hit : E.eval a=E.eval c₁) : ValleyHistory E c₁ := by
  refine ValleyHistory.axis.snoc a c₁ loc.1 (loc.2.trans S.first_lt)
    (S.first_rise.mono (Icc_subset_Icc_right loc.2.le)) hit ?_ S.first_critical
  intro y hy
  rcases le_total y p₁ with yp|py
  · exact hit.symm.trans_lt (S.first_rise ⟨loc.1.le,loc.2.le⟩ ⟨(loc.1.trans hy.1).le,yp⟩ hy.1)
  · exact S.first_fall ⟨py,hy.2.le⟩ (right_mem_Icc.mpr S.first_lt.le) hy.2

include S in
theorem before {h : ℝ} (high : E.eval p₁<h) : ∀ x∈Icc 0 c₁, E.eval x<h := by
  intro x hx
  rcases le_total x p₁ with xp|px
  · exact (S.first_rise.monotoneOn ⟨hx.1,xp⟩ (right_mem_Icc.mpr S.first_pos.le) xp).trans_lt high
  · exact (S.first_fall.antitoneOn (left_mem_Icc.mpr S.first_lt.le) ⟨px,hx.2⟩ px).trans_lt high

end TwoValleys
end SparseLienard
