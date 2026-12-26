module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.EscapingCritical

public section

/-! A regular radius persists for any convergent sequence of normalized
heights, including the critical value of a different continued branch. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter
open scoped Topology

theorem regular_inverse_along (F : ℝ[X][X]) {a h : ℝ} (hit : (specialize F 0).eval a=h)
    (regular : (specialize F 0).derivative.eval a≠0) {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} (ul : Tendsto u l (𝓝 0)) (vl : Tendsto v l (𝓝 h)) :
    ∃ R : ι → ℝ, Tendsto R l (𝓝 a) ∧ ∀ᶠ i in l, (specialize F (u i)).eval (R i)=v i := by
  let f := fun z : (ℝ × ℝ) × ℝ => (specialize F z.1.1).eval z.2-(h+z.1.2)
  have coords : ContDiff ℝ 1 (fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2)) := by fun_prop
  have sm : ContDiff ℝ 1 f := ((specialize_smooth F).comp coords).sub (contDiff_const.add (contDiff_snd.comp contDiff_fst))
  have d := ((specialize F 0).hasDerivAt a).sub_const h
  obtain ⟨G,initial,smooth,hits,_⟩ := regular_scalar_level (f := f) (r := a) sm.contDiffAt
    (by simp [f,hit]) (by simpa [f] using d) regular
  let z := fun i => (u i,v i-h)
  have zl : Tendsto z l (𝓝 0) := ul.prodMk_nhds (by simpa using vl.sub_const h)
  refine ⟨fun i => G (z i),by simpa only [Function.comp_def,initial] using smooth.continuousAt.tendsto.comp zl,?_⟩
  filter_upwards [zl.eventually hits] with i hi
  simpa [f,z] using sub_eq_zero.mp hi

theorem inverse_after_dilation (F : ℝ[X][X]) (W : ℝ → ℝ[X]) (A : ℝ → ℝ)
    (dil : ∀ S>0, ∀ x, (W S).eval (S*x)=A S*(specialize F S⁻¹).eval x)
    (apos : ∀ᶠ S in atTop, 0<A S) {a h : ℝ} (hit : (specialize F 0).eval a=h)
    (regular : (specialize F 0).derivative.eval a≠0) {H : ℝ → ℝ} (limit : Tendsto (fun S => H S/A S) atTop (𝓝 h)) :
    ∃ R : ℝ → ℝ, Tendsto (fun S => R S/S) atTop (𝓝 a) ∧ ∀ᶠ S in atTop, (W S).eval (R S)=H S := by
  obtain ⟨r,conv,hits⟩ := regular_inverse_along F hit regular tendsto_inv_atTop_zero limit
  refine ⟨fun S => S*r S,conv.congr' ?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with S sp
    rw [mul_div_cancel_left₀ _ sp.ne']
  · filter_upwards [eventually_gt_atTop (0:ℝ),apos,hits] with S sp ap root
    rw [dil S sp,root,mul_div_cancel₀ _ ap.ne']

end SparseLienard
