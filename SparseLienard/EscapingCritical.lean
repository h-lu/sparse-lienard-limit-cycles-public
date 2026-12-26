module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialScaleFamily

@[expose] public section

/-! Simple critical points of a limiting profile produce critical points of
the literal dilated polynomials, with both radius and height escaping to infinity. -/
noncomputable section
namespace SparseLienard
open Polynomial Filter
open scoped Topology

structure EscapingCritical (W : ℝ → ℝ[X]) (A : ℝ → ℝ) (r h k : ℝ) where
  point : ℝ → ℝ
  radius_limit : Tendsto (fun S => point S/S) atTop (𝓝 r)
  height_limit : Tendsto (fun S => (W S).eval (point S)/A S) atTop (𝓝 h)
  radius_top : Tendsto point atTop atTop
  height_top : Tendsto (fun S => (W S).eval (point S)) atTop atTop
  critical : ∀ᶠ S in atTop, (W S).derivative.eval (point S)=0 ∧
    0<(W S).derivative.derivative.eval (point S)*k

theorem escaping_critical_of_dilation (F : ℝ[X][X]) (W : ℝ → ℝ[X]) (A : ℝ → ℝ)
    (diverges : Tendsto A atTop atTop)
    (dilate : ∀ S>0, ∀ x, (W S).eval (S*x)=A S*(specialize F S⁻¹).eval x)
    {r : ℝ} (rp : 0<r) (hp : 0<(specialize F 0).eval r)
    (root : (specialize F 0).derivative.eval r=0)
    (nz : (specialize F 0).derivative.derivative.eval r≠0) :
    Nonempty (EscapingCritical W A r ((specialize F 0).eval r) ((specialize F 0).derivative.derivative.eval r)) := by
  obtain ⟨R,initial,smooth,hits⟩ := specialized_critical_point F root nz
  let t := fun S : ℝ => R S⁻¹
  let point := fun S : ℝ => S*t S
  have tl : Tendsto t atTop (𝓝 r) := by
    simpa only [t,Function.comp_def,initial] using smooth.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have pl : Tendsto point atTop atTop := tendsto_id.atTop_mul_pos rp tl
  have same : (fun S => (W S).eval (point S)) =ᶠ[atTop] (fun S => A S*(specialize F S⁻¹).eval (t S)) :=
    (eventually_gt_atTop (0:ℝ)).mono fun S sp => dilate S sp (t S)
  have vl := specialize_limit F tendsto_inv_atTop_zero tl
  refine ⟨⟨point,?_,?_,pl,(diverges.atTop_mul_pos hp vl).congr' same.symm,?_⟩⟩
  · apply tl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S sp
    exact (mul_div_cancel_left₀ (t S) sp.ne').symm
  · apply vl.congr'
    filter_upwards [same,diverges.eventually_gt_atTop 0] with S eq ap
    rw [eq,mul_div_cancel_left₀ _ ap.ne']
  · filter_upwards [tendsto_inv_atTop_zero.eventually hits,eventually_gt_atTop (0:ℝ),
      diverges.eventually_gt_atTop 0] with S roots sp ap
    have one := derivative_dilation (dilate S sp) (t S)
    have two := second_derivative_dilation sp.ne' (dilate S sp) (t S)
    change (specialize F S⁻¹).derivative.eval (t S)=0 ∧ _ at roots
    refine ⟨?_,?_⟩
    · rw [roots.1,mul_zero] at one
      exact (mul_eq_zero.mp one).resolve_left sp.ne'
    · have sign := mul_pos ap roots.2
      rw [← mul_assoc,← two,mul_assoc] at sign
      exact pos_of_mul_pos_right sign (sq_nonneg S)

theorem EscapingCritical.above_finite {ι : Type*} [Finite ι] {W : ℝ → ℝ[X]} {A : ℝ → ℝ}
    {r h k : ℝ} (C : EscapingCritical W A r h k) {v : ι → ℝ → ℝ} {v₀ : ι → ℝ}
    (bounded : ∀ i, Tendsto (v i) atTop (𝓝 (v₀ i))) :
    ∀ᶠ S in atTop, ∀ i, v i S<(W S).eval (C.point S) := by
  apply eventually_all.mpr
  intro i
  exact ((bounded i).eventually_lt_const (lt_add_one _)).and (C.height_top.eventually_gt_atTop (v₀ i+1)) |>.mono
    fun _ h => h.1.trans h.2

theorem EscapingCritical.eventually_ordered {W : ℝ → ℝ[X]} {A : ℝ → ℝ} {p c h m j k : ℝ}
    (P : EscapingCritical W A p h j) (C : EscapingCritical W A c m k) (pc : p<c) :
    ∀ᶠ S in atTop, P.point S<C.point S := by
  filter_upwards [P.radius_limit.eventually_lt C.radius_limit pc,eventually_gt_atTop (0:ℝ)] with S ord sp
  exact (div_lt_div_iff_of_pos_right sp).mp ord

end SparseLienard
