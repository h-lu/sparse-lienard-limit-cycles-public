module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyPrefix

public section

/-! The power substitution for full-line depth integrals. The density is
localized near a tested radius when the leading degree grows. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology

/-- In the density after the change of variables, `x=(r/R)^d`.
The two substitutions are equalities of Lebesgue integrals with their
Jacobians, including when the integrand takes both signs. -/
theorem depthIntegral_power_substitution {d : ℕ} (hd : 0<d) (l : ℕ) {R : ℝ} (rp : 0<R)
    (A B : ℝ → ℝ) :
    (d:ℝ)*R^d*depthIntegral (fun r => r^d*A r) (fun r => r^(d-1+l)*B r) (R^d) =
      ∫ x in Ioi (0:ℝ), let r := R*x^((d:ℝ)⁻¹)
        r^(1+l)*B r/(1+x*A r)^2 := by
  let f := fun r : ℝ => r*(r^(d-1+l)*B r)/(R^d+r^d*A r)^2
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  have scale := integral_comp_mul_left_Ioi' f 0 rp
  rw [mul_zero,smul_eq_mul] at scale
  have power := integral_comp_rpow_Ioi_of_pos (g := fun t => f (R*t)) (inv_pos.mpr pos)
  change (d:ℝ)*R^d*(∫ x in Ioi (0:ℝ), f x)=_
  rw [← scale,← power,← integral_const_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have xp : 0<x := hx
  let t := x^((d:ℝ)⁻¹)
  let r := R*t
  have tp : 0<t := Real.rpow_pos_of_pos xp _
  have rt : 0<r := mul_pos rp tp
  have td : t^d=x := Real.rpow_inv_natCast_pow xp.le hd.ne'
  have rd : r^d=R^d*x := by dsimp only [r]; rw [mul_pow,td]
  have numer : r*(r^(d-1+l)*B r)=r^d*(r^l*B r) := by
    rw [pow_add]
    have eq : r*r^(d-1)=r^d := by rw [← pow_succ',Nat.sub_add_cancel hd]
    linear_combination r^l*B r*eq
  have den : R^d+r^d*A r=R^d*(1+x*A r) := by rw [rd]; ring
  change (d:ℝ)*R^d*(R*(((d:ℝ)⁻¹*x^((d:ℝ)⁻¹-1)) • f r))=r^(1+l)*B r/(1+x*A r)^2
  dsimp only [f]
  rw [smul_eq_mul,Real.rpow_sub xp,Real.rpow_one,numer,den,rd,mul_pow (R^d),pow_add r 1 l,pow_one]
  change (d:ℝ)*R^d*(R*((((d:ℝ)⁻¹*(t/x))*(R^d*x*(r^l*B r)/((R^d)^2*(1+x*A r)^2)))))=_
  by_cases gap : 1+x*A r=0
  · simp [gap]
  · dsimp only [r]; field_simp

/-- The exact mass after freezing the two shapes in the power coordinate. -/
theorem depth_kernel_mass {A : ℝ} (ap : 0<A) (N : ℝ) :
    (∫ x in Ioi (0:ℝ), N/(1+x*A)^2)=N/A := by
  have der (x : ℝ) (hx : x∈Ici (0:ℝ)) :
      HasDerivAt (fun t : ℝ => -(1+t*A)⁻¹/A) (1/(1+x*A)^2) x := by
    have pos : 0<1+x*A := by linarith [mul_nonneg (show 0≤x from hx) ap.le]
    convert (((((hasDerivAt_id x).mul_const A).const_add 1).inv pos.ne').neg.div_const A) using 1 <;>
      simp; field_simp
  have top : Tendsto (fun x : ℝ => 1+x*A) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_mul_const ap)
  have lim := ((tendsto_inv_atTop_zero.comp top).neg).div_const A
  have int := integral_Ioi_of_hasDerivAt_of_nonneg' der (fun x _ => by positivity) lim
  have one : (∫ x in Ioi (0:ℝ), 1/(1+x*A)^2)=1/A := by simpa [neg_div] using int
  simp_rw [show ∀ x : ℝ, N/(1+x*A)^2=N*(1/(1+x*A)^2) by intro x; ring]
  rw [integral_const_mul,one]; ring

/-- One integrable majorant on the two fixed pieces suffices for a family
of signed kernels, including kernels restricted to a moving subinterval. -/
theorem depth_kernel_convergence {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (M C : ℝ)
    (meas : ∀ n, Measurable (f n))
    (bounds : ∀ᶠ n in atTop, ∀ x>0, (x≤1 → |f n x|≤M) ∧ (1≤x → |f n x|≤C/x^2))
    (pointwise : ∀ x>0, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in Ioi (0:ℝ), f n x) atTop (𝓝 (∫ x in Ioi (0:ℝ), g x)) := by
  let B := fun x : ℝ => if x≤1 then M else C*x^(-2:ℝ)
  have int : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
    apply IntegrableOn.union
    · refine (integrableOn_const (s := Ioc (0:ℝ) 1) (μ := volume) (C := M) (by simp [Real.volume_Ioc])).congr_fun ?_ measurableSet_Ioc
      intro x hx; simp [B,hx.2]
    · exact IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).const_mul C)
        (fun x hx => by simp [B,not_le.mpr (show 1<x from hx)]) measurableSet_Ioi
  apply tendsto_integral_filter_of_dominated_convergence B (.of_forall fun n => (meas n).aestronglyMeasurable) _ int
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact pointwise x hx
  · filter_upwards [bounds] with n bound
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    rw [Real.norm_eq_abs]
    by_cases h : x≤1
    · simpa [B,h] using (bound x hx).1 h
    · simpa [B,h,Real.rpow_neg (show 0<x from hx).le,Real.rpow_two,div_eq_mul_inv] using (bound x hx).2 (le_of_not_ge h)

end SparseLienard
