module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.QuadraticDepth

public section

/-! Integrated errors and two-sided mass at a positive quadratic floor. -/
noncomputable section
namespace SparseLienard
open Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 550000

theorem symmetric_remainder_mass {a δ k b C : ℝ} (ap : 0<a) (dp : 0≤δ) (kn : 0≤k) (cn : 0≤C)
    {f : ℝ → ℝ} (fi : IntervalIntegrable f volume (-δ) δ)
    (err : ∀ x, |x|≤δ → |f x-x*b/(a+k*x^2)^2|≤C*x^2/(a+x^2)^2) :
    |∫ x in -δ..δ, f x|≤C*Real.pi/Real.sqrt a := by
  let g := fun x : ℝ => x*b/(a+k*x^2)^2
  have pos (x : ℝ) : 0<(a+k*x^2)^2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg ap (mul_nonneg kn (sq_nonneg x)))
  have cont : Continuous g := by unfold g; fun_prop (disch := intro x; exact (pos x).ne')
  have le : -δ≤δ := by linarith
  have ig : IntervalIntegrable g volume (-δ) δ := cont.intervalIntegrable (-δ) δ
  have odd : (∫ x in -δ..δ, g x)=0 := odd_quadratic_integral a k b δ
  have sub := intervalIntegral.integral_sub fi ig
  rw [odd,sub_zero] at sub
  rw [← sub,intervalIntegral.integral_of_le le]
  have int := (quadratic_floor_mass ap).1.const_mul C
  have sint := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp (fi.sub ig)
  calc
    _ ≤ ∫ x in Ioc (-δ) δ, |f x-g x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioc (-δ) δ)) (fun x => f x-g x)
    _ ≤ ∫ x in Ioc (-δ) δ, C*(a+x^2)⁻¹ := by
      apply setIntegral_mono_on sint.abs int.integrableOn measurableSet_Ioc
      intro x hx
      have pos : 0<a+x^2 := by positivity
      apply (err x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).trans
      rw [← div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos pos) pos]
      nlinarith only [mul_nonneg (mul_nonneg cn ap.le) pos.le]
    _ ≤ ∫ x : ℝ, C*(a+x^2)⁻¹ := setIntegral_le_integral int (ae_of_all _ fun x => by dsimp only; positivity)
    _ = _ := by rw [integral_const_mul,(quadratic_floor_mass ap).2]; ring

theorem symmetric_bump_mass {a δ C : ℝ} (ap : 0<a) (cp : 0<C) (cut : Real.sqrt a≤δ)
    {f : ℝ → ℝ} (fi : IntervalIntegrable f volume (-δ) δ)
    (bound : ∀ x, |x|≤δ → 1/(C*(a+x^2)^2)≤f x ∧ f x≤C/(a+x^2)^2) :
    1/(2*C*(a*Real.sqrt a))≤(∫ x in -δ..δ, f x) ∧
    (∫ x in -δ..δ, f x)≤C*Real.pi/(a*Real.sqrt a) := by
  let s := Real.sqrt a
  have sp : 0<s := Real.sqrt_pos.mpr ap
  have sq : s^2=a := Real.sq_sqrt ap.le
  have le : -δ≤δ := by linarith [show s≤δ from cut]
  have small : Ioc (-s) s ⊆ Ioc (-δ) δ := Ioc_subset_Ioc (neg_le_neg cut) cut
  have fI := (intervalIntegrable_iff_integrableOn_Ioc_of_le le).mp fi
  rw [intervalIntegral.integral_of_le le]
  constructor
  · have comp : (∫ _ in Ioc (-s) s, 1/(4*C*a^2))≤∫ x in Ioc (-s) s, f x := by
      apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (fI.mono_set small) measurableSet_Ioc
      intro x hx
      have hx' := small hx
      apply le_trans _ (bound x (abs_le.mpr ⟨hx'.1.le,hx'.2⟩)).1
      have xs : |x|≤ s := abs_le.mpr ⟨hx.1.le,hx.2⟩
      have x2 : x^2≤a := by simpa only [sq_abs,sq] using pow_le_pow_left₀ (abs_nonneg x) xs 2
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (show a+x^2≤2*a by linarith) 2) cp.le]
    have exactMass : (∫ _ in Ioc (-s) s, 1/(4*C*a^2))=1/(2*C*(a*s)) := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul]
      field_simp; nlinarith only [sq]
    rw [← exactMass]
    apply comp.trans (setIntegral_mono_set fI _ (ae_of_all _ small))
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -δ) (b := δ))] with x hx
    exact (show 0≤1/(C*(a+x^2)^2) by positivity).trans (bound x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).1
  · have int := (quadratic_floor_mass ap).1.const_mul (C/a)
    calc
      _ ≤ ∫ x in Ioc (-δ) δ, C/a*(a+x^2)⁻¹ := by
        apply setIntegral_mono_on fI int.integrableOn measurableSet_Ioc
        intro x hx
        apply (bound x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).2.trans
        have pos : 0<a+x^2 := by positivity
        rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (sq_pos_of_pos pos) (mul_pos ap pos)]
        nlinarith only [mul_nonneg (mul_nonneg cp.le (sq_nonneg x)) pos.le]
      _ ≤ ∫ x : ℝ, C/a*(a+x^2)⁻¹ := setIntegral_le_integral int (ae_of_all _ fun x => by dsimp only; positivity)
      _ = _ := by rw [integral_const_mul,(quadratic_floor_mass ap).2]; ring

end SparseLienard
