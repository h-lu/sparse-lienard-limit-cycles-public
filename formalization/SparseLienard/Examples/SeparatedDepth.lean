import SparseLienard.RescaledDepth

/-! An independent even sextic and odd quintic. The signed depth at
one stays positive after a remote insertion, while the depth at the
fourth power of the scale is negative. -/
noncomputable section
namespace SparseLienard.Examples
open Filter MeasureTheory Set Polynomial
open scoped Topology

private def A (r : ℝ) := 1+r^2
private def B (r : ℝ) := 1-1000000*r^2
private def density (r : ℝ) := r^4*(1-1000000*r^2)/(1+r^4*(1+r^2))^2

private theorem density_integrable : IntegrableOn density (Ioi 0) := by
  have upper := (depth_monomial_integrable (d := 4) (p := 3) (by decide)).add
    ((depth_monomial_integrable (d := 4) (p := 5) (by decide)).const_mul 1000000)
  apply upper.mono' (show Measurable density by unfold density; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have rp : 0<r := hr
  have den : 1+r^4≤1+r^4*(1+r^2) := by nlinarith [pow_nonneg rp.le 6]
  have num : |1-1000000*r^2|≤1+1000000*r^2 := abs_le.mpr ⟨by linarith,by linarith [sq_nonneg r]⟩
  change |r^4*(1-1000000*r^2)/(1+r^4*(1+r^2))^2|≤r*r^3/(1+r^4)^2+1000000*(r*r^5/(1+r^4)^2)
  simp only [abs_div,abs_mul,abs_of_nonneg (pow_nonneg rp.le 4),abs_of_nonneg (sq_nonneg (1+r^4*(1+r^2)))]
  apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left num (pow_nonneg rp.le 4))
    (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) den 2)).trans_eq
  ring

private theorem local_depth_negative :
    depthIntegral (fun r : ℝ => 1*r^4*A r) (fun r => 1*r^3*B r) 1<0 := by
  have same : (fun r : ℝ => r*(1*r^3*B r)/(1+1*r^4*A r)^2)=density := by
    funext r; dsimp only [A,B,density]; ring
  unfold depthIntegral; rw [same]
  have int := density_integrable
  have i1 : IntegrableOn density (Ioc 0 1) := int.mono_set Ioc_subset_Ioi_self
  have i2 : IntegrableOn density (Ioc 1 2) := int.mono_set (fun r h => zero_lt_one.trans h.1)
  have i3 : IntegrableOn density (Ioi 2) := int.mono_set (Ioi_subset_Ioi (by norm_num))
  have i23 : IntegrableOn density (Ioi 1) := int.mono_set (Ioi_subset_Ioi zero_le_one)
  have small : (∫ r in Ioc (0:ℝ) 1, density r)≤1 := by
    have le := setIntegral_mono_on i1 (g := fun _ => (1:ℝ))
      (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc (by
        intro r hr; have rp := hr.1; have r1 := hr.2
        have den : 1≤1+r^4*(1+r^2) := le_add_of_nonneg_right (by positivity)
        unfold density; rw [div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le den))]
        nlinarith only [one_le_pow₀ (n := 2) den,pow_le_one₀ rp.le r1 (n := 4),pow_nonneg rp.le 6])
    norm_num [setIntegral_const,Real.volume_real_Ioc] at le; exact le
  have middle : (∫ r in Ioc (1:ℝ) 2, density r)≤ -2 := by
    have le := setIntegral_mono_on i2 (g := fun _ => (-2:ℝ))
      (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc (by
        intro r hr
        have r1 : 1≤r := hr.1.le; have r2 : r≤2 := hr.2
        have rp := zero_le_one.trans r1
        have u := mul_le_mul (pow_le_pow_left₀ rp r2 4) (add_le_add_right (pow_le_pow_left₀ rp r2 2) 1)
          (by positivity) (by norm_num : (0:ℝ)≤2^4)
        have cap : 1+r^4*(1+r^2)≤81 := by linarith only [u]
        have den : 0<1+r^4*(1+r^2) := by positivity
        have neg := mul_le_mul_of_nonneg_left (show 1-1000000*r^2≤ -999999 by linarith [one_le_pow₀ (n := 2) r1])
          (pow_nonneg rp 4)
        unfold density; rw [div_le_iff₀ (sq_pos_of_pos den)]
        nlinarith only [neg,one_le_pow₀ (n := 4) r1,pow_le_pow_left₀ den.le cap 2])
    norm_num [setIntegral_const,Real.volume_real_Ioc] at le; exact le
  have tail : (∫ r in Ioi (2:ℝ), density r)≤0 := integral_nonpos_of_ae (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2:ℝ)))] with r hr
    have r1 : 1≤r := by linarith [show (2:ℝ)<r from hr]
    unfold density
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [one_le_pow₀ (n := 2) r1])) (sq_nonneg _))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1),setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i1 i23,
    ← Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ)≤2),setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i2 i3]
  linarith

/-- At one common insertion scale the two actual signed half-line
integrals lie on opposite sides of zero. -/
theorem sextic_separated_depth_signs : ∀ᶠ S : ℝ in atTop,
    let E := fun r : ℝ => r^4*(1+(r/S)^2)
    let Q := fun r : ℝ => r^3*(1-1000000*(r/S)^2)
    0<depthIntegral E Q 1 ∧ depthIntegral E Q (S^4)<0 := by
  have floor (x : ℝ) (_ : 0≤x) : 1≤A x := by dsimp [A]; linarith [sq_nonneg x]
  have bound (x : ℝ) (_ : 0≤x) : |B x|≤1000000*A x := by
    unfold A B; apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg x]
  have ac : Continuous A := by unfold A; fun_prop
  have bc : Continuous B := by unfold B; fun_prop
  have de : (0:ℝ[X]).natDegree<4 := by simp
  have dq : (0:ℝ[X]).natDegree<3 := by simp
  have old := inserted_old_depth (β := 1) de dq (by decide) zero_lt_one zero_lt_one
    (by norm_num : (0:ℝ)≤1000000) zero_lt_one ac bc (by simp [A]) (by simp [B]) floor bound
    (by intro x hx; simp [pow_nonneg hx])
  have newlim := inserted_new_depth (β := 1) de dq (by decide) zero_lt_one zero_lt_one
    (by norm_num : (0:ℝ)≤1000000) zero_lt_one ac bc floor bound
  have pos := depth_monomial_positive (d := 4) (p := 3) (by decide)
  have lo := old.eventually_const_lt (show (0:ℝ)<_ by simpa using pos)
  have hi := newlim.eventually_lt_const local_depth_negative
  filter_upwards [lo,hi,eventually_gt_atTop (0:ℝ)] with S h k sp
  have even : insertedProfile 0 1 4 A S=fun r : ℝ => r^4*(1+(r/S)^2) := by
    funext r; simp [insertedProfile,A]
  have odd : insertedProfile 0 1 3 B S=fun r : ℝ => r^3*(1-1000000*(r/S)^2) := by
    funext r; simp [insertedProfile,B]
  rw [even,odd] at h k
  rw [mul_one] at k
  exact ⟨h,neg_of_mul_neg_right k (by positivity)⟩

end SparseLienard.Examples
