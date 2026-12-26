module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScaleInsertion

public section

/-! New depth tests at the insertion scale. The lower-degree remainders
vanish on compact rescaled intervals. The common tail of the original
field supplies the exterior dominator after the same change of scale. -/
noncomputable section
namespace SparseLienard
open Filter Set MeasureTheory Polynomial
open scoped Topology

theorem inserted_new_depth {P Q : ℝ[X]} {d p : ℕ} (de : P.natDegree<d) (dq : Q.natDegree<p)
    (deg : p+2<2*d) {α β m b H : ℝ} (ap : 0<α) (mp : 0 < m) (bp : 0≤b) (hp : 0<H)
    {A B : ℝ → ℝ} (Ac : Continuous A) (Bc : Continuous B)
    (floor : ∀ x≥0, m≤A x) (bound : ∀ x≥0, |B x|≤b*A x) :
    Tendsto (fun S : ℝ => (S^d)^2/(S^p*S^2)*
      depthIntegral (insertedProfile P α d A S) (insertedProfile Q β p B S) (S^d*H))
      atTop (𝓝 (depthIntegral (fun x => α*x^d*A x) (fun x => β*x^p*B x) H)) := by
  have cont (P : ℝ[X]) (α : ℝ) (d : ℕ) {A : ℝ → ℝ} (cc : Continuous A) :
      Continuous (fun z : ℝ × ℝ => normalizedProfile P α d A z.1 z.2) :=
    (dilatedRemainder_continuous P d).add ((continuous_const.mul (continuous_snd.pow _)).mul
      (cc.comp continuous_snd))
  obtain ⟨K,one,tail⟩ := insertedProfile_common_tail (β := β) de dq ap mp floor bound
  have expo : (p:ℝ)+1-2*d < -1 := by exact_mod_cast (show (p:ℤ)+1-2*d < -1 by omega)
  have lim := depthIntegral_tendsto_of_power_tail (t := fun S : ℝ => S⁻¹) tendsto_inv_atTop_zero
    (cont P α d Ac) (cont Q β p Bc) (H := H) (by
      intro x hx
      rw [normalizedProfile,dilatedRemainder_zero de,zero_add]
      exact add_pos_of_pos_of_nonneg hp (mul_nonneg (mul_nonneg ap.le (pow_nonneg hx _)) (mp.le.trans (floor x hx))))
    (K := 1) zero_lt_one expo (by
      filter_upwards [eventually_ge_atTop K] with S ks
      intro x hx
      have sp := zero_lt_one.trans_le (one.trans ks)
      have xp := zero_lt_one.trans_le hx
      obtain ⟨hl,hq⟩ := tail S sp (S*x) (ks.trans (le_mul_of_one_le_right sp.le hx))
      rw [mul_div_cancel_left₀ x sp.ne',mul_pow] at hl hq
      have normEven : α/2*x^d*A x ≤ normalizedProfile P α d A S⁻¹ x := by
        rw [normalizedProfile_value de.le α A sp,(le_div_iff₀ (pow_pos sp _))]
        linarith only [hl]
      have normOdd : |normalizedProfile Q β p B S⁻¹ x|≤(1+|β| *b)*x^p*A x := by
        rw [normalizedProfile_value dq.le β B sp,abs_div,abs_of_pos (pow_pos sp p),
          div_le_iff₀ (pow_pos sp p)]
        linarith only [hq]
      exact depth_density_power_bound xp hp mp (floor _ xp.le) (half_pos ap)
        (show 0≤1+|β| *b by positivity) normEven normOdd)
  have limitAt : depthIntegral (normalizedProfile P α d A 0) (normalizedProfile Q β p B 0) H =
      depthIntegral (fun x => α*x^d*A x) (fun x => β*x^p*B x) H := by
    congr 1
    · funext x; rw [normalizedProfile,dilatedRemainder_zero de,zero_add]
    · funext x; rw [normalizedProfile,dilatedRemainder_zero dq,zero_add]
  rw [limitAt] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with S sp
  simpa only [← normalizedProfile_value de.le α A sp,← normalizedProfile_value dq.le β B sp] using
    depthIntegral_rescale (insertedProfile P α d A S) (insertedProfile Q β p B S) sp
      (pow_pos sp d) (pow_ne_zero p sp.ne') H

theorem depthIntegral_vertical (E Q : ℝ → ℝ) (α β H : ℝ) :
    depthIntegral (fun x => α*E x) (fun x => β*Q x) (α*H)=β/α^2*depthIntegral E Q H := by
  unfold depthIntegral
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [← mul_add,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

end SparseLienard
