module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.Profiles

public section

/-! Global growth bounds for the even shape and the odd perturbation. -/
noncomputable section
namespace SparseLienard.R48Valley

theorem evenShape_lower {v z : ℝ} (vp : 0<v) (v1 : v≤1) (zp : 0≤z) :
    v/36*(1+z^3)≤evenShape v z := by
  rcases le_or_gt z 2 with small|large
  · have upper := pow_le_pow_left₀ zp small 3
    have low : v/4≤evenShape v z := by
      rcases le_total z (1/2) with far|near
      · have sq : (1/2:ℝ)^2≤(1-z)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
        unfold evenShape
        nlinarith only [sq,v1,mul_nonneg (sq_nonneg (1-z)) zp,mul_nonneg vp.le (sq_nonneg z)]
      · have sq := pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) near 2
        unfold evenShape
        nlinarith only [mul_le_mul_of_nonneg_left sq vp.le,mul_nonneg (sq_nonneg (1-z)) (by linarith : 0≤1+2*z)]
    nlinarith only [low,mul_le_mul_of_nonneg_left upper vp.le]
  · have sq : (z/2)^2 ≤ (z-1)^2 := pow_le_pow_left₀ (div_nonneg zp (by norm_num)) (by linarith) 2
    have one : 1≤z^3 := one_le_pow₀ (by linarith)
    have scale := mul_le_mul_of_nonneg_right v1 (show 0≤1+z^3 by positivity)
    unfold evenShape
    nlinarith only [mul_le_mul_of_nonneg_right sq zp,sq_nonneg (1-z),mul_nonneg vp.le (sq_nonneg z),one,scale]

theorem oddShape_upper {v r : ℝ} (v0 : 0≤v) (v1 : v≤1) (j : ℕ) (rp : 0≤r) :
    |oddShape v j r|≤5*(1+r^774) := by
  have power (m : ℕ) (hm : m≤774) : r^m≤1+r^774 := by
    rcases le_total r 1 with h|h
    · linarith [pow_le_one₀ rp h (n := m),pow_nonneg rp 774]
    · linarith [pow_le_pow_right₀ h hm]
  have B := power 258 (by decide)
  have C := power (774-2*j) (by omega)
  have prod := mul_le_mul_of_nonneg_right v1 (pow_nonneg rp 258)
  unfold oddShape
  apply abs_le.mpr
  constructor <;> nlinarith [pow_nonneg rp 774,pow_nonneg rp (774-2*j),pow_nonneg rp 258,
    mul_nonneg v0 (pow_nonneg rp 258)]

end SparseLienard.R48Valley
