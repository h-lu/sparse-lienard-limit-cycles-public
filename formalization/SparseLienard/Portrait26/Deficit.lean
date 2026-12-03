import SparseLienard.DeficitIntegral
import SparseLienard.FiniteLaplace
import SparseLienard.Portrait26.EndpointSigns
import SparseLienard.Portrait26.Decimal

noncomputable section
namespace SparseLienard.Portrait26
open Set

/-- Squared-hit deficit in seed ordinates, equal to N²⁸ times the
deficit in the supplement's dimensionless ordinates. -/
def seedDeficit (a σ W : ℝ) : ℝ :=
  ((lowerHit (seedField a) σ ((D*N^14:ℚ):ℝ))^2-(lowerHit (seedField a) σ W)^2)/2

theorem seed_launch_order (a : ℝ) {W V σ : ℝ} (low : 0 < W) (high : W < V)
    (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    lowerHit (seedField a) σ V < lowerHit (seedField a) σ W := by
  have unit : σ*σ=1 := by
    rcases side with e|e
    · simp [e]
    · change σ = -1 at e; simp [e]
  exact (seed_all_flights a low side).some.lower_lt_of_launch
    (seed_all_flights a (low.trans high) side).some (by norm_num [C]) unit (seed_divisible a) high

theorem seed_deficit_pos (a : ℝ) {σ W : ℝ} (low : 0 < W) (high : W < ((D*N^14:ℚ):ℝ))
    (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) : 0 < seedDeficit a σ W := by
  have less := seed_launch_order a low high side
  have neg := (seed_all_flights a low side).some.lower_neg
  have sum : 0 < -lowerHit (seedField a) σ ((D*N^14:ℚ):ℝ)-lowerHit (seedField a) σ W := by linarith
  unfold seedDeficit
  apply div_pos _ (by norm_num)
  nlinarith only [mul_pos (sub_pos.mpr less) sum]

/-- With the true reference hits matched, comparing the two finite
deficits is equivalent to comparing the true canonical lower hits. -/
theorem balanced_deficit_order {a W : ℝ} (bal : balancedReference a) (pos : 0 < W) :
    (0 < seedGap a W ↔ seedDeficit a (-1) W < seedDeficit a 1 W) ∧
    (seedGap a W < 0 ↔ seedDeficit a 1 W < seedDeficit a (-1) W) := by
  obtain ⟨b,⟨H⟩,⟨G⟩⟩ := bal
  let r := lowerHit (seedField a) 1 W
  let l := lowerHit (seedField a) (-1) W
  have rn : r < 0 := (seed_all_flights a pos (σ := 1) (by simp)).some.lower_neg
  have ln : l < 0 := (seed_all_flights a pos (σ := -1) (by simp)).some.lower_neg
  have id : seedDeficit a 1 W-seedDeficit a (-1) W = (r-l)*(-(l+r)/2) := by
    simp only [seedDeficit,lowerHit_eq H,lowerHit_eq G,r,l]; ring
  have positive : 0 < -(l+r)/2 := by linarith
  change (0 < r-l ↔ _) ∧ (r-l < 0 ↔ _)
  have p : 0 < seedDeficit a 1 W-seedDeficit a (-1) W ↔ 0 < r-l := by
    rw [id,mul_pos_iff_of_pos_right positive]
  have n : seedDeficit a 1 W-seedDeficit a (-1) W < 0 ↔ r-l < 0 := by
    rw [id]; exact ⟨fun h => neg_of_mul_neg_left h positive.le,fun h => mul_neg_of_neg_of_pos h positive⟩
  exact ⟨p.symm.trans sub_pos,n.symm.trans sub_neg⟩

/-- A signed difference of normalized logarithmic costs decides the real
return sign. The positive common scale cancels. Both logarithms here
are of squared deficits from actual transverse hits. -/
theorem balanced_log_order {a W e scale : ℝ} (bal : balancedReference a) (low : 0 < W)
    (high : W < ((D*N^14:ℚ):ℝ)) (he : 0 < e) (hs : 0 < scale) :
    let cost := fun σ => -e*Real.log (seedDeficit a σ W/scale)
    (0 < seedGap a W ↔ 0 < cost (-1)-cost 1) ∧
    (seedGap a W < 0 ↔ cost (-1)-cost 1 < 0) := by
  have l := div_pos (seed_deficit_pos a low high (σ := -1) (by simp)) hs
  have r := div_pos (seed_deficit_pos a low high (σ := 1) (by simp)) hs
  obtain ⟨p,n⟩ := balanced_deficit_order bal low
  dsimp only
  simp only [p,n,sub_pos,sub_neg,neg_mul,neg_lt_neg_iff,mul_lt_mul_iff_right₀ he,
    Real.log_lt_log_iff l r,Real.log_lt_log_iff r l,div_lt_div_iff_of_pos_right hs,and_self]

/-- Every seed deficit has an integral over its actual turning potentials;
the integrand is the exponential of the inward physical divergence. -/
theorem seed_deficit_integral (a : ℝ) {W σ : ℝ} (low : 0 < W) (high : W < ((D*N^14:ℚ):ℝ))
    (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    let F := turnPotential (profile 1 true a) (1/(C:ℝ)^2) σ
    let U := ((D*N^14:ℚ):ℝ)
    F W < F U ∧ ∃ J : ℝ → ℝ, ContinuousOn J (Icc (F W) (F U)) ∧
      (∀ u ∈ Icc (F W) (F U), ∃ x ∈ Icc W U,
        ∃ H : HalfFlight (seedField a) σ x (lowerHit (seedField a) σ x),
        ∃ t ∈ Ioo 0 H.time, H.path t 1=(profile 1 true a).eval (H.path t 0) ∧
          (H.path t 0)^2/2=u ∧ J u=∫ s in t..H.time, σ*(profile 1 true a).derivative.eval (H.path s 0)) ∧
      seedDeficit a σ W = (1/(C:ℝ)^2)*∫ u in F W..F U,Real.exp (-J u) := by
  have nz : σ ≠ 0 := by rcases side with e|e; simp [e]; change σ = -1 at e; simp [e]
  exact squared_deficit_integral (by norm_num [C]) nz (by simp [seed_profile,literal_profile]) high
    (fun h hh => seed_all_flights a (low.trans_le hh.1) side)

set_option maxRecDepth 10000 in
set_option exponentiation.threshold 2000 in
/-- Numerical budget of the finite Laplace estimate in the dimensionless
coordinates of Table S1, with the published coefficient-bound constant. -/
theorem table_log_error_budget :
    let s : ℝ := 1/2^880
    let L : ℝ := 4358*10^7
    3*s*(R:ℝ)*L+4*L^2*(ε:ℝ)+(ε:ℝ)*(|Real.log (ε:ℝ)|+Real.log 3) < (actionError:ℝ) := by
  have eps : (ε:ℝ) = (2^1760:ℝ)⁻¹ := by rw [epsilon_exact]; push_cast; rw [one_div]
  have lg : |Real.log (ε:ℝ)| ≤ (1760:ℝ) := by
    rw [eps,Real.log_inv,abs_neg,Real.log_pow,abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))]
    have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at b ⊢
    exact b
  have lg3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have le := mul_le_mul_of_nonneg_left (add_le_add lg lg3) (show 0 ≤ (ε:ℝ) by norm_num [ε,C,N])
  dsimp only
  calc
    _ ≤ 3*(1/2^880:ℝ)*(R:ℝ)*(4358*10^7)+4*(4358*10^7)^2*(ε:ℝ)+(ε:ℝ)*(1760+2) :=
      add_le_add le_rfl le
    _ < _ := by
      have cert : 3*(1/2^880)*R*(4358*10^7)+4*(4358*10^7)^2*ε+ε*(1760+2) < actionError := by decide +kernel
      convert! (Rat.cast_lt (K := ℝ)).mpr cert using 1
      push_cast
      ring

end SparseLienard.Portrait26
