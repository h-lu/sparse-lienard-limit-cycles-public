module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedScaleLimits

@[expose] public section

/-! A compact regular launch outside the two inner extrema of the growing trinomial.
The radius on the negative side is specified first. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology

def seedStretch (m : ℕ) : ℝ := 1+(9/10:ℝ)/m

def seedOuterRadius (m : ℕ) : ℝ := seedRadius m*seedStretch m

def seedMiddleHeight (m : ℕ) : ℝ :=
  let b := seedB m (seedRadius m)
  (seedProfile m b (seedA m b) (-1)).eval (seedOuterRadius m)

theorem seed_middle_scales :
    let G := Real.exp (9/10)
    let H := 16*G-(8/5)*G^2
    16<H ∧ Tendsto (fun m : ℕ => seedMiddleHeight m/m) atTop (𝓝 H) ∧
      Tendsto (fun m : ℕ => (m:ℝ)*(seedOuterRadius m^2-seedRadius m^2)) atTop (𝓝 (9/5)) := by
  let c : ℝ := 9/10
  let G := Real.exp c
  have gl : 2<G := by
    have := Real.quadratic_le_exp_of_nonneg (show 0≤c by norm_num [c])
    dsimp [G,c] at *; linarith
  have gr : G<3 := (Real.exp_lt_exp.mpr (show c<1 by norm_num [c])).trans Real.exp_one_lt_three
  have wide : 16<16*G-(8/5)*G^2 := by nlinarith only [gl,gr,mul_pos (sub_pos.mpr gr) (sub_pos.mpr gl)]
  have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have stretch : Tendsto seedStretch atTop (𝓝 1) := by
    change Tendsto (fun m : ℕ => 1+c/(m:ℝ)) atTop (𝓝 1)
    simpa [div_eq_mul_inv] using (inv.const_mul c).const_add 1
  have factor : Tendsto (fun m => seedStretch m^m) atTop (𝓝 G) := Real.tendsto_one_add_div_pow_exp c
  let w := seedOuterRadius
  let v := seedRadius
  let b := fun m => seedB m (v m)
  let a := fun m => seedA m (b m)
  have power : Tendsto (fun m : ℕ => w m^m/(m:ℝ)) atTop (𝓝 (4*G)) := by
    simpa [w,seedOuterRadius,mul_pow,div_mul_eq_mul_div] using seed_power_tendsto.mul factor
  have coef := seed_amplitude_limits
  have tilted : Tendsto (fun m : ℕ => (m:ℝ)*(1-b m/w m)) atTop (𝓝 (c-1)) := by
    have lim := ((tendsto_const_nhds (x := c)).sub coef.1).div stretch one_ne_zero
    apply (show Tendsto _ _ (𝓝 (c-1)) by simpa using lim).congr'
    filter_upwards [eventually_ge_atTop 6] with m hm
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have vp := zero_lt_one.trans (seedRadius_spec hm).1.1
    have sp : 0<seedStretch m := by dsimp [seedStretch]; positivity
    change (c-↑m*(b m/v m-1))/seedStretch m=↑m*(1-b m/(v m*seedStretch m))
    field_simp [vp.ne',show v m≠0 from vp.ne',sp.ne']
    dsimp [c,seedStretch]; field_simp; ring
  have height := ((power.pow 2).mul tilted).add (coef.2.2.mul power)
  have hl : Tendsto (fun m : ℕ => seedMiddleHeight m/(m:ℝ)) atTop (𝓝 (16*G-(8/5)*G^2)) := by
    have value : (4*G)^2*(c-1)+4*(4*G)=16*G-(8/5)*G^2 := by dsimp [c]; ring
    rw [value] at height
    apply height.congr'
    filter_upwards [eventually_ge_atTop 6] with m hm
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have vp := zero_lt_one.trans (seedRadius_spec hm).1.1
    have wp : 0<w m := mul_pos vp (by dsimp [seedStretch]; positivity)
    have jet := (seed_jet (m := m) (by omega) (b m) (a m) (-1) wp).1
    change (w m^m/m)^2*(↑m*(1-b m/w m))+a m*(w m^m/m)=(seedProfile m (b m) (a m) (-1)).eval (w m)/m
    rw [jet]; field_simp; ring
  have width := (seed_radius_tendsto.pow 2).mul ((inv.const_mul (c^2)).const_add (2*c))
  refine ⟨wide,hl,?_⟩
  apply (show Tendsto _ _ (𝓝 (9/5:ℝ)) by convert width using 1; norm_num [c]).congr'
  filter_upwards [eventually_ge_atTop 6] with m hm
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  dsimp [seedOuterRadius,seedStretch,c]; field_simp; ring

end SparseLienard.R48Valley
