module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedStationaryPair

@[expose] public section

/-! Large-exponent limits of the explicit equal-depth trinomial. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology

def seedRadius (m : ℕ) : ℝ := if h : 6 ≤ m then (seed_depth_equation h).choose else 1

theorem seedRadius_spec {m : ℕ} (hm : 6 ≤ m) :
    seedRadius m∈Ioo (1:ℝ) 2 ∧ (seedRadius m)^m*(seedRadius m)^(m-1)+1=
      (2*(m:ℝ)-1)*((seedRadius m)^m+(seedRadius m)^(m-1)) := by
  simpa [seedRadius,hm] using (seed_depth_equation hm).choose_spec

private theorem seed_power_bounds {m : ℕ} (hm : 6 ≤ m) :
    let v := seedRadius m
    let T := v^m
    let U := v^(m-1)
    1<U ∧ T=(2*(m:ℝ)-1)*(v+1)-1/U ∧ T<6*m := by
  let v := seedRadius m
  obtain ⟨hv,eq⟩ := seedRadius_spec hm
  let T := v^m
  let U := v^(m-1)
  have up : 1<U := one_lt_pow₀ hv.1 (by omega : m-1≠0)
  have vu : T=v*U := by dsimp only [T,U]; rw [mul_comm,← pow_succ]; congr 1; omega
  have id : T=(2*(m:ℝ)-1)*(v+1)-1/U := by
    apply (mul_right_cancel₀ (zero_lt_one.trans up).ne')
    rw [sub_mul,one_div_mul_cancel (zero_lt_one.trans up).ne']
    change T*U+1=(2*(m:ℝ)-1)*(T+U) at eq
    linear_combination eq+(2*(m:ℝ)-1)*vu
  have mr : 6≤(m:ℝ) := by exact_mod_cast hm
  have upper := mul_lt_mul_of_pos_left (show v+1<3 by linarith only [hv.2]) (show 0<2*(m:ℝ)-1 by linarith)
  exact ⟨up,id,by linarith only [id,upper,one_div_pos.mpr (zero_lt_one.trans up)]⟩

theorem seed_radius_tendsto : Tendsto seedRadius atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact (eventually_ge_atTop 6).mono fun m hm => hr.trans (seedRadius_spec hm).1.1
  · intro r hr
    have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
    filter_upwards [lim.eventually_lt_const (by norm_num : (0:ℝ)<1/6),eventually_ge_atTop 6] with m small hm
    have rp := zero_lt_one.trans hr
    have sm : (m:ℝ)/r^m<1/6 := by simpa using small
    have val := (div_lt_iff₀ (pow_pos rp _)).mp sm
    exact lt_of_pow_lt_pow_left₀ m rp.le ((seed_power_bounds hm).2.2.trans (by linarith only [val]))

theorem seed_power_tendsto :
    Tendsto (fun m : ℕ => (seedRadius m)^m/(m:ℝ)) atTop (𝓝 4) := by
  have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have loss : Tendsto (fun m : ℕ => 1/(seedRadius m)^(m-1)*(m:ℝ)⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ inv
    · filter_upwards [eventually_ge_atTop 6] with m hm
      have := (seed_power_bounds hm).1; positivity
    · filter_upwards [eventually_ge_atTop 6] with m hm
      exact mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le zero_lt_one (seed_power_bounds hm).1.le |>.trans_eq (by norm_num))
  have lim := (((tendsto_const_nhds (x := (2:ℝ))).sub inv).mul (seed_radius_tendsto.add_const 1)).sub loss
  apply (show Tendsto _ _ (𝓝 (4:ℝ)) by convert lim using 1; norm_num).congr'
  filter_upwards [eventually_ge_atTop 6] with m hm
  have pos : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have id := (seed_power_bounds hm).2.1
  rw [id]; field_simp

theorem seed_amplitude_limits :
    Tendsto (fun m : ℕ => m*(seedB m (seedRadius m)/seedRadius m-1)) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => seedB m (seedRadius m)) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => seedA m (seedB m (seedRadius m))) atTop (𝓝 4) := by
  let v := seedRadius
  let b := fun m => seedB m (v m)
  have inv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have g := (tendsto_const_nhds (x := (2:ℝ))).sub inv
  have p := seed_power_tendsto
  have lim := ((p.add_const 2).add (g.mul seed_radius_tendsto)).div
    (g.mul (p.sub (seed_radius_tendsto.mul inv))) (by norm_num)
  have first : Tendsto (fun m : ℕ => (m:ℝ)*(b m/v m-1)) atTop (𝓝 1) := by
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by convert lim using 1; norm_num).congr'
    filter_upwards [eventually_ge_atTop 6] with m hm
    have vp := zero_lt_one.trans (seedRadius_spec hm).1.1
    have mr : 6≤(m:ℝ) := by exact_mod_cast hm
    have up := (seed_power_bounds hm).1
    have tv : v m^m=v m*v m^(m-1) := by rw [mul_comm,← pow_succ]; congr 1; omega
    change ((v m^m/m+2)+(2-(m:ℝ)⁻¹)*v m)/((2-(m:ℝ)⁻¹)*(v m^m/m-v m*(m:ℝ)⁻¹))=_
    dsimp only [b,seedB]; rw [tv]
    have np : 0<(m:ℝ) := by linarith
    have vpos : 0<v m := vp
    have U : 1<v m^(m-1) := up
    rw [show 2-(m:ℝ)⁻¹=(2*m-1)/m by field_simp,
      show v m*v m^(m-1)/m-v m*(m:ℝ)⁻¹=v m*(v m^(m-1)-1)/m by ring]
    have denom : (-(1:ℝ)+↑m*2)≠0 := by linarith
    have denom' : v m^(m-1)+(-1)≠0 := by linarith
    field_simp [np.ne',vpos.ne',show (2*(m:ℝ)-1)≠0 by linarith,(sub_pos.mpr U).ne']; ring_nf; field_simp [denom,denom']; ring
  have bl : Tendsto b atTop (𝓝 1) := by
    have h := seed_radius_tendsto.mul ((first.mul inv).const_add 1)
    apply (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using h).congr'
    filter_upwards [eventually_ge_atTop 6] with m hm
    have vp := zero_lt_one.trans (seedRadius_spec hm).1.1
    have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    dsimp only [v] at *; field_simp; ring
  refine ⟨first,bl,?_⟩
  have h := (g.mul bl).const_add 2
  apply (show Tendsto _ _ (𝓝 (4:ℝ)) by convert h using 1; norm_num).congr'
  filter_upwards [eventually_ge_atTop 6] with m hm
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  dsimp [seedA,b,v]; field_simp

end SparseLienard.R48Valley
