module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.VariationBounds
public import SparseLienard.R48Valley.Landing

public section

/-! Negative shared band variation at the actual landing and floor.
The small odd shift `q` dominates the variation accumulated before
landing. The full skipped-arc offset is only linear in the degree. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology

set_option maxRecDepth 12000

theorem slope_value (n : ℕ) (r : ℝ) :
    (slopePoly n).eval r=r^(e n)*(((e n:ℝ)+2)*evenShape (η n) (r^258)
      +258*(2*(η n-3)*(r^258)^2+6*(r^258)^3)) := by
  rw [slopePoly,shiftedSlope,shiftedProfile_eval]
  apply congrArg (r^(e n)*·)
  simp [Fin.sum_univ_three,evenOffset,evenCoeff,evenShape]; ring

theorem landing_slope {n : ℕ} (hn : 200≤n) (D : Landing n) : D.a^(e n)≤(slopePoly n).eval D.a := by
  have xp := pow_pos D.a_pos 258
  have v := η_pos n
  have nlarge : (25000:ℝ)≤e n := by exact_mod_cast (show 25000≤e n by dsimp [e]; omega)
  have sh := initial_shape_floor v.le xp.le D.landing_cut.le
  have sq := pow_le_one₀ xp.le (D.landing_cut.le.trans (by norm_num)) (n := 2)
  rw [slope_value]
  apply le_mul_of_one_le_right (pow_nonneg D.a_pos.le _)
  nlinarith only [mul_le_mul_of_nonneg_left sh (show 0≤(e n:ℝ)+2 by positivity),
    nlarge,sq,mul_nonneg v.le (sq_nonneg (D.a^258)),pow_nonneg xp.le 3]

theorem odd_floor : ∀ᶠ n : ℕ in atTop, ∀ (j : Fin 4) (D : Landing n),
    (oddPoly n j).eval D.c ≤ -(q n)/4 := by
  filter_upwards [width_div_q_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/9),
    degree_width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/600),eventually_gt_atTop (0:ℕ)] with n tiny lw hn
  intro j D
  have cp := D.shape.crest_pos.trans D.shape.crest_lt_floor
  have zpos := pow_pos cp 258
  have z1 := pow_le_one₀ cp.le D.floor_right.le (n := 258)
  have cz : 3/4<D.c^258 := D.crest_cut.trans (pow_lt_pow_left₀ D.shape.crest_lt_floor D.shape.crest_pos.le (by decide))
  have wp := width_pos n
  have qpos := q_pos n
  have small := (div_lt_iff₀ qpos).mp tiny
  have bnd : oddShape (q n) j D.c≤ -(q n)/2 := by
    have hi := pow_le_one₀ cp.le D.floor_right.le (n := 774-2*(j:ℕ))
    dsimp only [oddShape]
    nlinarith only [hi,mul_le_mul_of_nonneg_left cz.le qpos.le,D.floor_left,small]
  have cr : D.c^258≤D.c := by
    simpa only [pow_one] using pow_le_pow_of_le_one cp.le D.floor_right.le (by decide : 1≤258)
  have widthBound : 1-D.c≤width n := by linarith [D.floor_left]
  let p := e n+(1+2*(j:ℕ))
  have pd : (p:ℝ)≤258*((n:ℝ)+4) := by
    exact_mod_cast (show p≤258*(n+4) by dsimp [p,e]; have := j.isLt; omega)
  have half : 1/2≤D.c^p := by
    have bern := one_add_mul_sub_le_pow (a := D.c) (by linarith) p
    nlinarith only [bern,mul_le_mul_of_nonneg_left widthBound (Nat.cast_nonneg p : (0:ℝ)≤p),
      mul_le_mul_of_nonneg_right pd wp.le,lw]
  rw [oddPoly_eval]
  exact (mul_le_mul_of_nonneg_left bnd (pow_nonneg cp.le _)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right half qpos.le])

theorem power_div_q_limit : Tendsto (fun n : ℕ => (3/4:ℝ)^(n-1)/q n) atTop (𝓝 0) := by
  let k := fun n : ℕ => n-1-n/2
  have big : Tendsto k atTop atTop := tendsto_atTop.mpr fun N =>
    (eventually_ge_atTop (2*N+3)).mono fun n hn => by dsimp [k]; omega
  apply ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)).comp big).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  change (3/4:ℝ)^(k n)=(3/4:ℝ)^(n-1)/(3/4:ℝ)^(n/2)
  apply (eq_div_iff (by positivity)).mpr
  rw [← pow_add]; congr 1; dsimp [k]; omega

/-- The ordinary coefficient on the band itself is strictly negative,
including the value of the odd polynomial at the moving floor. -/
theorem band_negative {j : ℕ} (hj : j≤3) : ∀ᶠ n : ℕ in atTop, ∀ D : Landing n,
    U n j D.a+(slopePoly n).eval D.a*(oddPoly n j).eval D.c<0 := by
  obtain ⟨M,mp,major⟩ := U_small_bound j
  have decay := power_div_q_limit.const_mul M
  filter_upwards [major,odd_floor,eventually_ge_atTop (200:ℕ),
    decay.eventually_lt_const (show M*0<1/4 by norm_num)] with n bound floor hn small
  intro D
  have a1 := D.a_lt_p.trans (D.shape.crest_lt_floor.trans D.floor_right)
  let u := 1+2*j
  have ex : 258*(n-1)≤e n+u := by dsimp [e,u]; omega
  have pw : D.a^(e n+u)≤(3/4:ℝ)^(n-1) := by
    apply (pow_le_pow_of_le_one D.a_pos.le a1.le ex).trans
    rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg D.a_pos.le _) D.landing_cut.le _
  have na : M*D.a^(e n+u)<q n/4 := by
    have small' : M*(3/4:ℝ)^(n-1)/q n<1/4 := by simpa only [mul_div_assoc] using small
    exact (mul_le_mul_of_nonneg_left pw mp.le).trans_lt (by linarith only [(div_lt_iff₀ (q_pos n)).mp small'])
  have ub := (le_abs_self _).trans (bound D.a ⟨D.a_pos.le,a1.le⟩)
  rw [show 2*e n+(1+2*j)=e n+(e n+u) by dsimp [u]; omega,pow_add] at ub
  have sl := landing_slope hn D
  have sp := (pow_pos D.a_pos (e n)).trans_le sl
  have odd := floor ⟨j,by omega⟩ D
  change (oddPoly n j).eval D.c≤ -(q n)/4 at odd
  nlinarith only [ub,mul_lt_mul_of_pos_left na (pow_pos D.a_pos (e n)),
    mul_le_mul_of_nonneg_left odd sp.le,mul_le_mul_of_nonneg_right sl (q_pos n).le]

end SparseLienard.R48Valley
