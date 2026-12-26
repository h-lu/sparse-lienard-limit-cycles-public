module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.CriticalPair

@[expose] public section

/-! The regular landing of the true floor height on the preceding rise.
All three radii are in the physical radial coordinate of the even
polynomial, with the auxiliary variable equal to its 258th power. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology

set_option maxRecDepth 12000
attribute [local irreducible] evenPoly

def radius (z : ℝ) := z^((258:ℝ)⁻¹)
theorem radius_power {z : ℝ} (hz : 0≤z) : (radius z)^258=z := Real.rpow_inv_natCast_pow hz (by decide)
theorem radius_pos {z : ℝ} (hz : 0<z) : 0<radius z := Real.rpow_pos_of_pos hz _
theorem radius_lt {z w : ℝ} (hz : 0≤z) (zw : z<w) : radius z<radius w :=
  Real.rpow_lt_rpow hz zw (by norm_num)

theorem at_radius {n : ℕ} (hn : 0<n) {z : ℝ} (hz : 0≤z) :
    (evenPoly n).eval (radius z)=level n z := by rw [level_at_radius hn,radius_power hz]

theorem initial_shape_floor {v z : ℝ} (vp : 0≤v) (zp : 0≤z) (upper : z≤3/4) :
    (1/16:ℝ)≤evenShape v z := by
  have sq := pow_le_pow_left₀ (by norm_num : 0≤(1/4:ℝ)) (show 1/4≤1-z by linarith) 2
  unfold evenShape
  nlinarith only [sq,mul_nonneg (sq_nonneg (1-z)) zp,mul_nonneg vp (sq_nonneg z)]

theorem unit_shape_ceiling {v z : ℝ} (v1 : v≤1) (zp : 0≤z) (z1 : z≤1) :
    evenShape v z≤4 := by
  have sq := pow_le_one₀ (sub_nonneg.mpr z1) (show 1-z≤1 by linarith) (n := 2)
  have cub := mul_le_mul_of_nonneg_right sq zp
  have ord := mul_le_mul_of_nonneg_right v1 (sq_nonneg z)
  unfold evenShape; nlinarith only [sq,cub,ord,pow_le_one₀ zp z1 (n := 2),z1]

structure Landing (n : ℕ) where
  p : ℝ
  c : ℝ
  a : ℝ
  shape : OneValley (evenPoly n).eval p c
  a_pos : 0<a
  a_lt_p : a<p
  attained : (evenPoly n).eval a=(evenPoly n).eval c
  landing_cut : a^258<3/4
  crest_cut : 3/4<p^258
  floor_left : 1-width n<c^258
  floor_right : c<1
  floor_lower : η n/2≤(evenPoly n).eval c
  floor_upper : (evenPoly n).eval c≤η n
  crest_root : critical n (p^258)=0
  floor_root : critical n (c^258)=0
  crest_simple : -2*(((n:ℝ)+2)*(3-η n))*(p^258)+3*(2*((n:ℝ)+3))*(p^258)^2<0
  floor_simple : 0< -2*(((n:ℝ)+2)*(3-η n))*(c^258)+3*(2*((n:ℝ)+3))*(c^258)^2

theorem physical_landing : ∀ᶠ n : ℕ in atTop, Nonempty (Landing n) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤8/9) (by norm_num)
  filter_upwards [critical_pair,eventually_gt_atTop (0:ℕ),
    degree_width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    decay.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with n geometry hn tiny small
  obtain ⟨p,c,pt,pc,left,right,ep,ec,dp,dc,shape⟩ := geometry
  have pp := shape.crest_pos
  have cp := pp.trans pc
  have ηp := η_pos n
  have level1 : level n 1=η n := by simp [level,evenShape]
  have sup : level n c≤η n := (shape.lastRise.monotoneOn (le_refl c) right.le right.le).trans_eq level1
  have bern := one_add_mul_sub_le_pow (a := c) (by linarith) (n+2)
  push_cast at bern
  have csq : (1/2:ℝ)≤c^(n+2) := by
    have small := mul_le_mul_of_nonneg_left (show 1-c≤width n by linarith) (show 0≤(n:ℝ)+2 by positivity)
    nlinarith only [bern,tiny,small,width_pos n]
  have floor : η n/2 ≤ level n c := by
    have nn := mul_nonneg (pow_nonneg cp.le n)
      (mul_nonneg (sq_nonneg (1-c)) (show 0≤1+2*c by linarith))
    rw [pow_add] at csq
    unfold level evenShape
    nlinarith only [nn,mul_le_mul_of_nonneg_left csq ηp.le]
  have compare : η n/(3/4:ℝ)^n<1/16 := by
    rw [η,← div_pow]; norm_num at ⊢; exact small
  have val : η n<level n (3/4) := by
    have h := (div_lt_iff₀ (by positivity : 0<(3/4:ℝ)^n)).mp compare
    have b := mul_le_mul_of_nonneg_left (initial_shape_floor ηp.le (by norm_num : 0≤(3/4:ℝ)) le_rfl)
      (by positivity : 0≤(3/4:ℝ)^n)
    exact h.trans_le ((mul_comm _ _).trans_le b)
  have lower : level n 0<level n c := by simpa [level,zero_pow hn.ne'] using (half_pos ηp).trans_le floor
  obtain ⟨a,ha,eq⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤3/4) (level_continuous n).continuousOn
    (show level n c ∈ Ioo _ _ from ⟨lower,sup.trans_lt val⟩)
  have radshape : OneValley (evenPoly n).eval (radius p) (radius c) := by
    refine ⟨radius_pos pp,radius_lt pp.le pc,?_,?_,?_⟩
    · intro x hx y hy lt
      dsimp only
      rw [level_at_radius hn,level_at_radius hn]
      have mem (v : ℝ) (hv : v ∈ Icc 0 (radius p)) : v^258 ∈ Icc 0 p :=
        ⟨pow_nonneg hv.1 _,(pow_le_pow_left₀ hv.1 hv.2 258).trans_eq (radius_power pp.le)⟩
      exact shape.firstRise (mem x hx) (mem y hy) (pow_lt_pow_left₀ lt hx.1 (by decide))
    · intro x hx y hy lt
      dsimp only
      rw [level_at_radius hn,level_at_radius hn]
      have mem (v : ℝ) (hv : v ∈ Icc (radius p) (radius c)) : v^258 ∈ Icc p c :=
        ⟨(radius_power pp.le) ▸ pow_le_pow_left₀ (radius_pos pp).le hv.1 258,
          (pow_le_pow_left₀ ((radius_pos pp).le.trans hv.1) hv.2 258).trans_eq (radius_power cp.le)⟩
      exact shape.descent (mem x hx) (mem y hy) (pow_lt_pow_left₀ lt ((radius_pos pp).le.trans hx.1) (by decide))
    · intro x hx y hy lt
      dsimp only
      rw [level_at_radius hn,level_at_radius hn]
      have mem (v : ℝ) (hv : radius c≤v) : c≤v^258 :=
        (radius_power cp.le) ▸ pow_le_pow_left₀ (radius_pos cp).le hv 258
      exact shape.lastRise (mem x hx) (mem y hy) (pow_lt_pow_left₀ lt ((radius_pos cp).le.trans hx) (by decide))
  have rc1 : radius c<1 := by simpa [radius] using radius_lt cp.le right
  refine ⟨⟨radius p,radius c,radius a,radshape,radius_pos ha.1,radius_lt ha.1.le (ha.2.trans pt),
    ?_,(radius_power ha.1.le).trans_lt ha.2,pt.trans_eq (radius_power pp.le).symm,
    left.trans_eq (radius_power cp.le).symm,rc1,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [at_radius hn ha.1.le,at_radius hn cp.le,eq]
  · rwa [at_radius hn cp.le]
  · rwa [at_radius hn cp.le]
  · simpa only [radius_power pp.le] using ep
  · simpa only [radius_power cp.le] using ec
  · simpa only [radius_power pp.le] using dp
  · simpa only [radius_power cp.le] using dc

end SparseLienard.R48Valley
