module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.FloorVariation
public import SparseLienard.R48Valley.ShapeBounds

@[expose] public section

/-! The six frozen test radii lie in the appropriate height bands.
The exterior variation dominates the offset accumulated at the floor. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology

set_option maxRecDepth 16000
attribute [local irreducible] nodeRadius nodeSign U evenPoly oddPoly

theorem initial_node_heights {i : Fin 6} (low : i.val<3) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Landing n, nodeRadius i ∈ Icc 0 D.p ∧
      (evenPoly n).eval (nodeRadius i)<(evenPoly n).eval D.c := by
  have zsmall : node i≤1/2 := by fin_cases i <;> norm_num [node] at *
  have zp := node_positive i
  have z1 : node i≤1 := zsmall.trans (by norm_num)
  have dec := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),dec.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with n hn sm
  intro D
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have sm' : (1/2:ℝ)^n/(η n)<1/8 := by rw [η,← div_pow]; norm_num at ⊢; exact sm
  have cost := mul_le_mul (pow_le_pow_left₀ zp.le zsmall n) (unit_shape_ceiling η1 zp.le z1)
    (evenShape_pos (η_pos n) zp.le).le (by positivity : (0:ℝ)≤(1/2:ℝ)^n)
  have sr : nodeRadius i≤D.p := le_of_pow_le_pow_left₀ (by decide : 258≠0) D.shape.crest_pos.le
    ((nodeRadius_power i).le.trans (zsmall.trans ((by norm_num : (1/2:ℝ)≤3/4).trans D.crest_cut.le)))
  refine ⟨⟨(nodeRadius_positive _).le,sr⟩,?_⟩
  rw [level_at_radius hn,nodeRadius_power,level]
  linarith only [cost,(div_lt_iff₀ (η_pos n)).mp sm',D.floor_lower]

theorem exterior_node_heights {i : Fin 6} (high : 3 ≤ i.val) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Landing n, D.c≤nodeRadius i ∧
      (evenPoly n).eval D.p<(evenPoly n).eval (nodeRadius i) := by
  have big : (3/2:ℝ)≤node i := by fin_cases i <;> norm_num [node] at *
  have zp := node_positive i
  have r1 : 1≤nodeRadius i := le_of_pow_le_pow_left₀ (by decide : 258≠0) (nodeRadius_positive i).le
    (by rw [one_pow,nodeRadius_power]; linarith)
  have powbig := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)
  filter_upwards [eventually_gt_atTop (0:ℕ),powbig.eventually (eventually_gt_atTop (16:ℝ))] with n hn large
  intro D
  have p1 := D.shape.crest_lt_floor.trans D.floor_right
  have z1 := pow_le_one₀ D.shape.crest_pos.le p1.le (n := 258)
  have pp := pow_nonneg D.shape.crest_pos.le 258
  have ce := unit_shape_ceiling (v := η n) (pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)) pp z1
  have cm := mul_le_mul (pow_le_one₀ pp z1 (n := n)) ce (evenShape_pos (η_pos n) pp).le zero_le_one
  have shape : (1/4:ℝ)≤evenShape (η n) (node i) := by
    have sq := pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) (show 1/2≤node i-1 by linarith) 2
    unfold evenShape
    nlinarith only [sq,mul_nonneg (sq_nonneg (1-node i)) zp.le,mul_nonneg (η_pos n).le (sq_nonneg (node i))]
  have ge := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2) big n) shape (by norm_num) (pow_nonneg zp.le _)
  refine ⟨D.floor_right.le.trans r1,?_⟩
  rw [level_at_radius hn,level_at_radius hn,nodeRadius_power]
  dsimp only [level]; linarith only [cm,ge,large]

def skippedOffset (n j : ℕ) (D : Landing n) :=
  U n j D.a+(slopePoly n).eval D.a*(oddPoly n j).eval D.c-U n j D.c

theorem skippedOffset_bound (j : ℕ) : ∃ B>0, ∀ᶠ n : ℕ in atTop, ∀ D : Landing n,
    |skippedOffset n j D| ≤ B*((n:ℝ)+1) := by
  obtain ⟨M,mp,major⟩ := U_small_bound j
  refine ⟨2*M+30000,by linarith,?_⟩
  filter_upwards [major,eventually_ge_atTop (200:ℕ)] with n major hn
  intro D
  have ap := D.a_pos
  have cp := D.shape.crest_pos.trans D.shape.crest_lt_floor
  have a1 := D.a_lt_p.trans (D.shape.crest_lt_floor.trans D.floor_right)
  have ua (r : ℝ) (rp : 0≤r) (r1 : r≤1) : |U n j r|≤M :=
    (major r ⟨rp,r1⟩).trans (mul_le_of_le_one_right mp.le (pow_le_one₀ rp r1))
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have q1 : q n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  let z := D.a^258
  have zp : 0≤z := pow_nonneg ap.le _
  have z1 : z≤1 := pow_le_one₀ ap.le a1.le
  have slope : |(slopePoly n).eval D.a|≤3000*((n:ℝ)+1) := by
    rw [abs_of_nonneg ((pow_nonneg ap.le _).trans (landing_slope hn D)),slope_value]
    have ef : (e n:ℝ)≤258*(n:ℝ) := by exact_mod_cast (show e n≤258*n by dsimp [e]; omega)
    have core : ((e n:ℝ)+2)*evenShape (η n) z +258*(2*(η n-3)*z^2+6*z^3)≤3000*((n:ℝ)+1) := by
      nlinarith only [mul_le_mul_of_nonneg_left (unit_shape_ceiling η1 zp z1) (show 0≤(e n:ℝ)+2 by positivity),
        mul_nonpos_of_nonpos_of_nonneg (show η n-3≤0 by linarith) (sq_nonneg z),pow_le_one₀ zp z1 (n := 3),ef,Nat.cast_nonneg n (α := ℝ)]
    exact (mul_le_mul_of_nonneg_left core (pow_nonneg ap.le _)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ap.le a1.le))
  have qo : |(oddPoly n j).eval D.c|≤10 := by
    rw [oddPoly_eval,abs_mul,abs_of_nonneg (pow_nonneg cp.le _)]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ cp.le D.floor_right.le))
    exact (oddShape_upper (q_pos n).le q1 j cp.le).trans (by linarith [pow_le_one₀ cp.le D.floor_right.le (n := 774)])
  have tri := (abs_sub_le (U n j D.a+(slopePoly n).eval D.a*(oddPoly n j).eval D.c) 0 (U n j D.c))
  simp only [sub_zero,zero_sub,abs_neg] at tri
  apply tri.trans
  have inner := abs_add_le (U n j D.a) ((slopePoly n).eval D.a*(oddPoly n j).eval D.c)
  rw [abs_mul] at inner
  nlinarith only [ua D.a ap.le a1.le,ua D.c cp.le D.floor_right.le,inner,
    mul_le_mul slope qo (abs_nonneg _) (by positivity),mul_nonneg mp.le (Nat.cast_nonneg n : (0:ℝ)≤n)]

end SparseLienard.R48Valley
