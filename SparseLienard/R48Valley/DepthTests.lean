module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.LocalDepth

public section

/-! The exterior full-integral tests and the regular contribution to the
three remaining tests, using the same fixed low cutoff. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set MeasureTheory Polynomial Classical
open scoped Topology
set_option maxRecDepth 8000
attribute [local irreducible] evenPoly oddPoly

theorem high_shape_floor {z w : ℝ} (hw : 1<w) (hz : w≤z) {v : ℝ} (vp : 0≤v) :
    ((w-1)/w)^2*(1+z^3)≤evenShape v z := by
  have wp : 0<w := by linarith
  have b : 0≤(w-1)/w := by positivity
  have le : (w-1)/w*z≤z-1 := by
    rw [div_mul_eq_mul_div,(div_le_iff₀ wp)]; nlinarith only [hz]
  have sq := pow_le_pow_left₀ (mul_nonneg b (wp.le.trans hz)) le 2
  have zr : 1≤z^3 := one_le_pow₀ (hw.le.trans hz)
  unfold evenShape
  nlinarith only [mul_le_mul_of_nonneg_right sq (wp.le.trans hz),
    mul_le_mul_of_nonneg_left zr (sq_nonneg ((w-1)/w)),sq_nonneg (1-z),mul_nonneg vp (sq_nonneg z)]

/-- Exact normalized mass of the full depth integral for every exterior
radius, with no bound on the perturbation assumed at a test. -/
theorem exterior_depth_limit {j : ℕ} (hj : j≤3) {R : ℝ} (rp : 0<R) (hw : 1<R^258) :
    Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*R^(258*n)*
      depthIntegral (evenPoly n).eval (oddPoly n j).eval (R^(258*n))) atTop
      (𝓝 (R^(1+2*j)*oddShape 0 j R/evenShape 0 (R^258))) := by
  have ap : 0<evenShape 0 (R^258) := by
    unfold evenShape; rw [zero_mul,add_zero]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
  have lim := regular_depth_mass hj rp (m := ((R^258-1)/R^258)^2)
    (sq_pos_of_pos (div_pos (sub_pos.mpr hw) (pow_pos rp _))) MeasurableSet.univ univ_mem ap (by
      intro n r hr _
      have zz := high_shape_floor hw (pow_le_pow_left₀ rp.le hr 258)
        (v := η n) (pow_nonneg (by norm_num : (0:ℝ)≤2/3) _)
      simpa only [← pow_mul] using zz)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa using (normalized_depth_kernel hn j rp).symm

/-- In the three interior tests, this integral retains exactly the
radii at or below the common cut, including a neighborhood of the node. -/
theorem interior_regular_depth_limit {j : ℕ} (hj : j≤3) {R T : ℝ} (rp : 0<R)
    (rt : R<T) (cut : T^258<1) :
    Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*R^(258*n)*
      depthIntegral (evenPoly n).eval (fun r => if r≤T then (oddPoly n j).eval r else 0) (R^(258*n))) atTop
      (𝓝 (R^(1+2*j)*oddShape 0 j R/evenShape 0 (R^258))) := by
  have zR := (pow_le_pow_left₀ rp.le rt.le 258).trans_lt cut
  have ap : 0<evenShape 0 (R^258) := by
    unfold evenShape; rw [zero_mul,add_zero]; exact mul_pos (sq_pos_of_pos (sub_pos.mpr zR)) (by positivity)
  have tp := rp.trans rt
  have tp1 : T≤1 := by by_contra! h; exact (not_lt_of_ge (one_le_pow₀ h.le)) cut
  have lim := regular_depth_mass hj rp (m := (1-T^258)^2/2)
    (div_pos (sq_pos_of_pos (sub_pos.mpr cut)) (by norm_num)) measurableSet_Iic (Iic_mem_nhds rt) ap (by
      intro n r hr hx
      have rpos := rp.trans_le hr
      have le : r≤T := hx
      have sq := pow_le_pow_left₀ (sub_pos.mpr cut).le (sub_le_sub_left (pow_le_pow_left₀ rpos.le le 258) 1) 2
      have zz := pow_nonneg rpos.le 258
      unfold evenShape
      nlinarith only [sq,mul_le_mul_of_nonneg_left (pow_le_one₀ rpos.le (le.trans tp1) (n := 774)) (sq_nonneg (1-T^258)),
        mul_nonneg (sq_nonneg (1-r^258)) zz,mul_nonneg (show 0≤η n from pow_nonneg (by norm_num : (0:ℝ)≤2/3) n) (sq_nonneg (r^258))])
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hd : 0<258*n := by omega
  have E : (evenPoly n).eval=(fun r => r^(258*n)*evenShape (η n) (r^258)) := by
    funext r; rw [evenPoly_eval,show e n+2=258*n by dsimp [e]; omega]
  have Q : (fun r => if r≤T then (oddPoly n j).eval r else 0)=
      (fun r => r^(258*n-1+2*j)*(if r≤T then oddShape (q n) j r else 0)) := by
    funext r; rw [oddPoly_eval,show e n+(1+2*j)=258*n-1+2*j by dsimp [e]; omega]; split <;> simp_all
  rw [E,Q,depthIntegral_power_substitution hd (2*j) rp]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  let r := sampledRadius R n x
  change (if r≤T then depthKernel n j R x else 0)=
    r^(1+2*j)*(if r≤T then oddShape (q n) j r else 0)/(1+x*evenShape (η n) (r^258))^2
  by_cases h : r≤T
  · simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h,mul_zero,zero_div]

private theorem odd_exterior {R : ℝ} (rp : 0<R) (j : ℕ) (hj : j≤3) :
    (R^258=3/2 → oddShape 0 j R<0) ∧ (R^258=4 → 0<oddShape 0 j R) := by
  have powEq : R^(774-2*j)=(R^258)^3/R^(2*j) := by
    rw [← pow_mul,show 258*3=(774-2*j)+(2*j) by omega,pow_add]; field_simp
  have one (hw : 1<R^258) : 1≤R := by by_contra! h; exact (not_lt_of_ge (pow_le_one₀ rp.le h.le)) hw
  unfold oddShape; rw [powEq]; constructor
  · intro hz
    have k := one_le_pow₀ (n := 2*j) (one (by rw [hz]; norm_num))
    rw [hz]; have le := div_le_self (by norm_num : (0:ℝ)≤(3/2)^3) k; linarith
  · intro hz
    have r6 : R^6<2 := by
      by_contra! h
      have raised := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 43
      rw [← pow_mul,show 6*43=258 by decide,hz] at raised
      norm_num at raised
    have k := (pow_le_pow_right₀ (one (by rw [hz]; norm_num)) (show 2*j≤6 by omega)).trans_lt r6
    rw [hz]; have big : (32:ℝ)<4^3/R^(2*j) := (lt_div_iff₀ (pow_pos rp _)).mpr (by linarith)
    linarith

/-- At the last two printed depths the *full signed integrals* have
opposite signs, simultaneously for the four allowed shifts. -/
theorem exterior_depth_signs : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4,
    depthIntegral (evenPoly n).eval (oddPoly n j).eval ((3/2:ℝ)^n)<0 ∧
    0<depthIntegral (evenPoly n).eval (oddPoly n j).eval ((4:ℝ)^n) := by
  apply eventually_all.mpr; intro j
  have hj : j.val≤3 := by omega
  have lim (w : ℝ) (hw : 1<w) :
      let R := w^((258:ℝ)⁻¹)
      Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*w^n*depthIntegral (evenPoly n).eval (oddPoly n j).eval (w^n))
        atTop (𝓝 (R^(1+2*j.val)*oddShape 0 j R/evenShape 0 w)) := by
    dsimp only
    have wp : 0<w := by linarith
    have eq : (w^((258:ℝ)⁻¹))^258=w := Real.rpow_inv_natCast_pow wp.le (by decide)
    have h := exterior_depth_limit hj (Real.rpow_pos_of_pos wp ((258:ℝ)⁻¹)) (eq.trans_gt hw)
    have power (n : ℕ) : (w^((258:ℝ)⁻¹))^(258*n)=w^n := by rw [pow_mul]; exact congrArg (·^n) eq
    simpa only [power,eq] using h
  have rp (w : ℝ) (hp : 0<w) := Real.rpow_pos_of_pos hp ((258:ℝ)⁻¹)
  have eq (w : ℝ) (hp : 0<w) := Real.rpow_inv_natCast_pow (n := 258) hp.le (by decide)
  have a := (odd_exterior (rp (3/2) (by norm_num)) j hj).1 (eq (3/2) (by norm_num))
  have b := (odd_exterior (rp 4 (by norm_num)) j hj).2 (eq 4 (by norm_num))
  have low := (lim (3/2) (by norm_num)).eventually_lt_const (div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (pow_pos (rp _ (by norm_num)) _) a) (by norm_num [evenShape]))
  have high := (lim 4 (by norm_num)).eventually_const_lt (div_pos
    (mul_pos (pow_pos (rp _ (by norm_num)) _) b) (by norm_num [evenShape]))
  filter_upwards [low,high,eventually_gt_atTop (0:ℕ)] with n lo hi hn
  have pos : (0:ℝ)<((258*n:ℕ):ℝ) := by exact_mod_cast (show 0<258*n by omega)
  exact ⟨neg_of_mul_neg_right lo (by positivity),pos_of_mul_pos_right hi (by positivity)⟩

end SparseLienard.R48Valley
