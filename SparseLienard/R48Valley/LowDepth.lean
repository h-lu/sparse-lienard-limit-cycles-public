module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.CenterMass
public import SparseLienard.R48Valley.DepthRates

@[expose] public section

/-! The three interior depths. After removing the negative resonant
mass the complete normalized integral has the regular limit. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter MeasureTheory Polynomial
open scoped Topology
set_option maxRecDepth 8000
attribute [local irreducible] oddPoly evenPoly

def normalizedJ (n j : ℕ) (w : ℝ) :=
  ((258*n:ℕ):ℝ)*w^n*depthIntegral (evenPoly n).eval (oddPoly n j).eval (w^n)

def floorCorrection (n j : ℕ) (w : ℝ) :=
  ((258*n:ℕ):ℝ)*w^n*q n*bumpMass n j (w^n)

def regularValue (j : ℕ) (w : ℝ) :=
  let R := w^((258:ℝ)⁻¹)
  R^(1+2*j)*oddShape 0 j R/evenShape 0 w

theorem low_depth_expansion {j : ℕ} (hj : j≤3) {w : ℝ} (wp : 0<w) (wl : w<15/16) :
    Tendsto (fun n => normalizedJ n j w+floorCorrection n j w) atTop (𝓝 (regularValue j w)) := by
  let R := w^((258:ℝ)⁻¹)
  let T := (15/16:ℝ)^((258:ℝ)⁻¹)
  have rp : 0<R := Real.rpow_pos_of_pos wp _
  have tp : 0<T := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<15/16) _
  have rw' : R^258=w := Real.rpow_inv_natCast_pow wp.le (by decide)
  have tz : T^258=15/16 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have rt : R<T := by by_contra! h; linarith only [pow_le_pow_left₀ tp.le h 258,rw',tz,wl]
  have t1 : T<1 := by by_contra! h; linarith only [one_le_pow₀ (n := 258) h,tz]
  have poweq (n : ℕ) : R^(258*n)=w^n := by rw [pow_mul,rw']
  have reg := interior_regular_depth_limit hj rp rt (show T^258<1 by rw [tz]; norm_num)
  simp only [poweq,rw'] at reg
  have far := off_floor_depth_limit hj wp tp t1.le (by rw [tz]; exact wl)
  have w1 : w<1 := by linarith
  have width0 : Tendsto coreWidth atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<4096)).mpr
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨C,one,est⟩ := center_mass_bounds hj
  have fit := floor_fits_core wp w1
  have odd : Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*w^n*oddMass n j (w^n)) atTop (𝓝 0) := by
    have lim := (quadratic_error_vanishes wp w1).const_mul (C*Real.pi)
    apply squeeze_zero_norm' _ (by simpa using lim)
    filter_upwards [fit,eventually_gt_atTop (0:ℕ)] with n inside hn
    have b := (est n hn _ (pow_pos wp _) inside).1
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤((258*n:ℕ):ℝ)*w^n by positivity)]
    apply (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq
    dsimp only [heightFloor]; push_cast; ring
  have total := (reg.add far).add odd
  rw [add_zero,add_zero] at total
  apply total.congr'
  filter_upwards [eventually_ge_atTop 4,width0.eventually_lt_const (sub_pos.mpr t1)] with n hn cut
  have splitEq := depth_split hn hj (pow_pos wp n) tp (coreWidth_pos n) (show T≤1-coreWidth n by linarith only [cut])
  rw [center_integral (show 0<n by omega) j (pow_pos wp n)] at splitEq
  dsimp only [normalizedJ,floorCorrection]
  rw [splitEq]; ring

private theorem regular_positive {w : ℝ} (wp : 0<w) (wl : w≤7/8) (j : ℕ) : 0<regularValue j w := by
  let R := w^((258:ℝ)⁻¹)
  have rp : 0<R := Real.rpow_pos_of_pos wp _
  have eq : R^258=w := Real.rpow_inv_natCast_pow wp.le (by decide)
  have odd : 0<oddShape 0 j R := by unfold oddShape; rw [eq]; linarith [pow_nonneg rp.le (774-2*j)]
  have ep : 0<evenShape 0 w := by unfold evenShape; simp only [zero_mul,add_zero]; exact mul_pos (sq_pos_of_pos (by linarith)) (by positivity)
  exact div_pos (mul_pos (pow_pos rp _) odd) ep

private theorem correction_bounds {j : ℕ} (hj : j≤3) {w : ℝ} (wp : 0<w) (w1 : w<1) :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      (1/C)*(resonance w)^n≤floorCorrection n j w ∧
      floorCorrection n j w≤C*((n:ℝ)*(resonance w)^n) := by
  obtain ⟨B,b1,est⟩ := center_mass_bounds hj
  let b := Real.sqrt (3/4)
  have bp : 0<b := Real.sqrt_pos.mpr (by norm_num)
  have Bp := zero_lt_one.trans_le b1
  let C := max (8*B) (258*b⁻¹*(B*Real.pi))
  have c1 : 8*B≤C := le_max_left _ _
  have c2 : 258*b⁻¹*(B*Real.pi)≤C := le_max_right _ _
  have cp : 0<C := (by positivity : 0<8*B).trans_le c1
  refine ⟨C,cp,?_⟩
  filter_upwards [floor_fits_core wp w1,eventually_ge_atTop (1:ℕ)] with n fit hn
  let a := heightFloor w n
  let t := w^n*q n/(a*Real.sqrt a)
  let M := a*Real.sqrt a*bumpMass n j (w^n)
  let z := (resonance w)^n
  have ap : 0<a := add_pos (pow_pos wp _) (pow_pos (by norm_num : (0:ℝ)<2/3) _)
  have sp := Real.sqrt_pos.mpr ap
  have rr : 0<resonance w := by unfold resonance; positivity
  have zp : 0<z := pow_pos rr _
  have tq := resonance_bounds wp n
  have lo : z/4≤t := tq.1
  have hi : t≤b⁻¹*z := tq.2
  have tt : 0<t := (by positivity : 0<z/4).trans_le lo
  have mm := (est n hn _ (pow_pos wp _) fit).2
  have ml : 1/(2*B)≤M := mm.1
  have mh : M≤B*Real.pi := mm.2
  have mpos : 0≤M := (by positivity : 0≤1/(2*B)).trans ml
  have one : (1:ℝ)≤258*(n:ℝ) := by exact_mod_cast (show 1≤258*n by omega)
  have eq : floorCorrection n j w=258*(n:ℝ)*(t*M) := by
    dsimp only [floorCorrection,t,M]; push_cast; field_simp
  rw [eq]
  constructor
  · calc
      _ ≤ (1/(8*B))*z := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) c1) zp.le
      _ = z/4*(1/(2*B)) := by ring
      _ ≤ t*M := mul_le_mul lo ml (by positivity) tt.le
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg tt.le mpos) one
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul hi mh mpos (by positivity)) (by positivity : 0≤258*(n:ℝ))).trans
    linarith only [mul_le_mul_of_nonneg_right c2 (show 0≤(n:ℝ)*z by positivity)]

theorem subresonant_positive {j : ℕ} (hj : j≤3) {w : ℝ} (wp : 0<w) (wl : w≤7/8) (small : resonance w<1) :
    ∀ᶠ n : ℕ in atTop, 0<depthIntegral (evenPoly n).eval (oddPoly n j).eval (w^n) := by
  have full := low_depth_expansion hj wp (by linarith)
  obtain ⟨C,cp,est⟩ := correction_bounds hj wp (by linarith)
  have zp : 0<resonance w := by unfold resonance; positivity
  have lim := (tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos zp] : |resonance w|<1)).const_mul C
  have zero : Tendsto (fun n => floorCorrection n j w) atTop (𝓝 0) := by
    apply squeeze_zero' _ (est.mono fun _ e => e.2) (by simpa using lim)
    filter_upwards [est] with n h; exact (by positivity : 0≤1/C*(resonance w)^n).trans h.1
  have good := (full.sub zero).eventually_const_lt (sub_pos.mpr (regular_positive wp wl j))
  filter_upwards [good,eventually_gt_atTop (0:ℕ)] with n pos hn
  simp only [add_sub_cancel_right] at pos
  exact pos_of_mul_pos_right pos (by positivity)

theorem resonant_negative {j : ℕ} (hj : j≤3) {w : ℝ} (wp : 0<w) (wl : w<15/16) (large : 1<resonance w) :
    ∀ᶠ n : ℕ in atTop, depthIntegral (evenPoly n).eval (oddPoly n j).eval (w^n)<0 := by
  have full := low_depth_expansion hj wp wl
  obtain ⟨C,cp,est⟩ := correction_bounds hj wp (by linarith)
  have grow := (tendsto_const_mul_atTop_of_pos (by positivity : 0<1/C)).mpr (tendsto_pow_atTop_atTop_of_one_lt large)
  have bound := full.eventually_lt_const (lt_add_one _)
  filter_upwards [est,bound,grow.eventually_gt_atTop (regularValue j w+1),eventually_gt_atTop (0:ℕ)] with n lo hi big hn
  have neg : normalizedJ n j w<0 := by linarith only [hi,big,lo.1]
  exact neg_of_mul_neg_right neg (by positivity)

/-- All five printed increasing depths have their full signed integral
strictly on the specified side of zero. One degree threshold works for
all four choices of the shifted odd exponents. -/
theorem four_depth_changes : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4,
    let J := depthIntegral (evenPoly n).eval (oddPoly n j).eval
    0<J ((1/2:ℝ)^n) ∧ J ((2/3:ℝ)^n)<0 ∧ 0<J ((7/8:ℝ)^n) ∧
    J ((3/2:ℝ)^n)<0 ∧ 0<J ((4:ℝ)^n) := by
  apply eventually_all.mpr; intro j
  have hj : j.val≤3 := by omega
  filter_upwards [subresonant_positive hj (by norm_num : (0:ℝ)<1/2) (by norm_num) resonance_three.1,
    resonant_negative hj (by norm_num : (0:ℝ)<2/3) (by norm_num) resonance_three.2.1,
    subresonant_positive hj (by norm_num : (0:ℝ)<7/8) (by norm_num) resonance_three.2.2,
    exterior_depth_signs] with n a b c high
  exact ⟨a,b,c,high j⟩

end SparseLienard.R48Valley
