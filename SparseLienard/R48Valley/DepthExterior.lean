module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthTests

@[expose] public section

/-! Outside the shrinking floor interval a single power tail works from
the fixed low cut all the way to infinity. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set MeasureTheory Polynomial Classical
open scoped Topology
set_option maxRecDepth 8000

def coreWidth (n : ℕ) : ℝ := (4096*((n:ℝ)+1))⁻¹

def radialDensity (n j : ℕ) (H r : ℝ) :=
  r*(oddPoly n j).eval r/(H+(evenPoly n).eval r)^2

theorem density_eq {n : ℕ} (hn : 0<n) (j : ℕ) (H r : ℝ) :
    radialDensity n j H r=r^(258*n+2*j)*oddShape (q n) j r/(H+r^(258*n)*evenShape (η n) (r^258))^2 := by
  rw [radialDensity,evenPoly_eval,oddPoly_eval,show e n+2=258*n by dsimp [e]; omega,
    show 258*n+2*j=(e n+(1+2*j))+1 by dsimp [e]; omega,pow_succ']; ring

theorem far_density_bound {n j : ℕ} (hn : 4≤n) (hj : j≤3) {T δ H r : ℝ}
    (tp : 0<T) (t1 : T≤1) (dp : 0<δ) (hp : 0<H) (tr : T≤r) (far : δ≤|r-1|) :
    |radialDensity n j H r| ≤ (10/(δ^4*T^(258*n)))/r^2 := by
  have rp := tp.trans_le tr
  have sep : δ≤|1-r^258| := by
    rcases le_total r 1 with small|large
    · rw [abs_of_nonpos (sub_nonpos.mpr small)] at far
      have le : r^258≤r := by simpa only [pow_one] using pow_le_pow_of_le_one rp.le small (show 1≤258 by decide)
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr large)] at far
      have le : r≤r^258 := by simpa only [pow_one] using pow_le_pow_right₀ large (show 1≤258 by decide)
      rw [abs_of_nonpos (by linarith)]; linarith
  have sq := pow_le_pow_left₀ dp.le sep 2
  rw [sq_abs] at sq
  have ηp : 0≤η n := pow_nonneg (by norm_num : (0:ℝ)≤2/3) _
  have lower : δ^2≤evenShape (η n) (r^258) := by
    unfold evenShape
    nlinarith only [sq,mul_nonneg (sq_nonneg (1-r^258)) (pow_nonneg rp.le 258),
      mul_nonneg ηp (sq_nonneg (r^258))]
  have den : r^(258*n)*δ^2≤H+r^(258*n)*evenShape (η n) (r^258) := by
    linarith only [mul_le_mul_of_nonneg_left lower (pow_nonneg rp.le (258*n)),hp]
  have odd := oddShape_upper (v := q n) (pow_nonneg (by norm_num : (0:ℝ)≤3/4) _)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤3/4) (by norm_num)) j rp.le
  have leading (k : ℕ) (hk : k≤258*n) : T^(258*n)*r^k≤r^(258*n) := calc
    _ ≤ T^(258*n-k)*r^k := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one tp.le t1 (Nat.sub_le _ _)) (pow_nonneg rp.le k)
    _ ≤ r^(258*n-k)*r^k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ tp.le tr _) (pow_nonneg rp.le k)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]
  have k1 := leading (2*j+2) (by omega)
  have k2 := leading (2*j+2+774) (by omega)
  simp only [pow_add] at k1 k2
  rw [density_eq (by omega),abs_div,abs_mul,abs_of_nonneg (pow_nonneg rp.le _)]
  simp only [abs_of_nonneg (sq_nonneg (H+r^(258*n)*evenShape (η n) (r^258)))]
  apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left odd (pow_nonneg rp.le _))
    (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) den 2)).trans
  rw [div_le_div_iff₀ (sq_pos_of_pos (by positivity)) (sq_pos_of_pos rp)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [pow_add]
  have big := add_le_add k1 k2
  nlinarith only [mul_le_mul_of_nonneg_left big (show 0≤5*r^(258*n)*δ^4 by positivity)]

private theorem far_integral_bound {n j : ℕ} (hn : 4≤n) (hj : j≤3) {T δ H : ℝ}
    (tp : 0<T) (t1 : T≤1) (dp : 0<δ) (hp : 0<H) :
    |∫ r in {r : ℝ | T<r ∧ δ≤|r-1|}, radialDensity n j H r| ≤
      (10/(δ^4*T^(258*n)))/T := by
  let s := {r : ℝ | T<r ∧ δ≤|r-1|}
  let C := 10/(δ^4*T^(258*n))
  have cp : 0≤C := by unfold C; positivity
  have sub : s⊆Ioi T := fun r hr => hr.1
  have ms : MeasurableSet s := measurableSet_Ioi.inter (measurableSet_le measurable_const (measurable_id.sub measurable_const).abs)
  have fm : Measurable (radialDensity n j H) := by unfold radialDensity; fun_prop
  have int : IntegrableOn (fun r : ℝ => C*r^(-2:ℝ)) (Ioi T) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) tp).const_mul C
  have upper r (hr : r∈s) : |radialDensity n j H r|≤C*r^(-2:ℝ) := by
    have rp := tp.trans hr.1
    simpa only [C,Real.rpow_neg rp.le,Real.rpow_two,div_eq_mul_inv] using far_density_bound hn hj tp t1 dp hp hr.1.le hr.2
  have aeupper := (ae_restrict_mem (μ := volume) ms).mono upper
  have absInt := (int.mono_set sub).mono' fm.abs.aestronglyMeasurable (by simpa using aeupper)
  calc
    _ ≤ ∫ r in s, |radialDensity n j H r| := by simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict s) (radialDensity n j H))
    _ ≤ ∫ r in s, C*r^(-2:ℝ) := integral_mono_ae absInt (int.mono_set sub) aeupper
    _ ≤ ∫ r in Ioi T, C*r^(-2:ℝ) := setIntegral_mono_set int
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun r hr =>
        mul_nonneg cp (Real.rpow_nonneg (tp.trans (show T<r from hr)).le _)) (ae_of_all _ sub)
    _ = _ := by rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) tp]; norm_num [C,div_eq_mul_inv,Real.rpow_neg_one]

/-- The absolute error from both sides of the omitted floor interval
tends to zero after the same normalization as the local mass. -/
theorem off_floor_depth_limit {j : ℕ} (hj : j≤3) {w T : ℝ} (wp : 0<w) (tp : 0<T) (t1 : T≤1)
    (lt : w<T^258) :
    Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*w^n*
      ∫ r in {r : ℝ | T<r ∧ coreWidth n≤|r-1|}, radialDensity n j (w^n) r) atTop (𝓝 0) := by
  let z := w/T^258
  have zp : 0≤z := (div_pos wp (pow_pos tp _)).le
  have z1 : z<1 := (div_lt_one (pow_pos tp _)).mpr lt
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 5 zp z1).const_mul (258*10*4096^4*16/T)
  apply squeeze_zero_norm' _ (by simpa using lim)
  filter_upwards [eventually_ge_atTop 4] with n hn
  have np : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have wn : 0<coreWidth n := by unfold coreWidth; positivity
  have bnd := far_integral_bound hn hj tp t1 wn (pow_pos wp n)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤((258*n:ℕ):ℝ)*w^n by positivity)]
  apply (mul_le_mul_of_nonneg_left bnd (by positivity)).trans
  have mult : ((n:ℝ)+1)^4≤16*(n:ℝ)^4 := by
    calc _ ≤ (2*(n:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
         _ = _ := by ring
  dsimp only [coreWidth,z]
  rw [div_pow,pow_mul]
  push_cast
  field_simp
  linarith only [mult]

end SparseLienard.R48Valley
