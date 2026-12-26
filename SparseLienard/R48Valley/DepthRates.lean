module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthExterior

@[expose] public section

/-! Exponential scales in the three interior depth tests. The parity
in the exponent of the perturbation enters both sides of the estimate. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set
open scoped Topology

def heightFloor (w : ℝ) (n : ℕ) := w^n+η n
def resonance (w : ℝ) :=
  Real.sqrt (3/4)*w/(max w (2/3)*Real.sqrt (max w (2/3)))

theorem sqrt_nat_power {w : ℝ} (wp : 0≤w) (n : ℕ) : Real.sqrt (w^n)=(Real.sqrt w)^n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg w) n),← pow_mul,pow_mul' (Real.sqrt w),Real.sq_sqrt wp]

private theorem floor_bounds {w : ℝ} (wp : 0<w) (n : ℕ) :
    let m := max w (2/3)
    m^n≤heightFloor w n ∧ heightFloor w n≤2*m^n := by
  have h1 := pow_le_pow_left₀ wp.le (le_max_left w (2/3)) n
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/3) (le_max_right w (2/3)) n
  dsimp only [heightFloor,η]
  refine ⟨?_,by linarith only [h1,h2]⟩
  rcases le_total w (2/3) with h|h
  · rw [max_eq_right h]; linarith [pow_nonneg wp.le n]
  · rw [max_eq_left h]; linarith [pow_nonneg (by norm_num : (0:ℝ)≤2/3) n]

theorem q_sqrt_bounds (n : ℕ) :
    let b := Real.sqrt (3/4)
    b^n≤q n ∧ q n≤b⁻¹*b^n := by
  let b := Real.sqrt (3/4)
  have bp : 0<b := Real.sqrt_pos.mpr (by norm_num)
  have b1 : b≤1 := by dsimp [b]; exact Real.sqrt_le_one.mpr (by norm_num)
  have eq : q n=b^(2*(n/2)) := by rw [pow_mul]; dsimp only [b,q]; rw [Real.sq_sqrt (by norm_num)]
  rw [eq]; constructor
  · exact pow_le_pow_of_le_one bp.le b1 (by omega)
  · change b^(2*(n/2))≤b⁻¹*b^n
    rw [← div_eq_inv_mul,le_div_iff₀ bp,← pow_succ]
    exact pow_le_pow_of_le_one bp.le b1 (by omega)

theorem resonance_bounds {w : ℝ} (wp : 0<w) (n : ℕ) :
    (resonance w)^n/4≤w^n*q n/(heightFloor w n*Real.sqrt (heightFloor w n)) ∧
    w^n*q n/(heightFloor w n*Real.sqrt (heightFloor w n))≤
      (Real.sqrt (3/4))⁻¹*(resonance w)^n := by
  let m := max w (2/3)
  let a := heightFloor w n
  let b := Real.sqrt (3/4)
  have mp : 0 < m := wp.trans_le (le_max_left _ _)
  obtain ⟨lo,hi⟩ := floor_bounds wp n
  have ap : 0<a := (pow_pos mp n).trans_le lo
  have sp := Real.sqrt_pos.mpr ap
  have bp : 0<b := Real.sqrt_pos.mpr (by norm_num)
  have ml : (Real.sqrt m)^n≤Real.sqrt a := (sqrt_nat_power mp.le n).symm.trans_le (Real.sqrt_le_sqrt lo)
  have mh : Real.sqrt a≤2*(Real.sqrt m)^n := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← sqrt_nat_power mp.le,mul_pow,Real.sq_sqrt (pow_nonneg mp.le n)]
    linarith only [hi,pow_nonneg mp.le n]
  have floor := mul_le_mul lo ml (pow_nonneg (Real.sqrt_nonneg m) n) ap.le
  have ceiling := mul_le_mul hi mh sp.le (by positivity : 0≤2*m^n)
  have same : (resonance w)^n=b^n*w^n/(m^n*(Real.sqrt m)^n) := by dsimp only [resonance,m,b]; rw [div_pow,mul_pow,mul_pow]
  obtain ⟨ql,qh⟩ := q_sqrt_bounds n
  have qp : 0<q n := (pow_pos bp n).trans_le ql
  change _≤w^n*q n/(a*Real.sqrt a) ∧ w^n*q n/(a*Real.sqrt a)≤_
  rw [same]
  constructor
  · rw [div_div,div_le_div_iff₀ (by positivity) (mul_pos ap sp)]
    nlinarith only [mul_le_mul_of_nonneg_left ceiling (mul_nonneg (pow_nonneg bp.le n) (pow_nonneg wp.le n)),
      mul_le_mul_of_nonneg_right ql (show 0≤4*w^n*m^n*(Real.sqrt m)^n by positivity)]
  · rw [mul_div_assoc',div_le_div_iff₀ (mul_pos ap sp) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left floor (show 0≤b⁻¹*b^n*w^n by positivity),
      mul_le_mul_of_nonneg_right qh (show 0≤w^n*m^n*(Real.sqrt m)^n by positivity)]

theorem floor_fits_core {w : ℝ} (wp : 0<w) (w1 : w<1) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (heightFloor w n)≤coreWidth n := by
  let m := max w (2/3)
  have mp : 0 < m := wp.trans_le (le_max_left _ _)
  have m1 : m<1 := max_lt w1 (by norm_num)
  let t := Real.sqrt m
  have tp : 0<t := Real.sqrt_pos.mpr mp
  have t1 : t<1 := (Real.sqrt_lt mp.le zero_le_one).mpr (by simpa using m1)
  have lim := ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos tp] : |t|<1)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one tp.le t1)).const_mul 8192
  filter_upwards [lim.eventually_lt_const (by norm_num : (8192:ℝ)*(0+0)<1)] with n small
  have hi := (floor_bounds wp n).2
  have est : Real.sqrt (heightFloor w n)≤2*t^n := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    dsimp only [t]; rw [← sqrt_nat_power mp.le,mul_pow,Real.sq_sqrt (pow_nonneg mp.le n)]
    linarith only [hi,pow_nonneg mp.le n]
  apply est.trans
  rw [coreWidth,← one_div,le_div_iff₀ (by positivity)]
  linarith only [small]

/-- Normalized integrated quadratic error vanishes in every interior test. -/
theorem quadratic_error_vanishes {w : ℝ} (wp : 0<w) (w1 : w<1) :
    Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)*w^n*((n:ℝ)+1)/Real.sqrt (heightFloor w n)) atTop (𝓝 0) := by
  let t := Real.sqrt w
  have tp : 0<t := Real.sqrt_pos.mpr wp
  have t1 : t<1 := (Real.sqrt_lt wp.le zero_le_one).mpr (by simpa using w1)
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 2 tp.le t1).const_mul 516
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ (by simpa using lim)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn
  have low : t^n≤Real.sqrt (heightFloor w n) := by
    rw [← sqrt_nat_power wp.le]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (pow_nonneg (by norm_num : (0:ℝ)≤2/3) n))
  have wpow : w^n=t^n*t^n := by
    rw [← sq,← pow_mul, mul_comm n 2,pow_mul,Real.sq_sqrt wp.le]
  apply (div_le_div_of_nonneg_left (by positivity) (pow_pos tp n) low).trans
  rw [wpow]; push_cast; field_simp
  nlinarith only [one,mul_le_mul_of_nonneg_right one (Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem resonance_three :
    resonance (1/2)<1 ∧ 1<resonance (2/3) ∧ resonance (7/8)<1 := by
  have sq (w m : ℝ) (eq : max w (2/3)=m) (mp : 0 ≤ m) :
      (resonance w)^2=(3/4)*w^2/m^3 := by
    rw [resonance,eq,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt mp]; ring
  have a := sq (1/2) (2/3) (by norm_num) (by norm_num)
  have b := sq (2/3) (2/3) (by norm_num) (by norm_num)
  have c := sq (7/8) (7/8) (by norm_num) (by norm_num)
  have bp : 0≤resonance (2/3) := by unfold resonance; positivity
  refine ⟨?_,?_,?_⟩
  · by_contra! h; nlinarith only [one_le_pow₀ (n := 2) h,a]
  · by_contra! h; nlinarith only [pow_le_one₀ bp h (n := 2),b]
  · by_contra! h; nlinarith only [one_le_pow₀ (n := 2) h,c]

end SparseLienard.R48Valley
