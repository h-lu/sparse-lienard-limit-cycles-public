module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OneValleyGeometry
public import SparseLienard.R48Valley.Profiles

@[expose] public section

/-! The crest and the floor of the frozen isolated block. The negative
critical test is within `(n+2)η` of one, which is also needed for the
odd ordinate at the true floor. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology

def level (n : ℕ) (z : ℝ) := z^n*evenShape (η n) z
def width (n : ℕ) := ((n:ℝ)+2)*η n
def critical (n : ℕ) := criticalCubic n (((n:ℝ)+2)*(3-η n)) (2*((n:ℝ)+3))

theorem η_pos (n : ℕ) : 0<η n := pow_pos (by norm_num : (0:ℝ)<2/3) _
theorem q_pos (n : ℕ) : 0<q n := pow_pos (by norm_num : (0:ℝ)<3/4) _
theorem width_pos (n : ℕ) : 0<width n := mul_pos (by positivity) (η_pos n)

theorem width_limit : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num : |(2/3:ℝ)|<1)).add (η_limit.const_mul 2)
  convert! h using 1 <;> first | (ext n; dsimp [width,η]; ring) | norm_num

theorem degree_width_limit : Tendsto (fun n : ℕ => ((n:ℝ)+4)*width n) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤2/3) (by norm_num)).add
    ((tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num : |(2/3:ℝ)|<1)).const_mul 6)).add (η_limit.const_mul 8)
  convert! h using 1 <;> first | (ext n; dsimp [width,η]; ring) | norm_num

theorem width_div_q_limit : Tendsto (fun n => width n/q n) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => ((n:ℝ)+2)*(8/9:ℝ)^n) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_abs_lt_one (by norm_num : |(8/9:ℝ)|<1)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤8/9) (by norm_num)).const_mul 2)
    simpa only [add_mul,mul_zero,add_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · exact fun n => (div_pos (width_pos n) (q_pos n)).le
  · intro n
    have den : (3/4:ℝ)^n≤q n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_self _ _)
    apply (div_le_div_of_nonneg_left (width_pos n).le (by positivity : 0<(3/4:ℝ)^n) den).trans_eq
    rw [width,η,mul_div_assoc,← div_pow]; norm_num

theorem level_continuous (n : ℕ) : Continuous (level n) := by unfold level evenShape; fun_prop

theorem level_at_radius {n : ℕ} (hn : 0<n) (r : ℝ) : (evenPoly n).eval r=level n (r^258) := by
  rw [evenPoly_eval,level,← pow_mul,show e n+2=258*n by dsimp [e]; omega]

theorem level_hasDerivAt {n : ℕ} (hn : 0<n) (z : ℝ) :
    HasDerivAt (level n) (z^(n-1)*critical n z) z := by
  have eq : level n=fun z => z^n+(η n-3)*z^(n+2)+2*z^(n+3) := by
    funext x; simp only [level,evenShape,pow_add]; ring
  rw [eq]
  convert! (((hasDerivAt_pow n z).add ((hasDerivAt_pow (n+2) z).const_mul (η n-3))).add
    ((hasDerivAt_pow (n+3) z).const_mul 2)) using 1
  simp only [critical,criticalCubic,show n+2-1=(n-1)+2 by omega,show n+3-1=(n-1)+3 by omega,pow_add]
  push_cast; ring

/-- The cubic factor crosses zero twice. Its derivatives at the
two roots have opposite strict signs. -/
theorem critical_pair :
    ∀ᶠ n : ℕ in atTop, ∃ p c : ℝ, (3/4:ℝ)<p ∧ p<c ∧ 1-width n<c ∧ c<1 ∧
      critical n p=0 ∧ critical n c=0 ∧
      -2*(((n:ℝ)+2)*(3-η n))*p+3*(2*((n:ℝ)+3))*p^2<0 ∧
      0< -2*(((n:ℝ)+2)*(3-η n))*c+3*(2*((n:ℝ)+3))*c^2 ∧
      OneValley (level n) p c := by
  filter_upwards [eventually_ge_atTop (30:ℕ),width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    degree_width_limit.eventually_lt_const (by norm_num : (0:ℝ)<1/3)] with n hn narrow tiny
  have nr : (30:ℝ)≤n := by exact_mod_cast hn
  have wt := width_pos n
  have ηp := η_pos n
  let v := 1-width n
  have lo : (3/4:ℝ)<v := by dsimp [v]; linarith
  have hi : v<1 := by dsimp [v]; linarith
  have gu : 0<critical n (3/4) := by
    unfold critical criticalCubic
    nlinarith only [nr,ηp,mul_nonneg (Nat.cast_nonneg n) ηp.le]
  have gv : critical n v<0 := by
    have id : critical n v=width n*v^2-6*width n+3*((n:ℝ)+4)*(width n)^2-
        2*((n:ℝ)+3)*(width n)^3 := by unfold critical criticalCubic v width; ring
    have av : v^2≤1 := pow_le_one₀ (by linarith) hi.le
    have cube : 0≤2*((n:ℝ)+3)*(width n)^3 := by positivity
    rw [id]; nlinarith only [mul_le_mul_of_nonneg_left av wt.le,mul_lt_mul_of_pos_right tiny wt,wt,cube]
  have gw : 0<critical n 1 := by
    rw [show critical n 1=width n by unfold critical criticalCubic width; ring]
    exact wt
  obtain ⟨p,pv,c,vc,erp,erc,dgp,dgc,fact⟩ := criticalCubic_positive_pair
    (c := 2*((n:ℝ)+3)) (by positivity) (by norm_num : 0≤(3/4:ℝ)) lo hi gu gv gw
  have pp := (by norm_num : (0:ℝ)<3/4).trans pv.1
  have pc := pv.2.trans vc.1
  have cp := pp.trans pc
  have sumpos := add_pos pp cp
  have positive (x : ℝ) (xp : 0≤x) : 0<2*((n:ℝ)+3)*((p+c)*x+p*c) := by positivity
  have sign (x : ℝ) (xp : 0<x) : (0<deriv (level n) x ↔ 0<(x-p)*(x-c)) ∧
      (deriv (level n) x<0 ↔ (x-p)*(x-c)<0) := by
    have equiv := fact x
    change (p+c)*critical n x=_ at equiv
    rw [mul_assoc ((x-p)*(x-c))] at equiv
    rw [(level_hasDerivAt (by omega : 0<n) x).deriv]
    constructor
    · rw [mul_pos_iff_of_pos_left (pow_pos xp _),← mul_pos_iff_of_pos_left sumpos,equiv,
        mul_pos_iff_of_pos_right (positive x xp.le)]
    · have left (a y : ℝ) (ap : 0<a) : a*y<0 ↔ y<0 := by
        simpa only [mul_zero] using (mul_lt_mul_iff_right₀ (b := y) (c := 0) ap)
      rw [left _ _ (pow_pos xp _),← left (p+c) _ sumpos,equiv,mul_comm ((x-p)*(x-c)),left _ _ (positive x xp.le)]
  refine ⟨p,c,pv.1,pc,vc.1,vc.2,erp,erc,dgp,dgc,oneValley_of_derivative_signs pp pc (level_continuous n) ?_ ?_ ?_⟩
  · intro x hx
    exact (sign x hx.1).1.mpr (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (hx.2.trans pc)))
  · intro x hx
    exact (sign x (pp.trans hx.1)).2.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2))
  · intro x hx
    exact (sign x (cp.trans hx)).1.mpr (mul_pos (sub_pos.mpr (pc.trans hx)) (sub_pos.mpr hx))

end SparseLienard.R48Valley
