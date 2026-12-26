module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedMiddleHeight
public import SparseLienard.R48Valley.TrinomialProfiles
public import SparseLienard.RadialArcBounds
public import SparseLienard.ScaledRadialAction

public section

/-! The two radial actions at a common compact launch of a balanced seed profile. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology

theorem seed_profile_radial_jet {m : ℕ} (hm : 2 ≤ m) (b a σ r : ℝ) :
    let P := seedProfile m b a σ
    r*P.derivative.divX.eval r=P.derivative.eval r := by
  dsimp only
  rw [divX_eval_sub_axis]
  simp [seedProfile,derivative_X_pow,show 2*m-1≠0 by omega,show 2*m-1-1≠0 by omega,show m-1≠0 by omega]

theorem seed_right_rise {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (bp : 0<b) {r : ℝ} (hr : 1<r) :
    0<(seedProfile m b (seedA m b) 1).derivative.eval r := by
  have rp := zero_lt_one.trans hr
  let a := seedA m b
  let P := seedProfile m b a 1
  have jet := (seed_jet hm b a 1 rp).2.1
  have mp : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have al : m*a=2*m+(2*m-1)*b := by dsimp [a,seedA]; field_simp
  have eq : r^m/r=r^(m-1) := by apply (div_eq_iff rp.ne').mpr; rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have formula : r*P.derivative.eval r=r^m*(2*m*(r^m-1)+(2*m-1)*b*(r^(m-1)-1)) := by
    change r*P.derivative.eval r=_ at jet
    rw [jet,show r^(m-1)=r^m/r from eq.symm]
    linear_combination (norm := ring) -r^m*al
  have h₁ := one_lt_pow₀ hr (show m≠0 by omega)
  have h₂ := one_lt_pow₀ hr (show m-1≠0 by omega)
  have two : 2≤(m:ℝ) := by exact_mod_cast hm
  have coef : 0<2*(m:ℝ)-1 := by linarith
  exact pos_of_mul_pos_right (formula ▸ mul_pos (pow_pos rp _) (add_pos (mul_pos (by positivity) (sub_pos.mpr h₁)) (mul_pos (mul_pos coef bp) (sub_pos.mpr h₂)))) rp.le

/-- The positive-side cost is bounded above using its exact radial derivative. -/
theorem seed_right_action_upper {m : ℕ} (hm : 2 ≤ m) {b a u : ℝ} (bp : 0<b) (ap : 0<a) (one : 1≤u)
    (rise : ∀ x∈Icc 1 u, 0≤(seedProfile m b a 1).derivative.eval x) :
    let P := seedProfile m b a 1
    slopeIntegral P.derivative.divX P.derivative.divX 1 u≤
      m*(P.eval u^2-P.eval 1^2+a*u^m*(P.eval u-P.eval 1)) := by
  let P := seedProfile m b a 1
  let g := P.derivative.divX
  apply radial_action_upper P g (seed_profile_radial_jet hm b a 1) one rise
  intro x hx
  have xp := zero_lt_one.trans_le hx.1
  obtain ⟨v,d,_⟩ := seed_jet hm b a 1 xp
  have gr := seed_profile_radial_jet hm b a 1 x
  change x*g.eval x=P.derivative.eval x at gr
  have gn := nonneg_of_mul_nonneg_right (gr ▸ rise x hx) xp
  have step : g.eval x≤x*P.derivative.eval x := by
    rw [← gr]; calc
      _ ≤ x*g.eval x := le_mul_of_one_le_left gn hx.1
      _ ≤ x*(x*g.eval x) := le_mul_of_one_le_left (mul_nonneg xp.le gn) hx.1
  have left : x*P.derivative.eval x ≤ m*(2*P.eval x+a*x^m) := by
    change x*P.derivative.eval x=_ at d
    change P.eval x=_ at v
    apply sub_nonneg.mp
    rw [show (m:ℝ)*(2*P.eval x+a*x^m)-x*P.derivative.eval x=b*(x^m)^2/x by rw [v,d]; ring]
    positivity
  exact step.trans (left.trans (mul_le_mul_of_nonneg_left (by
    exact add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp.le hx.2 _) ap.le) _) (Nat.cast_nonneg m)))

/-- At this launch the left cost strictly dominates. Both crossings are
beyond radii at which the common minimum is attained. -/
theorem seed_middle_action : ∀ᶠ m : ℕ in atTop,
    let v := seedRadius m
    let b := seedB m v
    let a := seedA m b
    let P := seedProfile m b a 1
    let Q := seedProfile m b a (-1)
    let h := seedMiddleHeight m
    let w := seedOuterRadius m
    0<h ∧ v<w ∧ (∀ x∈Icc 0 v, Q.eval x<h) ∧ (∀ x∈Icc 0 1, P.eval x<h) ∧
      ∃ u>1, P.eval u=h ∧
        slopeIntegral P.derivative.divX P.derivative.divX 1 u<slopeIntegral Q.derivative.divX Q.derivative.divX v w := by
  obtain ⟨Hpos,height,width⟩ := seed_middle_scales
  obtain ⟨tilted,bLim,aLim⟩ := seed_amplitude_limits
  have floorL := aLim.mul seed_power_tendsto
  filter_upwards [height.eventually_const_lt (show 1<(16*Real.exp (9/10)-(8/5)*Real.exp (9/10)^2) by linarith only [Hpos]),
    floorL.eventually_lt height (by linarith only [Hpos]),width.eventually_lt_const (by norm_num : (9/5:ℝ)<19/10),
    tilted.eventually_const_lt zero_lt_one, bLim.eventually_lt_const (by norm_num : (1:ℝ)<2),
    aLim.eventually_lt_const (by norm_num : (4:ℝ)<5),eventually_ge_atTop 100000] with m Hlarge floor width tilt bHi aHi hm
  let v := seedRadius m
  let b := seedB m v
  let a := seedA m b
  let h := seedMiddleHeight m
  let w := seedOuterRadius m
  let P := seedProfile m b a 1
  let Q := seedProfile m b a (-1)
  have ⟨hv,eq⟩ := seedRadius_spec (m := m) (by omega)
  obtain ⟨bp,ap,stat,_,depth,neg,_⟩ := seed_equal_minima_at (m := m) (by omega) hv eq
  have mr : 100000≤(m:ℝ) := by exact_mod_cast hm
  have mp : 0<(m:ℝ) := by linarith
  have vp : 0<v := zero_lt_one.trans hv.1
  have hw : v<w := by apply lt_mul_of_one_lt_right vp; dsimp [seedStretch]; linarith only [div_pos (by norm_num : (0:ℝ)<9/10) mp]
  change 0<↑m*(b/v-1) at tilt
  change 1<h/(m:ℝ) at Hlarge
  have vb : v<b := by
    have pos := pos_of_mul_pos_right tilt mp.le
    simpa only [one_mul] using (lt_div_iff₀ vp).mp (show 1<b/v by linarith only [pos])
  have big : 100000<h := mr.trans_lt (by simpa only [one_mul] using (lt_div_iff₀ mp).mp Hlarge)
  have floor' : a*v^m<h := by
    change a*(v^m/m)<h/m at floor
    rwa [← mul_div_assoc,div_lt_div_iff_of_pos_right mp] at floor
  have early (x : ℝ) (hx : x∈Icc 0 v) : Q.eval x<h := by
    have id : x^(2*m)=x^(2*m-1)*x := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    have pp := pow_nonneg hx.1 (2*m-1)
    dsimp [Q,seedProfile]; simp only [eval_add,eval_pow,eval_X,eval_C_mul,eval_sub,neg_one_mul]
    rw [id]
    nlinarith only [mul_nonneg pp (sub_nonneg.mpr (hx.2.trans vb.le)),mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 m) ap.le,floor']
  have first (x : ℝ) (hx : x∈Icc 0 1) : P.eval x<h := by
    have p₁ := pow_le_one₀ hx.1 hx.2 (n := 2*m)
    have p₂ := pow_le_one₀ hx.1 hx.2 (n := 2*m-1)
    simp only [P,seedProfile,eval_add,eval_pow,eval_X,eval_C_mul,eval_sub,one_mul]
    nlinarith only [p₁,mul_le_mul_of_nonneg_left p₂ bp.le,mul_nonneg ap.le (pow_nonneg hx.1 m),bHi,big]
  have grow := seed_profile_tail (m := m) (by omega) b a 1
  obtain ⟨R,riseR,HR,rr⟩ := (grow.and (((tendsto_pow_atTop (α := ℝ) (show 2*m≠0 by omega)).eventually_gt_atTop (2*h)).and (eventually_gt_atTop 1))).exists
  obtain ⟨u,hu,hit⟩ := intermediate_value_Ioo rr.le P.continuous.continuousOn (show h∈Ioo (P.eval 1) (P.eval R) from ⟨first 1 (by simp),by linarith only [riseR,HR]⟩)
  change P.eval u=h at hit
  have hp : 0<h := by linarith only [big]
  refine ⟨hp,hw,early,first,u,hu.1,hit,?_⟩
  have inc (x : ℝ) (hx : x∈Icc 1 u) : 0≤P.derivative.eval x := by
    rcases hx.1.eq_or_lt with eq|lt
    · subst x; exact stat.ge
    · exact (seed_right_rise (m := m) (by omega) bp lt).le
  have upper := seed_right_action_upper (m := m) (by omega) bp ap hu.1.le inc
  change slopeIntegral P.derivative.divX P.derivative.divX 1 u≤↑m*(P.eval u^2-P.eval 1^2+a*u^m*(P.eval u-P.eval 1)) at upper
  have lower := radial_action_lower Q _ (seed_profile_radial_jet (m := m) (by omega) b a (-1)) vp.le hw
  have qhit : Q.eval w=h := rfl
  rw [qhit,← depth] at lower
  rw [hit] at upper
  have up := zero_lt_one.trans hu.1
  have T := pow_pos up m
  have eqU := (seed_jet (m := m) (by omega) b a 1 up).1
  change P.eval u=_ at eqU
  rw [hit] at eqU
  have size : u^m<h/100 := by
    by_contra! bad
    have small : h/100-a>200 := by linarith only [big,aHi]
    have pos := mul_le_mul_of_nonneg_right (show 200≤u^m-a by linarith only [bad,small]) T.le
    nlinarith only [eqU,div_nonneg (mul_nonneg bp.le (sq_nonneg (u^m))) up.le,bad,pos,big]
  have delta : 0<h-P.eval 1 := sub_pos.mpr (neg.trans hp)
  have cap : a*u^m≤(h-P.eval 1)/20 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show a≤5 from aHi.le) T.le,size,neg]
  have ds : 0<w^2-v^2 := sub_pos.mpr (pow_lt_pow_left₀ hw vp.le (by decide : 2≠0))
  have us : slopeIntegral P.derivative.divX P.derivative.divX 1 u ≤ m*(21/20)*(h-P.eval 1)^2 := by
    apply upper.trans
    rw [show (m:ℝ)*(21/20)*(h-P.eval 1)^2=↑m*((21/20)*(h-P.eval 1)^2) by ring]
    apply mul_le_mul_of_nonneg_left _ mp.le
    nlinarith only [mul_le_mul_of_nonneg_right cap delta.le,mul_nonpos_of_nonpos_of_nonneg neg.le delta.le]
  by_contra! reverse
  have both := lower.trans (mul_le_mul_of_nonneg_left (reverse.trans us) ds.le)
  change ↑m*(w^2-v^2)<19/10 at width
  nlinarith only [both,mul_lt_mul_of_pos_right width (sq_pos_of_pos delta),sq_pos_of_pos delta]

end SparseLienard.R48Valley
