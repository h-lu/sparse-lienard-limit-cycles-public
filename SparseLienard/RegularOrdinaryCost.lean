module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RegularCutCost
public import SparseLienard.PreparedCrossing

public section

/-! The ordinary lower-hit exponential rate on a moving polynomial family
along a regular rising crossing, at a fixed positive launch. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem exteriorRateError_tendsto : Tendsto exteriorRateError (𝓝[>] 0) (𝓝 0) := by
  have lim := (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.abs
  have root := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto
  apply (show Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) by simpa using (root.add lim).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε ep
  simp [exteriorRateError,abs_of_pos (show 0<ε from ep)]

/-- The true ordinary flight, measured above its own asymptotic intercept.
The limit permits a varying coefficient vector converging to an arbitrary
point of the coefficient square. -/
theorem regular_ordinary_cost {E Q R g k w : ℝ[X]} {h σ : ℝ} (hp : 0<h) (side : σ=1 ∨ σ= -1)
    (e2 : X^2∣E) (q2 : X^2∣Q) (r2 : X^2∣R) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (dr : R.natDegree<E.natDegree)
    (ee : ∀ x, E.eval (-x)=E.eval x) (oq : ∀ x, Q.eval (-x)= -Q.eval x) (orr : ∀ x, R.eval (-x)= -R.eval x)
    (gd : ∀ x, x*g.eval x=E.derivative.eval x) (kd : ∀ x, x*k.eval x=Q.derivative.eval x)
    (wd : ∀ x, x*w.eval x=R.derivative.eval x)
    {z : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (zl : Tendsto z (𝓝[>] 0) (𝓝 v))
    (square : ∀ᶠ ε : ℝ in 𝓝[>] 0, |(z ε).1|≤1 ∧ |(z ε).2|≤1)
    (W : FirstCrossingWindow (perturbedPolynomial E Q R (σ*v.1,σ*v.2)) h)
    (cut : AboveHeightCut E Q R h W.right) :
    let P := fun ε => perturbedPolynomial E Q R (z ε)
    let v₀ := (σ*v.1,σ*v.2)
    Tendsto (fun ε => -ε*Real.log (lowerHit (field (P ε) ε) σ h-ordinaryLimit (P ε) ε σ))
      (𝓝[>] 0) (𝓝 (cappedInwardAction (perturbedProfile E Q R v₀) (perturbedPolynomial g k w v₀) h W.right)) := by
  let P := fun ε => perturbedPolynomial E Q R (z ε)
  let u := fun ε => (σ*(z ε).1,σ*(z ε).2)
  let v₀ := (σ*v.1,σ*v.2)
  let d := W.right
  let A := perturbedPolynomial E Q R v₀
  let Z := fun ε => perturbedPolynomial g k w (u ε)
  let q := fun ε => perturbedProfile E Q R (u ε)
  have dp' : 0<d := W.left_nonneg.trans_lt W.lt_right
  have ul : Tendsto u (𝓝[>] 0) (𝓝 v₀) := ((continuous_fst.continuousAt.tendsto.comp zl).const_mul σ).prodMk_nhds ((continuous_snd.continuousAt.tendsto.comp zl).const_mul σ)
  let diff := fun ε => u ε-v₀
  have tozero : Tendsto diff (𝓝[>] 0) (𝓝 0) := by simpa [diff] using ul.sub_const v₀
  have eq (ε : ℝ) : perturbedProfile A Q R (diff ε)=q ε := by
    funext x; simp [A,diff,q,perturbedPolynomial_eval,perturbedProfile]; ring
  obtain ⟨δ,δp,stable⟩ := W.stable Q R
  obtain ⟨K,_,tails⟩ := perturbed_rising_tail lp dp dq dr
  obtain ⟨C,_,rates⟩ := polynomial_ordinary_log_rate hp.le e2 q2 r2 lp dp dq dr ee oq orr gd kd wd
  let D := 2*familyBound g k w d+d*familyBound g.derivative k.derivative w.derivative d
  have sqrt0 : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have error := (exteriorRateError_tendsto.const_mul C).add ((sqrt0.mul_const d).mul_const D)
  let cost := fun ε => cappedInwardAction (q ε) (Z ε) h d
  have costLim : Tendsto cost (𝓝[>] 0)
      (𝓝 (cappedInwardAction (perturbedProfile E Q R v₀) (perturbedPolynomial g k w v₀) h d)) :=
    (continuousAt_profileCap_cost E Q R g k w dp'.le h v₀).tendsto.comp ul
  let hit := fun ε => -ε*Real.log (lowerHit (field (P ε) ε) σ h-ordinaryLimit (P ε) ε σ)
  have zero : Tendsto (fun ε => hit ε-cost ε) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa using error)
    filter_upwards [rates,square,tozero.eventually stable,(sqrt0.mul_const d).eventually_lt_const (show 0*d<δ by simpa),self_mem_nhdsWithin]
      with ε rate bounds shape room ep
    have plus : 0<ε := ep
    have one := bounds.1
    have two := bounds.2
    have u1 : |(u ε).1|≤1 := by rcases side with rfl|rfl <;> simpa [u] using one
    have u2 : |(u ε).2|≤1 := by rcases side with rfl|rfl <;> simpa [u] using two
    obtain ⟨before,edge,rise⟩ := shape
    rw [eq] at before edge rise
    obtain ⟨parity,der,jet,p2⟩ := perturbed_side_data (z ε) σ side e2 q2 r2 ee oq orr gd kd wd
    change (fun x => (P ε).eval (σ*x))=q ε at parity
    have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
    have grow : Tendsto (q ε) atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop K).mono
      fun x hx => (tails x hx _ u1 u2).1) ((tendsto_rpow_atTop (show (0:ℝ)<E.natDegree by exact_mod_cast (show 0<E.natDegree by omega))).const_mul_atTop (div_pos lp (by norm_num : (0:ℝ)<4)))
    have crest : h<(P ε).eval (σ*d) := (congrFun parity d).symm ▸ edge
    obtain ⟨_,⟨F⟩⟩ := halfFlight_of_radius_barrier p2 plus unit hp dp' crest
    have p0 : (P ε).eval 0=0 := ((double_zero_iff _).mp p2).1
    obtain ⟨t,tm,tr,_⟩ := F.unique_turn p0 plus
    have turn := sub_eq_zero.mp tr
    have loc := F.postTurnHeight_fixed_cut plus unit p0 tm turn W.left_nonneg W.lt_right room
      (fun x hx => (congrFun parity x).symm ▸ before x hx) crest (parity ▸ rise) (parity ▸ grow)
    rw [parity] at loc
    let start := turnPotential (P ε) ε σ h
    have nonneg : 0 ≤ start := by rw [show start=F.path t 0^2/2 from F.turnPotential_eq plus p0 tm turn]; positivity
    have radius : Real.sqrt (2*start)=σ*F.path t 0 := by
      rw [show start=F.path t 0^2/2 from F.turnPotential_eq plus p0 tm turn,
        show 2*(F.path t 0^2/2)=(σ*F.path t 0)^2 by rw [mul_pow,sq σ,unit,one_mul]; ring,Real.sqrt_sq (F.side t tm).le]
    have sm : ContDiff ℝ 1 (q ε) := by
      rw [show q ε=(perturbedPolynomial E Q R (u ε)).eval from (funext (perturbedPolynomial_eval E Q R (u ε))).symm]
      exact Polynomial.contDiff_aeval (𝕜 := ℝ) _ 1
    have deriv (x : ℝ) : HasDerivAt (q ε) (x*(Z ε).eval x) x := by
      rw [show x*(Z ε).eval x=σ*(P ε).derivative.eval (σ*x) from jet x,← parity]
      convert ((P ε).hasDerivAt (σ*x)).comp x ((hasDerivAt_id x).const_mul σ) using 1 <;> simp [Function.comp_def,mul_comm]
    obtain ⟨p,sp,best,err⟩ := rate (z ε) one two σ side h ⟨hp,le_rfl⟩
    have val := turn_minimum_eq_postTurnAction (Z ε) sm deriv grow nonneg (radius ▸ loc.1.2.le) sp best
    have cap := cappedInwardAction_height_lipschitz (Z ε) sm dp'.le (postTurnHeight (q ε) (σ*F.path t 0)) h
    have tail : cappedTailMinimum (q ε) h d=h := by
      rw [cappedTailMinimum_eq_finite (le_refl d) sm.continuous.continuousOn (fun x hx => (cut.2 _ u1 u2 x hx).le)]
      simp [suffixMin,min_eq_left edge.le,d]
    change _ ∧ |postTurnHeight (q ε) (σ*F.path t 0)-cappedTailMinimum (q ε) h d|≤_ at loc
    rw [tail] at loc
    rw [abs_sub_comm h] at cap
    have bd := perturbed_slope_variation g k w u1 u2 dp'.le
    change slopeVariation (Z ε) d≤D at bd
    rw [radius] at val
    change |hit ε-turnInwardAction (q ε) (Z ε) p|≤C*exteriorRateError ε at err
    change |hit ε-cost ε|≤_
    calc
      _ ≤ _ := abs_sub_le _ (turnInwardAction (q ε) (Z ε) p) _
      _ ≤ _ := add_le_add err (val ▸ cap.trans (mul_le_mul loc.2 bd (slopeVariation_nonneg _ dp'.le) (mul_nonneg (Real.sqrt_nonneg ε) dp'.le)))
  simpa only [sub_add_cancel,zero_add,hit] using zero.add costLim

end SparseLienard
