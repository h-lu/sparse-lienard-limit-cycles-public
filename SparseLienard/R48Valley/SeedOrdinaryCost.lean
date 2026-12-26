module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedMiddleAction
public import SparseLienard.RegularOrdinaryCost
public import SparseLienard.TerminalWell
public import SparseLienard.PreparedActionTransfer

public section

/-! Limits of the actual ordinary hits at a regular outer crossing of the
trinomial. Both sides use the same polynomial coefficient function. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Set Filter
open scoped Topology

theorem seed_left_rise {m : ℕ} (hm : 2 ≤ m) {b a v : ℝ} (ap : 0<a) (vp : 0<v)
    (crit : (seedProfile m b a (-1)).derivative.eval v=0) (neg : (seedProfile m b a (-1)).eval v<0) :
    ∀ x>v, 0<(seedProfile m b a (-1)).derivative.eval x := by
  let P := seedProfile m b a (-1)
  have van : P.eval 0=0 := by simp [P,seedProfile,show 2*m≠0 by omega,show m≠0 by omega,show 2*m-1≠0 by omega]
  have small : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), b*x^(m-1)<a := by
    have cont : Continuous (fun x : ℝ => b*x^(m-1)) := by fun_prop
    exact cont.continuousAt.eventually_lt_const (by simpa [show m-1≠0 by omega] using ap)
  obtain ⟨r,⟨early,rv⟩,rp⟩ := (((small.and (eventually_lt_nhds vp)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have high : 0<P.eval r := by
    change 0<r at rp
    have power : r^(2*m-1)=r^m*r^(m-1) := by rw [← pow_add]; congr 1; omega
    simp only [P,seedProfile,eval_add,eval_pow,eval_X,eval_C_mul,eval_sub,neg_one_mul,power]
    nlinarith only [mul_pos (pow_pos rp m) (sub_pos.mpr early),pow_pos rp (2*m)]
  obtain ⟨terms,grow⟩ := seed_sparse_and_coercive hm b a (-1)
  exact positive_derivative_after_sparse_well terms grow rp rv (show P.eval 0<P.eval r by rw [van]; exact high) (neg.trans high) crit

/-- At a fixed seed exponent and fixed launch, one may pass to the singular
action while varying the lower odd coefficient toward the equal-depth value. -/
theorem seed_ordinary_cost {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {b a σ h v u : ℝ} (ap : 0<a)
    (side : σ=1 ∨ σ= -1) (hp : 0<h) (vp : 0≤v) (vu : v<u)
    (hit : (seedProfile m b a σ).eval u=h)
    (least : ∀ x∈Icc 0 v, (seedProfile m b a σ).eval v≤(seedProfile m b a σ).eval x)
    (before : ∀ x∈Icc 0 v, (seedProfile m b a σ).eval x<h)
    (rise : ∀ x>v, 0<(seedProfile m b a σ).derivative.eval x)
    {lam : ℝ → ℝ} (lim : Tendsto lam (𝓝[>] 0) (𝓝 (-a))) :
    let P := fun ε => trinomialBase m b+C (lam ε)*X^m
    let G := (seedProfile m b a σ).derivative.divX
    Tendsto (fun ε => -ε*Real.log (lowerHit (field (P ε) ε) σ h-ordinaryLimit (P ε) ε σ)) (𝓝[>] 0) (𝓝 (slopeIntegral G G v u)) := by
  let E : ℝ[X] := X^(2*m)
  let Q : ℝ[X] := C b*X^(2*m-1)
  let B := a+1
  let R : ℝ[X] := C B*X^m
  let z := fun ε => ((1:ℝ),lam ε/B)
  let z₀ := ((1:ℝ),-a/B)
  let p := seedProfile m b a σ
  have bp : 0<B := by dsimp [B]; linarith only [ap]
  have zl : Tendsto z (𝓝[>] 0) (𝓝 z₀) := tendsto_const_nhds.prodMk_nhds (lim.div_const B)
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, |(z ε).1|≤1 ∧ |(z ε).2|≤1 := by
    have lt : |-a/B|<1 := by rw [abs_div,abs_neg,abs_of_pos ap,abs_of_pos bp,div_lt_one bp]; dsimp [B]; linarith
    filter_upwards [(lim.div_const B).abs.eventually_lt_const lt] with ε bound
    exact ⟨by norm_num [z],bound.le⟩
  have base : perturbedPolynomial E Q R (σ*z₀.1,σ*z₀.2)=p := by
    apply Polynomial.funext; intro x
    simp [z₀,p,perturbedPolynomial,E,Q,R,seedProfile]; field_simp; ring
  have p2 : X^2∣E := pow_dvd_pow X (by omega)
  have q2 : X^2∣Q := dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
  have r2 : X^2∣R := dvd_mul_of_dvd_right (pow_dvd_pow X hm) _
  have gd (T : ℝ[X]) (dvd : X^2∣T) (x : ℝ) : x*T.derivative.divX.eval x=T.derivative.eval x := by
    rw [divX_eval_sub_axis,((double_zero_iff T).mp dvd).2,sub_zero]
  have dp : E.natDegree=2*m := by simp [E]
  have degree : 2<E.natDegree := dp ▸ (by omega)
  have dq : Q.natDegree<E.natDegree := (natDegree_C_mul_le ..).trans_lt (by simp [E]; omega)
  have dr : R.natDegree<E.natDegree := (natDegree_C_mul_le ..).trans_lt (by simp [E]; omega)
  have lp : 0<E.leadingCoeff := by simp [E]
  have even := even_two_mul m
  have od : Odd (2*m-1) := ⟨m-1,by omega⟩
  have ee (x : ℝ) : E.eval (-x)=E.eval x := by simp [E,even.neg_pow]
  have oq (x : ℝ) : Q.eval (-x)= -Q.eval x := by simp [Q,od.neg_pow]
  have orr (x : ℝ) : R.eval (-x)= -R.eval x := by simp [R,odd.neg_pow]
  obtain ⟨d,far,cut⟩ := exists_above_height_cut lp (by omega) dq dr h (u+1)
  have data : ∃ W' : FirstCrossingWindow (perturbedPolynomial E Q R (σ*z₀.1,σ*z₀.2)) h, W'.right=d ∧
      cappedInwardAction p.eval p.derivative.divX h d=slopeIntegral p.derivative.divX p.derivative.divX v u := by
    rw [base]
    exact final_rise_window_action (P := p) (seed_profile_radial_jet hm b a σ) vp vu (show u<d by linarith only [far]) hit least before rise
  obtain ⟨W',edge,cost⟩ := data
  have act := regular_ordinary_cost hp side p2 q2 r2 lp degree dq dr ee oq orr (gd E p2) (gd Q q2) (gd R r2) zl small W' (edge ▸ cut)
  have rad : perturbedProfile E Q R (σ*z₀.1,σ*z₀.2)=p.eval := (funext (perturbedPolynomial_eval E Q R (σ*z₀.1,σ*z₀.2))).symm.trans (congrArg (fun T : ℝ[X] => T.eval) base)
  have slope : perturbedPolynomial E.derivative.divX Q.derivative.divX R.derivative.divX (σ*z₀.1,σ*z₀.2)=p.derivative.divX := by
    rw [← base,perturbedPolynomial_derivative]; simp only [perturbedPolynomial,divX_add,divX_C_mul]
  have eq (ε : ℝ) : perturbedPolynomial E Q R (z ε)=trinomialBase m b+C (lam ε)*X^m := by
    simp only [perturbedPolynomial,E,Q,R,z,trinomialBase,map_one,one_mul,← mul_assoc,← map_mul,div_mul_cancel₀ _ bp.ne']
  change Tendsto (fun ε => -ε*Real.log (lowerHit (field (perturbedPolynomial E Q R (z ε)) ε) σ h-ordinaryLimit (perturbedPolynomial E Q R (z ε)) ε σ)) _
    (𝓝 (cappedInwardAction (perturbedProfile E Q R (σ*z₀.1,σ*z₀.2)) (perturbedPolynomial E.derivative.divX Q.derivative.divX R.derivative.divX (σ*z₀.1,σ*z₀.2)) h W'.right)) at act
  simpa only [edge,rad,slope,cost,eq] using act

end SparseLienard.R48Valley
