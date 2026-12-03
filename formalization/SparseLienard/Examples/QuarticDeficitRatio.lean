import SparseLienard.Examples.QuarticDescent
import SparseLienard.RadialDeficitRatio
import SparseLienard.PairedReturnDerivative

/-! Two different descending turns of an independent quartic, with a
common actual reference at lower ordinate -8 and an exact action. -/
noncomputable section
namespace SparseLienard.Examples
open Set Polynomial MeasureTheory Hilbert16Target
open scoped Topology
attribute [local irreducible] field turnPotential lowerHit turnRadius
set_option maxHeartbeats 650000

private def quarticSlope : ℝ[X] := C 4-C 4*X^2

private theorem quartic_action :
    (∫ u in ((5/4:ℝ)^2/2)..((7/5:ℝ)^2/2), (radialFall quarticSlope u)^2)=15077493/8000000 := by
  let a : ℝ := (5/4)^2/2
  let b : ℝ := (7/5)^2/2
  have ab : a≤b := by norm_num [a,b]
  let F := fun u : ℝ => 64*u^3/3-32*u^2+16*u
  have der (u : ℝ) : HasDerivAt F ((8*u-4)^2) u := by
    convert! ((((hasDerivAt_pow 3 u).const_mul 64).div_const 3).sub ((hasDerivAt_pow 2 u).const_mul 32)).add
      ((hasDerivAt_id u).const_mul 16) using 1
    ring
  have action := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun u _ => der u)
    ((by fun_prop : Continuous (fun u : ℝ => (8*u-4)^2)).intervalIntegrable ..)
  change (∫ u in a..b, (radialFall quarticSlope u)^2)=_
  calc
    _ = ∫ u in a..b, (8*u-4)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ab]
      intro u hu
      have pos : 0≤2*u := by linarith only [hu.1,show 0≤a by norm_num [a]]
      simp only [radialFall,quarticSlope,potentialRadius,eval_sub,eval_C,eval_mul,eval_pow,eval_X,Real.sq_sqrt pos]
      ring
    _ = _ := by rw [action]; norm_num [a,b,F]

/-- The log ratio of the two squared launch deficits is exponentially
scaled with coefficient 15077493/8000000, on either side for every
restoring strength in (0,1/100]. -/
theorem quartic_physical_deficit_ratio {ε σ : ℝ} (ep : 0<ε) (small : ε≤1/100) (side : σ=1 ∨ σ= -1) :
    ∃ S : DescendingMark quarticCrest ε σ 8 (7/5), ∃ S₀ : DescendingMark quarticCrest ε σ 8 (5/4),
      S.reference=S₀.reference ∧
      |Real.log (upperDeficit S.reference S.upper/upperDeficit S₀.reference S₀.upper)+(15077493/8000000)/ε|≤
        ratioError 40 2 (24/(5/4)) (((7/5)^2-(5/4)^2)/2) 1 21 := by
  have ev (x : ℝ) : quarticCrest.eval (σ*x)=2*x^2-x^4 := by
    rcases side with rfl|rfl <;> simp [quarticCrest]
    ring
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have dvd : X^2∣quarticCrest := dvd_sub (dvd_mul_left ..) (pow_dvd_pow X (by decide : 2≤4))
  have speed : Real.sqrt ε≤1/10 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [small]⟩
  have shot (x : ℝ) (lt : 1<x) (before : x<3/2) := descending_mark (H := 8) dvd ep unit zero_lt_one lt before
    (by norm_num : (3:ℝ)/2<3) (by rw [ev]; norm_num) (by rw [ev]; norm_num) (K := 6)
    (fun y hy => by rw [ev]; have e := pow_le_pow_left₀ hy.1 hy.2 4; norm_num at e; linarith only [e,sq_nonneg y])
    (by linarith only [speed])
  obtain ⟨S,past,stop⟩ := shot (7/5) (by norm_num) (by norm_num)
  obtain ⟨S₀,_,_⟩ := shot (5/4) (by norm_num) (by norm_num)
  have slope (x : ℝ) : x*quarticSlope.eval x=σ*quarticCrest.derivative.eval (σ*x) := by
    rcases side with rfl|rfl <;> simp [quarticSlope,quarticCrest] <;> ring
  have evg (x : ℝ) : quarticSlope.eval x=4-4*x^2 := by simp [quarticSlope]
  have dg (x : ℝ) : quarticSlope.derivative.eval x= -8*x := by simp [quarticSlope]; ring
  have sq {x l : ℝ} (lo : l≤x) (lp : 0≤l) := pow_le_pow_left₀ lp lo 2
  have ratio := S.radial_log_deficit_ratio S₀ ep unit (by simp [quarticCrest]) slope
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)<5/4)
    (show (7/5:ℝ)∈Icc (5/4) (7/5) by constructor <;> norm_num)
    (show (5/4:ℝ)∈Icc (5/4) (7/5) by constructor <;> norm_num) (by norm_num) past.le stop
    (by linarith only [small]) (by norm_num : (0:ℝ)≤40) (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)≤24)
    (fun x hx => by rw [evg]; apply abs_le.mpr; constructor <;> nlinarith only [sq hx.2 hx.1,sq_nonneg x])
    (fun x hx => by rw [evg]; nlinarith only [sq hx.1 (by norm_num)])
    (fun x hx => by rw [dg]; apply abs_le.mpr; constructor <;> linarith only [hx.1,hx.2])
    (by norm_num : (0:ℝ)<1) (by rw [ev]; norm_num) (K := 18)
    (fun x hx => by rw [ev]; nlinarith only [sq hx.2 hx.1,sq_nonneg (x^2)])
    (by linarith only [speed] : 18+Real.sqrt ε*3≤21)
  rw [quartic_action] at ratio
  exact ⟨S,S₀,S.reference_eq.trans S₀.reference_eq.symm,ratio⟩

/-- The very same quartic reference has a neutral multiplier. Reflection
gives actual matching halves at lower hit -8 and a locally constant
zero difference on the reverse section. -/
theorem quartic_reference_multiplier_one {ε : ℝ} (ep : 0<ε) (small : ε≤1/100) :
    ∃ (h : ℝ) (F : HalfFlight (field quarticCrest ε) 1 h (-8)) (G : HalfFlight (field quarticCrest ε) (-1) h (-8))
      (γ : ℝ → Plane), PeriodicSolution (field quarticCrest ε) γ (F.time+G.time) ∧ γ 0=axis h ∧
      Real.exp (∫ t in (0:ℝ)..(F.time+G.time),divergence (field quarticCrest ε) (γ t))=1 := by
  obtain ⟨S,_,_,_⟩ := quartic_physical_deficit_ratio ep small (σ := 1) (.inl rfl)
  have symm (x : ℝ) : quarticCrest.eval (-x)=quarticCrest.eval x := by simp [quarticCrest]; ring
  have zero : quarticCrest.eval 0=0 := by simp [quarticCrest]
  let F := S.refFlight
  let G := F.reflect_even symm
  obtain ⟨A,_,_⟩ := F.exists_flip
  obtain ⟨_,_,_,_,near⟩ := actual_half_germ (by simp [zero] : (-quarticCrest).eval 0=0) one_ne_zero A
  let d := fun w => ((lowerHit (field (-quarticCrest) ε) 1 w)^2-(lowerHit (field (-quarticCrest) ε) (-1) w)^2)/2
  have vanishes : d =ᶠ[𝓝 (8:ℝ)] fun _ => 0 := by
    simp only [neg_neg] at near
    filter_upwards [near] with v data
    obtain ⟨J,_⟩ := data
    have same := lowerHit_eq (J.reflect_even (by intro x; simp [symm]))
    simp [d,same]
  have atRef : deriv d 8=0 := vanishes.deriv_eq.trans (deriv_const ..)
  have equal := not_ne_iff.mp (fun neq => (shared_lower_simple_iff F G zero).mpr neq atRef)
  obtain ⟨γ,orbit,mark,_,value,_⟩ := multiplier_of_actual_halves zero F G
  rw [equal,div_self (actual_half_deriv_ne_zero zero (by norm_num) G)] at value
  exact ⟨_,F,G,γ,orbit,mark,value⟩

end SparseLienard.Examples
