import SparseLienard.Examples.QuarticDescent
import SparseLienard.R48FoldMatchTwo
import SparseLienard.ParametricMarkedLaunch
import SparseLienard.ReflectedFlightDomain

/-! Physical tests independent of the frozen seed and insertion degrees. -/
noncomputable section
namespace SparseLienard.Examples
open Set Polynomial Filter
open scoped Topology ContDiff
attribute [local irreducible] field markedLaunch turnRadius
set_option maxHeartbeats 800000

/-- In the fixed quartic, the marked trajectory turns exactly at the axis
ordinate zero, on each side, while the later shot ends at minus eight. -/
theorem quartic_descending_zero {ε σ : ℝ} (ep : 0<ε) (small : ε≤1/100) (side : σ=1 ∨ σ= -1) :
    ∃ S : DescendingMark quarticCrest ε σ 8 (Real.sqrt 2), S.flight.path S.time 1=0 ∧
      (1:ℝ)/8<turnPotential quarticCrest ε σ S.reference-turnPotential quarticCrest ε σ S.upper := by
  have ev (x : ℝ) : quarticCrest.eval (σ*x)=2*x^2-x^4 := by
    rcases side with rfl|rfl <;> simp [quarticCrest]
    ring
  have dvd : X^2∣quarticCrest := dvd_sub (dvd_mul_left ..) (pow_dvd_pow X (by decide : 2≤4))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have sqr := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have pos := Real.sqrt_nonneg (2:ℝ)
  have one : 1<Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have bound : Real.sqrt 2<3/2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have speed : Real.sqrt ε≤1/10 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [small]⟩)
  obtain ⟨S,far,_⟩ := descending_mark (H := 8) dvd ep unit zero_lt_one one bound (by norm_num : (3:ℝ)/2<3)
    (by rw [ev]; norm_num) (by rw [ev]; norm_num) (K := 6) (fun x hx => by
      rw [ev]; have h := pow_le_pow_left₀ hx.1 hx.2 4
      norm_num at h
      linarith only [h,sq_nonneg x]) (by linarith only [speed])
  have gap := (S.potential_gap ep (by simp [quarticCrest]) pos le_rfl bound far).2
  rw [sqr] at gap
  refine ⟨S,?_,by linarith only [gap]⟩
  rw [S.turning,ev,show (Real.sqrt 2)^4=((Real.sqrt 2)^2)^2 by ring,sqr]; norm_num

/-- In a varying quartic profile, the upper intercept at a moving radius
near the descending zero depends smoothly on the physical perturbation. -/
theorem quartic_moving_launch_smooth {ε : ℝ} (ep : 0<ε) (small : ε≤1/100) :
    ContDiffAt ℝ 1 (fun t : ℝ => markedLaunch (quarticCrest+C t*X^2) ε 1 (Real.sqrt 2+t)) 0 := by
  obtain ⟨S,_,_⟩ := quartic_descending_zero (σ := 1) ep small (.inl rfl)
  let P := fun t : ℝ => quarticCrest+C t*X^2
  have eq : P 0=quarticCrest := by simp [P]
  have F : HalfFlight (field (P 0) ε) 1 S.upper S.lower := by rw [eq]; exact S.flight
  have smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (P z.1).eval z.2) := by
    simp only [P,quarticCrest,eval_add,eval_sub,eval_C_mul,eval_pow,eval_X]; fun_prop
  exact F.smooth_markedLaunch smooth ep (by norm_num) (by intro t; simp [P,quarticCrest])
    (r := fun t => Real.sqrt 2+t) (by fun_prop) (by rw [eq,add_zero]; exact S.radius)

/-- At unit restoring strength, every smaller positive launch returns
on the quartic side through which a reference shot to minus eight travels. -/
theorem quartic_enclosed_flights (σ : ℝ) (side : σ=1 ∨ σ= -1) :
    ∃ h>0, Nonempty (HalfFlight (field quarticCrest 1) σ h (-8)) ∧
      ∀ v∈Ioc 0 h, ∃ l, Nonempty (HalfFlight (field quarticCrest 1) σ v l) := by
  let P : ℝ[X] := -quarticCrest
  have dvd : X^2∣quarticCrest := dvd_sub (dvd_mul_left ..) (pow_dvd_pow X (by decide : 2≤4))
  have unit : σ*σ=1 := by rcases side with rfl|rfl <;> norm_num
  have rep : P=X^4-C 2*X^2 := by unfold P quarticCrest; ring
  have deg : P.natDegree=4 := by rw [rep]; compute_degree!
  have lead : P.leadingCoeff=1 := by rw [leadingCoeff,deg,rep]; norm_num [coeff_X_pow,coeff_C_mul]
  have large := P.tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (show 0<P.natDegree by omega)) (lead ▸ zero_le_one)
  have tail : Tendsto (fun x => P.eval (σ*x)) atTop atTop := large.congr fun x => by
    rcases side with rfl|rfl <;> simp [rep]
    ring
  obtain ⟨l,⟨S⟩⟩ := halfFlight_of_coercive (P := P) (dvd_neg.mpr dvd) zero_lt_one unit (by norm_num : (0:ℝ)<8) tail
  obtain ⟨G,_⟩ := S.exists_flip
  have F : HalfFlight (field quarticCrest 1) σ (-l) (-8) := by simpa only [P,neg_neg] using G
  exact ⟨-l,F.upper_pos,⟨F⟩,fun _ hv => F.below_of_reflected_tail dvd unit tail hv⟩

/-- A nonsymmetric sextic seed at every coefficient in a genuine interval
admits an exact two-sided reference match using the outer seventh power. -/
theorem sextic_two_sided_match : ∀ᶠ R : ℝ in atTop, ∀ q∈Icc (-2:ℝ) (-1),
    ∃ u∈Ioo (-2:ℝ) 0, ∃ a : ℝ,
      Nonempty (HalfFlight (field (R48Fold.literal (X^6+X^5) 6 2 R (q,u,0)) 1) 1 a (-(R^6*2))) ∧
      Nonempty (HalfFlight (field (R48Fold.literal (X^6+X^5) 6 2 R (q,u,0)) 1) (-1) a (-(R^6*2))) := by
  let P : ℝ[X] := X^6+X^5
  have dvd : X^2∣P := dvd_add (pow_dvd_pow X (by decide)) (pow_dvd_pow X (by decide))
  have degree : P.natDegree=6 := by
    rw [show P=(X^6+X^5 : ℝ[X]) from rfl,natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have lead : P.leadingCoeff=1 := by simp [leadingCoeff,degree,P,coeff_X_pow]
  have coeff : P.coeff (6-1)=1 := by norm_num [P,coeff_X_pow]
  filter_upwards [R48Fold.exact_reference_match (m := 2) dvd degree (lead ▸ zero_lt_one) (by decide)
    (by decide) (by decide) (-2) (-1) 0 (by norm_num : (0:ℝ)<2)] with R matched
  intro q hq
  simpa only [coeff,sub_zero,neg_add_cancel,show -(1:ℝ)-1= -2 by norm_num] using matched q hq 0 (by simp)

end SparseLienard.Examples
