import SparseLienard.AscendingMark

/-! An independent compact upper-gap computation for the quartic
crest at radius one. The lower hits are fixed at −2 and −6. -/
noncomputable section
namespace SparseLienard.Examples
open Set Polynomial MeasureTheory
open scoped NNReal
set_option maxHeartbeats 450000
attribute [local irreducible] field turnPotential

def quarticCrest : ℝ[X] := C 2*X^2-X^4
private def weight : ℝ[X] := C 4-C 4*X^2
private theorem crest_eval (x : ℝ) : quarticCrest.eval x=2*x^2-x^4 := by simp [quarticCrest]
private theorem weight_eval (x : ℝ) : weight.eval x=4-4*x^2 := by simp [weight]

private theorem descending : AntitoneOn quarticCrest.eval (Ici 1) := by
  intro x hx y hy xy
  have x1 : (1:ℝ)≤x := hx
  have sx : (1:ℝ)≤x^2 := by nlinarith only [sq_nonneg (x-1),x1]
  have sxy : x^2≤y^2 := pow_le_pow_left₀ (zero_le_one.trans x1) xy 2
  simp only [crest_eval]
  nlinarith only [mul_nonneg (sub_nonneg.mpr sxy) (by linarith only [sx,sxy] : 0≤x^2+y^2-2)]

private theorem above_axis (x : ℝ) (hx : x∈Icc 0 1) : 0≤quarticCrest.eval x := by
  have sx : x^2≤1 := pow_le_one₀ hx.1 hx.2
  rw [crest_eval]
  nlinarith only [mul_nonneg (sq_nonneg x) (by linarith only [sx] : 0≤2-x^2)]

/-- All hypotheses on both turned arcs, including a common ε-long
interval of turning potentials, follow from rational radial barriers. -/
theorem quartic_compact_upper_gap {ε : ℝ} (ep : 0<ε) (small : ε≤1/100) :
    ∃ h k : ℝ, h<k ∧ Nonempty (HalfFlight (field quarticCrest ε) 1 h (-2)) ∧
      Nonempty (HalfFlight (field quarticCrest ε) 1 k (-6)) ∧
      let r := Real.sqrt (2*turnPotential quarticCrest ε 1 h)
      1<r ∧ r≤7/4 ∧
      |-ε*Real.log ((k^2-h^2)/2)-(∫ x in (1:ℝ)..r, x*(4-4*x^2)^2)|≤
        40*Real.sqrt ε+800*ε+ε*(|Real.log ε|+Real.log 2)+ε*|Real.log ε| := by
  let P := quarticCrest
  have dvd : X^2∣P := ⟨C 2-X^2,by dsimp [P,quarticCrest]; ring⟩
  have zero : (-P).eval 0=0 := by simp [P,crest_eval]
  have smallRoot : Real.sqrt ε≤1/10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num at small ⊢; linarith only [small])
  have shot (d : ℝ) (dp : 0<d) (up : d≤6) : ∃ v, Nonempty (HalfFlight (field (-P) ε) 1 d v) := by
    apply halfFlight_of_radius_barrier (dvd_neg.mpr dvd) ep (by norm_num) dp (R := 2) (by norm_num)
    have endVal : (-P).eval (1*2)=8 := by norm_num [P,crest_eval]
    rw [endVal]; linarith only [up]
  obtain ⟨u,⟨A⟩⟩ := shot 2 (by norm_num) (by norm_num)
  obtain ⟨v,⟨B⟩⟩ := shot 6 (by norm_num) (by norm_num)
  have first := A.turn_radius_bounds ep (by norm_num) zero (R := 7/4) (r := 1) (M := 0)
    (by norm_num) (by norm_num [P,crest_eval]) (fun x hx => by simpa [P] using neg_nonpos.mpr (above_axis x hx))
    (by linarith only [smallRoot])
  have buffer (x : ℝ) (hx : x∈Icc 0 (15/8)) : (-P).eval (1*x)≤11/2 := by
    simp only [P,eval_neg,one_mul]
    rcases le_or_gt x 1 with low|high
    · linarith only [above_axis x ⟨hx.1,low⟩]
    · have drop := descending high.le (by norm_num : (15/8:ℝ)∈Ici 1) hx.2
      norm_num [crest_eval] at drop ⊢
      linarith only [drop]
  have second := B.turn_radius_bounds ep (by norm_num) zero (R := 2) (r := 15/8) (M := 11/2)
    (by norm_num) (by norm_num [P,crest_eval]) buffer (by linarith only [smallRoot])
  obtain ⟨right,_,_⟩ := A.exists_flip
  obtain ⟨later,_,_⟩ := B.exists_flip
  have H : HalfFlight (field P ε) 1 (-u) (-2) := by simpa only [neg_neg] using right
  have K : HalfFlight (field P ε) 1 (-v) (-6) := by simpa only [neg_neg] using later
  have firstPot := A.reflected_turnPotential ep zero
  have secondPot := B.reflected_turnPotential ep zero
  simp only [neg_neg] at firstPot secondPot
  rw [← firstPot] at first
  rw [← secondPot] at second
  have nonneg {a b : ℝ} (G : HalfFlight (field P ε) 1 a b) : 0≤turnPotential P ε 1 a := by
    have z := ((double_zero_iff P).mp dvd).1
    obtain ⟨t,ts,tr,_⟩ := G.unique_turn z ep
    rw [G.turnPotential_eq ep z ts (sub_eq_zero.mp tr)]; positivity
  have length : ε≤turnPotential P ε 1 (-v)-turnPotential P ε 1 (-u) := by
    have upper := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤7/4)).mp first.2
    have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15/8) second.1.le 2
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (nonneg K))] at lower
    linarith only [small,upper,lower]
  have limit (x : ℝ) (hx : x∈Icc 0 2) : |weight.eval x|≤(20:ℝ≥0) := by
    have sqr := pow_le_pow_left₀ hx.1 hx.2 2
    rw [weight_eval,abs_le]; norm_num at sqr ⊢; constructor <;> nlinarith only [sqr,sq_nonneg x]
  have variation (x : ℝ) (hx : x∈Icc 0 2) : |weight.eval 0|+(∫ t in (0:ℝ)..x, |weight.derivative.eval t|)≤(20:ℝ≥0) := by
    have integr : (∫ t in (0:ℝ)..x, |weight.derivative.eval t|)=∫ t in (0:ℝ)..x, 8*t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      intro t ht
      norm_num [weight,derivative_C_mul_X_pow]
      rw [abs_of_nonneg ht.1]; ring
    rw [integr,intervalIntegral.integral_const_mul,integral_id,weight_eval]
    have sqr := pow_le_pow_left₀ hx.1 hx.2 2
    norm_num at sqr ⊢; linarith only [sqr]
  obtain ⟨lt,rate⟩ := crest_descent_upper_gap H K dvd ep (by norm_num) (by norm_num) (p := 1) (R := 2)
    (by norm_num) (by norm_num) (by norm_num [P,crest_eval]) (g := weight)
    (fun x => by norm_num [P,quarticCrest,weight,derivative_C_mul_X_pow]; ring)
    20 limit variation (fun x _ => by simp only [one_mul,P,crest_eval]; nlinarith only [sq_nonneg (x^2-1)])
    (by simpa using descending.mono (show Icc (1:ℝ) 2 ⊆ Ici 1 from fun _ hx => hx.1)) first.1.le length
  refine ⟨-u,-v,lt,⟨H⟩,⟨K⟩,first.1,first.2,?_⟩
  simp only [weight_eval] at rate
  convert rate using 1
  norm_num
  ring

/-- On the same quartic the right turn at radius one half selects a
finite common launch. Even symmetry closes its two physical halves. -/
theorem quartic_prescribed_ascending_cycle {ε : ℝ} (ep : 0<ε) (small : ε≤1/100) :
    ∃ A : AscendingMark quarticCrest ε (1/2) (1/4) 1,
      7/16≤A.height ∧ A.height≤1/2+Real.sqrt ε/2 ∧
      lowerHit (field quarticCrest ε) 1 A.height=lowerHit (field quarticCrest ε) (-1) A.height ∧
      ∃ O, Hilbert16Target.PeriodicOrbit (field quarticCrest ε) O ∧ O∩upperAxis={axis A.height} := by
  have dvd : X^2∣quarticCrest := ⟨C 2-X^2,by dsimp [quarticCrest]; ring⟩
  have smallRoot : Real.sqrt ε≤1/10 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [small])
  have early (s : ℝ) (x : ℝ) (hx : x∈Icc 0 s) : quarticCrest.eval x≤2*s^2 := by
    rw [crest_eval]
    nlinarith only [pow_le_pow_left₀ hx.1 hx.2 2,sq_nonneg (x^2)]
  have even (x : ℝ) : quarticCrest.eval (-x)=quarticCrest.eval x := by simp only [crest_eval]; ring
  have val : quarticCrest.eval (1/2)=7/16 := by norm_num [crest_eval]
  obtain ⟨A,bound⟩ := ascending_mark (R := 1) (a := 1/2) (r := 1) (l := 1/4) (M := 1/2) (K := 1/8)
    dvd ep (by norm_num) (by norm_num) (by norm_num) (by norm_num [crest_eval])
    (fun x hx => (early (1/2) x hx).trans (by norm_num))
    (by norm_num [crest_eval]; linarith only [smallRoot])
    (fun x hx => by rw [even]; exact (early (1/4) x hx).trans (by norm_num))
    (by norm_num [crest_eval]; linarith only [smallRoot])
    (by norm_num [crest_eval]; linarith only [smallRoot])
  have mirror := A.right.reflect_even even
  exact ⟨A,val ▸ A.lower_launch,by linarith only [bound],(lowerHit_eq mirror).symm,
    periodicOrbit_of_halves (by norm_num [crest_eval]) A.right mirror⟩

end SparseLienard.Examples
