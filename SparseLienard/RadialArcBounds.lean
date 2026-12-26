module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MovingDescentAction

public section

/-! Bounds for the radial action on an interval with prescribed endpoint levels. -/
noncomputable section
namespace SparseLienard
open Set Polynomial MeasureTheory

/-- Weighted Cauchy--Schwarz for the radial action, including an axis endpoint. -/
theorem radial_action_lower (P g : ℝ[X]) (jet : ∀ r, r*g.eval r=P.derivative.eval r)
    {a b : ℝ} (an : 0≤a) (ab : a<b) :
    2*(P.eval b-P.eval a)^2≤(b^2-a^2)*slopeIntegral g g a b := by
  let k := 2*(P.eval b-P.eval a)/(b^2-a^2)
  have den : 0<b^2-a^2 := by nlinarith only [mul_pos (sub_pos.mpr ab) (show 0<b+a by linarith)]
  have nn : 0≤∫ r in a..b, r*(g.eval r-k)^2 := intervalIntegral.integral_nonneg ab.le
    (fun r hr => mul_nonneg (an.trans hr.1) (sq_nonneg _))
  let A := C (2*k)*P
  let B := C (k^2/2)*X^2
  have da (r : ℝ) : A.derivative.eval r=2*k*(r*g.eval r) := by simp [A,jet]
  have db (r : ℝ) : B.derivative.eval r=k^2*r := by simp [B]; ring
  have F := A.derivative.continuous.intervalIntegrable (μ := volume) a b
  have G := B.derivative.continuous.intervalIntegrable (μ := volume) a b
  have I : IntervalIntegrable (fun r => r*g.eval r*g.eval r) volume a b :=
    ((continuous_id.mul g.continuous).mul g.continuous).intervalIntegrable a b
  have eq : (∫ r in a..b, r*(g.eval r-k)^2)=slopeIntegral g g a b-(A.eval b-A.eval a)+(B.eval b-B.eval a) := by
    unfold slopeIntegral
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => A.hasDerivAt r) F,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => B.hasDerivAt r) G,
      ← intervalIntegral.integral_sub I F,← intervalIntegral.integral_add (I.sub F) G]
    apply intervalIntegral.integral_congr
    intro r _; dsimp only; rw [da,db]; ring
  rw [eq] at nn
  simp only [A,B,eval_C_mul,eval_pow,eval_X] at nn
  dsimp only [k] at nn
  field_simp [den.ne'] at nn
  nlinarith only [nn]

/-- A pointwise affine upper bound for the radial slope integrates exactly
between the two endpoint heights. -/
theorem radial_action_upper (P g : ℝ[X]) (jet : ∀ r, r*g.eval r=P.derivative.eval r)
    {a b M c : ℝ} (ab : a≤b) (rising : ∀ r∈Icc a b, 0≤P.derivative.eval r)
    (bound : ∀ r∈Icc a b, g.eval r≤M*(2*P.eval r+c)) :
    slopeIntegral g g a b≤M*(P.eval b^2-P.eval a^2+c*(P.eval b-P.eval a)) := by
  let A := C M*(P^2+C c*P)
  have cmp := intervalIntegral.integral_mono_on (μ := volume) ab
    (((continuous_id.mul g.continuous).mul g.continuous).intervalIntegrable (μ := volume) a b)
    (A.derivative.continuous.intervalIntegrable (μ := volume) a b) (fun r hr => by
      change r*g.eval r*g.eval r≤A.derivative.eval r
      rw [jet]
      calc
        _ ≤ P.derivative.eval r*(M*(2*P.eval r+c)) := mul_le_mul_of_nonneg_left (bound r hr) (rising r hr)
        _ = _ := by simp [A,derivative_pow]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => A.hasDerivAt r) (A.derivative.continuous.intervalIntegrable (μ := volume) a b)] at cmp
  calc
    _ ≤ A.eval b-A.eval a := cmp
    _ = _ := by simp [A]; ring

end SparseLienard
