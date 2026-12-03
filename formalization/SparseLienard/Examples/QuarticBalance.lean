import SparseLienard.SeedBalanceSign

/-! A quartic with a cubic bias and an exactly computable physical balance. -/
noncomputable section
namespace SparseLienard.Examples
open Polynomial

theorem quartic_balance_minus_two {ε : ℝ} (he : 0<ε) (a : ℝ) :
    ordinaryLimit ((X^4+C 2*X^3)+C a*X^3) ε 1=ordinaryLimit ((X^4+C 2*X^3)+C a*X^3) ε (-1) ↔ a= -2 := by
  let E : ℝ[X] := X^4
  have dvd : X^2∣E := pow_dvd_pow X (by decide : 2≤4)
  have ev (x : ℝ) : E.eval (-x)=E.eval x := by simp only [E,eval_pow,eval_X,Even.neg_pow (by decide : Even 4)]
  have tail (x : ℝ) (_ : (1:ℝ)≤x) : 1*x^(4:ℝ)≤E.eval x := by simp only [Real.rpow_ofNat,E,eval_pow,eval_X,one_mul,le_refl]
  have zero := ordinaryGap_even dvd he zero_lt_one (by norm_num : (2:ℝ)<4) ev tail
  have order := (odd_ordinary_gap_continuous_strictMono (m := 3) dvd he zero_lt_one (by norm_num : (2:ℝ)<4)
    (by decide) (by norm_num) (by decide) tail (by simpa only [ev] using tail)).2
  have base : ordinaryGap (E+C 0*X^3) ε=0 := by simpa using zero
  have combine : ((X^4+C 2*X^3)+C a*X^3)=(E+C (2+a)*X^3) := by rw [map_add]; dsimp [E]; ring
  rw [combine]
  constructor
  · intro eq
    have z : ordinaryGap (E+C (2+a)*X^3) ε=0 := sub_eq_zero.mpr eq
    have sum : 2+a=0 := order.injective (z.trans base.symm)
    linarith
  · rintro rfl
    apply sub_eq_zero.mp
    change ordinaryGap (E+C (2+ -2)*X^3) ε=0
    simpa only [add_neg_cancel] using base

end SparseLienard.Examples
