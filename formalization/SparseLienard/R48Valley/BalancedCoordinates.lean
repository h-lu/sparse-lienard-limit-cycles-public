import SparseLienard.InsertionDilation
import SparseLienard.R48Valley.SecondInsertion

/-! The R06 physical coordinates and the R07 final dilation describe
exactly the same polynomial if the second insertion radius is T*S. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial

theorem joint_balance_coordinates {E Q : ℝ[X]} {n m : ℕ} (de : E.natDegree=e n+2)
    (dq : Q.natDegree=e n+1) {T b : ℝ} (tp : 0<T) (bp : 0<b) (S : ℝ) :
    let F := insertedEvenPoly E.eraseLead E.leadingCoeff n S
    let G := insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S
    preparedPolynomial F G m T b (preparedBalance F G m T b)=
      nextBalancedField (rescaled E T (T^(2*m))) (rescaled Q T (b*T^(2*m-1))) n m (T*S) := by
  let M := T^(2*m)
  let N := b*T^(2*m-1)
  have ev := rescaled_scaledBlock E evenOffset (evenCoeff (η n)) tp.ne' (pow_ne_zero _ tp.ne' : M≠0) S
  have od := rescaled_scaledBlock Q (oddOffset 0) (oddCoeff (q n)) tp.ne' (mul_ne_zero bp.ne' (pow_ne_zero _ tp.ne') : N≠0) S
  simp only [natDegree_rescaled _ tp.ne' (pow_ne_zero _ tp.ne' : M≠0),de] at ev
  simp only [natDegree_rescaled _ tp.ne' (mul_ne_zero bp.ne' (pow_ne_zero _ tp.ne') : N≠0),dq] at od
  dsimp only [preparedPolynomial,preparedBalance,nextBalancedField,insertedEvenPoly,insertedOddPoly]
  simp only [map_zero,zero_mul,add_zero,Nat.mul_zero,ev,od]

end SparseLienard.R48Valley
