import SparseLienard.BalancedDepthTests
import SparseLienard.R48Valley.SecondNewCycles

/-! The five old depths and the five new depths of the second insertion.
The indices of the two ordered lists refer to different radial scales. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 450000
attribute [local irreducible] evenPoly oddPoly

theorem second_depth_integral_tests :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4,
      let E := evenPoly n
      let Q := oddPoly n j
      let D := fun i => (depthNode i)^n
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff (n+3) S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff (n+3) 0 S
        let V := fun i => S^(e (n+3)+2)*(E.leadingCoeff*(depthNode i)^(n+3))
        let J := depthIntegral F.eval G.eval
        (∀ i l, D i<V l) ∧ StrictMono V ∧ (∀ i, 0<(-1:ℝ)^i.val*J (D i)) ∧
          ∀ i, 0<((-1:ℝ)^i.val*(Q.leadingCoeff/|Q.leadingCoeff|))*J (V i) := by
  obtain ⟨N,step⟩ := sewn_depth_tests.exists_forall_of_atTop
  filter_upwards [local_depth_sign_list,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n old large hn
  intro on j
  obtain ⟨prep,de,dq⟩ := isolated_preparation_profile hn on j
  let E := evenPoly n
  let Q := oddPoly n j
  let D := fun i => (depthNode i)^n
  have er : E.eraseLead.natDegree<e (n+3)+2 := by have := E.eraseLead_natDegree_le; change E.natDegree=_ at de; omega
  have qr : Q.eraseLead.natDegree<e (n+3)+1 := by have := Q.eraseLead_natDegree_le; change Q.natDegree=_ at dq; omega
  have nz : Q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (fun zero => by change Q.natDegree=_ at dq; simp [zero] at dq)
  have evalOld (P : ℝ[X]) (k : ℕ) (eq : P.natDegree=k) :
      (fun x => P.eraseLead.eval x+P.leadingCoeff*x^k)=P.eval := by
    subst k
    funext x
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using congrArg (Polynomial.eval x) P.eraseLead_add_C_mul_X_pow
  have ee := evalOld E _ de
  have qq := evalOld Q _ dq
  have nonneg (r : ℝ) (rp : 0≤r) : 0≤E.eraseLead.eval r+E.leadingCoeff*r^(e (n+3)+2) := by
    rw [congrFun ee r]
    rcases rp.eq_or_lt with eq|lt
    · exact eq ▸ prep.axis_data.1.ge
    · exact (prep.positive r lt).le
  have next := step (n+3) (by omega) 0 5 E.eraseLead Q.eraseLead E.leadingCoeff Q.leadingCoeff
    er (by simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] using qr) prep.leading nz nonneg D
    (fun i => pow_pos (depthNode_positive i) n)
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,ee,qq] at next
  filter_upwards [next] with S data
  dsimp only
  rw [insertedEvenPoly_eval,insertedOddPoly_eval]
  refine ⟨data.2.2.1,data.2.1,fun i => ?_,data.2.2.2⟩
  let J := depthIntegral E.eval Q.eval (D i)
  have sign : 0<(-1:ℝ)^i.val*J := old j i
  have jn : J≠0 := fun eq => by rw [eq,mul_zero] at sign; exact sign.false
  have same := data.1 i jn
  apply pos_of_mul_pos_right (a := J^2) _ (sq_nonneg J)
  linarith only [mul_pos sign same]

end SparseLienard.R48Valley
