import SparseLienard.SubleadingTail
import SparseLienard.R48Valley.BoundedInsertion
import SparseLienard.R48Valley.PolynomialData

/-! After the first valley the odd leading degree is d-1. The updated
classical fields on both sides have one lower power estimate independent
of the insertion scale, for arbitrary fixed odd strength and lower seed. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000

theorem inserted_field_power_tail {n : ℕ} (hn : 0<n) {P Q R : ℝ[X]} {α : ℝ}
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+1) (dr : R.natDegree<e n+2)
    (ap : 0<α) (β t : ℝ) {σ : ℝ} (side : σ=1 ∨ σ= -1) :
    ∃ c>0, ∃ K≥(1:ℝ), ∀ x≥K, ∀ S>0,
      c*x^(e n+2) ≤ (insertedEvenPoly P α n S+C t*insertedOddPoly Q β n 0 S+R).eval (σ*x) := by
  let d := e n+2
  let p := e n+1
  let T := P+C t*Q+R
  let L := T.comp (C σ*X)
  have low : T.natDegree<d := (natDegree_add_le ..).trans_lt (max_lt
    ((natDegree_add_le ..).trans_lt (max_lt de ((natDegree_C_mul_le ..).trans_lt (dq.trans (by omega))))) dr)
  have deg : L.natDegree<d := by
    have sn : σ≠0 := by rcases side with rfl|rfl <;> norm_num
    simpa [L,natDegree_comp,natDegree_C_mul sn] using low
  let m := η n/36
  let A := fun z => evenShape (η n) (z^258)
  let B := oddShape (q n) 0
  let w := fun z : ℝ => 1+z^774
  have eta := η_pos n
  have mp : 0 < m := div_pos eta (by norm_num)
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have q0 : 0≤q n := pow_nonneg (by norm_num : (0:ℝ)≤3/4) _
  have q1 : q n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  have eq (x S : ℝ) : (insertedEvenPoly P α n S+C t*insertedOddPoly Q β n 0 S+R).eval (σ*x)=
      L.eval x+α*x^d*A (x/S)+(t*β*σ)*x^p*B (x/S) := by
    have ed : Even (e n+2) := ⟨129*n,by dsimp [e]; omega⟩
    have od : Odd (e n+1) := ⟨129*n-1,by dsimp [e]; omega⟩
    simp only [eval_add,eval_mul,eval_C,congrFun (insertedEvenPoly_eval P α n S),
      congrFun (insertedOddPoly_eval Q β n 0 S),insertedEven,insertedOdd,insertedProfile,
      Nat.mul_zero,Nat.add_zero,L,T,eval_comp,eval_X,A,B,d,p]
    rcases side with rfl|rfl
    · simp only [one_mul,mul_one]; ring
    · simp only [neg_one_mul,mul_neg_one,ed.neg_pow,od.neg_pow,neg_div,Even.neg_pow (by decide : Even 258)]
      simp only [oddShape,Nat.mul_zero,Nat.sub_zero,Even.neg_pow (by decide : Even 258),Even.neg_pow (by decide : Even 774)]
      ring
  have bounded := subleading_shape_tail (a := α) (m := m) (b := 5) (A := A) (B := B) (w := w) deg
    (show p<d by dsimp [p,d]; omega) ap mp (t*β*σ)
    (fun z zp => by dsimp [w]; linarith [pow_nonneg zp 774])
    (fun z zp => by simpa only [A,w,← pow_mul] using evenShape_lower eta η1 (pow_nonneg zp 258))
    (fun z zp => oddShape_upper q0 q1 0 zp)
  obtain ⟨K,all⟩ := ((eventually_ge_atTop (1:ℝ)).and bounded).exists_forall_of_atTop
  exact ⟨α*m/4,by positivity,K,(all K le_rfl).1,fun x hx S sp => (all x hx).2 S sp |>.trans_eq (eq x S).symm⟩

end SparseLienard.R48Valley
