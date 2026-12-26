module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialInsertion
public import SparseLienard.R48Valley.DepthInsertion

@[expose] public section

/-! Literal coefficients and exact supports after one separated insertion. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Finset

def insertedEvenPoly (P : ℝ[X]) (α : ℝ) (n : ℕ) (S : ℝ) :=
  scaledBlock P α (e n+2) evenOffset (evenCoeff (η n)) S
def insertedOddPoly (Q : ℝ[X]) (β : ℝ) (n j : ℕ) (S : ℝ) :=
  scaledBlock Q β (e n+(1+2*j)) (oddOffset j) (oddCoeff (q n)) S

theorem insertedEvenPoly_eval (P : ℝ[X]) (α : ℝ) (n : ℕ) (S : ℝ) :
    (insertedEvenPoly P α n S).eval=insertedEven P α n S := by
  have eq : (fun t : ℝ => ∑ i, evenCoeff (η n) i*t^(evenOffset i))=
      (fun t => evenShape (η n) (t^258)) := by
    funext t; simp [Fin.sum_univ_three,evenCoeff,evenOffset,evenShape]; ring
  funext r; rw [insertedEvenPoly,scaledBlock_eval,eq]; rfl

theorem insertedOddPoly_eval (Q : ℝ[X]) (β : ℝ) (n j : ℕ) (S : ℝ) :
    (insertedOddPoly Q β n j S).eval=insertedOdd Q β n j S := by
  have eq : (fun t : ℝ => ∑ i, oddCoeff (q n) i*t^(oddOffset j i))=oddShape (q n) j := by
    funext t; simp [Fin.sum_univ_three,oddCoeff,oddOffset,oddShape]; ring
  funext r; rw [insertedOddPoly,scaledBlock_eval,eq]; rfl

theorem inserted_pair_support {n j : ℕ} (hn : 0<n) (hj : j≤3) {P Q : ℝ[X]} {α β S : ℝ}
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j)) (an : α≠0) (bn : β≠0) (sn : S≠0) :
    let d := 258*n
    (insertedEvenPoly P α n S).support=P.support∪{d,d+516,d+774} ∧
    (insertedOddPoly Q β n j S).support=Q.support∪{d-1+2*j,d-1+2*j+258,d+774-1} := by
  have ei : Function.Injective evenOffset := by intro i k h; fin_cases i <;> fin_cases k <;> simp [evenOffset] at *
  have oi : Function.Injective (oddOffset j) := by intro i k h; fin_cases i <;> fin_cases k <;> simp [oddOffset] at * <;> omega
  have η1 : η n≤1 := pow_le_one₀ (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  have qp : 0<q n := pow_pos (by norm_num : (0:ℝ)<3/4) _
  have eno (i : Fin 3) : evenCoeff (η n) i≠0 := by fin_cases i <;> simp [evenCoeff]; linarith
  have ono (i : Fin 3) : oddCoeff (q n) i≠0 := by fin_cases i <;> norm_num [oddCoeff]; linarith
  rw [insertedEvenPoly,scaledBlock_support de ei an sn _ eno,insertedOddPoly,scaledBlock_support dq oi bn sn _ ono]
  constructor <;> apply congrArg _ <;> ext z <;> simp [Fin.exists_fin_succ,evenOffset,oddOffset,e] <;> omega

end SparseLienard.R48Valley
