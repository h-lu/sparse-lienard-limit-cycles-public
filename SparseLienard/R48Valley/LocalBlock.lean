module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.InsertedPolynomials
public import SparseLienard.R48Valley.PositiveLists
public import SparseLienard.R48Valley.SimpleExtrema
public import SparseLienard.R48Valley.LowDepth
public import SparseLienard.R48Valley.DepthSewing

@[expose] public section

/-! Lemma 3.3 and simultaneous transplantation of its five depth
tests in the insertion step of Lemma 4.1. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000

def depthNode : Fin 5 → ℝ := ![1/2,2/3,7/8,3/2,4]

theorem depthNode_positive (i : Fin 5) : 0<depthNode i := by fin_cases i <;> norm_num [depthNode]
theorem depthNodes_ordered {n : ℕ} (hn : 0<n) : StrictMono (fun i => (depthNode i)^n) := by
  have inc : StrictMono depthNode := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> norm_num [depthNode]
  intro i k ik; exact pow_lt_pow_left₀ (inc ik) (depthNode_positive i).le hn.ne'

theorem isolated_support {j n : ℕ} (hj : j≤3) (hn : 0<n) :
    let d := 258*n
    ((evenPoly n).support={d,d+516,d+774}) ∧
    ((oddPoly n j).support={d-1+2*j,d-1+2*j+258,d+774-1}) := by
  have es : insertedEvenPoly 0 1 n 1=evenPoly n := by
    simp [insertedEvenPoly,scaledBlock,evenPoly,shiftedProfile]
  have os : insertedOddPoly 0 1 n j 1=oddPoly n j := by
    simp [insertedOddPoly,scaledBlock,oddPoly,shiftedProfile]
  simpa only [es,os,support_zero,Finset.empty_union] using inserted_pair_support hn hj
    (P := 0) (Q := 0) (by simp) (by simp) (α := 1) (β := 1) (S := 1) one_ne_zero one_ne_zero one_ne_zero

attribute [local irreducible] evenPoly oddPoly slopePoly

theorem local_depth_sign_list : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4, ∀ i : Fin 5,
    0<(-1:ℝ)^i.val*depthIntegral (evenPoly n).eval (oddPoly n j).eval ((depthNode i)^n) := by
  filter_upwards [four_depth_changes] with n good
  intro j i
  obtain ⟨a,b,c,d,e'⟩ := good j
  fin_cases i
  · simpa [depthNode] using a
  · simpa [depthNode] using b
  · simpa [depthNode] using c
  · simpa [depthNode,show (-1:ℝ)^3 = -1 by norm_num] using d
  · simpa [depthNode,show (-1:ℝ)^4 = 1 by norm_num] using e'

/-- One degree threshold for all the quantifiers of the local lemma.
The height tests are on the branch-inverse action formulas, and the
depth tests integrate the literal profile over the entire positive ray. -/
theorem isolated_valley_six_six_four : ∀ᶠ n : ℕ in atTop, ∃ D : Landing n,
    (∀ r>0, 0<(evenPoly n).eval r) ∧
    (∀ r>0, (evenPoly n).derivative.eval r=0 ↔ r=D.p ∨ r=D.c) ∧
    (evenPoly n).derivative.derivative.eval D.p<0 ∧ 0<(evenPoly n).derivative.derivative.eval D.c ∧
    StrictMono (fun i => (depthNode i)^n) ∧ ∀ j : Fin 4,
      (∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧ ∀ i,
        let V := oneValleyVariations (evenPoly n) (slopePoly n) (oddPoly n j) D.p D.c (H i)
        0<(-1:ℝ)^i.val*V.1 ∧ 0<(-1:ℝ)^i.val*V.2) ∧
      ∀ i, 0<(-1:ℝ)^i.val*depthIntegral (evenPoly n).eval (oddPoly n j).eval ((depthNode i)^n) := by
  filter_upwards [six_six_variation_changes,local_depth_sign_list,eventually_gt_atTop (0:ℕ)] with n both depths hn
  obtain ⟨D,tests⟩ := both
  obtain ⟨critical,mx,mn⟩ := D.simple_extrema hn
  exact ⟨D,fun _ => evenPoly_pos n,critical,mx,mn,depthNodes_ordered hn,fun j => ⟨tests j,depths j⟩⟩

/-- An arbitrary finite old list and the five signed local tests survive
on the same inserted pair for every sufficiently large scale. -/
theorem sewn_depth_tests : ∀ᶠ n : ℕ in atTop, ∀ (j : Fin 4) (m : ℕ) (P Q : ℝ[X]) (α β : ℝ),
    P.natDegree<e n+2 → Q.natDegree<e n+(1+2*j.val) → 0<α → β≠0 →
    (∀ r≥0, 0≤P.eval r+α*r^(e n+2)) → ∀ (h : Fin m → ℝ), (∀ i, 0<h i) →
    let d := e n+2
    let J₀ := depthIntegral (fun r => P.eval r+α*r^d) (fun r => Q.eval r+β*r^(e n+(1+2*j.val)))
    ∀ᶠ S : ℝ in atTop,
      let J := depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S)
      let H := fun i => S^d*(α*(depthNode i)^n)
      (∀ i, J₀ (h i)≠0 → 0<J₀ (h i)*J (h i)) ∧ StrictMono H ∧
      (∀ i l, h i<H l) ∧ ∀ i, 0<(-1:ℝ)^i.val*(β/|β|)*J (H i) := by
  filter_upwards [local_depth_sign_list,eventually_gt_atTop (0:ℕ)] with n signs hn
  intro j m P Q α β de dq ap bn old h hp
  have z := simultaneous_depth_transport hn (show j.val≤3 by omega) de dq ap bn old h hp
    (fun i => (depthNode i)^n) (fun i => pow_pos (depthNode_positive i) n)
  filter_upwards [z,eventually_gt_atTop (0:ℝ)] with S tr sp
  dsimp only at tr ⊢
  refine ⟨tr.1,fun i k ik => mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (depthNodes_ordered hn ik) ap) (pow_pos sp _),
    tr.2.2,?_⟩
  intro i
  let a := depthIntegral (evenPoly n).eval (oddPoly n j).eval ((depthNode i)^n)
  let J := depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S) (S^(e n+2)*(α*(depthNode i)^n))
  have pos : 0<(-1:ℝ)^i.val*a := signs j i
  have nz : a≠0 := fun eq => by rw [eq,mul_zero] at pos; exact pos.false
  have other : 0<(β/|β| *a)*J := tr.2.1 i nz
  apply pos_of_mul_pos_right (a := a^2) _ (sq_nonneg a)
  change 0<a^2*((-1:ℝ)^i.val*(β/|β|)*J)
  linarith only [mul_pos pos other]

end SparseLienard.R48Valley
