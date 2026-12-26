module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.PhysicalSignLists
public import SparseLienard.PreparedBalance
public import SparseLienard.AlternatingCycles

public section

/-! A single exact tail balance for the literal preparation of the local
block. The six ordinary brackets already give six isolated physical
cycles; the other two lists are comparisons of incoming trajectories. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Hilbert16Target
open scoped Topology
set_option maxRecDepth 14000

theorem isolated_low_data {n : ℕ} (hn : 0<n) (j : Fin 4) :
    (∀ i∈(evenPoly n).support, 2*(129*n) ≤ i) ∧
    (∀ i∈(oddPoly n j).support, 2*(129*n)-1 ≤ i) ∧ (evenPoly n).coeff (2*(129*n))=1 := by
  obtain ⟨es,os⟩ := isolated_support (show j.val≤3 by omega) hn
  have deg : e n+2=2*(129*n) := by dsimp [e]; omega
  refine ⟨fun i mem => ?_,fun i mem => ?_,?_⟩
  · rw [es] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega
  · rw [os] at mem; simp only [Finset.mem_insert,Finset.mem_singleton] at mem; omega
  · simp [evenPoly,shiftedProfile,Fin.sum_univ_three,evenCoeff,evenOffset,deg,C_mul_X_pow_eq_monomial,coeff_monomial]

attribute [local irreducible] evenPoly oddPoly slopePoly incomingHit preparedPolynomial

/-- All three raw sign lists belong to the same exactly balanced field.
For the six ordinary brackets the witnesses include the isolated images
of actual periodic solutions and their distinct upper-axis marks. -/
theorem balanced_isolated_six_six_four :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ b : ℝ, 0<b → ∃ B>0, ∀ᶠ A : ℝ in atTop,
        let m := 129*n
        let a := preparedBalance (evenPoly n) (oddPoly n j) m A b
        let P := preparedPolynomial (evenPoly n) (oddPoly n j) m A b a
        let y := fun i => A^(258*n)*H i
        |a|≤B ∧ (∀ v, ordinaryLimit (preparedPolynomial (evenPoly n) (oddPoly n j) m A b v) 1 1 =
            ordinaryLimit (preparedPolynomial (evenPoly n) (oddPoly n j) m A b v) 1 (-1) ↔ v=a) ∧
        ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) ∧
        (∀ i, ∃ op om ip im : ℝ,
          Nonempty (HalfFlight (field P 1) 1 (y i) op) ∧ Nonempty (HalfFlight (field P 1) (-1) (y i) om) ∧
          PhysicalIncomingMark P 1 (y i) ip ∧ PhysicalIncomingMark P (-1) (y i) im ∧
          0<(-1:ℝ)^i.val*(om-op) ∧ 0<(-1:ℝ)^i.val*(ip-im)) ∧
        (∀ i : Fin 5, ∃ ip im : ℝ, PhysicalIncomingMark P 1 (-(A^(258*n)*(depthNode i)^n)) ip ∧
          PhysicalIncomingMark P (-1) (-(A^(258*n)*(depthNode i)^n)) im ∧ 0<(-1:ℝ)^i.val*(ip-im)) ∧
        ∃ O : Fin 6 → Set Plane, Function.Injective O ∧ ∀ i, PeriodicOrbit (field P 1) (O i) ∧
          IsolatedOrbit (field P 1) (O i) ∧ ∃ v∈Ioo (y i.castSucc) (y i.succ), O i∩upperAxis={axis v} := by
  filter_upwards [prepared_isolated_six_six_four,eventually_gt_atTop (0:ℕ)] with n signs hn
  intro on j
  obtain ⟨D,all⟩ := signs on
  obtain ⟨H,inc,pos,_,_,_,tests⟩ := all j
  refine ⟨H,inc,pos,fun b bp => ?_⟩
  have hj : j.val≤3 := by omega
  obtain ⟨el,ql,ec⟩ := isolated_low_data hn j
  obtain ⟨even,odd⟩ := isolated_parity hn hj
  have ep := fun (x : ℝ) (hp : 0<x) => evenPoly_pos n hp
  have dq := (isolated_depth_data hn hj).1.trans_eq (isolated_even_degree_leading hn).1.symm
  have hm : 2≤129*n := by omega
  have cp := ec.symm ▸ (zero_lt_one : (0:ℝ)<1)
  obtain ⟨_,_,B,Bp,balanced⟩ := prepared_balance_limit hm ((by decide : Odd 129).mul on) el ql cp ep dq even odd b
  refine ⟨B,Bp,?_⟩
  filter_upwards [balanced,tests b B bp Bp.le,eventually_gt_atTop (0:ℝ)] with A bal atA ap
  dsimp only
  let a := preparedBalance (evenPoly n) (oddPoly n j) (129*n) A b
  let P := preparedPolynomial (evenPoly n) (oddPoly n j) (129*n) A b a
  let y := fun i => A^(258*n)*H i
  have equal : ordinaryLimit P 1 1=ordinaryLimit P 1 (-1) := (bal.2 a).mpr rfl
  obtain ⟨positive,negative⟩ := atA a bal.1
  have raw (i : Fin 7) : ∃ op om ip im : ℝ,
      Nonempty (HalfFlight (field P 1) 1 (y i) op) ∧ Nonempty (HalfFlight (field P 1) (-1) (y i) om) ∧
      PhysicalIncomingMark P 1 (y i) ip ∧ PhysicalIncomingMark P (-1) (y i) im ∧
      0<(-1:ℝ)^i.val*(om-op) ∧ 0<(-1:ℝ)^i.val*(ip-im) := by
    obtain ⟨op,om,ip,im,OP,OM,IP,IM,_,_,use⟩ := positive i
    exact ⟨op,om,ip,im,OP,OM,IP,IM,use equal⟩
  obtain ⟨dvd,flights⟩ := prepared_all_flights hm el ql cp ep dq even odd ap b a
  refine ⟨bal.1,bal.2,equal,raw,negative,isolated_cycles_of_alternating dvd zero_lt_one y
    (fun i j ij => mul_lt_mul_of_pos_left (inc ij) (pow_pos ap _)) (fun i => mul_pos (pow_pos ap _) (pos i)) flights ?_⟩
  intro i
  obtain ⟨op,om,_,_,OP,OM,_,_,s,_⟩ := raw i
  rwa [lowerHit_eq OM.some,lowerHit_eq OP.some]

end SparseLienard.R48Valley
