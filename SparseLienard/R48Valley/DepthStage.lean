module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Counts
public import SparseLienard.OrderedSignLists
public import SparseLienard.R48Valley.FirstDepthBlock
public import SparseLienard.R48Valley.SecondNewCycles

@[expose] public section

/-! Data carried by the negative-depth induction of Lemma 4.1. It uses
the prefix actually prescribed in (4.1), including its lowest odd power. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 600000
attribute [local irreducible] evenPoly oddPoly slopePoly

structure DepthStage (n : ℕ) (j : Fin 4) (L : ℕ) (E Q : ℝ[X]) : Prop where
  profile : PreparationProfile E Q (129*n)
  even_degree : E.natDegree=e (n+3*L)+2
  odd_degree : Q.natDegree=e (n+3*L)+1
  unit_even : E.coeff (2*(129*n))=1
  unit_odd : Q.coeff (2*(129*n)-1)=1
  leading_sign : 0<(-1:ℝ)^j.val*Q.leadingCoeff
  support : insert (129*n) (E.support∪Q.support)=(preparedDegrees n j L).toFinset
  critical : Nonempty (CriticalPortrait E (2*L))
  depths : ∃ H : Fin (j.val+4*L+1) → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
    ∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (H i)

private theorem first_even_rescaled (n : ℕ) {S : ℝ} (sp : 0<S) :
    insertedEvenPoly 0 1 n S=rescaled (evenPoly n) S (S^(e n+2)) := by
  apply Polynomial.funext; intro x
  rw [congrFun (insertedEvenPoly_eval ..) x,eval_rescaled,evenPoly_eval]
  simp only [insertedEven,insertedProfile,eval_zero,zero_add,one_mul,div_pow]
  field_simp

theorem first_signed_stage : ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, ∃ E Q : ℝ[X], DepthStage n j 1 E Q ∧ PositiveValleyStage E Q (j.val+6) := by
  filter_upwards [first_inserted_signed_data,physical_landing,eventually_gt_atTop (0:ℕ)] with n first geom hn
  intro on j
  obtain ⟨D⟩ := geom
  obtain ⟨O,_⟩ := D.first_portrait hn
  let d := 258*n
  let m := 129*n
  have hd : 2*m=d := by dsimp [d,m]; omega
  have ed : e n+2=d := by dsimp [d,e]; omega
  have hj := j.isLt
  obtain ⟨E,Q,h,v,positive,es,qs,low,sign,⟨S,sp,eq⟩,hi,hp,vi,apart,old,new⟩ := first j
  obtain ⟨H,ord,pos,depths⟩ := splice_alternating_tests (k := 4) hi vi hp apart old new
  have ef : E=rescaled (evenPoly n) S (S^d) := eq.trans (by simpa only [ed] using first_even_rescaled n sp)
  obtain ⟨base,de,_⟩ := isolated_preparation_profile hn on j
  have power := pow_pos sp d
  have evenP := base.dilate sp power (one_ne_zero : (1:ℝ)≠0)
  have degE : E.natDegree=e (n+3)+2 := by rw [ef,natDegree_rescaled _ sp.ne' power.ne']; exact de
  have ec : E.coeff (2*m)=1 := by
    rw [ef,coeff_rescaled,(isolated_low_data hn j).2.2,one_mul,hd,inv_pow,mul_inv_cancel₀ power.ne']
  have oddData {k : ℕ} (mem : k∈Q.support) : k%2=1 ∧ d-1≤k ∧ k≤d+773 := by
    rw [qs] at mem
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] at mem
    dsimp only [d]
    rcases mem with ⟨i,eq'⟩|eq'|eq'
    · have := i.isLt; omega
    · omega
    · omega
  have upper : Q.natDegree≤d+773 := natDegree_le_iff_coeff_eq_zero.mpr fun k big =>
    notMem_support_iff.mp (fun mem => big.not_ge (oddData mem).2.2)
  have degQ : Q.natDegree=d+773 := le_antisymm upper (le_natDegree_of_mem_supp _ (by rw [qs]; simp [d]))
  have oq (x : ℝ) : Q.eval (-x)= -Q.eval x := by
    simpa only [neg_one_mul] using eval_neg_of_support_sign (s := -1)
      (fun k mem => (Nat.odd_iff.mpr (oddData mem).1).neg_one_pow) x
  have P : PreparationProfile E Q m := ⟨base.seed_min,base.seed_odd,ef ▸ evenP.even_low,
    fun k mem => hd ▸ (oddData mem).2.1,ec.symm ▸ zero_lt_one,ef ▸ evenP.positive,
    by rw [degQ,degE]; dsimp [d,e]; omega,ef ▸ evenP.leading,ef ▸ evenP.even_eval,oq⟩
  refine ⟨E,Q,?_,positive⟩
  refine ⟨P,by simpa only [Nat.mul_one] using degE,?_,ec,hd ▸ low,sign,?_,
    ⟨(O.dilate sp power).changePolynomial ef.symm⟩,H,ord,pos,depths⟩
  · rw [degQ]; dsimp [d,e]; omega
  · rw [es,qs]
    ext k
    fin_cases j <;> simp [preparedDegrees,prefixDegrees,blockDegree,extra,Fin.exists_fin_succ] <;> omega

theorem first_depth_stage : ∀ᶠ n : ℕ in atTop, Odd n → ∀ j : Fin 4, ∃ E Q : ℝ[X], DepthStage n j 1 E Q := by
  filter_upwards [first_signed_stage] with n first
  intro on j
  obtain ⟨E,Q,depth,_⟩ := first on j
  exact ⟨E,Q,depth⟩

end SparseLienard.R48Valley
