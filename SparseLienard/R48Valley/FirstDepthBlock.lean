module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.LocalBlock
public import SparseLienard.MonomialPositiveTests
public import SparseLienard.R48Valley.PositiveStageInsertion
public import SparseLienard.R48Valley.LeadingInsertion

public section

/-! Start Lemma 4.1 with each of the four exact odd prefixes. One actual
inserted polynomial pair realizes the old and new signed depth lists. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial Finset
open scoped Topology
set_option maxRecDepth 8000

/-- The first inserted pair has its exact polynomial supports and its
two ordered depth lists. The last old test and the first new test both
have sign (-1)^j, so their union supplies j+4 changes. -/
theorem first_inserted_signed_data : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4,
    let d := 258*n
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+1) → ℝ) (v : Fin 5 → ℝ),
      PositiveValleyStage E Q (j.val+6) ∧ E.support={d,d+516,d+774} ∧
      Q.support=(Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val))∪{d-1+2*j.val+258,d+774-1} ∧
      Q.coeff (d-1)=1 ∧ 0<(-1:ℝ)^j.val*Q.leadingCoeff ∧
      (∃ S : ℝ, 0<S ∧ E=insertedEvenPoly 0 1 n S) ∧
      StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono v ∧ (∀ i l, h i<v l) ∧
      (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (h i)) ∧
      ∀ l, 0<(-1:ℝ)^(j.val+l.val)*depthIntegral E.eval Q.eval (v l) := by
  filter_upwards [sewn_depth_tests,positive_stage_insertion,eventually_gt_atTop (0:ℕ)] with n sewing insertTests hn
  intro j
  dsimp only
  have hj : j.val≤3 := by omega
  let d := 258*n
  let p := e n+(1+2*j.val)
  have de : e n+2=d := by dsimp [d,e]; omega
  have pp : 0<p := by dsimp [p]; omega
  have he : 6≤e n := by dsimp [e]; omega
  obtain ⟨b,R,b0,signs,inc,rp,Qdata⟩ := valley_prefix_tests he hj
  let Q : ℝ[X] := ∑ i : Fin (j.val+1), C (b i)*X^(e n+1+2*i.val)
  let h := fun i => (R i)^(e n+2)
  let top := Fin.last j.val
  let β := b top
  let I := Finset.univ.image (fun i : Fin (j.val+1) => e n+1+2*i.val)
  have qs : Q.support=I := Qdata.1
  have qc : Q.coeff p=β := by
    dsimp only [Q,β]
    simp only [finsetSum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial_apply]
    rw [Finset.sum_eq_single top]
    · simp [top,p,Nat.add_assoc]
    · intro i _ ne
      apply ite_eq_right; intro e'; apply ne; apply Fin.ext
      dsimp [top,p] at *; omega
    · simp
  have sig : 0<(-1:ℝ)^j.val*β := signs top
  have bn : β≠0 := fun eq => by rw [eq,mul_zero] at sig; exact sig.false
  have pin : p∈Q.support := mem_support_iff.mpr (qc ▸ bn)
  have qdeg : Q.natDegree=p := by
    apply le_antisymm _ (le_natDegree_of_mem_supp p pin)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k high; by_contra ne
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (qs ▸ (mem_support_iff.mpr ne : k∈Q.support))
    have := i.isLt; dsimp only [p] at high; omega
  have rem := Q.eraseLead_natDegree_le
  rw [qdeg] at rem
  have degQ : Q.eraseLead.natDegree<p := by omega
  have degE : (0:ℝ[X]).natDegree<e n+2 := by simp
  have βq : Q.leadingCoeff=β := by change Q.coeff Q.natDegree=β; rwa [qdeg]
  have oq : (fun r => Q.eraseLead.eval r+β*r^p)=Q.eval := by
    funext r
    have eq := congrArg (Polynomial.eval r) Q.eraseLead_add_C_mul_X_pow
    simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X,qdeg,βq] using eq
  have hpos (i) : 0<h i := pow_pos (rp i) _
  have oldtest (i) : 0<(-1:ℝ)^i.val*
      depthIntegral (fun r : ℝ => (0:ℝ[X]).eval r+1*r^(e n+2)) (fun r => Q.eraseLead.eval r+β*r^p) (h i) := by
    rw [oq]; simpa only [eval_zero,one_mul,zero_add] using (Qdata.2 i).2
  have sewn := sewing j (j.val+1) 0 Q.eraseLead 1 β degE degQ zero_lt_one bn
    (by intro x hx; simp [pow_nonneg hx]) h hpos
  have pair : Q.eraseLead+C β*X^p=Q := by simpa only [qdeg,βq] using Q.eraseLead_add_C_mul_X_pow
  have prefixMarks := monomial_positive_stage R inc rp (fun i => (Qdata.2 i).1)
  have initial : PositiveValleyStage ((0:ℝ[X])+C 1*X^(e n+2)) (Q.eraseLead+C β*X^p) j.val := by
    simpa only [pair,map_one,one_mul,zero_add] using prefixMarks
  have empty : Nonempty (CriticalPortrait ((0:ℝ[X])+C 1*X^(e n+2)) 0) := by
    rw [zero_add]; exact ⟨monomialPortrait 1 _⟩
  have positive := insertTests j 0 Q.eraseLead 1 β degE degQ zero_lt_one sig empty initial
  obtain ⟨S,sp,marks,old,mono,apart,fresh⟩ := ((eventually_gt_atTop (0:ℝ)).and (positive.and sewn)).exists
  let E₁ := insertedEvenPoly 0 1 n S
  let Q₁ := insertedOddPoly Q.eraseLead β n j S
  let J := depthIntegral E₁.eval Q₁.eval
  let v := fun i => S^(e n+2)*(1*(depthNode i)^n)
  have Jeq : J=depthIntegral (insertedEven 0 1 n S) (insertedOdd Q.eraseLead β n j S) := by
    dsimp only [J,E₁,Q₁]; rw [insertedEvenPoly_eval,insertedOddPoly_eval]
  obtain ⟨se,so⟩ := inserted_pair_support hn hj degE degQ one_ne_zero bn sp.ne'
  have ids : I=Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val) := by
    have e1 : e n+1=d-1 := by dsimp [e,d]; omega
    simp only [I,e1]
  have ptop : d-1+2*j.val=p := by dsimp [p,d,e]; omega
  have posOld i : 0<(-1:ℝ)^i.val*J (h i) := by
    let A := depthIntegral (fun r : ℝ => (0:ℝ[X]).eval r+1*r^(e n+2)) (fun r => Q.eraseLead.eval r+β*r^p) (h i)
    have good : 0<(-1:ℝ)^i.val*A := oldtest i
    have nz : A≠0 := fun eq => by rw [eq,mul_zero] at good; exact good.false
    have carry : 0<A*J (h i) := Jeq ▸ old i nz
    apply pos_of_mul_pos_right (a := A^2) _ (sq_nonneg A)
    linarith only [mul_pos good carry]
  have baseCoeff : Q.coeff (e n+1)=1 := by
    simp only [Q,finsetSum_coeff,C_mul_X_pow_eq_monomial,coeff_monomial_apply]
    rw [Finset.sum_eq_single (0:Fin (j.val+1))]
    · simpa using b0
    · intro i _ ne
      apply ite_eq_right
      intro eq
      exact ne (Fin.ext (by simp only [Fin.val_zero]; omega))
    · simp
  have lowQ : Q₁.coeff (d-1)=1 := by
    have old := inserted_odd_old_coeff hj qdeg S (k := d-1) (by rw [qdeg]; dsimp [p,d,e]; omega)
    rw [βq] at old
    exact old.trans ((show d-1=e n+1 by dsimp [d,e]; omega) ▸ baseCoeff)
  have leadQ := (inserted_odd_leading hj degQ bn sp).2
  have newSign : 0<(-1:ℝ)^j.val*Q₁.leadingCoeff := by
    change 0<(-1:ℝ)^j.val*(insertedOddPoly Q.eraseLead β n j S).leadingCoeff
    rw [leadQ,← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos sig (by norm_num)) (pow_pos sp _)
  refine ⟨E₁,Q₁,h,v,marks,by simpa only [support_zero,Finset.empty_union] using se,?_,lowQ,newSign,⟨S,sp,rfl⟩,
    fun i l il => pow_lt_pow_left₀ (inc il) (rp i).le (by omega),hpos,mono,apart,posOld,?_⟩
  · rw [show Q₁.support=Q.eraseLead.support∪{p,p+258,d+774-1} by simpa only [← ptop] using so,
      eraseLead_support,qdeg,qs,ids,ptop]
    have inI : p∈Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val) := ids ▸ qs ▸ pin
    ext k; by_cases eq : k=p <;> simp [eq,inI] <;> tauto
  · intro i
    have sgn : 0<(-1:ℝ)^j.val*(β/|β|) := by rw [← mul_div_assoc]; exact div_pos sig (abs_pos.mpr bn)
    have vsg : 0<(-1:ℝ)^i.val*(β/|β|)*J (v i) := Jeq ▸ fresh i
    rw [pow_add]
    apply pos_of_mul_pos_right (a := (β/|β|)^2) _ (sq_nonneg _)
    linarith only [mul_pos sgn vsg]

theorem first_inserted_depth_data : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4,
    let d := 258*n
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+1) → ℝ) (v : Fin 5 → ℝ),
      E.support={d,d+516,d+774} ∧
      Q.support=(Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val))∪{d-1+2*j.val+258,d+774-1} ∧
      Q.coeff (d-1)=1 ∧ 0<(-1:ℝ)^j.val*Q.leadingCoeff ∧
      (∃ S : ℝ, 0<S ∧ E=insertedEvenPoly 0 1 n S) ∧
      StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono v ∧ (∀ i l, h i<v l) ∧
      (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (h i)) ∧
      ∀ l, 0<(-1:ℝ)^(j.val+l.val)*depthIntegral E.eval Q.eval (v l) := by
  filter_upwards [first_inserted_signed_data] with n step
  intro j
  obtain ⟨E,Q,h,v,_,data⟩ := step j
  exact ⟨E,Q,h,v,data⟩

theorem first_inserted_depth_block : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 4,
    let d := 258*n
    ∃ (E Q : ℝ[X]) (h : Fin (j.val+1) → ℝ) (v : Fin 5 → ℝ),
      E.support={d,d+516,d+774} ∧
      Q.support=(Finset.univ.image (fun i : Fin (j.val+1) => d-1+2*i.val))∪{d-1+2*j.val+258,d+774-1} ∧
      (∃ S : ℝ, 0<S ∧ E=insertedEvenPoly 0 1 n S) ∧
      StrictMono h ∧ (∀ i, 0<h i) ∧ StrictMono v ∧ (∀ i l, h i<v l) ∧
      (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (h i)) ∧
      ∀ l, 0<(-1:ℝ)^(j.val+l.val)*depthIntegral E.eval Q.eval (v l) := by
  filter_upwards [first_inserted_depth_data] with n step
  intro j
  obtain ⟨E,Q,h,v,es,qs,_,_,rest⟩ := step j
  exact ⟨E,Q,h,v,es,qs,rest⟩

end SparseLienard.R48Valley
