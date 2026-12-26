module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthStage

public section

/-! One four-power step of the depth induction. An arbitrary old stage
keeps its signed full integrals and acquires four more changes above
every old depth, on a compatible preparation with the new exact support. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 550000

private theorem continued_support {n : ℕ} {E Q : ℝ[X]} {S : ℝ} (hn : 0<n) (sp : 0<S)
    (de : E.natDegree=e n+2) (dq : Q.natDegree=e n+1) (en : E.leadingCoeff≠0) (qn : Q.leadingCoeff≠0) :
    let d := 258*n
    (insertedEvenPoly E.eraseLead E.leadingCoeff n S).support=E.support∪{d+516,d+774} ∧
    (insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S).support=Q.support∪{d+257,d+773} := by
  have er : E.eraseLead.natDegree<e n+2 := by have := E.eraseLead_natDegree_le; omega
  have qr : Q.eraseLead.natDegree<e n+1 := by have := Q.eraseLead_natDegree_le; omega
  obtain ⟨ev,od⟩ := inserted_pair_support hn (j := 0) (by decide) er qr en qn sp.ne'
  let d := 258*n
  have ed : E.natDegree=d := de.trans (by dsimp [d,e]; omega)
  have qd : Q.natDegree=d-1 := dq.trans (by dsimp [d,e]; omega)
  have eIn : d∈E.support := ed ▸ (mem_support_iff.mpr en : E.natDegree∈E.support)
  have qIn : d-1∈Q.support := qd ▸ (mem_support_iff.mpr qn : Q.natDegree∈Q.support)
  dsimp only
  constructor
  · rw [ev,eraseLead_support,ed]
    ext k
    by_cases eq : k=d <;> simp [eq,d,eIn] at *
  · rw [od,eraseLead_support,qd]
    have next : d-1+258=d+257 := by dsimp [d]; omega
    change (Q.support.erase (d-1))∪{d-1+2*0,d-1+2*0+258,d+774-1}=_
    ext k
    by_cases eq : k=d-1 <;> simp [eq,qIn,next,d] at *

theorem depth_stage_step : ∀ᶠ t : ℕ in atTop,
    ∀ (n : ℕ) (j : Fin 4) (L : ℕ) (E Q : ℝ[X]), t=n+3*L → 0<L → DepthStage n j L E Q →
      ∀ᶠ S : ℝ in atTop, DepthStage n j (L+1)
        (insertedEvenPoly E.eraseLead E.leadingCoeff t S) (insertedOddPoly Q.eraseLead Q.leadingCoeff t 0 S) := by
  filter_upwards [sewn_depth_tests,physical_landing,eventually_gt_atTop (0:ℕ)] with t sew geom tp
  intro n j L E Q eq hl old
  let d := 258*t
  let m := 129*n
  have de : E.natDegree=e t+2 := eq ▸ old.even_degree
  have dq : Q.natDegree=e t+1 := eq ▸ old.odd_degree
  have er : E.eraseLead.natDegree<e t+2 := by have := E.eraseLead_natDegree_le; omega
  have qr : Q.eraseLead.natDegree<e t+1 := by have := Q.eraseLead_natDegree_le; omega
  have qn : Q.leadingCoeff≠0 := fun no => (by have s := old.leading_sign; rw [no,mul_zero] at s; exact s.false : False)
  have ee : E.eraseLead+C E.leadingCoeff*X^(e t+2)=E := by rw [← de,eraseLead_add_C_mul_X_pow]
  have qq : Q.eraseLead+C Q.leadingCoeff*X^(e t+1)=Q := by rw [← dq,eraseLead_add_C_mul_X_pow]
  have evalE := congrArg (fun P : ℝ[X] => P.eval) ee
  have evalQ := congrArg (fun P : ℝ[X] => P.eval) qq
  have ev : (fun x => E.eraseLead.eval x+E.leadingCoeff*x^(e t+2))=E.eval := by
    funext x; simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using congrFun evalE x
  have od : (fun x => Q.eraseLead.eval x+Q.leadingCoeff*x^(e t+1))=Q.eval := by
    funext x; simpa only [eval_add,eval_mul,eval_C,eval_pow,eval_X] using congrFun evalQ x
  have ep (x : ℝ) (xp : 0≤x) : 0≤E.eraseLead.eval x+E.leadingCoeff*x^(e t+2) := by
    rw [congrFun ev x]
    rcases xp.eq_or_lt with rfl|lt
    · exact old.profile.axis_data.1.ge
    · exact (old.profile.positive x lt).le
  have ez : E.eraseLead.eval 0=0 := by simpa [old.profile.axis_data.1] using congrFun ev 0
  obtain ⟨D⟩ := geom
  obtain ⟨O⟩ := old.critical
  obtain ⟨B⟩ := D.insertion_branches tp er old.profile.leading (O.changePolynomial ee.symm)
  obtain ⟨H,ord,pos,signed⟩ := old.depths
  have tests := sew 0 _ E.eraseLead Q.eraseLead E.leadingCoeff Q.leadingCoeff er
    (by simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] using qr) old.profile.leading qn ep H pos
  simp only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,ev,od,← insertedEvenPoly_eval,← insertedOddPoly_eval] at tests
  filter_upwards [tests,B.portrait,B.positive_ray er old.profile.leading ez,eventually_gt_atTop (0:ℝ)]
    with S marks portrait positive sp
  let F := insertedEvenPoly E.eraseLead E.leadingCoeff t S
  let G := insertedOddPoly Q.eraseLead Q.leadingCoeff t 0 S
  let J := depthIntegral F.eval G.eval
  let h := fun i => S^(e t+2)*(E.leadingCoeff*(depthNode i)^t)
  have prior i : 0<(-1:ℝ)^i.val*J (H i) := by
    let u := depthIntegral E.eval Q.eval (H i)
    have sig : 0<(-1:ℝ)^i.val*u := signed i
    have ne : u≠0 := fun eq => by rw [eq,mul_zero] at sig; exact sig.false
    have carry : 0<u*J (H i) := marks.1 i ne
    apply pos_of_mul_pos_right (a := u^2) _ (sq_nonneg u)
    linarith only [mul_pos sig carry]
  let ω := Q.leadingCoeff/|Q.leadingCoeff|
  have orientation : 0<(-1:ℝ)^j.val*ω := by
    dsimp only [ω]; rw [← mul_div_assoc]; exact div_pos old.leading_sign (abs_pos.mpr qn)
  have fresh (i : Fin 5) : 0<(-1:ℝ)^(j.val+4*L+i.val)*J (h i) := by
    have raw : 0<(-1:ℝ)^i.val*ω*J (h i) := marks.2.2.2 i
    rw [pow_add,pow_add,pow_mul,show (-1:ℝ)^4=1 by norm_num,one_pow,mul_one]
    apply pos_of_mul_pos_right (a := ω^2) _ (sq_nonneg ω)
    linarith only [mul_pos orientation raw]
  obtain ⟨H',ord',pos',signed'⟩ := splice_alternating_tests (k := 4) ord marks.2.1 pos marks.2.2.1 prior fresh
  have prof := next_preparation_profile old.profile tp de dq sp positive
  have top := inserted_even_leading er old.profile.leading sp
  have oddTop := inserted_odd_leading (j := 0) (by decide) qr qn sp
  have lowE : 2*m≤E.natDegree := le_natDegree_of_ne_zero old.profile.coefficient.ne'
  have lowQ : 2*m-1≤Q.natDegree := le_natDegree_of_ne_zero (old.unit_odd.symm ▸ one_ne_zero)
  obtain ⟨T,_,_,_,_⟩ := portrait
  refine ⟨prof,top.1.trans ?_,oddTop.1.trans ?_,(inserted_even_old_coeff de S lowE).trans old.unit_even,
    (inserted_odd_old_coeff (j := 0) (by decide) dq S lowQ).trans old.unit_odd,?_,?_,?_,?_⟩
  · dsimp [e]; omega
  · dsimp [e]; omega
  · rw [oddTop.2,← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos old.leading_sign (by norm_num)) (pow_pos sp _)
  · obtain ⟨eS,qS⟩ := continued_support tp sp de dq old.profile.leading.ne' qn
    have union : insert m (F.support∪G.support)=insert m (E.support∪Q.support)∪{d+257,d+516,d+773,d+774} := by
      rw [show F.support=_ from eS,show G.support=_ from qS]
      ext x; simp only [d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
    rw [show insert m (F.support∪G.support)=_ from union,old.support]
    ext x
    simp [preparedDegrees,blockDegree,extra,hl.ne',d,eq]
  · rw [Nat.mul_add,Nat.mul_one]; exact ⟨T⟩
  · rw [show j.val+4*(L+1)=j.val+4*L+4 by omega]
    exact ⟨H',ord',pos',signed'⟩

end SparseLienard.R48Valley
