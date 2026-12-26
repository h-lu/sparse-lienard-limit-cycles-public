module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedValleyStage
public import SparseLienard.R48Valley.ContinuedBends
public import SparseLienard.R48Valley.NewArcPoints

public section

/-! The complete critical portrait supplies the interval motions and the
last rise for an insertion above any finite old profile, including the
monomial prefix with an empty critical list. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000

namespace InsertionBranches
variable {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ} {O : CriticalPortrait (P+C α*X^(e n+2)) N}
variable (B : InsertionBranches D P α O)

theorem all_roots : ∀ᶠ S in atTop, ∀ x>0, (insertedEvenPoly P α n S).derivative.eval x=0 ↔
    (∃ k, (B.old k).point S=x) ∨ B.peak.point S=x ∨ B.floor.point S=x := by
  filter_upwards [B.portrait] with S ⟨T,points,_,roots,_⟩
  intro x xp
  rw [roots x xp,points,Fin.exists_fin_succ']
  simp only [Fin.snoc_last,Fin.snoc_castSucc,Fin.exists_fin_succ']
  tauto

theorem radius_motion (de : P.natDegree<e n+2) (ap : 0<α) :
    ∃ M : RegularRadiusMotion atTop (P+C α*X^(e n+2)) (insertedEvenPoly P α n),
      ∀ k, M.radius (O.radius k)=(B.old k).point := by
  classical
  let E := P+C α*X^(e n+2)
  have degree := natDegree_C_mul_X_pow (e n+2) α ap.ne'
  have eq : E.natDegree=e n+2 :=
    (natDegree_add_eq_right_of_natDegree_lt (by rw [degree]; exact de)).trans degree
  have nonzero : E.derivative≠0 := by
    intro hz
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  let M := criticalRadiusMotion O (fun k => (B.old k).point) (fun k => (B.old k).radius_limit)
    (fun x xp zero => ((O.exhausts nonzero).2 x xp).mp zero) _ _ B.peak.radius_top B.floor.radius_top B.all_roots
  refine ⟨M,fun k => ?_⟩
  change (if h : ∃ i, O.radius i=O.radius k then (B.old h.choose).point else fun _ => O.radius k)=(B.old k).point
  have existsIndex : ∃ i, O.radius i=O.radius k := ⟨k,rfl⟩
  rw [dite_eq_left existsIndex]
  exact congrArg (fun i => (B.old i).point) (O.ordered.injective existsIndex.choose_spec)

include B in
theorem cuts (de : P.natDegree<e n+2) (ap : 0<α) :
    RetainsRadialCuts atTop (P+C α*X^(e n+2)) (insertedEvenPoly P α n) :=
  fun _ _ _ limit above => B.retained_cut de ap limit above

theorem outer_bend (de : P.natDegree<e n+2) (ap : 0<α)
    (M : RegularRadiusMotion atTop (P+C α*X^(e n+2)) (insertedEvenPoly P α n))
    (same : ∀ k, M.radius (O.radius k)=(B.old k).point) {u : ℝ} (un : 0≤u)
    (endOld : ∀ x>u, (P+C α*X^(e n+2)).derivative.eval x≠0) :
    ∀ᶠ S in atTop, let F := insertedEvenPoly P α n S
      LastValley F (M.radius u S) (B.peak.point S) (B.floor.point S) ∧
      ∀ x∈Ioo (B.peak.point S) (B.floor.point S), F.derivative.eval x≠0 := by
  have bounded (k : Fin N) : ∀ᶠ S in atTop, (B.old k).point S≤ M.radius u S := by
    have le : O.radius k≤u := le_of_not_gt (fun past => endOld _ past (O.critical k))
    rcases le.eq_or_lt with eq|lt
    · rw [← eq,same]; exact .of_forall fun _ => le_rfl
    · exact ((B.old k).radius_limit.eventually_lt (M.limit u) lt).mono fun _ h => h.le
  have nonneg : ∀ᶠ S in atTop, 0≤ M.radius u S := by
    rcases un.eq_or_lt with rfl|pos
    · rw [M.zero]; exact .of_forall fun _ => le_rfl
    · exact ((M.limit u).eventually_const_lt pos).mono fun _ h => h.le
  have val := specialize_limit (oldEvenFamily P α n) tendsto_inv_atTop_zero (M.limit u)
  simp only [oldEvenFamily_zero,oldEvenFamily_at] at val
  let E := P+C α*X^(e n+2)
  have pn := D.shape.crest_lt_floor
  have down := D.shape.descent (left_mem_Icc.mpr pn.le) (right_mem_Icc.mpr pn.le) pn
  filter_upwards [B.all_roots,eventually_all.mpr bounded,nonneg,(M.limit u).eventually_lt_const (lt_add_one u),
    B.peak.radius_top.eventually_gt_atTop (u+1),normalized_radius_lt B.peak.radius_limit B.floor.radius_limit pn,
    val.eventually_lt_const (lt_add_one (E.eval u)),B.peak.height_top.eventually_gt_atTop (E.eval u+1),
    B.floor.height_limit.eventually_lt B.peak.height_limit down,B.floor.critical,eventually_gt_atTop (0:ℝ)]
      with S roots old nonneg bound high rad low crest fall floor sp
  let F := insertedEvenPoly P α n S
  have top := inserted_even_leading de ap sp
  have lead : 0<F.leadingCoeff := top.2.1 ▸ (by positivity)
  apply last_valley_of_outer_roots (bound.trans high) rad (low.trans crest)
    ((div_lt_div_iff_of_pos_right (mul_pos ap (pow_pos sp _))).mp fall) floor.1 _
    (F.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (top.1 ▸ (by omega))) lead.le)
  intro x ux crit
  rcases (roots x (nonneg.trans_lt ux)).mp crit with ⟨k,eq⟩|eq|eq
  · exact (ux.not_ge (eq ▸ old k)).elim
  · exact .inl eq.symm
  · exact .inr eq.symm

end InsertionBranches
end SparseLienard.R48Valley
