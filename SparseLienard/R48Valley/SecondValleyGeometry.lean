module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TwoValleyGeometry
public import SparseLienard.R48Valley.NewArcPoints

public section

/-! The four actual critical radii after insertion into a one-valley
base, including the continuation of the first floor's landing. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 12000

private theorem snoc_four {v : Fin 2 → ℝ} {p c : ℝ} :
    Fin.snoc (Fin.snoc v p) c= ![v 0,v 1,p,c] := by
  funext i
  fin_cases i <;> rfl

theorem InsertionBranches.two_valleys {n : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) 2} (B : InsertionBranches D P α O)
    (de : P.natDegree<e n+2) (ap : 0<α) (axis : P.eval 0=0)
    (fall : (P+C α*X^(e n+2)).eval (O.radius 1)<(P+C α*X^(e n+2)).eval (O.radius 0)) :
    ∀ᶠ S : ℝ in atTop, TwoValleys (insertedEvenPoly P α n S)
      ((B.old 0).point S) ((B.old 1).point S) (B.peak.point S) (B.floor.point S) := by
  have dn := D.shape.descent (left_mem_Icc.mpr D.shape.crest_lt_floor.le) (right_mem_Icc.mpr D.shape.crest_lt_floor.le) D.shape.crest_lt_floor
  filter_upwards [B.portrait,(B.old 1).height_limit.eventually_lt (B.old 0).height_limit fall,
    B.floor.height_limit.eventually_lt B.peak.height_limit dn,eventually_gt_atTop (0:ℝ)] with S data oldGap newGap sp
  obtain ⟨T,pts,_,all,higher⟩ := data
  rw [snoc_four] at pts
  let F := insertedEvenPoly P α n S
  let r := fun i : Fin 2 => (B.old i).point S
  have pts' : T.radius= ![r 0,r 1,B.peak.point S,B.floor.point S] := pts
  have rad {i j : Fin 4} (ij : i<j) := pts' ▸ T.ordered ij
  have pos : 0<r 0 := by simpa [pts'] using T.positive (0 : Fin 4)
  have hp : 0<F.eval (r 0) := by simpa [pts',F] using T.height_pos (0 : Fin 4)
  have top := inserted_even_leading de ap sp
  have lp : 0<F.leadingCoeff := top.2.1 ▸ (by positivity)
  have product := mul_pos ap (pow_pos sp (e n+2))
  have dn' := (div_lt_div_iff_of_pos_right product).mp newGap
  apply twoValleys_of_critical_data pos (rad (by decide : (0:Fin 4)<1)) (rad (by decide : (1:Fin 4)<2))
    (rad (by decide : (2:Fin 4)<3)) ((top.2.2.trans axis).trans_lt hp) oldGap ((higher 1).trans dn') dn'
    (F.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (top.1 ▸ (by omega))) lp.le)
  intro x xp
  rw [all x xp,pts']
  simp only [Fin.exists_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.exists_fin_zero,or_false]
  tauto

theorem InsertionBranches.first_landing {n : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) 2} (B : InsertionBranches D P α O) (axis : P.eval 0=0)
    (fall : (P+C α*X^(e n+2)).eval (O.radius 1)<(P+C α*X^(e n+2)).eval (O.radius 0)) :
    ∃ a₀ : ℝ, ∃ a : ℝ → ℝ, Tendsto a atTop (𝓝 a₀) ∧
      ∀ᶠ S : ℝ in atTop, a S∈Ioo 0 ((B.old 0).point S) ∧
        (insertedEvenPoly P α n S).eval (a S)=(insertedEvenPoly P α n S).eval ((B.old 1).point S) := by
  let E := P+C α*X^(e n+2)
  have ez : E.eval 0=0 := by simp [E,axis]
  obtain ⟨a,loc,hit⟩ := intermediate_value_Ioo (O.positive 0).le E.continuous.continuousOn
    (show E.eval (O.radius 1)∈Ioo (E.eval 0) (E.eval (O.radius 0)) from ⟨ez.trans_lt (O.height_pos 1),fall⟩)
  have nz : E.derivative≠0 := by
    intro zero
    have simple : E.derivative.derivative.eval (O.radius 0)≠0 := O.simple 0
    simp [zero] at simple
  have reg : E.derivative.eval a≠0 := by
    intro bad
    obtain ⟨i,eq⟩ := ((O.exhausts nz).2 a loc.1).mp bad
    exact loc.2.not_ge (eq ▸ O.ordered.monotone (Fin.zero_le i))
  let F := oldEvenFamily P α n
  have base : specialize F 0=E := oldEvenFamily_zero ..
  obtain ⟨A,lim,lands⟩ := regular_inverse_along F (a := a) (by simpa only [base] using hit) (by simpa only [base] using reg)
    tendsto_inv_atTop_zero (B.old 1).height_limit
  refine ⟨a,A,lim,?_⟩
  filter_upwards [lands,lim.eventually_const_lt loc.1,lim.eventually_lt (B.old 0).radius_limit loc.2] with S hits pos lt
  exact ⟨⟨pos,lt⟩,by simpa only [F,oldEvenFamily_at] using hits⟩

end SparseLienard.R48Valley
