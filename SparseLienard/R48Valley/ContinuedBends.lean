module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalValleyBend
public import SparseLienard.ValleyVariationLimits
public import SparseLienard.R48Valley.OldEnvelope

public section

/-! Every consecutive old crest/floor bend persists on the actual
inserted polynomial, for an arbitrary length of the former portrait. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology

theorem InsertionBranches.old_bend {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (p c : Fin N) (pc : p.val+1=c.val) (prev : Option (Fin N))
    (consecutive : prev.elim (p.val=0) (fun k => k.val+1=p.val))
    (up : (P+C α*X^(e n+2)).eval (prev.elim 0 O.radius)<(P+C α*X^(e n+2)).eval (O.radius p))
    (down : (P+C α*X^(e n+2)).eval (O.radius c)<(P+C α*X^(e n+2)).eval (O.radius p)) :
    ∀ᶠ S : ℝ in atTop, ValleyBend (insertedEvenPoly P α n S)
      (prev.elim 0 (fun k => (B.old k).point S)) ((B.old p).point S) ((B.old c).point S) := by
  let F := insertedEvenPoly P α n
  have start : Tendsto (fun S => (F S).eval (prev.elim 0 (fun k => (B.old k).point S))) atTop
      (𝓝 ((P+C α*X^(e n+2)).eval (prev.elim 0 O.radius))) := by
    cases prev with
    | none =>
      simpa only [F,oldEvenFamily_at,oldEvenFamily_zero,Option.elim_none] using
        specialize_limit (oldEvenFamily P α n) tendsto_inv_atTop_zero (tendsto_const_nhds (x := (0:ℝ)))
    | some k => exact (B.old k).height_limit
  filter_upwards [B.portrait,start.eventually_lt (B.old p).height_limit up,
    (B.old c).height_limit.eventually_lt (B.old p).height_limit down] with S portrait up' down'
  obtain ⟨T,points,_,_,_⟩ := portrait
  have oldPoint (k : Fin N) : T.radius k.castSucc.castSucc=(B.old k).point S := by
    rw [points]; simp only [Fin.snoc_castSucc]
  rw [← oldPoint p,← oldPoint c]
  apply T.valley_bend (by simpa only [Fin.val_castSucc] using pc)
  · cases prev with
    | none => exact .inl ⟨rfl,consecutive⟩
    | some k => exact .inr ⟨k.castSucc.castSucc,(oldPoint k).symm,consecutive⟩
  · rwa [oldPoint]
  · rwa [oldPoint,oldPoint]

/-- An old admissible cutoff stays admissible for a cap which moves
with the old floor. The common exterior bound controls every later valley. -/
theorem InsertionBranches.retained_cut {n N : ℕ} {D : Landing n} {P : ℝ[X]} {α : ℝ}
    {O : CriticalPortrait (P+C α*X^(e n+2)) N} (B : InsertionBranches D P α O)
    (de : P.natDegree<e n+2) (ap : 0<α) {b h : ℝ} {z : ℝ → ℝ}
    (zl : Tendsto z atTop (𝓝 h)) (above : ∀ x≥b, h<(P+C α*X^(e n+2)).eval x) :
    ∀ᶠ S : ℝ in atTop, ∀ x≥b, z S<(insertedEvenPoly P α n S).eval x := by
  obtain ⟨R,_,far⟩ := B.shared_old_cut de ap (h+1) b
  have stable := specialized_ray_above_cap (oldEvenFamily P α n) tendsto_inv_atTop_zero zl
    (by simpa only [oldEvenFamily_zero] using above)
    ⟨R,by simpa only [oldEvenFamily_at] using far.mono (fun _ data => data.1)⟩
  simpa only [oldEvenFamily_at] using stable

end SparseLienard.R48Valley
