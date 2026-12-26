module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CriticalPortrait
public import SparseLienard.TwoValleyGeometry

public section

/-! Consecutive entries of an exhaustive critical portrait determine
the regular open rises and the skipped descent of a completed valley. -/
noncomputable section
namespace SparseLienard
open Set Polynomial

/-- The predecessor is the axis for the first crest and the previous
critical radius for every subsequent crest. -/
theorem CriticalPortrait.valley_bend {E : ℝ[X]} {N : ℕ} (O : CriticalPortrait E N)
    {u : ℝ} {p c : Fin N} (pc : p.val+1=c.val)
    (prior : (u=0 ∧ p.val=0) ∨ ∃ k : Fin N, u=O.radius k ∧ k.val+1=p.val)
    (up : E.eval u<E.eval (O.radius p)) (down : E.eval (O.radius c)<E.eval (O.radius p)) :
    ValleyBend E u (O.radius p) (O.radius c) := by
  have nz : E.derivative≠0 := fun eq => O.simple p (by simp [eq])
  have roots := (O.exhausts nz).2
  have between (i j : Fin N) (adj : i.val+1=j.val) (x : ℝ) (hx : x∈Ioo (O.radius i) (O.radius j)) :
      E.derivative.eval x≠0 := by
    intro crit
    obtain ⟨k,rfl⟩ := (roots x ((O.positive i).trans hx.1)).mp crit
    have left : i.val<k.val := O.ordered.lt_iff_lt.mp hx.1
    have right : k.val<j.val := O.ordered.lt_iff_lt.mp hx.2
    omega
  have rise : u<O.radius p ∧ ∀ x∈Ioo u (O.radius p), E.derivative.eval x≠0 := by
    rcases prior with ⟨rfl,first⟩|⟨k,rfl,adj⟩
    · refine ⟨O.positive p,fun x hx crit => ?_⟩
      obtain ⟨j,rfl⟩ := (roots x hx.1).mp crit
      have before : j.val<p.val := O.ordered.lt_iff_lt.mp hx.2
      omega
    · exact ⟨O.ordered (show k.val<p.val by omega),between k p adj⟩
  have sep := O.ordered (show p.val<c.val by omega)
  exact ⟨rise.1,sep,rising_on_regular_interval rise.1.le up.le rise.2,
    falling_on_regular_interval sep.le down.le (between p c pc),O.critical c,rise.2⟩

end SparseLienard
