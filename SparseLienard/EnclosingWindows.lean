module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OuterWindowPrefix
public import SparseLienard.ReferenceSignSplit

public section

/-! Extending ordered physical windows through a hyperbolic enclosing mark. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology
attribute [local irreducible] field lowerHit

theorem PhysicalOuterPortrait.enclosing_windows {n m N : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {R H s l a b v ω : ℝ} (D : PhysicalOuterPortrait P m y R H s l a b)
    (order : ReferenceActionOrder P 1 H ω) (below : v< -lowerHit (field (-P) 1) 1 H)
    (deep : SignedOrdinaryHits P v ω) (windows : ReturnWindowPrefix P N v) :
    (∃ O : Set Plane, HyperbolicLimitCycle (field P 1) O ∧ O∩upperAxis={axis (-lowerHit (field (-P) 1) 1 H)}) ∧
      ∃ e : ℝ, ReturnWindowPrefix P (N+2) e := by
  obtain ⟨_,_,_,S,T,_,_,_,same,_⟩ := D.marks
  have G : HalfFlight (field P 1) (-1) S.reference (-H) := same ▸ T.refFlight
  obtain ⟨orbit,minus,plus⟩ := shared_reference_signs S.refFlight G ((double_zero_iff _).mp D.doubleZero).1
    (order S.refFlight G)
  have low := below.trans_eq S.reference_eq.symm
  obtain ⟨x,⟨markX,xr⟩,vx⟩ := ((minus.and self_mem_nhdsWithin).and
    ((eventually_gt_nhds low).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e,markE,re⟩ := (plus.and self_mem_nhdsWithin).exists
  have left := windows.append D.doubleZero D.reflectedTail vx deep markX
  have both := left.append D.doubleZero D.reflectedTail (show x<e from lt_trans xr re) markX (by simpa using markE)
  exact ⟨S.reference_eq ▸ orbit,e,both⟩

end SparseLienard
