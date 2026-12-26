module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.EnclosingWindows
public import SparseLienard.R48FoldSplitMarks

public section

/-! Three disjoint windows around the ascending match, followed by the
transferred prefix and the two windows through the enclosing match. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target R48Fold
open scoped Topology
attribute [local irreducible] field lowerHit turnRadius

theorem AscendingActionOrder.bridge {m : ℕ} {P : ℝ[X]} {a l b x v ω : ℝ}
    (ordered : AscendingActionOrder P a l b ω)
    (dvd : X^2∣P) (tail : ∀ σ : ℝ, σ=1 ∨ σ= -1 → Tendsto (fun x => (-P).eval (σ*x)) atTop atTop)
    (A : AscendingMark P 1 a l b) (matchA : ascentResidual A=0)
    (low : x<A.height) (high : A.height<v) (first : SignedOrdinaryHits P x ω) (last : SignedOrdinaryHits P v (-ω))
    (windows : ReturnWindowPrefix P m x) : ReturnWindowPrefix P (m+3) v := by
  obtain ⟨_,minus,plus⟩ := shared_hit_signs A.right A.left (sub_eq_zero.mp matchA)
    ((double_zero_iff _).mp dvd).1 (ordered A)
  obtain ⟨p,⟨atP,pl⟩,xp⟩ := ((minus.and self_mem_nhdsWithin).and
    ((eventually_gt_nhds low).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨q,⟨atQ,ql⟩,qv⟩ := ((plus.and self_mem_nhdsWithin).and
    ((eventually_lt_nhds high).filter_mono nhdsWithin_le_nhds)).exists
  have left := windows.append dvd tail xp first atP
  have middle := left.append dvd tail (show p<q from lt_trans pl ql) atP (by simpa using atQ)
  exact middle.append dvd tail qv atQ last

theorem PhysicalOuterPortrait.hyperbolic_marks {n m : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {R H s l a b ω : ℝ} (D : PhysicalOuterPortrait P m y R H s l a b)
    (rise : AscendingActionOrder P (R*a) (R*l) (R*b) ω) (ref : ReferenceActionOrder P 1 H ω)
    (rp : 0<R) (a1 : a≤1) :
    ∃ x< -lowerHit (field (-P) 1) 1 H, ∃ A B : Set Plane, A≠B ∧
      (HyperbolicLimitCycle (field P 1) A ∧ A∩upperAxis={axis x}) ∧
      (HyperbolicLimitCycle (field P 1) B ∧ B∩upperAxis={axis (-lowerHit (field (-P) 1) 1 H)}) := by
  obtain ⟨M,_,_,S,T,past,_,m1,m2,_⟩ := D.marks
  have zero := ((double_zero_iff _).mp D.doubleZero).1
  obtain ⟨⟨A,hypA,markA⟩,_⟩ := shared_hit_signs M.right M.left (sub_eq_zero.mp m1) zero (rise M)
  have G : HalfFlight (field P 1) (-1) S.reference (-H) := m2 ▸ T.refFlight
  obtain ⟨⟨B,hypB,markB⟩,_⟩ := shared_reference_signs S.refFlight G zero (ref S.refFlight G)
  have r := M.right.turnRadius_eq zero_lt_one (by norm_num) zero M.right_inside M.right_turn
  rw [one_mul,M.prescribed] at r
  have bound := mul_le_mul_of_nonneg_left a1 rp.le
  rw [mul_one] at bound
  have before := M.right.launch_lt_of_radius_lt S.flight D.doubleZero zero_lt_one (by norm_num)
    (by rw [r,S.radius]; exact bound.trans_lt past)
  have strict := before.trans S.upper_lt
  refine ⟨_,strict.trans_eq S.reference_eq,A,B,?_,⟨hypA,markA⟩,hypB,S.reference_eq ▸ markB⟩
  rintro rfl
  exact strict.ne (axis_injective (singleton_injective (markA.symm.trans markB)))

end SparseLienard
