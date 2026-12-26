module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.DisjointReturnWindows
public import SparseLienard.R48Valley.MatchedSupport

public section

/-! Counting finite ordinary and transferred incoming brackets between two
marked orbits. Only the physical order and alternating signs enter here. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
attribute [local irreducible] field lowerHit
set_option maxHeartbeats 850000

private def lowerEnd {n : ℕ} (y : Fin (n+1) → ℝ) (i : Fin n) := min (y i.castSucc) (y i.succ)
private def upperEnd {n : ℕ} (y : Fin (n+1) → ℝ) (i : Fin n) := max (y i.castSucc) (y i.succ)

/-- On the matched field the original launches lie below the ascending
cycle. The two transferred lists lie strictly between that cycle and the
reference. Their shared decreasing launch map separates the two lists. -/
theorem PhysicalOuterPortrait.transferred_cycles {n k m : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {z : Fin (k+1) → ℝ} {R H s l a b bound η : ℝ}
    (D : PhysicalOuterPortrait P m y R H s l a b)
    (V : PhysicalHeightTests P R H s bound η (Sum.elim y z)
      (Sum.elim (fun i : Fin (n+1) => (-1:ℝ)^i.val) (fun i : Fin (k+1) => (-1:ℝ)^i.val)))
    (inc : StrictMono y) (pos : ∀ i, 0<y i) (dec : StrictAnti z) (neg : ∀ i, z i<0)
    (bounded : ∀ i, |Sum.elim y z i|≤bound) (rp : 0<R) (a1 : a≤1) (hm : 2 ≤ m) (odd : Odd m) :
    (∃ O : Fin (n+(n+k)+2) → Set Plane, Function.Injective O ∧ ∀ i,
      PeriodicOrbit (field P 1) (O i) ∧ IsolatedOrbit (field P 1) (O i)) ∧
      openRealization (insert m P.support) (n+(n+k)) := by
  obtain ⟨A,_,_,S,_,_,_,_,_,_,_,_,above,aboveRef,O₁,O₂,diff,first,second⟩ := D.marks
  obtain ⟨L,U,RL,_,β,⟨anti,partners⟩,marks⟩ := V
  have insideY (i) : y i∈Icc (-bound) bound := abs_le.mp (bounded (.inl i))
  have insideZ (i) : z i∈Icc (-bound) bound := abs_le.mp (bounded (.inr i))
  have between {v : ℝ} (hv : v∈Icc (-bound) bound) : A.height<β v ∧ β v<S.reference := by
    obtain ⟨x,hx,_,_,J,_,launch,_,_,_,_⟩ := partners v hv
    have turn := A.right.turnRadius_eq zero_lt_one (by norm_num) ((double_zero_iff _).mp D.doubleZero).1
      A.right_inside A.right_turn
    rw [one_mul,A.prescribed] at turn
    have ra : R*a≤R := by simpa using mul_le_mul_of_nonneg_left a1 rp.le
    have lt := A.right.launch_lt_of_radius_lt J.flight D.doubleZero zero_lt_one (by norm_num)
      (by rw [turn,J.radius]; exact ra.trans_lt (RL.trans hx.1))
    have ref := J.reference_eq.trans S.reference_eq.symm
    exact ⟨launch ▸ lt,launch ▸ ref ▸ J.upper_lt⟩
  let p := fun i => β (y i)
  let q := fun i => β (z i)
  have pdec : StrictAnti p := fun i j lt => anti (insideY i) (insideY j) (inc lt)
  have qinc : StrictMono q := fun i j lt => anti (insideZ j) (insideZ i) (dec lt)
  have W₀ : DisjointReturnWindows P (lowerEnd y) (upperEnd y) :=
    signed_disjoint_windows D.doubleZero D.reflectedTail y (.inl inc) 1 (by simpa using D.ordinarySigns)
  have W₁ : DisjointReturnWindows P (lowerEnd p) (upperEnd p) :=
    signed_disjoint_windows D.doubleZero D.reflectedTail p (.inr pdec) (-1) (fun i => by simpa [p] using marks (.inl i))
  have W₂ : DisjointReturnWindows P (lowerEnd q) (upperEnd q) :=
    signed_disjoint_windows D.doubleZero D.reflectedTail q (.inl qinc) (-1) (fun i => by simpa [q] using marks (.inr i))
  have oldTop (i : Fin n) : upperEnd y i ≤ y (Fin.last n) :=
    max_le (inc.monotone (Fin.le_last _)) (inc.monotone (Fin.le_last _))
  have pr (i : Fin n) : A.height<lowerEnd p i ∧ upperEnd p i<S.reference :=
    ⟨lt_min (between (insideY _)).1 (between (insideY _)).1,max_lt (between (insideY _)).2 (between (insideY _)).2⟩
  have qr (i : Fin k) : A.height<lowerEnd q i ∧ upperEnd q i<S.reference :=
    ⟨lt_min (between (insideZ _)).1 (between (insideZ _)).1,max_lt (between (insideZ _)).2 (between (insideZ _)).2⟩
  have pq (i j) : p i<q j := anti (insideZ j) (insideY i) ((neg j).trans (pos i))
  have newWindows := W₁.join W₂ (fun i j => max_le
    (le_min (pq _ _).le (pq _ _).le) (le_min (pq _ _).le (pq _ _).le))
  have allWindows := W₀.join newWindows (by
    rintro i (j|j)
    · exact (oldTop i).trans (above.trans (pr j).1).le
    · exact (oldTop i).trans (above.trans (qr j).1).le)
  obtain ⟨⟨inner,inject,entry⟩,family⟩ := allWindows.realization D.doubleZero hm odd
  refine ⟨?_,by simpa using family⟩
  let outer : Fin 2 → Set Plane := ![O₁,O₂]
  have outerInj : Function.Injective outer := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [outer]
  have apart (i : Fin n ⊕ (Fin n ⊕ Fin k)) (j : Fin 2) : inner i≠outer j := by
    obtain ⟨_,_,v,hv,hit⟩ := entry i
    have excludes : v≠A.height ∧ v≠S.reference := by
      rcases i with i | (i|i)
      · exact ⟨(hv.2.trans ((oldTop i).trans_lt above)).ne,(hv.2.trans ((oldTop i).trans_lt aboveRef)).ne⟩
      · exact ⟨((pr i).1.trans hv.1).ne',(hv.2.trans (pr i).2).ne⟩
      · exact ⟨((qr i).1.trans hv.1).ne',(hv.2.trans (qr i).2).ne⟩
    intro eq
    have same := hit.symm.trans (congrArg (·∩upperAxis) eq)
    fin_cases j
    · exact excludes.1 (axis_injective (singleton_injective (same.trans first.2.2)))
    · exact excludes.2 (axis_injective (singleton_injective (same.trans second.2.2)))
  let orbit := Sum.elim inner outer
  have inj : Function.Injective orbit := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (inject eq)
    · exact False.elim (apart i j eq)
    · exact False.elim (apart j i eq.symm)
    · exact congrArg Sum.inr (outerInj eq)
  have prop (i) : PeriodicOrbit (field P 1) (orbit i) ∧ IsolatedOrbit (field P 1) (orbit i) := by
    rcases i with i|i
    · exact ⟨(entry i).1,(entry i).2.1⟩
    · fin_cases i
      · exact ⟨first.1,first.2.1⟩
      · exact ⟨second.1,second.2.1⟩
  let innerIndex : (Fin n ⊕ (Fin n ⊕ Fin k)) ≃ Fin (n+(n+k)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let index := ((Equiv.sumCongr innerIndex (Equiv.refl (Fin 2))).trans finSumFinEquiv).symm
  exact ⟨orbit ∘ index,inj.comp index.injective,fun i => prop (index i)⟩

end SparseLienard
