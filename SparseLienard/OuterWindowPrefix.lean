module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrderedReturnPrefix
public import SparseLienard.R48Valley.MatchedSupport

public section

/-! Two additional windows between physical signs in the three terminal lists.
One crosses the ascending mark. The other ends at the translated deep test. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open R48Fold
attribute [local irreducible] field lowerHit turnPotential turnRadius
set_option maxHeartbeats 1000000

theorem PhysicalOuterPortrait.through_prefix_height_windows {o n k m t : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {z : Fin (k+1) → ℝ} {R H s l a b bound η u : ℝ}
    (D : PhysicalOuterPortrait P m y R H s l a b) (initial : ReturnWindowPrefix P o (y (Fin.last n)))
    (V : PhysicalHeightTests P R H s bound η (Sum.elim (Sum.elim y z) (fun _ : Unit => u))
      (Sum.elim (Sum.elim (fun i : Fin (n+1) => (-1:ℝ)^i.val) (fun i : Fin (k+1) => (-1:ℝ)^i.val))
        (fun _ : Unit => -((-1:ℝ)^k))))
    (inc : StrictMono y) (dec : StrictAnti z) (ordered : ∀ i j, z j≤y i)
    (bounded : ∀ i, |Sum.elim y z i|≤bound) (ub : |u|≤bound) (deep : u<z (Fin.last k))
    (rp : 0<R) (a1 : a≤1)
    (bridge : ∀ A : AscendingMark P 1 (R*a) (R*l) (R*b), ascentResidual A=0 →
      ∀ x v : ℝ, x<A.height → A.height<v → SignedOrdinaryHits P x ((-1:ℝ)^n) →
      SignedOrdinaryHits P v (-((-1:ℝ)^n)) → ReturnWindowPrefix P o x → ReturnWindowPrefix P (o+t) v) :
    ∃ v< -lowerHit (field (-P) 1) 1 H, SignedOrdinaryHits P v ((-1:ℝ)^k) ∧
      ReturnWindowPrefix P (o+(n+k)+t+1) v := by
  obtain ⟨A,_,_,S,_,_,_,m1,_,_,_,_,above,_⟩ := D.marks
  obtain ⟨L,U,RL,_,β,⟨anti,partners⟩,marks⟩ := V
  have insideY (i) : y i∈Icc (-bound) bound := abs_le.mp (bounded (.inl i))
  have insideZ (i) : z i∈Icc (-bound) bound := abs_le.mp (bounded (.inr i))
  have between {v : ℝ} (hv : v∈Icc (-bound) bound) :
      A.height<β v ∧ β v< -lowerHit (field (-P) 1) 1 H := by
    obtain ⟨x,hx,_,_,J,_,launch,_,_,_,_⟩ := partners v hv
    have turn := A.right.turnRadius_eq zero_lt_one (by norm_num) ((double_zero_iff _).mp D.doubleZero).1
      A.right_inside A.right_turn
    rw [one_mul,A.prescribed] at turn
    have ra : R*a≤R := by simpa using mul_le_mul_of_nonneg_left a1 rp.le
    have lt := A.right.launch_lt_of_radius_lt J.flight D.doubleZero zero_lt_one (by norm_num)
      (by rw [turn,J.radius]; exact ra.trans_lt (RL.trans hx.1))
    exact ⟨launch ▸ lt,launch ▸ J.reference_eq ▸ J.upper_lt⟩
  let p := fun i => β (y i)
  let q := fun i => β (z i)
  have pdec : StrictAnti p := fun i j lt => anti (insideY i) (insideY j) (inc lt)
  have qinc : StrictMono q := fun i j lt => anti (insideZ j) (insideZ i) (dec lt)
  have pmarks (i) : SignedOrdinaryHits P (p i) (-((-1:ℝ)^i.val)) := marks (.inl (.inl i))
  have qmarks (i) : SignedOrdinaryHits P (q i) (-((-1:ℝ)^i.val)) := marks (.inl (.inr i))
  have umark : SignedOrdinaryHits P (β u) ((-1:ℝ)^k) := by simpa using marks (.inr ())
  have WP := signed_disjoint_windows D.doubleZero D.reflectedTail p (.inr pdec) (-1) (by simpa using pmarks)
  have WQ := signed_disjoint_windows D.doubleZero D.reflectedTail q (.inl qinc) (-1) (by simpa using qmarks)
  have first := bridge A m1 (y (Fin.last n)) (p (Fin.last n)) above (between (insideY (Fin.last n))).1
    (D.ordinarySigns (Fin.last n)) (pmarks (Fin.last n)) initial
  obtain ⟨lo,hi,B,stop⟩ := first
  have withP := B.join WP (fun i j => (stop i).trans (le_min (pdec.antitone (Fin.le_last _)) (pdec.antitone (Fin.le_last _))))
  have pq (i j) : p i≤q j := anti.antitoneOn (insideZ j) (insideY i) (ordered i j)
  have withQ := withP.join WQ (by
    rintro (i|i) j
    · exact (stop i).trans (le_min (pq _ _) (pq _ _))
    · exact max_le (le_min (pq _ _) (pq _ _)) (le_min (pq _ _) (pq _ _)))
  have last : ReturnWindowPrefix P (o+t+n+k) (q (Fin.last k)) := by
    simpa using withQ.toPrefix (b := q (Fin.last k)) (by
      rintro ((i|i)|i)
      · exact (stop i).trans (pq _ _)
      · exact max_le (pq _ _) (pq _ _)
      · exact max_le (qinc.monotone (Fin.le_last _)) (qinc.monotone (Fin.le_last _)))
  have endLt : q (Fin.last k)<β u := anti (abs_le.mp ub) (insideZ _) deep
  have last' := last.append D.doubleZero D.reflectedTail endLt (qmarks (Fin.last k)) (by simpa using umark)
  exact ⟨_,(between (abs_le.mp ub)).2,umark,(show o+t+n+k+1=o+(n+k)+t+1 by omega) ▸ last'⟩

theorem PhysicalOuterPortrait.through_ordered_height_windows {n k m t : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {z : Fin (k+1) → ℝ} {R H s l a b bound η u : ℝ}
    (D : PhysicalOuterPortrait P m y R H s l a b)
    (V : PhysicalHeightTests P R H s bound η (Sum.elim (Sum.elim y z) (fun _ : Unit => u))
      (Sum.elim (Sum.elim (fun i : Fin (n+1) => (-1:ℝ)^i.val) (fun i : Fin (k+1) => (-1:ℝ)^i.val))
        (fun _ : Unit => -((-1:ℝ)^k))))
    (inc : StrictMono y) (dec : StrictAnti z) (ordered : ∀ i j, z j≤y i)
    (bounded : ∀ i, |Sum.elim y z i|≤bound) (ub : |u|≤bound) (deep : u<z (Fin.last k))
    (rp : 0<R) (a1 : a≤1)
    (bridge : ∀ A : AscendingMark P 1 (R*a) (R*l) (R*b), ascentResidual A=0 →
      ∀ x v : ℝ, x<A.height → A.height<v → SignedOrdinaryHits P x ((-1:ℝ)^n) →
      SignedOrdinaryHits P v (-((-1:ℝ)^n)) → ReturnWindowPrefix P n x → ReturnWindowPrefix P (n+t) v) :
    ∃ v< -lowerHit (field (-P) 1) 1 H, SignedOrdinaryHits P v ((-1:ℝ)^k) ∧
      ReturnWindowPrefix P (n+(n+k)+t+1) v := by
  have W := signed_disjoint_windows D.doubleZero D.reflectedTail y (.inl inc) 1 (by simpa using D.ordinarySigns)
  have initial : ReturnWindowPrefix P n (y (Fin.last n)) := by
    simpa using W.toPrefix (b := y (Fin.last n)) (fun i => max_le (inc.monotone (Fin.le_last _)) (inc.monotone (Fin.le_last _)))
  exact D.through_prefix_height_windows initial V inc dec ordered bounded ub deep rp a1 bridge

theorem PhysicalOuterPortrait.through_deep_windows_with_bridge {n k m t : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {z : Fin (k+1) → ℝ} {R H s l a b bound η u : ℝ}
    (D : PhysicalOuterPortrait P m y R H s l a b)
    (V : PhysicalHeightTests P R H s bound η (Sum.elim (Sum.elim y z) (fun _ : Unit => u))
      (Sum.elim (Sum.elim (fun i : Fin (n+1) => (-1:ℝ)^i.val) (fun i : Fin (k+1) => (-1:ℝ)^i.val))
        (fun _ : Unit => -((-1:ℝ)^k))))
    (inc : StrictMono y) (pos : ∀ i, 0<y i) (dec : StrictAnti z) (neg : ∀ i, z i<0)
    (bounded : ∀ i, |Sum.elim y z i|≤bound) (ub : |u|≤bound) (deep : u<z (Fin.last k))
    (rp : 0<R) (a1 : a≤1)
    (bridge : ∀ A : AscendingMark P 1 (R*a) (R*l) (R*b), ascentResidual A=0 →
      ∀ x v : ℝ, x<A.height → A.height<v → SignedOrdinaryHits P x ((-1:ℝ)^n) →
      SignedOrdinaryHits P v (-((-1:ℝ)^n)) → ReturnWindowPrefix P n x → ReturnWindowPrefix P (n+t) v) :
    ∃ v< -lowerHit (field (-P) 1) 1 H, SignedOrdinaryHits P v ((-1:ℝ)^k) ∧
      ReturnWindowPrefix P (n+(n+k)+t+1) v := by
  exact D.through_ordered_height_windows V inc dec (fun i j => ((neg j).trans (pos i)).le)
    bounded ub deep rp a1 bridge

theorem PhysicalOuterPortrait.through_deep_windows {n k m : ℕ} {P : ℝ[X]} {y : Fin (n+1) → ℝ}
    {z : Fin (k+1) → ℝ} {R H s l a b bound η u : ℝ}
    (D : PhysicalOuterPortrait P m y R H s l a b)
    (V : PhysicalHeightTests P R H s bound η (Sum.elim (Sum.elim y z) (fun _ : Unit => u))
      (Sum.elim (Sum.elim (fun i : Fin (n+1) => (-1:ℝ)^i.val) (fun i : Fin (k+1) => (-1:ℝ)^i.val))
        (fun _ : Unit => -((-1:ℝ)^k))))
    (inc : StrictMono y) (pos : ∀ i, 0<y i) (dec : StrictAnti z) (neg : ∀ i, z i<0)
    (bounded : ∀ i, |Sum.elim y z i|≤bound) (ub : |u|≤bound) (deep : u<z (Fin.last k))
    (rp : 0<R) (a1 : a≤1) :
    ∃ v< -lowerHit (field (-P) 1) 1 H, SignedOrdinaryHits P v ((-1:ℝ)^k) ∧
      ReturnWindowPrefix P (n+(n+k)+2) v := by
  apply D.through_deep_windows_with_bridge (t := 1) V inc pos dec neg bounded ub deep rp a1
  intro A _ x v low high left right windows
  exact windows.append D.doubleZero D.reflectedTail (low.trans high) left right

end SparseLienard
