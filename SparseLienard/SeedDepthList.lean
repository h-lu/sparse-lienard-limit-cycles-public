module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.OrderedSignLists

@[expose] public section

/-! Joining two bounded seed tests to the descending list. The first
height repeats the last height of the preceding block of common launches. -/
namespace SparseLienard
open Set

def seedDepthList {k : ℕ} (top near far : ℝ) (z : Fin (k+1) → ℝ) : Fin (k+2+1) → ℝ :=
  Fin.cons top (Fin.cons near (Fin.cons far (Fin.tail z)))

theorem seedDepthList_strictAnti {k : ℕ} {top near far : ℝ} {z : Fin (k+1) → ℝ}
    (dec : StrictAnti z) (order : z 0<far) (first : far<near) (second : near<top) :
    StrictAnti (seedDepthList top near far z) := by
  have more (i : Fin k) : z i.succ<far := (dec (Fin.succ_pos i)).trans order
  have low : StrictAnti (Fin.cons far (Fin.tail z)) :=
    (Fin.strictMono_cons (α := ℝᵒᵈ)).mpr ⟨more,fun _ _ h => dec (Fin.succ_lt_succ_iff.mpr h)⟩
  have middle : StrictAnti (Fin.cons near (Fin.cons far (Fin.tail z))) := by
    apply (Fin.strictMono_cons (α := ℝᵒᵈ)).mpr
    exact ⟨Fin.forall_fin_succ.mpr ⟨first,fun i => (more i).trans first⟩,low⟩
  apply (Fin.strictMono_cons (α := ℝᵒᵈ)).mpr
  exact ⟨Fin.forall_fin_succ.mpr ⟨second,Fin.forall_fin_succ.mpr ⟨first.trans second,fun i => ((more i).trans first).trans second⟩⟩,middle⟩

theorem seedDepthList_signs {k : ℕ} {top near far : ℝ} {z : Fin (k+1) → ℝ}
    (test : ℝ → ℝ → Prop) (topSign : test top 1) (nearSign : test near (-1)) (farSign : test far 1)
    (old : ∀ i : Fin (k+1), test (z i) ((-1:ℝ)^i.val)) :
    ∀ i, test (seedDepthList top near far z i) ((-1:ℝ)^i.val) := by
  intro i
  refine Fin.cases (by simpa [seedDepthList] using topSign) (fun j => ?_) i
  refine Fin.cases (by simpa [seedDepthList] using nearSign) (fun j => ?_) j
  refine Fin.cases (by simpa only [seedDepthList,Fin.cons_succ,Fin.cons_zero,Fin.val_succ,Fin.val_zero,pow_succ,pow_zero,one_mul,neg_mul_neg, mul_one] using farSign) (fun j => ?_) j
  simpa [seedDepthList,Fin.tail,pow_succ] using old j.succ

end SparseLienard
