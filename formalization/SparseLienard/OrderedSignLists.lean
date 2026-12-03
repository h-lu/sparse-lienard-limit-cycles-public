module
public import Mathlib.Tactic

public section

/-! Joining two ordered finite sign lists at separated heights. -/
namespace SparseLienard

/-- When the right list starts with the last sign of the left list,
discard its first test to obtain one list with the sum of their changes. -/
theorem splice_ordered_marks {m k : ℕ} {P : ℕ → ℝ → Prop}
    {h : Fin (m+1) → ℝ} {v : Fin (k+1) → ℝ} (hi : StrictMono h) (vi : StrictMono v)
    (pos : ∀ i, 0<h i) (apart : ∀ i l, h i<v l)
    (old : ∀ i, P i.val (h i))
    (new : ∀ l, P (m+l.val) (v l)) :
    ∃ H : Fin (m+k+1) → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ i, P i.val (H i) := by
  let H (i : Fin (m+k+1)) :=
    if t : i.val<m+1 then h ⟨i.val,t⟩ else v ⟨i.val-m,by omega⟩
  refine ⟨H,?_,?_,?_⟩
  · intro i l il
    have lt : i.val<l.val := il
    dsimp only [H]
    split <;> split
    · exact hi lt
    · exact apart _ _
    · omega
    · apply vi; change i.val-m<l.val-m; omega
  · intro i; dsimp only [H]; split
    · exact pos _
    · exact (pos 0).trans (apart 0 _)
  · intro i; dsimp only [H]; split
    · exact old ⟨i.val,by assumption⟩
    · rename_i outside
      have eq : i.val=m+(i.val-m) := by omega
      have fresh := new (⟨i.val-m,by omega⟩ : Fin (k+1))
      simpa only [← eq] using fresh

theorem splice_alternating_tests {m k : ℕ} {J : ℝ → ℝ}
    {h : Fin (m+1) → ℝ} {v : Fin (k+1) → ℝ} (hi : StrictMono h) (vi : StrictMono v)
    (pos : ∀ i, 0<h i) (apart : ∀ i l, h i<v l)
    (old : ∀ i, 0<(-1:ℝ)^i.val*J (h i))
    (new : ∀ l, 0<(-1:ℝ)^(m+l.val)*J (v l)) :
    ∃ H : Fin (m+k+1) → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ i, 0<(-1:ℝ)^i.val*J (H i) :=
  splice_ordered_marks (P := fun i x => 0<(-1:ℝ)^i*J x) hi vi pos apart old new

end SparseLienard
