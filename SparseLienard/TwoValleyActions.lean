module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MultiValleyActions
public import SparseLienard.TwoValleyGeometry

public section

noncomputable section
namespace SparseLienard
open Set Polynomial

/-- A terminal test after one earlier valley. The hypotheses prescribe
both actual landings, the active inverse, and the order of the old crest. -/
theorem TwoValleys.outer_action_test {E Q g : ℝ[X]} {p₁ c₁ p₂ c₂ a₁ a₂ v h : ℝ}
    (shape : TwoValleys E p₁ c₁ p₂ c₂) (first : a₁∈Ioo 0 p₁) (land₁ : E.eval a₁=E.eval c₁)
    (second : a₂∈Ioo c₁ p₂) (land₂ : E.eval a₂=E.eval c₂) (hit : E.eval v=h)
    (high : E.eval p₁<h) (floorReg : h≠E.eval c₂) (crestReg : h≠E.eval p₂)
    (lowSide : h<E.eval c₂ → v∈Ioo c₁ p₂) (highSide : ¬h<E.eval c₂ → c₂<v)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    let U := radialVariation g Q
    let off := U a₁-U c₁+g.eval a₁*Q.eval c₁
    let V := lastValleyValues h (E.eval c₂) (E.eval p₂) off (U v) (U a₂+g.eval a₂*Q.eval c₂) (U c₂)
    Nonempty (PositiveActionTest E Q g h V.1 V.2) := by
  let history := shape.history first land₁
  have off : history.offset g Q=radialVariation g Q a₁-radialVariation g Q c₁+g.eval a₁*Q.eval c₁ := by
    simp [history,TwoValleys.history,ValleyHistory.offset]
  simpa only [off] using shape.outer.action_test history second land₂ hit (shape.before high)
    floorReg crestReg lowSide highSide qz gd

/-- The second floor bounds the complete ray beyond the second crest. -/
theorem TwoValleys.after_second_crest {E : ℝ[X]} {p₁ c₁ p₂ c₂ y : ℝ}
    (S : TwoValleys E p₁ c₁ p₂ c₂) (after : p₂≤y) : E.eval c₂≤E.eval y := by
  rcases le_total y c₂ with yc|cy
  · exact S.outer.fall.antitoneOn ⟨after,yc⟩ (right_mem_Icc.mpr S.outer.peak_lt.le) yc
  · exact S.outer.tail.monotoneOn (Set.mem_Ici.mpr (le_refl c₂)) cy cy

/-- A second valley above the tested cap and the first floor preserves
all three inner action formulas. The old inverse lies before the second crest. -/
theorem TwoValleys.inner_action_test {E Q g : ℝ[X]} {p₁ c₁ p₂ c₂ a v h : ℝ}
    (S : TwoValleys E p₁ c₁ p₂ c₂) (reg : ∀ x∈Ioo 0 p₁, E.derivative.eval x≠0)
    (land : a∈Ioo 0 p₁) (level : E.eval a=E.eval c₁) (hit : E.eval v=h)
    (axis : E.eval 0<h) (vc : v<p₂) (tall : max h (E.eval c₁)<E.eval c₂)
    (hc : h≠E.eval c₁) (hp : h≠E.eval p₁)
    (low : h<E.eval c₁ → v∈Ioo 0 p₁) (high : ¬h<E.eval c₁ → c₁<v)
    (qz : Q.eval 0=0) (gd : ∀ x, E.derivative.eval x=x*g.eval x) :
    let U := radialVariation g Q
    let V := lastValleyValues h (E.eval c₁) (E.eval p₁) 0 (U v) (U a+g.eval a*Q.eval c₁) (U c₁)
    Nonempty (PositiveActionTest E Q g h V.1 V.2) := by
  let bend : ValleyBend E 0 p₁ c₁ := ⟨S.first_pos,S.first_lt,S.first_rise,S.first_fall,S.first_critical,reg⟩
  exact bend.action_test_before S.outer.start_lt vc S.outer.rise S.outer.first_regular
    (fun _ hy => tall.trans_le (S.after_second_crest hy.le)) ValleyHistory.axis land level hit
    (fun x hx => (le_antisymm hx.2 hx.1) ▸ axis) hc hp low high qz gd

end SparseLienard
