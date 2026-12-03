import SparseLienard.Subdivision
import SparseLienard.Portrait26.Seed

noncomputable section
namespace SparseLienard.Portrait26
open Certificate

private def coarseB : Box := ⟨1930581262187/10^12,1930581262188/10^12⟩
private def coarseA : Box := ⟨5585365201205/10^12,5585365201206/10^12⟩
private def coarseRadius (right : Bool) : Box :=
  if right then ⟨999999999999/10^12,1000000000001/10^12⟩
  else ⟨1658480471066/10^12,1658480471067/10^12⟩

def seedMinBox (right : Bool) := if right then seedRight else seedLeft

private def within (small big : Box) : Prop := big.lo ≤ small.lo ∧ small.hi ≤ big.hi
private instance (a b : Box) : Decidable (within a b) := inferInstanceAs (Decidable (_ ∧ _))

private theorem widen {a b : Box} {x : ℝ} (inBox : within a b) (hx : a.Contains x) :
    b.Contains x := ⟨le_trans (by exact_mod_cast inBox.1) hx.1, hx.2.trans (by exact_mod_cast inBox.2)⟩

private def remainderTest (right : Bool) (T : Box) : Bool :=
  let rem := Terms.groupedBox (boxes coarseB coarseA (.point 0)) T (coarseRadius right) 25
    (terms (halfSign right) true)
  decide (1/4 < rem.lo)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem remainder_checks (right : Bool) :
    subdivide (remainderTest right) 16 ⟨0,4⟩ = true := by
  cases right <;> decide +kernel

/-- The supplementary quadratic barrier at a stationary seed radius is
uniform throughout the published reference parameter box. -/
theorem quadratic_barrier (right : Bool) {α ρ x : ℝ} (ha : parameterBox.Contains α)
    (hr : (seedMinBox right).Contains ρ) (stationary : quantity .slope (halfSign right) true α ρ = 0)
    (hx : x ∈ Set.Icc (0:ℝ) 4) :
    (x-ρ)^2/4 ≤ quantity .value (halfSign right) true α x - quantity .value (halfSign right) true α ρ := by
  have hρ := widen (show within (seedMinBox right) (coarseRadius right) by cases right <;> decide +kernel) hr
  have hB := widen (show within bBox coarseB by decide +kernel) B_mem
  have hα := widen (show within parameterBox coarseA by decide +kernel) ha
  have env : ∀ i, (boxes coarseB coarseA (.point 0) i).Contains (input B α 0 i) := by
    intro i
    cases i
    · exact hB
    · exact hα
    · exact Box.mem_point 0
  obtain ⟨T,ht,check⟩ := subdivide_sound (remainder_checks right)
    (show (⟨0,4⟩ : Box).Contains x by simpa [Box.Contains] using hx)
  have encl := Terms.grouped_sound env ht hρ 25 (terms (halfSign right) true)
  have low : (1/4 : ℝ) < Terms.remainder (input B α 0) x ρ (terms (halfSign right) true) := by
    have cmp := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true check)
    push_cast at cmp
    exact cmp.trans_le encl.1
  have taylor := Terms.eval_remainder (input B α 0) x ρ (terms (halfSign right) true)
  change (profile (halfSign right) true α).derivative.eval ρ = 0 at stationary
  change _ - _ - (profile (halfSign right) true α).derivative.eval ρ * _ = _ at taylor
  rw [stationary,zero_mul,sub_zero] at taylor
  change _ ≤ (profile (halfSign right) true α).eval x - (profile (halfSign right) true α).eval ρ
  unfold profile
  rw [taylor]
  linarith [mul_le_mul_of_nonneg_left low.le (sq_nonneg (x-ρ))]

end SparseLienard.Portrait26
