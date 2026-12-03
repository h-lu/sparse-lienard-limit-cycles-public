import SparseLienard.Portrait26.SeedData
import SparseLienard.Portrait26.EndpointData

namespace SparseLienard.Portrait26
open Certificate

def halfSign (right : Bool) : ℚ := if right then 1 else -1

def seedRight : Box := rightBoxes.seedMin.mul (.point N)
def seedLeft : Box := leftBoxes.seedMin.mul (.point N)

def checkControl (s : ControlTest) : Bool :=
  let A := Box.point s.α
  let gap := (evaluate .value 1 true A s.rightMin).add (evaluate .value (-1) true A s.leftMin).neg
  rootCheck .slope 1 true true A s.rightMin (.point 0) &&
  rootCheck .slope (-1) true true A s.leftMin (.point 0) &&
  decide (parameterBox.lo ≤ s.α ∧ s.α ≤ parameterBox.hi ∧
    seedRight.lo ≤ s.rightMin.lo ∧ s.rightMin.hi ≤ seedRight.hi ∧
    seedLeft.lo ≤ s.leftMin.lo ∧ s.leftMin.hi ≤ seedLeft.hi) &&
  (if s.positive then decide (s.margin + s.errorBound < gap.lo)
   else decide (gap.hi < -(s.margin + s.errorBound)))

set_option maxRecDepth 20000 in
theorem controls_checked : controls.all checkControl = true := by decide +kernel

/-- These signs apply even after the specified independent one-sided
hit errors. Each stationary radius is validated against the derivative. -/
theorem control_stationary_gaps {s : ControlTest} (hs : s ∈ controls) :
    ∃ r l : ℝ, s.rightMin.Contains r ∧ s.leftMin.Contains l ∧
      quantity .slope 1 true s.α r = 0 ∧ quantity .slope (-1) true s.α l = 0 ∧
      ∀ er el : ℝ, 0 ≤ er → er ≤ s.errorBound → 0 ≤ el → el ≤ s.errorBound →
        let d := (quantity .value 1 true s.α r - er) - (quantity .value (-1) true s.α l - el)
        if s.positive then (s.margin : ℝ) < d else d < -(s.margin : ℝ) := by
  have check := List.all_eq_true.mp controls_checked s hs
  simp only [checkControl, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨⟨cr,cl⟩,_⟩,cs⟩ := check
  obtain ⟨r,hr,dr⟩ := rootCheck_sound cr (Box.mem_point s.α) (Box.mem_point 0)
  obtain ⟨l,hl,dl⟩ := rootCheck_sound cl (Box.mem_point s.α) (Box.mem_point 0)
  refine ⟨r,l,hr,hl,by simpa using dr,by simpa using dl,?_⟩
  intro er el er0 er1 el0 el1
  have diff := (evaluate_sound (Box.mem_point s.α) hr .value 1 true).add
    (evaluate_sound (Box.mem_point s.α) hl .value (-1) true).neg
  obtain ⟨lo,hi⟩ := diff
  dsimp only
  split <;> rename_i h
  · simp only [h, ↓reduceIte, decide_eq_true_eq] at cs
    have bound : (s.margin : ℝ) + s.errorBound < _ :=
      lt_of_lt_of_le (by exact_mod_cast cs) lo
    linarith
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at cs
    have b : _ < -((s.margin : ℝ) + s.errorBound) := hi.trans_lt (by exact_mod_cast cs)
    linarith

def seedLevel (h : ℚ) : Box := ⟨h-4/C,h⟩

def checkSeed (s : SeedTest) : Bool :=
  let evalA := fun side r => evaluate .action side true parameterBox r
  let sr := (evalA 1 s.rightTurn).add (evalA 1 seedRight).neg
  let sl := (evalA (-1) s.leftTurn).add (evalA (-1) seedLeft).neg
  let diff := sl.add sr.neg
  rootCheck .value 1 true true parameterBox s.rightTurn (seedLevel s.height) &&
  rootCheck .value (-1) true true parameterBox s.leftTurn (seedLevel s.height) &&
  (if s.positive then decide (1008 < diff.lo) else decide (diff.hi < -1008))

set_option maxRecDepth 20000 in
theorem seed_radii_checked :
    rootCheck .slope 1 true true parameterBox seedRight (.point 0) = true ∧
    rootCheck .slope (-1) true true parameterBox seedLeft (.point 0) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem seed_tests_checked : seedTests.all checkSeed = true := by decide +kernel

/-- At the three larger seed launches the signed action differences
tolerate errors of four units on each half. -/
theorem seed_cost_separation {s : SeedTest} (hs : s ∈ seedTests) {α r l ρr ρl er el : ℝ}
    (ha : parameterBox.Contains α) (hr : s.rightTurn.Contains r) (hl : s.leftTurn.Contains l)
    (hρr : seedRight.Contains ρr) (hρl : seedLeft.Contains ρl)
    (her : |er| ≤ 4) (hel : |el| ≤ 4) :
    let A := fun σ => quantity .action σ true α
    let d := (A (-1) l - A (-1) ρl + el) - (A 1 r - A 1 ρr + er)
    if s.positive then 1000 < d else d < -1000 := by
  have check := List.all_eq_true.mp seed_tests_checked s hs
  simp only [checkSeed, Bool.and_eq_true] at check
  have ar := (evaluate_sound ha hr .action 1 true).add (evaluate_sound ha hρr .action 1 true).neg
  have al := (evaluate_sound ha hl .action (-1) true).add (evaluate_sound ha hρl .action (-1) true).neg
  obtain ⟨lo,hi⟩ := al.add ar.neg
  obtain ⟨er0,er1⟩ := abs_le.mp her
  obtain ⟨el0,el1⟩ := abs_le.mp hel
  dsimp only
  split <;> rename_i sign
  · simp only [sign, ↓reduceIte, decide_eq_true_eq] at check
    have b : (1008 : ℝ) < _ := lt_of_lt_of_le (by exact_mod_cast check.2) lo
    linarith
  · simp only [Bool.eq_false_iff.mpr sign, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at check
    have b : _ < (-1008 : ℝ) := hi.trans_lt (by exact_mod_cast check.2)
    linarith

end SparseLienard.Portrait26
