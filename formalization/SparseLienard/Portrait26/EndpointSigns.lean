import SparseLienard.Portrait26.EndpointData

namespace SparseLienard.Portrait26

open Certificate

def levelBox (h : ℚ) : Box := ⟨h - R/(C*N^13), h⟩

def costDifference (e : Endpoint) : Box :=
  (costBox (-1) leftBoxes e.exterior e.leftTurn).add
    (costBox 1 rightBoxes e.exterior e.rightTurn).neg

/-- The published margin allows also for two finite action errors. -/
def costMargin : ℚ := 1/2^110
def actionError : ℚ := 365/10^256

def checkEndpoint (e : Endpoint) : Bool :=
  rootCheck .value 1 false true parameterBox e.rightTurn (levelBox e.height) &&
  rootCheck .value (-1) false true parameterBox e.leftTurn (levelBox e.height) &&
  (if e.positive then decide (costMargin + 2*actionError < (costDifference e).lo)
   else decide ((costDifference e).hi < -(costMargin + 2*actionError)))

set_option maxRecDepth 20000 in
theorem right_shape_checked : checkShape 1 rightBoxes = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem left_shape_checked : checkShape (-1) leftBoxes = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem all_endpoints_checked : endpoints.all checkEndpoint = true := by decide +kernel

theorem table_heights_and_signs :
    endpoints.map (fun e => (e.height, e.positive)) =
      [(7/10000,false),(8/10000,true),(11/1000,true),(116/10000,false),
       (122/10000,false),(128/10000,true),(7/100,true),(85/1000,false),
       (82000,false),(140000,true),(1000000,true),(3000000,false)] := by decide +kernel

theorem endpoint_inverses (e : Endpoint) (he : e ∈ endpoints) {α u v : ℝ}
    (ha : parameterBox.Contains α) (hu : (levelBox e.height).Contains u)
    (hv : (levelBox e.height).Contains v) :
    (∃ t, e.rightTurn.Contains t ∧ (profile 1 false α).eval t = u) ∧
    (∃ t, e.leftTurn.Contains t ∧ (profile (-1) false α).eval t = v) := by
  have checks := List.all_eq_true.mp all_endpoints_checked e he
  simp only [checkEndpoint, Bool.and_eq_true] at checks
  exact ⟨rootCheck_sound checks.1.1 ha hu, rootCheck_sound checks.1.2 ha hv⟩

/-- All twelve strict signs for the *action expressions*, uniformly over
the reference parameter interval. The two errors are independent. -/
theorem endpoint_cost_separation (e : Endpoint) (he : e ∈ endpoints) {α t u δr δl : ℝ}
    (ha : parameterBox.Contains α) (right : Shape 1 α rightBoxes)
    (left : Shape (-1) α leftBoxes) (ht : e.rightTurn.Contains t) (hu : e.leftTurn.Contains u)
    (hr : |δr| ≤ (actionError : ℝ)) (hl : |δl| ≤ (actionError : ℝ)) :
    let d := (shapeCost left e.exterior u + δl) - (shapeCost right e.exterior t + δr)
    if e.positive then (costMargin : ℝ) < d else d < -(costMargin : ℝ) := by
  have chk := List.all_eq_true.mp all_endpoints_checked e he
  have h := (costBox_sound left ha hu e.exterior).add (costBox_sound right ha ht e.exterior).neg
  change (costDifference e).Contains (shapeCost left e.exterior u + -shapeCost right e.exterior t) at h
  obtain ⟨dl,du⟩ := h
  obtain ⟨rl,ru⟩ := abs_le.mp hr
  obtain ⟨ll,lu⟩ := abs_le.mp hl
  dsimp only
  split <;> rename_i sign
  · simp [checkEndpoint,sign] at chk
    have bd : (costMargin : ℝ)+2*actionError < (costDifference e).lo := by exact_mod_cast chk.2
    linarith
  · simp [checkEndpoint,sign] at chk
    have bd : ((costDifference e).hi : ℝ) + costMargin < -(2*(actionError : ℝ)) := by exact_mod_cast chk.2
    linarith

end SparseLienard.Portrait26
