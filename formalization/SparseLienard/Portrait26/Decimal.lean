import SparseLienard.LowerBarrier
import SparseLienard.Portrait26.Ordinary

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate
set_option maxRecDepth 10000

private def decimalBudget : ℚ := 46305/10^106

/-- A quadratic inner well and the degree-14 tail give the physical
one-sided error at the 102-place decimal controls, in seed coordinates. -/
theorem decimal_seed_envelope (right : Bool) {a W b ρ : ℝ} (ha : parameterBox.Contains a)
    (hr : (seedMinBox right).Contains ρ) (st : quantity .slope (halfSign right) true a ρ = 0)
    (H : HalfFlight (seedField a) (halfSign right) W b)
    (low : 2^100 ≤ W) (high : W ≤ ((D*N^14:ℚ):ℝ)) :
    0 ≤ quantity .value (halfSign right) true a ρ-b ∧
      quantity .value (halfSign right) true a ρ-b ≤ (46305/10^106:ℝ) := by
  let m := quantity .value (halfSign right) true a ρ
  let z : ℝ := 1/2^169
  have pos : 0 < z := by norm_num [z]
  have unit : (halfSign right:ℝ)*(halfSign right:ℝ)=1 := by cases right <;> norm_num [halfSign]
  have neg : m < 0 := by
    have test : (evaluate .value (halfSign right) true parameterBox (seedMinBox right)).hi < 0 := by
      cases right <;> decide +kernel
    exact (evaluate_sound ha hr .value _ true).2.trans_lt (by exact_mod_cast test)
  have loss := H.quadratic_tail_loss (P := profile 1 true a) (m := m) (A := 4) (ρ := ρ) (z := z)
    (by norm_num [C]) unit (by norm_num [R,N] : 0 < (R:ℝ)*N)
    (high.trans_lt (outer_radius_test right ha)) (neg.trans H.upper_pos).le (by norm_num) pos
    (by intro x hx near; rw [reflected_value]; exact quadratic_barrier right ha hr st ⟨hx.1,near⟩)
    (by
      intro x hx far
      rw [reflected_value]
      have tail := seed_tail right ha far hx.2
      change x^14/200 ≤ quantity .value (halfSign right) true a x at tail
      have small : (1+x)^2 ≤ (2*x)^2 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith) 2
      have big : (800:ℝ) ≤ x^11 := (by norm_num : (800:ℝ) ≤ 4^11).trans (pow_le_pow_left₀ (by norm_num) far 11)
      have cmp := mul_le_mul_of_nonneg_right big (pow_nonneg hx.1 3)
      nlinarith only [mul_le_mul_of_nonneg_left small hx.1,cmp,tail,neg])
  have pi := mul_le_mul_of_nonneg_left Real.pi_lt_four.le (show 0 ≤ 2*4/z by positivity)
  have budget : z^2 + (1/(C:ℝ)^2)*(2*4/z*4+1) ≤ (46305/10^106:ℝ) := by norm_num [z,C]
  refine ⟨(physical_seed_envelope right ha hr st H low high).1,loss.trans ?_⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add pi le_rfl)
    (by norm_num [C] : 0 ≤ 1/(C:ℝ)^2))).trans budget

def seedGap (a W : ℝ) : ℝ := lowerHit (seedField a) 1 W - lowerHit (seedField a) (-1) W

private theorem decimal_control {s : ControlTest} (mem : s ∈ controls)
    (budget : decimalBudget ≤ s.errorBound) {W : ℝ} (low : 2^100 ≤ W) (high : W ≤ ((D*N^14:ℚ):ℝ)) :
    if s.positive then (s.margin:ℝ) < seedGap s.α W else seedGap s.α W < -(s.margin:ℝ) := by
  obtain ⟨ρr,ρl,hr,hl,dr,dl,gap⟩ := control_stationary_gaps mem
  have cert := List.all_eq_true.mp controls_checked s mem
  simp only [checkControl,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨_,pa,qa,r₀,r₁,l₀,l₁⟩,_⟩ := cert
  have ha : parameterBox.Contains s.α := ⟨by exact_mod_cast pa,by exact_mod_cast qa⟩
  have rb : seedRight.Contains ρr := ⟨le_trans (by exact_mod_cast r₀) hr.1,hr.2.trans (by exact_mod_cast r₁)⟩
  have lb : seedLeft.Contains ρl := ⟨le_trans (by exact_mod_cast l₀) hl.1,hl.2.trans (by exact_mod_cast l₁)⟩
  have pos : 0 < W := lt_of_lt_of_le (by positivity) low
  have er := decimal_seed_envelope true ha rb dr (seed_all_flights s.α pos (σ := 1) (by simp)).some low high
  have el := decimal_seed_envelope false ha lb dl (seed_all_flights s.α pos (σ := -1) (by simp)).some low high
  have cap := (Rat.cast_le (K := ℝ)).mpr budget
  change ((46305/10^106:ℚ):ℝ) ≤ _ at cap
  push_cast at cap
  simpa only [halfSign,↓reduceIte,Bool.false_eq_true,sub_sub_cancel,seedGap] using
    gap _ _ er.1 (er.2.trans cap) el.1 (el.2.trans cap)

set_option maxRecDepth 10000 in
theorem decimal_endpoint_margins {W : ℝ} (low : 2^100 ≤ W) (high : W ≤ ((D*N^14:ℚ):ℝ)) :
    (425/10^104:ℝ) < seedGap (grid gridIndex) W ∧
      seedGap (grid (gridIndex+1)) W < -(219/10^103:ℝ) := by
  constructor
  · have h := decimal_control (s := controls[2]) (List.getElem_mem ..) (by decide +kernel) low high
    change ((425/10^104:ℚ):ℝ) < seedGap (grid gridIndex) W at h; push_cast at h; exact h
  · have h := decimal_control (s := controls[3]) (List.getElem_mem ..) (by decide +kernel) low high
    change seedGap (grid (gridIndex+1)) W < -((219/10^103:ℚ):ℝ) at h; push_cast at h; exact h

private theorem grid_mono : Monotone (fun j : ℤ => ((grid j:ℚ):ℝ)) := by
  intro a b h
  simp only [grid,Rat.cast_div,Rat.cast_intCast]
  gcongr

theorem decimal_grid_signs (j : ℤ) {W : ℝ} (low : 2^100 ≤ W) (high : W ≤ ((D*N^14:ℚ):ℝ)) :
    (j ≤ gridIndex → 0 < seedGap (grid j) W) ∧
      (gridIndex < j → seedGap (grid j) W < 0) := by
  have ⟨l,r⟩ := decimal_endpoint_margins low high
  have anti := (seed_gap_strictAnti (lt_of_lt_of_le (by positivity) low)).antitone
  exact ⟨fun le => (lt_trans (by norm_num : (0:ℝ) < 425/10^104) l).trans_le (anti (grid_mono le)),
    fun gt => (anti (grid_mono (show gridIndex+1 ≤ j by omega))).trans_lt (lt_trans r (by norm_num : -(219/10^103:ℝ) < 0))⟩

theorem balanced_decimal_location {a : ℝ} (bal : balancedReference a) :
    ((grid gridIndex:ℚ):ℝ) < a ∧ a < ((grid (gridIndex+1):ℚ):ℝ) := by
  let W : ℝ := ((D*N^14:ℚ):ℝ)
  have ⟨l,r⟩ := decimal_endpoint_margins (W := W) (by norm_num [W,D,N]) le_rfl
  obtain ⟨b,⟨H⟩,⟨G⟩⟩ := bal
  have zero : seedGap a W = 0 := by simp only [seedGap,W,lowerHit_eq H,lowerHit_eq G,sub_self]
  have anti : Antitone (fun u => seedGap u W) := (seed_gap_strictAnti (by norm_num [W,D,N])).antitone
  constructor
  · exact lt_of_not_ge (fun le => (lt_trans (by norm_num : (0:ℝ) < 425/10^104) l).not_ge ((anti le).trans_eq zero))
  · exact lt_of_not_ge (fun le => (lt_trans r (by norm_num : -(219/10^103:ℝ) < 0)).not_ge (zero.symm.trans_le (anti le)))

/-- With the other six coefficients frozen, no 102-place grid value
has a closed ordinary return in any of the six classical valley windows. -/
theorem decimal_grid_valley (j : ℤ) (i : Fin 8) (valley : 2 ≤ i.val) {h : ℝ}
    (height : (classicalWindow i).Contains h) :
    let X := field (classicalPrimitive (grid j)) 1
    lowerHit X 1 h ≠ lowerHit X (-1) h := by
  have limits : ∀ n : Fin 8, 2 ≤ n.val → C*2^100 ≤ (classicalWindow n).lo ∧
      (classicalWindow n).hi ≤ C*(D*N^14) := by decide +kernel
  let W := h/(C:ℝ)
  have c : 0 < (C:ℝ) := by norm_num [C]
  have eq : (C:ℝ)*W = h := mul_div_cancel₀ _ c.ne'
  obtain ⟨bot,top⟩ := limits i valley
  have low : 2^100 ≤ W := (le_div_iff₀ c).mpr (by
    have a : (C:ℝ)*2^100 ≤ (classicalWindow i).lo := by exact_mod_cast bot
    linarith [height.1])
  have high : W ≤ ((D*N^14:ℚ):ℝ) := (div_le_iff₀ c).mpr (by
    have a : ((classicalWindow i).hi:ℝ) ≤ (C:ℝ)*((D*N^14:ℚ):ℝ) := by exact_mod_cast top
    linarith [height.2])
  have hit (σ : ℝ) (mem : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
      lowerHit (field (classicalPrimitive (grid j)) 1) σ h = (C:ℝ)*lowerHit (seedField (grid j)) σ W := by
    rw [← eq]
    exact lowerHit_eq (classical_flight_of_seed (seed_all_flights (grid j)
      (lt_of_lt_of_le (by positivity) low) mem).some).some
  dsimp only
  rw [hit 1 (by simp),hit (-1) (by simp),ne_eq,mul_right_inj' c.ne']
  intro same
  have zero : seedGap (grid j) W = 0 := sub_eq_zero.mpr same
  have signs := decimal_grid_signs j low high
  rcases le_or_gt j gridIndex with le|gt
  · exact (signs.1 le).ne' zero
  · exact (signs.2 gt).ne zero

end SparseLienard.Portrait26
