import SparseLienard.CanonicalHit
import SparseLienard.FiniteFlight
import SparseLienard.Portrait26.PhysicalBounds

noncomputable section
namespace SparseLienard.Portrait26
open Set Hilbert16Target
open scoped Topology ContDiff

private theorem smooth_seedField :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (seedField z.1) z.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (seedField z.1) z.2 0)
    simp only [seedField,field_x,seed_profile,literal_profile]
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (seedField z.1) z.2 1)
    simp only [seedField,field_y]
    fun_prop

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
/-- Finite existence of the two reference half-flights over I is
sufficient for an exact common return strictly inside I. -/
theorem reference_balance_of_flights
    (flights : ∀ α ∈ Icc (parameterBox.lo:ℝ) (parameterBox.hi:ℝ),
      ∀ σ ∈ ({(1:ℝ),-1}:Set ℝ), ∃ b, Nonempty (HalfFlight (seedField α) σ ((D*N^14:ℚ):ℝ) b)) :
    ∃ α ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), ∃ b : ℝ,
      Nonempty (HalfFlight (seedField α) 1 ((D*N^14:ℚ):ℝ) b) ∧
      Nonempty (HalfFlight (seedField α) (-1) ((D*N^14:ℚ):ℝ) b) ∧
      ∃ O, PeriodicOrbit (seedField α) O ∧ O ∩ upperAxis = {axis ((D*N^14:ℚ):ℝ)} := by
  let W : ℝ := ((D*N^14:ℚ):ℝ)
  let I := Icc (parameterBox.lo:ℝ) (parameterBox.hi:ℝ)
  have ord : (parameterBox.lo:ℝ) ≤ parameterBox.hi := by
    exact_mod_cast (by decide +kernel : parameterBox.lo ≤ parameterBox.hi)
  have pos : (2:ℝ)^100 ≤ W := by norm_num [W,D,N]
  have atZero (α : ℝ) : (profile 1 true α).eval 0 = 0 := by simp [seed_profile,literal_profile]
  have cont {σ : ℝ} (mem : σ ∈ ({(1:ℝ),-1}:Set ℝ)) (nz : σ ≠ 0) :
      ContinuousOn (fun α => lowerHit (seedField α) σ W) I := by
    intro a ha
    obtain ⟨b,⟨H⟩⟩ := flights a ha σ mem
    change HalfFlight (seedField a) σ W b at H
    have dep : fieldValue (seedField a) (axis W) 0 ≠ 0 := by
      rw [seedField,field_x,axis_x,axis_y,atZero,sub_zero]; exact H.upper_pos.ne'
    have arr : fieldValue (seedField a) (axis b) 0 ≠ 0 := by
      rw [seedField,field_x,axis_x,axis_y,atZero,sub_zero]; exact H.lower_neg.ne
    exact (continuous_lowerHit_parameter seedField smooth_seedField H nz dep arr).continuousWithinAt
  let gap := fun a => lowerHit (seedField a) 1 W - lowerHit (seedField a) (-1) W
  have continuity : ContinuousOn gap I := (cont (by simp) one_ne_zero).sub
    (cont (by simp) (neg_ne_zero.mpr one_ne_zero))
  have actual (a : ℝ) (ha : a ∈ I) (σ : ℝ) (hσ : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
      Nonempty (HalfFlight (seedField a) σ W (lowerHit (seedField a) σ W)) := by
    obtain ⟨b,⟨H⟩⟩ := flights a ha σ hσ
    rw [lowerHit_eq H]
    exact ⟨H⟩
  have left := (binary_endpoint_margins pos le_rfl).1
    (actual _ (left_mem_Icc.mpr ord) 1 (by simp)).some
    (actual _ (left_mem_Icc.mpr ord) (-1) (by simp)).some
  have right := (binary_endpoint_margins pos le_rfl).2
    (actual _ (right_mem_Icc.mpr ord) 1 (by simp)).some
    (actual _ (right_mem_Icc.mpr ord) (-1) (by simp)).some
  have left' : 0 < gap parameterBox.lo := lt_trans (by positivity) left
  have right' : gap parameterBox.hi < 0 := lt_trans right (by norm_num)
  obtain ⟨a,ha,root⟩ := intermediate_value_Icc' ord continuity ⟨right'.le,left'.le⟩
  have al : (parameterBox.lo:ℝ) < a := ha.1.lt_of_ne (fun e => left'.ne' (e.symm ▸ root))
  have ar : a < (parameterBox.hi:ℝ) := ha.2.lt_of_ne (fun e => right'.ne (e ▸ root))
  have r := (actual a ha 1 (by simp)).some
  have l := actual a ha (-1) (by simp)
  have eq := sub_eq_zero.mp root
  rw [← eq] at l
  exact ⟨a,⟨al,ar⟩,_,⟨r⟩,l,periodicOrbit_of_halves (atZero a) r l.some⟩

theorem seed_divisible (α : ℝ) : Polynomial.X^2 ∣ profile 1 true α := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  interval_cases k <;> simp [profile,terms,Certificate.Terms.polynomial]

/-- Every tested launch, including the large reference, has a physical
return on both sides for the entire binary interval. -/
theorem seed_halfFlight {α W σ : ℝ} (ha : parameterBox.Contains α) (positive : 0 < W)
    (high : W ≤ ((D*N^14:ℚ):ℝ)) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    ∃ b, Nonempty (HalfFlight (seedField α) σ W b) := by
  have go (right : Bool) : ∃ b, Nonempty (HalfFlight (seedField α) (halfSign right) W b) := by
    apply halfFlight_of_radius_barrier (seed_divisible α) (by norm_num [C])
      (show (halfSign right:ℝ)*(halfSign right:ℝ) = 1 by cases right <;> norm_num [halfSign])
      positive (show 0 < (R:ℝ)*N by norm_num [R,N])
    exact high.trans_lt (outer_radius_test right ha)
  rcases side with eq|eq
  · subst σ; exact go true
  · change σ = -1 at eq; subst σ; exact go false

/-- Existence of an exactly balanced parameter with an actual closed
reference orbit at W = D N¹⁴. -/
theorem reference_balance :
    ∃ α ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), ∃ b : ℝ,
      Nonempty (HalfFlight (seedField α) 1 ((D*N^14:ℚ):ℝ) b) ∧
      Nonempty (HalfFlight (seedField α) (-1) ((D*N^14:ℚ):ℝ) b) ∧
      ∃ O, PeriodicOrbit (seedField α) O ∧ O ∩ upperAxis = {axis ((D*N^14:ℚ):ℝ)} := by
  apply reference_balance_of_flights
  exact fun _ ha _ hs => seed_halfFlight ha (by norm_num [D,N]) le_rfl hs

end SparseLienard.Portrait26
