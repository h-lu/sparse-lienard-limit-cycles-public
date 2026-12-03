import SparseLienard.Portrait26.SmallSign
import SparseLienard.Scaling

noncomputable section
namespace SparseLienard.Portrait26
open Set Hilbert16Target

theorem classical_in_seed_units (a : ℝ) :
    rescaled (profile 1 true a) 1 (C:ℝ) = classicalPrimitive a := by
  apply Polynomial.funext
  intro x
  simp only [classicalPrimitive,eval_rescaled,div_one,seed_profile]
  ring

/-- Field, clock and both section ordinates are transported together. -/
theorem classical_flight_of_seed {a σ h b : ℝ} (H : HalfFlight (seedField a) σ h b) :
    Nonempty (HalfFlight (field (classicalPrimitive a) 1) σ ((C:ℝ)*h) ((C:ℝ)*b)) := by
  have G := H.rescale (A := 1) (B := (C:ℝ)) zero_lt_one (by norm_num [C])
  have strength : 1/(C:ℝ)^2*((C:ℝ)/1)^2 = 1 := by norm_num [C]
  simpa only [classical_in_seed_units,strength] using Nonempty.intro G

theorem classical_lowerHit {a W σ : ℝ} (ha : parameterBox.Contains a) (pos : 0 < W)
    (high : W ≤ ((D*N^14:ℚ):ℝ)) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    lowerHit (field (classicalPrimitive a) 1) σ ((C:ℝ)*W) = (C:ℝ)*lowerHit (seedField a) σ W :=
  lowerHit_eq (classical_flight_of_seed (seed_canonical_flight ha pos high side).some).some

theorem classical_halfFlight {a h σ : ℝ} (ha : parameterBox.Contains a) (pos : 0 < h)
    (high : h ≤ ((C*D*N^14:ℚ):ℝ)) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    ∃ b, Nonempty (HalfFlight (field (classicalPrimitive a) 1) σ h b) := by
  have c : 0 < (C:ℝ) := by norm_num [C]
  have hc : h/C ≤ ((D*N^14:ℚ):ℝ) := (div_le_iff₀ c).mpr (by push_cast at high ⊢; linarith)
  obtain ⟨b,⟨H⟩⟩ := seed_halfFlight ha (div_pos pos c) hc side
  exact ⟨_,by simpa only [mul_div_cancel₀ _ c.ne'] using classical_flight_of_seed H⟩

theorem classical_reference_balance :
    ∃ a ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), balancedReference a ∧
      (∀ u, parameterBox.Contains u → balancedReference u → u = a) ∧
      (classicalPrimitive a).support = support26 ∧ ∃ O, PeriodicOrbit (field (classicalPrimitive a) 1) O ∧
        O ∩ upperAxis = {axis ((C*D*N^14:ℚ):ℝ)} := by
  obtain ⟨a,ha,bal,unique⟩ := reference_balance_unique
  obtain ⟨b,⟨r⟩,⟨l⟩⟩ := bal
  have z : (classicalPrimitive a).eval 0 = 0 := by simp [classicalPrimitive,literal_profile]
  refine ⟨a,ha,⟨b,⟨r⟩,⟨l⟩⟩,unique,classical_support ⟨ha.1.le,ha.2.le⟩,?_⟩
  simpa only [Rat.cast_mul,mul_assoc] using periodicOrbit_of_halves z
    (classical_flight_of_seed r).some (classical_flight_of_seed l).some

theorem first_classical_gap_negative {a : ℝ} (ha : parameterBox.Contains a) :
    let h := ((1/(100*C):ℚ):ℝ)
    lowerHit (field (classicalPrimitive a) 1) 1 h - lowerHit (field (classicalPrimitive a) 1) (-1) h < 0 := by
  have pos : 0 < (firstSeedLaunch:ℝ) := by norm_num [firstSeedLaunch,C]
  have high : (firstSeedLaunch:ℝ) ≤ ((D*N^14:ℚ):ℝ) := by norm_num [firstSeedLaunch,C,D,N]
  have eq : ((1/(100*C):ℚ):ℝ) = (C:ℝ)*firstSeedLaunch := by norm_num [firstSeedLaunch,C]
  simp only [eq,classical_lowerHit ha pos high (σ := 1) (by simp),
    classical_lowerHit ha pos high (σ := -1) (by simp),← mul_sub]
  exact mul_neg_of_pos_of_neg (by norm_num [C]) (first_seed_gap_negative ha)

end SparseLienard.Portrait26
