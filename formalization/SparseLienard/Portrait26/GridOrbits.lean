import SparseLienard.PeriodicSection
import SparseLienard.Portrait26.NearbyWindows

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target

/-- Vanishing of the two low coefficients holds for all real choices of
the seventh-power coefficient, including decimal controls outside the bracket. -/
theorem classical_divisible (a : ℝ) : Polynomial.X^2 ∣ classicalPrimitive a := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro k hk
  interval_cases k <;> simp [classicalPrimitive,coeff_rescaled,profile,terms,Terms.polynomial]

/-- Proposition S1 for globally periodic orbit images of the literal classical field.
No upper launch in any of the six closed valley intervals occurs on the decimal grid. -/
theorem decimal_grid_excludes_periodic_orbits (j : ℤ) (i : Fin 8) (valley : 2 ≤ i.val)
    {h : ℝ} (height : (classicalWindow i).Contains h) {O : Set Plane}
    (orbit : PeriodicOrbit (field (classicalPrimitive (grid j)) 1) O) : axis h ∉ O := by
  have positive : 0 < h := ((Rat.cast_pos (K := ℝ)).mpr (classicalWindows_ordered.1 i).1).trans_le height.1
  obtain ⟨u,b,⟨H⟩,⟨G⟩,sectionMark⟩ := matched_halves_of_periodic_orbit (classical_divisible _) zero_lt_one orbit
  intro member
  have sec : axis h ∈ O ∩ upperAxis := ⟨member,axis_mem_upper.mpr positive⟩
  rw [sectionMark,mem_singleton_iff] at sec
  obtain rfl := axis_injective sec
  exact decimal_grid_valley j i valley height ((lowerHit_eq H).trans (lowerHit_eq G).symm)

/-- Explicit link from the remaining analytic dependence of the return gap to
isolation of each of the eight already constructed physical periodic images. -/
theorem marked_isolated_of_analytic {a : ℝ} (ha : parameterBox.Contains a) (bal : balancedReference a)
    {i : Fin 8} {O : Set Plane} (marked : markedOrbit a i O)
    (regular : AnalyticOnNhd ℝ (fun y => lowerHit (field (classicalPrimitive a) 1) 1 y-
      lowerHit (field (classicalPrimitive a) 1) (-1) y)
      (Icc ((classicalWindow i).lo:ℝ) ((classicalWindow i).hi:ℝ))) :
    IsolatedOrbit (field (classicalPrimitive a) 1) O := by
  obtain ⟨orbit,h,inside,sectionMark⟩ := marked
  apply isolated_orbit_of_analytic_gap (S := Icc ((classicalWindow i).lo:ℝ) ((classicalWindow i).hi:ℝ))
    (classical_divisible _) zero_lt_one orbit sectionMark
    ⟨inside.1.le,inside.2.le⟩ isPreconnected_Icc regular
  refine ⟨(classicalWindow i).lo,left_mem_Icc.mpr (Rat.cast_le.mpr (classicalWindows_ordered.1 i).2.le),?_⟩
  obtain ⟨neg,_⟩|⟨pos,_⟩ := all_classical_window_signs ha bal i
  · exact sub_ne_zero.mp neg.ne
  · exact sub_ne_zero.mp pos.ne'

end SparseLienard.Portrait26
