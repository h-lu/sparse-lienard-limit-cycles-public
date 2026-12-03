import SparseLienard.FiniteFlight

/-! Standalone application of the finite-flight theorem to a quadratic
classical primitive. Both half-arcs are related by time reversal and reflection. -/

noncomputable section
namespace SparseLienard
open Polynomial Set Hilbert16Target

/-- The quadratic primitive X² has a physical periodic orbit through
every positive axis launch. No R48 constants or certificates are imported. -/
theorem quadratic_periodic_launch {h : ℝ} (pos : 0 < h) :
    ∃ O, PeriodicOrbit (field (X^2) 1) O ∧ O ∩ upperAxis = {axis h} := by
  obtain ⟨_,⟨H⟩⟩ := halfFlight_of_radius_barrier (P := (X^2:ℝ[X])) dvd_rfl
    (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)*1=1) pos (R := h+1) (by linarith) (by
      simp; nlinarith [sq_nonneg h])
  exact periodicOrbit_of_halves (by simp) H (H.reflect_even (by intro x; simp))

end SparseLienard
