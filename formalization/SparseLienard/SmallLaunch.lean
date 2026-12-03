import SparseLienard.LocalLaunch
import SparseLienard.Scaling

noncomputable section
namespace SparseLienard
open Set Filter Polynomial Hilbert16Target
open scoped Topology

theorem Portrait26.small_classical_launches {α : ℝ} (ha : Portrait26.parameterBox.Contains α) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ σ ∈ ({(1:ℝ),-1}:Set ℝ), ∃ b,
      Nonempty (HalfFlight (field (Portrait26.classicalPrimitive α) 1) σ a b) := by
  apply small_launch_halves
  apply X_pow_dvd_iff.mpr
  intro k hk
  apply notMem_support_iff.mp
  rw [Portrait26.classical_support ha]
  interval_cases k <;> decide +kernel

end SparseLienard
