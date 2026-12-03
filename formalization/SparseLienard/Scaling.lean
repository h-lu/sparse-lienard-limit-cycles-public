import SparseLienard.CoordinateChange
import SparseLienard.Portrait26.Profile

noncomputable section
namespace SparseLienard
open Polynomial Hilbert16Target
namespace Portrait26

def classicalPrimitive (α : ℝ) : ℝ[X] :=
  rescaled (profile 1 false α) N ((C:ℝ)*(N:ℝ)^14)

theorem classical_support {α : ℝ} (ha : parameterBox.Contains α) :
    (classicalPrimitive α).support = support26 := by
  rw [classicalPrimitive,support_rescaled,exact_support ha] <;> norm_num [C,N]

theorem classical_velocity {α t : ℝ} {γ : ℝ → Plane}
    (ode : HasDerivAt γ (fieldValue (field (profile 1 false α) ε)
      (γ ((C*(N:ℝ)^13)*t))) ((C*(N:ℝ)^13)*t)) :
    let η := fun s => scaleState N ((C:ℝ)*(N:ℝ)^14) (γ ((C*(N:ℝ)^13)*s))
    HasDerivAt η (fieldValue (field (classicalPrimitive α) 1) (η t)) t := by
  have hN : 0 < (N:ℝ) := by norm_num [N]
  have hC : 0 < (C:ℝ) := by norm_num [C]
  have time : ((C:ℝ)*(N:ℝ)^14)/N = C*(N:ℝ)^13 := by
    field_simp
  have strength : (ε:ℝ)*(C*(N:ℝ)^13)^2 = 1 := by norm_num [ε,C,N]
  have h := scaled_velocity (P := profile 1 false α) (ε := (ε:ℝ)) (t := t) hN
    (mul_pos hC (pow_pos hN 14)) (by simpa only [time] using ode)
  simpa only [time,strength,classicalPrimitive] using h

end Portrait26
end SparseLienard
