import SparseLienard.CompactBrackets
import SparseLienard.Portrait26.Isolated

/-! Consequence for the full seven-dimensional coefficient space near
the ordinary portrait. The exact balance retains its isolated-orbit
statement with unspecified multipliers. -/
noncomputable section
namespace SparseLienard.Portrait26
open Set Polynomial
open scoped Topology

/-- A nearby coefficient vector on the literal seven-term support has
eight simultaneous hyperbolic cycles, persistent on a nonempty open
set. The original balanced vector supplies the actual eight brackets. -/
theorem open_eight_from_ordinary_portrait : openRealization support26 8 := by
  obtain ⟨a,inside,bal,_,support,_⟩ := classical_reference_balance
  have box : parameterBox.Contains a := ⟨inside.1.le,inside.2.le⟩
  let lo := fun i : Fin 8 => ((classicalWindow i).lo:ℝ)
  let hi := fun i : Fin 8 => ((classicalWindow i).hi:ℝ)
  have order (i j : Fin 8) (ij : i<j) : hi i≤lo j := Rat.cast_le.mpr (classicalWindows_ordered.2 i j ij).le
  have len (i : Fin 8) : lo i≤hi i := Rat.cast_le.mpr (classicalWindows_ordered.1 i).2.le
  have result := openRealization_of_signed_windows (classical_divisible a) (m := 7) (by decide) (by decide) lo hi len order
    (classical_window_flights box) (all_classical_window_signs box bal)
  rwa [support,Finset.insert_eq_of_mem (by decide : 7∈support26)] at result

end SparseLienard.Portrait26
