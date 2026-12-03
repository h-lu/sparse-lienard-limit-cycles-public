import SparseLienard.Portrait26.ClassicalReturns

noncomputable section
namespace SparseLienard.Portrait26
open Certificate Set Hilbert16Target

/-- The first two brackets are specified in W; the six valley brackets
are specified in y. Here all eight use the classical physical ordinate Y=CW. -/
def classicalWindow (i : Fin 8) : Box :=
  let seed (a b : ℚ) : Box := ⟨C*a,C*b⟩
  let valley (a b : ℚ) : Box := seed (N^14*a) (N^14*b)
  ![seed (1/(100*C^2)) 21,seed 22 32768,valley (7/10000) (8/10000),
    valley (11/1000) (116/10000),valley (122/10000) (128/10000),
    valley (7/100) (85/1000),valley 82000 140000,valley 1000000 3000000] i

theorem classicalWindows_ordered :
    (∀ i, 0 < (classicalWindow i).lo ∧ (classicalWindow i).lo < (classicalWindow i).hi) ∧
    (∀ i j : Fin 8, i < j → (classicalWindow i).hi < (classicalWindow j).lo) := by decide +kernel

def markedOrbit (α : ℝ) (i : Fin 8) (O : Set Plane) : Prop :=
  PeriodicOrbit (field (classicalPrimitive α) 1) O ∧
    ∃ h ∈ Ioo ((classicalWindow i).lo:ℝ) ((classicalWindow i).hi:ℝ), O ∩ upperAxis = {axis h}

/-- Paper-facing target for the exact eight ordinary cycles. -/
def ExactOrdinaryPortrait : Prop :=
  ∃ α ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ), balancedReference α ∧
    (∀ a, parameterBox.Contains a → balancedReference a → a = α) ∧
    (classicalPrimitive α).support = support26 ∧
    ∃ O : Fin 8 → Set Plane, Function.Injective O ∧
      ∀ i, markedOrbit α i (O i) ∧ IsolatedOrbit (field (classicalPrimitive α) 1) (O i)

/-- The eight certified ranges distinguish the orbit images even if the
orbits have equal periods or intersect the lower axis at nearby ordinates. -/
theorem distinct_marked_orbits {α : ℝ} {O : Fin 8 → Set Plane} (marks : ∀ i, markedOrbit α i (O i)) :
    Function.Injective O := by
  have ordered {i j : Fin 8} (lt : i < j) : O i ≠ O j := by
    obtain ⟨_,h,hh,hit⟩ := marks i
    obtain ⟨_,k,hk,hit'⟩ := marks j
    have sep : ((classicalWindow i).hi:ℝ) < (classicalWindow j).lo :=
      Rat.cast_lt.mpr (classicalWindows_ordered.2 _ _ lt)
    have ne := (hh.2.trans (sep.trans hk.1)).ne
    intro eq
    rw [eq,hit'] at hit
    exact ne (axis_injective (singleton_injective hit.symm))
  intro i j e
  exact le_antisymm (le_of_not_gt fun lt => ordered lt e.symm) (le_of_not_gt fun lt => ordered lt e)

/-- Physical endpoint signs and existence of the flights on the eight
intervals suffice for eight distinct periodic orbits in the classical field. -/
theorem eight_periodic_of_signed_windows (α : ℝ)
    (flights : ∀ i h, (classicalWindow i).Contains h → ∀ σ ∈ ({(1:ℝ),-1}:Set ℝ),
      ∃ b, Nonempty (HalfFlight (field (classicalPrimitive α) 1) σ h b))
    (signs : let F := field (classicalPrimitive α) 1
      let d := fun h => lowerHit F 1 h - lowerHit F (-1) h
      ∀ i, let W := classicalWindow i
        (d W.lo < 0 ∧ 0 < d W.hi) ∨ (0 < d W.lo ∧ d W.hi < 0)) :
    ∃ O : Fin 8 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit α i (O i) := by
  have zero : (classicalPrimitive α).eval 0 = 0 := by simp [classicalPrimitive,literal_profile]
  have each (i : Fin 8) : ∃ O, markedOrbit α i O := by
    have order := Rat.cast_le (K := ℝ) |>.mpr (classicalWindows_ordered.1 i).2.le
    obtain ⟨h,hh,O,hO,hit⟩ := orbit_in_bracket zero order (flights i) (signs i)
    exact ⟨O,hO,h,hh,hit⟩
  choose O mark using each
  exact ⟨O,distinct_marked_orbits mark,mark⟩

/-- Every ordinate of all eight stated windows belongs to both physical
return domains in the degree-26 classical field. -/
theorem classical_window_flights {a : ℝ} (ha : parameterBox.Contains a) (i : Fin 8) (h : ℝ)
    (height : (classicalWindow i).Contains h) (σ : ℝ) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    ∃ b, Nonempty (HalfFlight (field (classicalPrimitive a) 1) σ h b) := by
  have upper : ∀ j, (classicalWindow j).hi ≤ C*D*N^14 := by decide +kernel
  apply classical_halfFlight ha (lt_of_lt_of_le (by exact_mod_cast (classicalWindows_ordered.1 i).1) height.1)
    (height.2.trans (by exact_mod_cast upper i)) side

theorem eight_periodic_of_endpoint_signs {a : ℝ} (ha : parameterBox.Contains a)
    (signs : let X := field (classicalPrimitive a) 1
      let d := fun h => lowerHit X 1 h - lowerHit X (-1) h
      ∀ i, let W := classicalWindow i
        (d W.lo < 0 ∧ 0 < d W.hi) ∨ (0 < d W.lo ∧ d W.hi < 0)) :
    ∃ O : Fin 8 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit a i (O i) :=
  eight_periodic_of_signed_windows a (classical_window_flights ha) signs

end SparseLienard.Portrait26
