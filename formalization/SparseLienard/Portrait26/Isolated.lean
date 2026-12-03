import SparseLienard.AnalyticReturn
import SparseLienard.Portrait26.GridOrbits

noncomputable section
namespace SparseLienard.Portrait26
open Set Certificate Hilbert16Target

/-- The two canonical lower hits are analytic on the entire positive
axis for every value of the seventh-power coefficient. -/
theorem classical_gap_analytic (a : ℝ) :
    AnalyticOnNhd ℝ (fun y => lowerHit (field (classicalPrimitive a) 1) 1 y -
      lowerHit (field (classicalPrimitive a) 1) (-1) y) (Ioi 0) := by
  intro y hy
  have c : 0 < (C:ℝ) := by norm_num [C]
  have zero : (classicalPrimitive a).eval 0=0 := by simp [classicalPrimitive,literal_profile]
  have leg (σ : ℝ) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) (nz : σ ≠ 0) :
      AnalyticAt ℝ (lowerHit (field (classicalPrimitive a) 1) σ) y := by
    have H := (classical_flight_of_seed (seed_all_flights a (div_pos hy c) side).some).some
    rw [mul_div_cancel₀ _ c.ne'] at H
    exact analytic_lowerHit zero nz H
  exact (leg 1 (by simp) one_ne_zero).sub (leg (-1) (by simp) (by norm_num))

/-- The first seed sign rules out an annulus of periodic orbits for
every coefficient of the dyadic interval, including exact balance. -/
theorem classical_periodic_isolated {a : ℝ} (ha : parameterBox.Contains a) {O : Set Plane}
    (orbit : PeriodicOrbit (field (classicalPrimitive a) 1) O) :
    IsolatedOrbit (field (classicalPrimitive a) 1) O := by
  obtain ⟨h,b,⟨H⟩,_,mark⟩ := matched_halves_of_periodic_orbit (classical_divisible _) zero_lt_one orbit
  apply isolated_orbit_of_analytic_gap (S := Ioi 0) (classical_divisible _) zero_lt_one orbit mark
    H.upper_pos isPreconnected_Ioi (classical_gap_analytic a)
  exact ⟨((1/(100*C):ℚ):ℝ),by norm_num [C],sub_ne_zero.mp (first_classical_gap_negative ha).ne⟩

/-- The frozen degree-26 ordinary portrait, with actual planar
isolation at the unique exactly balanced coefficient. -/
theorem exact_ordinary_portrait : ExactOrdinaryPortrait := by
  obtain ⟨a,inside,bal,unique,supp,_,_,O,distinct,marks⟩ := balanced_eight_periodic_orbits
  exact ⟨a,inside,bal,unique,supp,O,distinct,fun i =>
    ⟨marks i,classical_periodic_isolated ⟨inside.1.le,inside.2.le⟩ (marks i).1⟩⟩

/-- An open interval in the seventh-power coefficient retains the same
eight windows and exact support, including planar isolation of the cycles. -/
theorem nearby_eight_isolated {a : ℝ} (ha : a ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ))
    (bal : balancedReference a) :
    ∃ r > (0:ℝ), ∀ v ∈ Ioo (a-r) (a+r), (classicalPrimitive v).support=support26 ∧
      ∃ O : Fin 8 → Set Plane, Function.Injective O ∧
        ∀ i, markedOrbit v i (O i) ∧ IsolatedOrbit (field (classicalPrimitive v) 1) (O i) := by
  obtain ⟨r,pos,window⟩ := nearby_eight_windows ha bal
  let s := min r (min (a-parameterBox.lo) (parameterBox.hi-a))
  have hs : 0<s := lt_min pos (lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2))
  refine ⟨s,hs,?_⟩
  intro v hv
  have sr : s≤r := min_le_left _ _
  have left : s≤a-parameterBox.lo := (min_le_right _ _).trans (min_le_left _ _)
  have right : s≤parameterBox.hi-a := (min_le_right _ _).trans (min_le_right _ _)
  have box : parameterBox.Contains v := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨support,O,distinct,marks⟩ := window v ⟨by linarith [hv.1],by linarith [hv.2]⟩
  exact ⟨support,O,distinct,fun i => ⟨marks i,classical_periodic_isolated box (marks i).1⟩⟩

end SparseLienard.Portrait26
