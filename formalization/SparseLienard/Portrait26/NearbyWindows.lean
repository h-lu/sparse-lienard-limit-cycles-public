import SparseLienard.Portrait26.EightOrbits

noncomputable section
namespace SparseLienard.Portrait26
open Set Filter Hilbert16Target
open scoped Topology ContDiff

theorem classical_parameter_continuity {h σ : ℝ} (h0 : 0 < h) (side : σ ∈ ({(1:ℝ),-1}:Set ℝ)) :
    Continuous (fun a => lowerHit (field (classicalPrimitive a) 1) σ h) := by
  let X := fun a => field (classicalPrimitive a) 1
  have smooth : ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (X z.1) z.2) := by
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (X z.1) z.2 0)
      simp only [X,field_x,classicalPrimitive,eval_rescaled,literal_profile]
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℝ × Plane => fieldValue (X z.1) z.2 1)
      simp only [X,field_y]; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro a
  have c : 0 < (C:ℝ) := by norm_num [C]
  have H := (classical_flight_of_seed (seed_all_flights a (div_pos h0 c) side).some).some
  rw [mul_div_cancel₀ _ c.ne'] at H
  have zero : (classicalPrimitive a).eval 0=0 := by simp [classicalPrimitive,literal_profile]
  apply continuous_lowerHit_parameter X smooth H
  · rcases side with eq|eq; simp [eq]; change σ=-1 at eq; simp [eq]
  · simp [X,zero,H.upper_pos.ne']
  · simp [X,zero,H.lower_neg.ne]

/-- All eight strict sign brackets and their distinct marked ordinary orbits persist
on one open interval neighborhood in the seventh-power coefficient. -/
theorem nearby_eight_windows {a : ℝ} (ha : a ∈ Ioo (parameterBox.lo:ℝ) (parameterBox.hi:ℝ))
    (bal : balancedReference a) :
    ∃ r > (0:ℝ), ∀ v ∈ Ioo (a-r) (a+r), (classicalPrimitive v).support=support26 ∧
      ∃ O : Fin 8 → Set Plane, Function.Injective O ∧ ∀ i, markedOrbit v i (O i) := by
  let d := fun v h => lowerHit (field (classicalPrimitive v) 1) 1 h-lowerHit (field (classicalPrimitive v) 1) (-1) h
  let bracket := fun v (i : Fin 8) => let W := classicalWindow i
    (d v W.lo < 0 ∧ 0 < d v W.hi) ∨ (0 < d v W.lo ∧ d v W.hi < 0)
  have stable (i : Fin 8) : ∀ᶠ v in 𝓝 a, bracket v i := by
    let W := classicalWindow i
    have lc := classicalWindows_ordered.1 i
    have cont (h : ℝ) (pos : 0 < h) : ContinuousAt (fun v => d v h) a :=
      ((classical_parameter_continuity pos (σ := 1) (by simp)).sub
       (classical_parameter_continuity pos (σ := -1) (by simp))).continuousAt
    have low := cont (W.lo:ℝ) (Rat.cast_pos.mpr lc.1)
    have high := cont (W.hi:ℝ) (Rat.cast_pos.mpr (lc.1.trans lc.2))
    rcases all_classical_window_signs ⟨ha.1.le,ha.2.le⟩ bal i with ⟨l,r⟩|⟨l,r⟩
    · filter_upwards [low.eventually_lt continuousAt_const l,continuousAt_const.eventually_lt high r] with v vl vr
      exact Or.inl ⟨vl,vr⟩
    · filter_upwards [continuousAt_const.eventually_lt low l,high.eventually_lt continuousAt_const r] with v vl vr
      exact Or.inr ⟨vl,vr⟩
  have all := (eventually_all.mpr stable).and (Ioo_mem_nhds ha.1 ha.2)
  obtain ⟨r,r0,inside⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨r,r0,?_⟩
  intro v hv
  have mem : v ∈ Metric.ball a r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hv.1,hv.2]
  obtain ⟨signs,param⟩ := inside mem
  have box : parameterBox.Contains v := ⟨param.1.le,param.2.le⟩
  exact ⟨classical_support box,eight_periodic_of_endpoint_signs box signs⟩

end SparseLienard.Portrait26
