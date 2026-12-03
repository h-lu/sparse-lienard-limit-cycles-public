import SparseLienard.RisingArcLoss

/-! A family of Lipschitz profiles close in slope to a fixed rise loses
little-o of the slope error when its initial dips are removed. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory
open scoped Topology NNReal

theorem rising_arc_loss_div_tendsto {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {a c : ℝ} (ac : a≤c) {q : ℝ → ℝ} {K : ℝ≥0} (qlip : LipschitzOnWith K q (Icc a c))
    (rise : ∀ᵐ x ∂volume.restrict (Ioo a c), 0<deriv q x)
    {p : ι → ℝ → ℝ} {D : ι → ℝ} (small : Tendsto D L (𝓝 0))
    (pos : ∀ᶠ i in L, 0<D i)
    (lip : ∀ᶠ i in L, ∃ k, LipschitzOnWith k (p i) (Icc a c))
    (close : ∀ᶠ i in L, ∀ᵐ x ∂volume.restrict (Ioo a c), |deriv (p i) x-deriv q x|≤D i) :
    Tendsto (fun i => riseLoss (p i) a c/D i) L (𝓝 0) := by
  let I := Ioo a c
  let μ := volume.restrict I
  let χ := fun (d x : ℝ) => if deriv q x≤d then (1:ℝ) else 0
  have chiMeas (d : ℝ) : Measurable (χ d) :=
    measurable_const.ite (measurableSet_le (measurable_deriv _) measurable_const) measurable_const
  have chiBound (d x : ℝ) : 0≤χ d x ∧ χ d x≤1 := by dsimp only [χ]; split <;> norm_num
  have one : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrableOn_const (by simp [I,Real.volume_Ioo])
  have chiInt (d : ℝ) : Integrable (χ d) μ := one.mono' (chiMeas d).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (chiBound d x).1]; exact (chiBound d x).2)
  have thin : Tendsto (fun i => ∫ x, χ (D i) x ∂μ) L (𝓝 0) := by
    have zero : (∫ _ : ℝ, (0:ℝ) ∂μ)=0 := by simp
    rw [← zero]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun _ => (chiMeas _).aestronglyMeasurable) ?_ one ?_
    · exact .of_forall fun i => .of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (chiBound (D i) x).1]; exact (chiBound _ x).2
    · filter_upwards [rise] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [small.eventually_lt_const hx] with i hi
      simp [χ,not_le.mpr hi]
  let M := (K:ℝ)+1
  have mn : 0≤M := by dsimp [M]; positivity
  have bound : ∀ᶠ i in L, 0≤riseLoss (p i) a c/D i ∧
      riseLoss (p i) a c/D i≤2*M*(∫ x, χ (D i) x ∂μ) := by
    filter_upwards [pos,lip,close,small.eventually_lt_const zero_lt_one] with i dp ⟨k,pk⟩ dc d1
    have slope : ∀ᵐ x ∂μ, |deriv (p i) x|≤M := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := c)),dc] with x hx diff
      have b := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) qlip
      have tri := abs_sub_le (deriv (p i) x) (deriv q x) 0
      simp only [Real.norm_eq_abs,sub_zero] at b tri
      dsimp only [M]; linarith
    have loss := (rising_arc_loss ac pk mn slope).2
    have abi : AbsolutelyContinuousOnInterval (p i) a c :=
      (uIcc_of_le ac ▸ pk : LipschitzOnWith k (p i) (uIcc a c)).absolutelyContinuousOnInterval
    have int : Integrable (deriv (p i)) μ := abi.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self
    have nonneg : Integrable (fun x => max (-(deriv (p i) x)) 0) μ := int.neg.sup (integrable_zero _ _ _)
    have point : ∀ᵐ x ∂μ, max (-(deriv (p i) x)) 0≤D i*χ (D i) x := by
      filter_upwards [rise,dc] with x qr h
      have diff := (abs_le.mp h).1
      dsimp only [χ]; split <;> rename_i whereQ
      · rw [mul_one]; exact max_le (by linarith) dp.le
      · rw [mul_zero]; exact max_le (by linarith [lt_of_not_ge whereQ]) le_rfl
    have cmp := integral_mono_ae nonneg ((chiInt (D i)).const_mul _) point
    rw [integral_const_mul] at cmp
    refine ⟨div_nonneg loss.1 dp.le,(div_le_iff₀ dp).mpr ?_⟩
    exact loss.2.trans ((mul_le_mul_of_nonneg_left cmp (by positivity : 0≤2*M)).trans_eq (by ring))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  simpa only [mul_zero] using thin.const_mul (2*M)

end SparseLienard
