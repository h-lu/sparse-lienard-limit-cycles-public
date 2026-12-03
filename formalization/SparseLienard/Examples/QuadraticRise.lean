import SparseLienard.SmallRiseLoss

/-! A quadratic rise whose perturbed profile first decreases near the
axis. Its lost squared slope is little-o of the linear coefficient. -/
noncomputable section
namespace SparseLienard.Examples
open Set Filter MeasureTheory
open scoped Topology

theorem quadratic_initial_rise_loss :
    Tendsto (fun t : ℝ => riseLoss (fun x => x^2-t*x) 0 1/t) (𝓝[>] 0) (𝓝 0) := by
  let q := fun x : ℝ => x^2
  have smooth : ContDiff ℝ 1 q := contDiff_id.pow 2
  obtain ⟨K,lip⟩ := smooth.contDiffOn.exists_lipschitzOnWith (s := Icc (0:ℝ) 1) one_ne_zero (convex_Icc ..) isCompact_Icc
  have dq (x : ℝ) : HasDerivAt q (2*x) x := by simpa [q] using hasDerivAt_pow 2 x
  refine rising_arc_loss_div_tendsto (L := 𝓝[>] (0:ℝ)) zero_le_one lip ?_ (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    self_mem_nhdsWithin ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with x hx
    rw [(dq x).deriv]; exact mul_pos (by norm_num) hx.1
  · apply Eventually.of_forall; intro t
    have reg : ContDiff ℝ 1 (fun x : ℝ => x^2-t*x) := (contDiff_id.pow 2).sub (contDiff_const.mul contDiff_id)
    exact reg.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    apply Eventually.of_forall; intro x
    have test := (dq x).sub ((hasDerivAt_id x).const_mul t)
    change HasDerivAt (fun x : ℝ => x^2-t*x) (2*x-t*1) x at test
    rw [test.deriv,(dq x).deriv,show 2*x-t*1-2*x= -t by ring,abs_neg,abs_of_pos (show 0<t from ht)]

end SparseLienard.Examples
