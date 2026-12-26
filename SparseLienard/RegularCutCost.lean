module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.CappedWeight

public section

/-! Continuity of the capped action on a fixed cut with moving polynomial
coefficients. Several minimizing radii may have the same height. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem continuousAt_profileCap_cost (E Q R g k w : ℝ[X]) {A : ℝ} (ap : 0≤A) (h : ℝ) (v : ℝ×ℝ) :
    ContinuousAt (fun z => inwardWeightedAction (profileCap E Q R z h A)
      (perturbedPolynomial g k w z) A) v := by
  obtain ⟨M,cap⟩ := profileCap_sub_bound E Q R h A
  let f := fun (p : ℝ[X]) (z : ℝ×ℝ) => inwardWeightedAction (profileCap E Q R z h A) p A
  have each (p : ℝ[X]) : ContinuousAt (f p) v := by
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    let V := |p.eval A|+|p.eval 0|+(∫ x in (0:ℝ)..A, |p.derivative.eval x|)
    have lim : Tendsto (fun z : ℝ×ℝ => ((|z.1-v.1|+|z.2-v.2|)*M)*V) (𝓝 v) (𝓝 0) := by
      have cont : Continuous (fun z : ℝ×ℝ => ((|z.1-v.1|+|z.2-v.2|)*M)*V) := by fun_prop
      simpa using cont.continuousAt.tendsto (x := v)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ lim
    apply Eventually.of_forall; intro z
    rw [Real.dist_eq,abs_sub_comm]
    exact inwardWeightedAction_sub_le p ap (profileCap_continuous E Q R v h A) (profileCap_continuous E Q R z h A) (cap z v)
  have eq (z : ℝ×ℝ) := inwardWeightedAction_perturbed g k w z ap (profileCap_continuous E Q R z h A)
  simp_rw [eq]
  exact ((each g).add (continuous_fst.continuousAt.mul (each k))).add (continuous_snd.continuousAt.mul (each w))

end SparseLienard
