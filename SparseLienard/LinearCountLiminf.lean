module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.Counts

public section

/-! A finite support realization bounds the common-field supremum. Any
fixed additive loss in a linear count disappears after division by k. -/
noncomputable section
namespace SparseLienard
open Set Filter Hilbert16Target
open scoped ENNReal Topology

theorem openRealization.le_cycleSup {K : Finset ℕ} {n : ℕ} (A : openRealization K n) (zero : 0∉K) :
    (n : ℝ≥0∞) ≤ cycleSup K.card true := by
  obtain ⟨_,_,⟨c,hc⟩,good⟩ := A
  obtain ⟨support,cycles⟩ := good c hc
  have hz : (primitive K c).eval 0=0 := by simp [← Polynomial.coeff_zero_eq_eval_zero,coeff_primitive,zero]
  exact le_iSup_of_le _ (le_iSup_of_le (congrArg Finset.card support) (le_iSup_of_le hz
    (le_iSup_of_le _ (le_iSup_of_le cycles le_rfl))))

theorem linear_count_liminf {f : ℕ → ℝ≥0∞} {a b : ℕ} (ha : 1≤a)
    (bound : ∀ᶠ k : ℕ in atTop, ((a*k-b : ℕ) : ℝ≥0∞)≤f k) :
    (a : ℝ≥0∞) ≤ liminf (fun k : ℕ => f k / k) atTop := by
  have ratio : Tendsto (fun k : ℕ => (a : ℝ)-(b : ℝ)/k) atTop (𝓝 (a : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (a:ℝ))).sub
      (tendsto_const_nhds.div_atTop (g := fun k : ℕ => (k : ℝ)) tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ => (b:ℝ)/k) atTop (𝓝 0))
  have lower : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal ((a:ℝ)-(b:ℝ)/k)≤f k/k := by
    filter_upwards [bound,eventually_gt_atTop b] with k hk large
    have pos : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have bk : b≤a*k := large.le.trans (by simpa using Nat.mul_le_mul_right k ha)
    have eq : (a:ℝ)-(b:ℝ)/k=((a*k-b:ℕ):ℝ)/k := by
      rw [Nat.cast_sub bk,Nat.cast_mul]
      field_simp
    rw [eq,ENNReal.ofReal_div_of_pos pos]
    simpa using ENNReal.div_le_div_right hk (k:ℝ≥0∞)
  have lim := (ENNReal.tendsto_ofReal ratio).liminf_eq
  simpa [lim] using liminf_le_liminf lower

end SparseLienard
