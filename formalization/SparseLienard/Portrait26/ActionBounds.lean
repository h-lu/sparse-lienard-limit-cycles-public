import SparseLienard.CoefficientVariation
import SparseLienard.ActionVariation
import SparseLienard.Portrait26.Deficit

noncomputable section
namespace SparseLienard.Portrait26
open Polynomial Certificate Set

/-- Polynomial extension of the dimensionless reflected profile's derivative divided by radius. -/
def outerSlope (right : Bool) (a : ℝ) : ℝ[X] :=
  ((terms (halfSign right) false).radialSlope).polynomial (input B a 0)

theorem outer_profile_eval (right : Bool) (a t : ℝ) : (profile (halfSign right) false a).eval t =
    (profile 1 false a).eval ((halfSign right:ℝ)*t) := by
  cases right <;> simp [halfSign,literal_profile]
  ring

theorem outerSlope_identity (right : Bool) (a x : ℝ) :
    x*(outerSlope right a).eval x=(halfSign right:ℝ)*(profile 1 false a).derivative.eval ((halfSign right:ℝ)*x) := by
  have d := ((profile 1 false a).hasDerivAt ((halfSign right:ℝ)*x)).comp
    (h := fun t : ℝ => (halfSign right:ℝ)*t) x ((hasDerivAt_id x).const_mul (halfSign right:ℝ))
  have same := d.congr_of_eventuallyEq (Filter.Eventually.of_forall (outer_profile_eval right a))
  have factor := Terms.radialSlope_identity (terms (halfSign right) false) (input B a 0) x (by
    intro p hp
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
  exact factor.trans (by simpa [profile,mul_comm] using (((profile (halfSign right) false a).hasDerivAt x).unique same))

theorem outerSlope_norm (right : Bool) {a r : ℝ} (ha : parameterBox.Contains a)
    (lo : 0 ≤ r) (hi : r ≤ (R:ℝ)) :
    (terms (halfSign right) false).radialSlope.coefficientNorm (input B a 0) r ≤ 4358*10^7 := by
  let ts := (terms (halfSign right) false).radialSlope
  let bbox := boxes bBox parameterBox (.point 0)
  have env (i : Input) : (bbox i).Contains (input B a 0 i) := by
    cases i
    · exact B_mem
    · exact ha
    · exact_mod_cast Box.mem_point 0
  have cert : ts.normUpper bbox R < 4358*10^7 := by cases right <;> decide +kernel
  exact (Terms.coefficientNorm_mono ts _ lo hi).trans
    ((Terms.normUpper_sound ts env (by norm_num [R] : 0 ≤ R)).trans (by exact_mod_cast cert.le))

theorem outerSlope_variation (right : Bool) {a r : ℝ} (ha : parameterBox.Contains a)
    (lo : 0 ≤ r) (hi : r ≤ (R:ℝ)) :
    |(outerSlope right a).eval 0| + (∫ x in (0:ℝ)..r, |(outerSlope right a).derivative.eval x|) ≤ 4358*10^7 :=
  (Terms.endpoint_variation _ _ lo).trans (outerSlope_norm right ha lo hi)

theorem outerSlope_bound (right : Bool) {a r : ℝ} (ha : parameterBox.Contains a)
    (lo : 0 ≤ r) (hi : r ≤ (R:ℝ)) : |(outerSlope right a).eval r| ≤ 4358*10^7 :=
  (Terms.abs_eval_le_coefficientNorm _ _ lo).trans (outerSlope_norm right ha lo hi)

/-- The same radius barrier in the dimensionless variables of the action table. -/
theorem dimensionless_radius_test (right : Bool) {a : ℝ} (ha : parameterBox.Contains a) :
    (D:ℝ) < (profile 1 false a).eval ((halfSign right:ℝ)*R) := by
  have hn : 0 < (N:ℝ) := by norm_num [N]
  have bar := outer_radius_test right ha
  rw [seed_profile] at bar
  push_cast at bar
  rw [show (halfSign right:ℝ)*((R:ℝ)*N)/N=(halfSign right:ℝ)*R by field_simp] at bar
  exact (mul_lt_mul_iff_right₀ (pow_pos hn 14)).mp (by simpa only [mul_comm (D:ℝ)] using bar)

theorem dimensionless_flight (right : Bool) {a h : ℝ} (ha : parameterBox.Contains a)
    (pos : 0 < h) (high : h ≤ (D:ℝ)) :
    ∃ b, Nonempty (HalfFlight (field (profile 1 false a) ε) (halfSign right) h b) := by
  have div : X^2 ∣ profile 1 false a := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    interval_cases k <;> simp [profile,terms,Terms.polynomial]
  exact halfFlight_of_radius_barrier div (by norm_num [ε,C,N]) (by cases right <;> norm_num [halfSign]) pos
    (by norm_num [R] : 0 < (R:ℝ)) (high.trans_lt (dimensionless_radius_test right ha))

set_option exponentiation.threshold 2000 in
/-- Uniform physical inward-divergence error at every admissible launch on both sides of Table S1. -/
theorem table_inward_action_error (right : Bool) {a h b t : ℝ} (ha : parameterBox.Contains a)
    (H : HalfFlight (field (profile 1 false a) ε) (halfSign right) h b) (high : h ≤ (D:ℝ))
    (ht : t ∈ Ioo 0 H.time) (turn : H.path t 1=(profile 1 false a).eval (H.path t 0)) :
    let σ : ℝ := halfSign right
    let q := fun x => (profile 1 false a).eval (σ*x)
    let r := σ*H.path t 0
    |(ε:ℝ)*(∫ u in t..H.time, σ*(profile 1 false a).derivative.eval (H.path u 0))-
      inwardAction q (outerSlope right a) r| ≤ (1/2^880:ℝ)*R*(4358*10^7) := by
  have he : 0 < (ε:ℝ) := by norm_num [ε,C,N]
  have unit : (halfSign right:ℝ)*(halfSign right:ℝ)=1 := by cases right <;> norm_num [halfSign]
  have range := H.radial_range_of_barrier he.le unit (by norm_num [R] : 0 < (R:ℝ))
    (high.trans_lt (dimensionless_radius_test right ha)) t ⟨ht.1.le,ht.2.le⟩
  have main := H.inward_action_error he unit (by simp [literal_profile]) ht turn (outerSlope_identity right a)
  have root : Real.sqrt (ε:ℝ) = 1/2^880 := by
    rw [Real.sqrt_eq_iff_eq_sq he.le (by positivity),epsilon_exact]
    push_cast
    norm_num
  have bound := outerSlope_variation right ha range.1 range.2
  apply main.trans
  rw [root]
  calc
    _ ≤ (1/2^880:ℝ)*((halfSign right:ℝ)*H.path t 0)*(4358*10^7) :=
      mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity) range.1)
    _ ≤ _ := by gcongr; exact range.2

end SparseLienard.Portrait26
