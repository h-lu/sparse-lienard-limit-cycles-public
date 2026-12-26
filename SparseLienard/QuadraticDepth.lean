module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PowerDepth

public section

/-! Bounds for signed integrals near a quadratic floor. The odd part
of the frozen numerator integrates to zero on a symmetric interval. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology

/-- On an interval of width at most half an inverse degree, all lower
powers are uniformly comparable to one. -/
theorem power_window_bounds {r t : ℝ} {k : ℕ} (rt : |r-1|≤t) (t1 : t≤1/2)
    (kt : (k:ℝ)*t≤1/2) : 1/2≤r^k ∧ r^k≤2 := by
  have nn := (abs_nonneg (r-1)).trans rt
  obtain ⟨lo,hi⟩ := abs_le.mp rt
  have rp : 0≤r := by linarith
  have base : 0≤1-t := by linarith
  have low : (1/2:ℝ)≤(1-t)^k := by
    have bern := one_add_mul_le_pow (a := -t) (by linarith) k
    rw [← sub_eq_add_neg] at bern; linarith only [bern,kt]
  have product : r*(1-t)≤1 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show r≤1+t by linarith) base,sq_nonneg t]
  have cap := pow_le_one₀ (mul_nonneg rp base) product (n := k)
  rw [mul_pow] at cap
  exact ⟨low.trans (pow_le_pow_left₀ base (by linarith) _),
    by nlinarith only [mul_le_mul_of_nonneg_left low (pow_nonneg rp k),cap]⟩

theorem power_window_error {r t : ℝ} {k : ℕ} (rt : |r-1|≤t) (t1 : t≤1/2)
    (kt : (k:ℝ)*t≤1/2) : |r^k-1|≤2*k*|r-1| := by
  have nn := (abs_nonneg (r-1)).trans rt
  have rp : 0≤r := by linarith [(abs_le.mp rt).1]
  have sum : (∑ i ∈ Finset.range k, r^i)≤2*k := by
    apply (Finset.sum_le_sum (g := fun _ => (2:ℝ)) ?_).trans_eq
    · simp; ring
    · intro i hi; have ik : (i:ℝ)≤k := by exact_mod_cast (Finset.mem_range.mp hi).le
      exact (power_window_bounds rt t1 ((mul_le_mul_of_nonneg_right ik nn).trans kt)).2
  rw [← geom_sum_mul,abs_mul,abs_of_nonneg (Finset.sum_nonneg fun i _ => pow_nonneg rp i)]
  exact mul_le_mul_of_nonneg_right sum (abs_nonneg _)

/-- A polynomial has a uniform first-order difference bound from one
throughout the compact interval. The quotient is itself a polynomial. -/
theorem polynomial_difference_at_one (P : ℝ[X]) : ∃ C≥(1:ℝ), ∀ r ∈ Icc (0:ℝ) 2,
    |P.eval r-P.eval 1|≤C*|r-1| ∧ |P.eval r|≤C := by
  obtain ⟨Q,eq⟩ := (show X-C (1:ℝ)∣P-C (P.eval 1) from X_sub_C_dvd_sub_C_eval)
  obtain ⟨M,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn Q.continuous.continuousOn
  obtain ⟨N,hn⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn P.continuous.continuousOn
  refine ⟨max 1 (max M N),le_max_left _ _,fun r hr => ⟨?_,?_⟩⟩
  · have q := congrArg (Polynomial.eval r) eq
    simp only [eval_sub,eval_C,eval_mul,eval_X] at q
    rw [q,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (((hm r hr).trans (le_max_left _ _)).trans (le_max_right _ _)) (abs_nonneg _)
  · exact ((hn r hr).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem inverse_square_difference {u v : ℝ} (hu : 1/2≤u) (hv : 1/2≤v) :
    |1/u^2-1/v^2|≤16*|u-v| := by
  have up : 0<u := by linarith
  have vp : 0<v := by linarith
  have iu : 0≤1/u := by positivity
  have iv : 0≤1/v := by positivity
  have u2 : 1/u≤2 := (div_le_iff₀ up).mpr (by linarith)
  have v2 : 1/v≤2 := (div_le_iff₀ vp).mpr (by linarith)
  have eq : 1/u^2-1/v^2=(v-u)*(1/u*(1/v)*(1/u+1/v)) := by field_simp; ring
  rw [eq,abs_mul,abs_sub_comm v u,abs_of_nonneg (mul_nonneg (mul_nonneg iu iv) (add_nonneg iu iv))]
  have bound := mul_le_mul (mul_le_mul u2 v2 iv (by norm_num)) (add_le_add u2 v2)
    (add_nonneg iu iv) (by norm_num : (0:ℝ)≤2*2)
  linarith only [mul_le_mul_of_nonneg_left bound (abs_nonneg (u-v))]

/-- Replacing a moving denominator and a moving prefactor by their
values in the symmetric quadratic model costs one order of distance. -/
theorem quadratic_odd_error {x N b D D₀ V L C : ℝ} (vp : 0<V) (lp : 0≤L) (cp : 0≤C)
    (hD : V/2≤D) (hD₀ : V/2≤D₀) (hn : |N-b|≤C*L*|x|) (hb : |b|≤C)
    (hd : |D-D₀|≤C*L*|x| *V) :
    |x*N/D^2-x*b/D₀^2|≤(4*C+16*C^2)*L*x^2/V^2 := by
  let u := D/V
  let v := D₀/V
  have hu : 1/2≤u := (le_div_iff₀ vp).mpr (by linarith)
  have hv : 1/2≤v := (le_div_iff₀ vp).mpr (by linarith)
  have up : 0<u := by linarith
  have diff : |u-v|≤C*L*|x| := by
    dsimp only [u,v]; rw [← sub_div,abs_div,abs_of_pos vp]; exact (div_le_iff₀ vp).mpr hd
  have inv : 1/u^2≤4 := (div_le_iff₀ (sq_pos_of_pos up)).mpr (by
    nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(1/2:ℝ)) hu 2])
  have diff2 := (inverse_square_difference hu hv).trans (mul_le_mul_of_nonneg_left diff (by norm_num))
  have sum : |N/u^2-b/v^2|≤(4*C+16*C^2)*L*|x| := by
    have eq : N/u^2-b/v^2=(N-b)*(1/u^2)+b*(1/u^2-1/v^2) := by ring
    rw [eq]; apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (show 0≤1/u^2 by positivity)]
    nlinarith only [mul_le_mul hn inv (by positivity) (by positivity : 0≤C*L*|x|),
      mul_le_mul hb diff2 (abs_nonneg _) cp]
  have eq : x*N/D^2-x*b/D₀^2=x*(N/u^2-b/v^2)/V^2 := by
    dsimp only [u,v]; simp only [div_pow,div_div_eq_mul_div]; field_simp
  rw [eq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg V)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left sum (abs_nonneg x)).trans_eq
  rw [← sq_abs x]; ring

/-- The Cauchy kernel controls the integrated error, uniformly in the
positive floor height. -/
theorem quadratic_floor_mass {a : ℝ} (ap : 0<a) :
    Integrable (fun x : ℝ => (a+x^2)⁻¹) ∧ (∫ x : ℝ, (a+x^2)⁻¹)=Real.pi/Real.sqrt a := by
  have sp := Real.sqrt_pos.mpr ap
  have sq := Real.sq_sqrt ap.le
  have eq : (fun x : ℝ => (a+x^2)⁻¹)=(fun x => a⁻¹*(1+((Real.sqrt a)⁻¹*x)^2)⁻¹) := by
    funext x; rw [mul_pow,inv_pow,sq]; field_simp
  rw [eq]
  refine ⟨(integrable_inv_one_add_mul_sq (inv_ne_zero sp.ne')).const_mul _,?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr sp)]
  field_simp; linarith only [sq]

theorem odd_quadratic_integral (a k b δ : ℝ) :
    (∫ x in -δ..δ, x*b/(a+k*x^2)^2)=0 := by
  have h := intervalIntegral.integral_comp_neg (fun x : ℝ => x*b/(a+k*x^2)^2) (a := -δ) (b := δ)
  simp only [neg_neg,neg_mul,neg_sq,neg_div,intervalIntegral.integral_neg] at h
  linarith only [h]

end SparseLienard
