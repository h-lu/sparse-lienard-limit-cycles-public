module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PowerDepth
public import SparseLienard.R48Valley.ShapeBounds

@[expose] public section

/-! Localization of the actual half-line depth density in its power
coordinate. One fixed set can retain the regular part of a low test;
the exterior tests use the entire ray. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set MeasureTheory Polynomial
open scoped Topology
open Classical

set_option maxRecDepth 8000

def sampledRadius (R : ℝ) (n : ℕ) (x : ℝ) := R*x^(((258*n:ℕ):ℝ)⁻¹)

def depthKernel (n j : ℕ) (R x : ℝ) :=
  let r := sampledRadius R n x
  r^(1+2*j)*oddShape (q n) j r/(1+x*evenShape (η n) (r^258))^2

theorem sampledRadius_limit {x : ℝ} (xp : 0<x) (R : ℝ) :
    Tendsto (fun n => sampledRadius R n x) atTop (𝓝 R) := by
  have grow : Tendsto (fun n : ℕ => ((258*n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N => (eventually_ge_atTop N).mono fun n hn => by omega)
  have zero := tendsto_inv_atTop_zero.comp grow
  simpa [sampledRadius,Function.comp_def] using
    (((Real.continuousAt_const_rpow xp.ne' (b := 0)).tendsto.comp zero).const_mul R)

private theorem kernel_limit (j : ℕ) {x R : ℝ} (xp : 0<x) (ap : 0<evenShape 0 (R^258)) :
    Tendsto (fun n => depthKernel n j R x) atTop
      (𝓝 (R^(1+2*j)*oddShape 0 j R/(1+x*evenShape 0 (R^258))^2)) := by
  have rad := sampledRadius_limit xp R
  have z := rad.pow 258
  have ev : Tendsto (fun n => evenShape (η n) ((sampledRadius R n x)^258)) atTop (𝓝 (evenShape 0 (R^258))) :=
    ((((tendsto_const_nhds.sub z).pow 2).mul (tendsto_const_nhds.add (z.const_mul 2))).add (η_limit.mul (z.pow 2)))
  have ov : Tendsto (fun n => oddShape (q n) j (sampledRadius R n x)) atTop (𝓝 (oddShape 0 j R)) :=
    (tendsto_const_nhds.sub ((q_limit.const_add (9/8:ℝ)).mul z)).add ((rad.pow _).div_const 8)
  exact ((rad.pow _).mul ov).div ((tendsto_const_nhds.add (ev.const_mul x)).pow 2) (by positivity)

private theorem power_weight_bound {r : ℝ} (rp : 0≤r) {k : ℕ} (hk : k≤774) :
    r^k≤1+r^774 := by
  rcases le_total r 1 with low|high
  · linarith [pow_le_one₀ rp low (n := k),pow_nonneg rp 774]
  · linarith [pow_le_pow_right₀ high hk]

/-- Normalized regular mass with the actual varying polynomial numerator and
denominator. The window contains a neighborhood of the tested radius. -/
theorem regular_depth_mass {j : ℕ} (hj : j≤3) {R m : ℝ} (rp : 0<R) (mp : 0 < m)
    {s : Set ℝ} (hs : MeasurableSet s) (near : s∈𝓝 R) (ap : 0<evenShape 0 (R^258))
    (floor : ∀ n : ℕ, ∀ r≥R, r∈s → m*(1+r^774)≤evenShape (η n) (r^258)) :
    Tendsto (fun n => ∫ x in Ioi (0:ℝ),
      if sampledRadius R n x ∈ s then depthKernel n j R x else 0) atTop
      (𝓝 (R^(1+2*j)*oddShape 0 j R/evenShape 0 (R^258))) := by
  have meas (n : ℕ) : Measurable (sampledRadius R n) := by unfold sampledRadius; fun_prop
  have km (n : ℕ) : Measurable (depthKernel n j R) := by
    unfold depthKernel oddShape evenShape
    fun_prop (disch := aesop)
  rw [← depth_kernel_mass ap]
  apply depth_kernel_convergence (5*(1+R^774)^2) (5/m^2)
  · intro n; exact Measurable.ite (hs.preimage (meas n)) (km n) measurable_const
  · apply Eventually.of_forall; intro n x xp
    by_cases inside : sampledRadius R n x∈s
    · simp only [ite_eq_left inside]
      let r := sampledRadius R n x
      have rt : 0<r := mul_pos rp (Real.rpow_pos_of_pos xp _)
      have ηp : 0<η n := pow_pos (by norm_num : (0:ℝ)<2/3) _
      have nn := (evenShape_pos ηp (pow_nonneg rt.le 258)).le
      have odd := oddShape_upper (v := q n) (pow_nonneg (by norm_num : (0:ℝ)≤3/4) _) (pow_le_one₀ (by norm_num : (0:ℝ)≤3/4) (by norm_num)) j rt.le
      change |oddShape (q n) j r|≤_ at odd
      have weight := power_weight_bound rt.le (show 1+2*j≤774 by omega)
      have num : |r^(1+2*j)*oddShape (q n) j r|≤5*(1+r^774)^2 := by
        rw [abs_mul,abs_of_nonneg (pow_nonneg rt.le _)]
        nlinarith only [mul_le_mul weight odd (abs_nonneg _) (by positivity : 0≤1+r^774)]
      change (_ → |r^(1+2*j)*oddShape (q n) j r/(1+x*evenShape (η n) (r^258))^2|≤_) ∧ _
      have ep : 0≤(((258*n:ℕ):ℝ)⁻¹) := by positivity
      have den : 1≤1+x*evenShape (η n) (r^258) := by linarith [mul_nonneg xp.le nn]
      constructor
      · intro small
        have le : r≤R := mul_le_of_le_one_right rp.le (Real.rpow_le_one xp.le small ep)
        rw [abs_div,abs_of_nonneg (sq_nonneg (1+x*evenShape (η n) (r^258)))]
        apply (div_le_self (abs_nonneg _) (one_le_pow₀ den)).trans (num.trans _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_right (pow_le_pow_left₀ rt.le le 774) 1) 2) (by norm_num)
      · intro big
        have le : R≤r := le_mul_of_one_le_right rp.le (Real.one_le_rpow big ep)
        have low : x*m*(1+r^774)≤1+x*evenShape (η n) (r^258) := by
          linarith only [mul_le_mul_of_nonneg_left (floor n r le inside) xp.le]
        change |r^(1+2*j)*oddShape (q n) j r/(1+x*evenShape (η n) (r^258))^2|≤5/m^2/x^2
        rw [abs_div,abs_of_nonneg (sq_nonneg (1+x*evenShape (η n) (r^258)))]
        apply (div_le_div₀ (by positivity) num (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) low 2)).trans_eq
        have nz : 0<1+r^774 := by positivity
        field_simp
    · simp only [ite_eq_right inside,abs_zero]; constructor <;> intro _ <;> positivity
  · intro x xp
    exact (kernel_limit j xp ap).congr' (((sampledRadius_limit xp R).eventually near).mono fun n hn => (ite_eq_left hn).symm)

theorem normalized_depth_kernel {n : ℕ} (hn : 0<n) (j : ℕ) {R : ℝ} (rp : 0<R) :
    (258*n:ℕ)*R^(258*n)*depthIntegral (evenPoly n).eval (oddPoly n j).eval (R^(258*n)) =
      ∫ x in Ioi (0:ℝ), depthKernel n j R x := by
  have hd : 0<258*n := by omega
  have de : e n+2=258*n := by dsimp [e]; omega
  have dq : e n+(1+2*j)=258*n-1+2*j := by dsimp [e]; omega
  have E : (evenPoly n).eval=(fun r => r^(258*n)*evenShape (η n) (r^258)) := by funext r; rw [evenPoly_eval,de]
  have Q : (oddPoly n j).eval=(fun r => r^(258*n-1+2*j)*oddShape (q n) j r) := by funext r; rw [oddPoly_eval,dq]
  rw [E,Q]; exact depthIntegral_power_substitution hd _ rp _ _

end SparseLienard.R48Valley
