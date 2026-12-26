module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.QuadraticDepth
public import SparseLienard.RadialReciprocal

public section

/-! Concentration of the radial reciprocal-profile integral at a unique
nondegenerate interior minimum of a supercubic polynomial on the ray. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology

theorem polynomial_well_factor {P : ℝ[X]} {s : ℝ} (critical : P.derivative.eval s=0) :
    ∃ B : ℝ[X], (∀ r, P.eval r-P.eval s=(r-s)^2*B.eval r) ∧
      2*B.eval s=P.derivative.derivative.eval s := by
  obtain ⟨Q,eq⟩ := (show X-C s ∣ P-C (P.eval s) from X_sub_C_dvd_sub_C_eval)
  have deriv := congrArg (fun F : ℝ[X] => F.derivative.eval s) eq
  simp [derivative_mul,critical] at deriv
  obtain ⟨B,div⟩ := (show X-C s ∣ Q-C (Q.eval s) from X_sub_C_dvd_sub_C_eval)
  rw [← deriv,map_zero,sub_zero] at div
  rw [div] at eq
  have second := congrArg (fun F : ℝ[X] => F.derivative.derivative.eval s) eq
  simp [derivative_mul] at second
  refine ⟨B,fun r => ?_,by linarith only [second]⟩
  have value := congrArg (Polynomial.eval r) eq
  simp only [eval_sub,eval_C,eval_X,eval_mul] at value
  rw [value]; ring

/-- After translation and dilation the entire density has a single
integrable Cauchy majorant, including the moving endpoint of the ray. -/
theorem quadratic_well_mass {P : ℝ[X]} {s : ℝ} (sp : 0<s) (critical : P.derivative.eval s=0)
    (curv : 0<P.derivative.derivative.eval s)
    (least : ∀ r≥(0:ℝ), r≠s → P.eval s<P.eval r)
    (growth : ∀ᶠ r : ℝ in atTop, r^3≤P.eval r-P.eval s) :
    Tendsto (fun t : ℝ => t*radialMass P.eval (P.eval s-t^2)) (𝓝[>] 0)
      (𝓝 (s*(Real.pi/Real.sqrt (P.derivative.derivative.eval s/2)))) := by
  obtain ⟨B,factor,jet⟩ := polynomial_well_factor critical
  have bp (r : ℝ) (hr : 0≤r) : 0<B.eval r := by
    by_cases eq : r=s
    · subst r; linarith only [curv,jet]
    · exact pos_of_mul_pos_right (show 0<(r-s)^2*B.eval r by rw [← factor]; exact sub_pos.mpr (least r hr eq)) (sq_nonneg _)
  obtain ⟨K,tail⟩ := ((eventually_ge_atTop (max 1 s)).and growth).exists_forall_of_atTop
  have kp : 0≤K := zero_le_one.trans ((le_max_left ..).trans (tail K le_rfl).1)
  have far (r : ℝ) (h : K≤r) : r≤B.eval r := by
    have big := tail r h
    have rp : 0<r := zero_lt_one.trans_le ((le_max_left ..).trans big.1)
    have sr : s≤r := (le_max_right ..).trans big.1
    have scale := pow_le_pow_left₀ (sub_nonneg.mpr sr) (sub_le_self r sp.le) 2
    have le := big.2.trans_eq (factor r)
    have V := le.trans (mul_le_mul_of_nonneg_right scale (bp r rp.le).le)
    exact le_of_mul_le_mul_left (a := r^2) (by linarith only [V]) (sq_pos_of_pos rp)
  have cont : ContinuousOn (fun r : ℝ => r/B.eval r) (Icc 0 K) :=
    continuousOn_id.div B.continuous.continuousOn (fun r hr => (bp r hr.1).ne')
  obtain ⟨D,bdd⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  let M := max 1 D
  have mp : 0<M := zero_lt_one.trans_le (le_max_left ..)
  have ratio (r : ℝ) (rp : 0≤r) : r≤M*B.eval r := by
    rcases le_total r K with inK|out
    · exact (div_le_iff₀ (bp r rp)).mp ((le_abs_self _).trans ((bdd r ⟨rp,inK⟩).trans (le_max_right ..)))
    · exact (far r out).trans (le_mul_of_one_le_left (bp r rp).le (le_max_left ..))
  let F := fun t x : ℝ => if 0<s+t*x then (s+t*x)/(1+B.eval (s+t*x)*x^2) else 0
  let A := 2*(s+1+M)
  have ap : 0<A := by dsimp [A]; positivity
  have dom (t x : ℝ) (tp : 0<t) (t1 : t≤1) : |F t x|≤A*(1+x^2)⁻¹ := by
    dsimp only [F]
    split_ifs with h
    · let r := s+t*x
      have br := bp _ h.le
      have denom : 0<1+B.eval r*x^2 := by positivity
      change |r/(1+B.eval r*x^2)|≤_
      rw [abs_of_nonneg (div_nonneg h.le denom.le),← div_eq_mul_inv,div_le_div_iff₀ denom (by positivity)]
      by_cases small : |x|≤1
      · have xx : x^2≤1 := by nlinarith only [sq_abs x,mul_self_le_mul_self (abs_nonneg x) small]
        have tx : t*x≤1 := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans small) tp.le).trans (by simpa using t1)
        have rb : r ≤ s+1 := by dsimp [r]; linarith only [tx]
        have ls := mul_le_mul rb (show 1+x^2≤2 by linarith) (by positivity) (by positivity : 0 ≤ s+1)
        dsimp [A] at *; nlinarith only [ls,mul_nonneg ap.le (mul_nonneg br.le (sq_nonneg x)),mp]
      · have xx : 1≤x^2 := by nlinarith only [sq_abs x,mul_self_le_mul_self zero_le_one (le_of_not_ge small)]
        have step := mul_le_mul_of_nonneg_right (ratio r h.le) (sq_nonneg x)
        have rx := mul_le_mul_of_nonneg_left xx h.le
        dsimp [A] at *; nlinarith only [step,rx,ap,mul_nonneg (show 0≤2*(s+1) by positivity) (mul_nonneg br.le (sq_nonneg x))]
    · rw [abs_zero]; positivity
  have conv : Tendsto (fun t => ∫ x : ℝ, F t x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, s/(1+B.eval s*x^2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => A*(1+x^2)⁻¹)
    · exact .of_forall fun t => (show Measurable (F t) by dsimp [F]; exact Measurable.ite (by measurability) (by fun_prop) measurable_const).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t tp t1
      exact .of_forall fun x => dom t x tp t1.le
    · simpa using (integrable_inv_one_add_mul_sq (b := (1:ℝ)) one_ne_zero).const_mul A
    · apply Filter.Eventually.of_forall
      intro x
      have lift : Tendsto (fun t : ℝ => s+t*x) (𝓝[>] 0) (𝓝 s) := by
        simpa using (tendsto_const_nhds (x := s)).add (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).mul_const x)
      have den : 0<1+B.eval s*x^2 := by have := bp s sp.le; positivity
      exact (lift.div ((tendsto_const_nhds (x := (1:ℝ))).add ((B.continuous.continuousAt.tendsto.comp lift).mul_const (x^2))) den.ne').congr'
        ((lift.eventually_const_lt sp).mono fun t ht => by simp [F,ht])
  have integral_eq {t : ℝ} (tp : 0<t) :
      (∫ x : ℝ, F t x)=t*radialMass P.eval (P.eval s-t^2) := by
    let f := (Ioi (0:ℝ)).indicator (fun r => r/(P.eval r-(P.eval s-t^2)))
    have eq (x : ℝ) : F t x=t^2*f (s+t*x) := by
      dsimp [F,f]; by_cases h : 0<s+t*x
      · rw [ite_eq_left h,indicator_of_mem h]
        rw [show P.eval (s+t*x)-(P.eval s-t^2)=(B.eval (s+t*x)*x^2+1)*t^2 by nlinarith only [factor (s+t*x)]]
        field_simp
        rw [add_comm]
      · rw [ite_eq_right h,indicator_of_notMem h,mul_zero]
    simp_rw [eq]
    rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => f (s+y)) t,integral_add_left_eq_self]
    simp only [f,integral_indicator measurableSet_Ioi,smul_eq_mul,abs_of_pos (inv_pos.mpr tp),radialMass]
    field_simp
  have root := Real.sqrt_pos.mpr (bp s sp.le)
  have endEq : (∫ x : ℝ, s/(1+B.eval s*x^2))=s*(Real.pi/Real.sqrt (P.derivative.derivative.eval s/2)) := by
    have j : B.eval s=P.derivative.derivative.eval s/2 := by linarith only [jet]
    have eq (x : ℝ) : s/(1+B.eval s*x^2)=s*(1+(Real.sqrt (B.eval s)*x)^2)⁻¹ := by
      rw [mul_pow,Real.sq_sqrt (bp s sp.le).le,div_eq_mul_inv]
    simp_rw [eq]
    rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos root,j]
  rw [endEq] at conv
  apply conv.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_eq ht

end SparseLienard
