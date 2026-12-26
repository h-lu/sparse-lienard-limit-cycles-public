module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PolynomialInsertion
public import SparseLienard.ValleyPrefix

@[expose] public section

/-! Simultaneous prefix tests in Lemma 4.1. The two equal positive-height
variations use the actual uncapped action integral. The depth tests use
the integral on the full positive half-line. -/
noncomputable section
namespace SparseLienard
open Set Filter MeasureTheory Polynomial
open scoped Topology

/-- For the base even monomial of degree `e+2`, the unperturbed slope
in potential is `(e+2) r^e`. -/
def baseVariation (e : ℕ) (Q : ℝ[X]) (R : ℝ) := ∫ r in (0:ℝ)..R,
  ((e:ℝ)+2)*r^e*Q.derivative.eval r - ((e:ℝ)+2)*e*r^(e-1)*Q.eval r

theorem baseVariation_monomial {e p : ℕ} (ep : 0<e) (pp : 0<p) (b R : ℝ) :
    baseVariation e (C b*X^p) R =
      ((e:ℝ)+2)*b*((p:ℝ)-e)/((p:ℝ)+e)*R^(e+p) := by
  rw [← action_monomial_integral (e := e) (p := p) (by omega)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X]
  have h₁ : x^e*x^(p-1)=x^(e+p-1) := by rw [← pow_add]; congr 1; omega
  have h₂ : x^(e-1)*x^p=x^(e+p-1) := by rw [← pow_add]; congr 1; omega
  linear_combination ((e:ℝ)+2)*b*p*h₁-((e:ℝ)+2)*b*e*h₂

private theorem baseVariation_sum {n : ℕ} (e : ℕ) (P : Fin n → ℝ[X]) (R : ℝ) :
    baseVariation e (∑ i, P i) R = ∑ i, baseVariation e (P i) R := by
  let g := fun (i : Fin n) (r : ℝ) => ((e:ℝ)+2)*r^e*(P i).derivative.eval r-
    ((e:ℝ)+2)*e*r^(e-1)*(P i).eval r
  have gc (i : Fin n) : Continuous (g i) :=
    ((continuous_const.mul (continuous_id.pow _)).mul (P i).derivative.continuous).sub
      ((continuous_const.mul (continuous_id.pow _)).mul (P i).continuous)
  change _ = ∑ i, ∫ r in (0:ℝ)..R, g i r
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (gc i).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [g,derivative_sum,eval_finsetSum,Finset.mul_sum,Finset.sum_sub_distrib]

private theorem depth_monomial_sum {n d : ℕ} (p : Fin n → ℕ) (growth : ∀ i, p i+2<2*d)
    (b : Fin n → ℝ) {S : ℝ} (sp : 0<S) :
    depthIntegral (fun r => r^d) (fun r => (∑ i, C (b i)*X^(p i) : ℝ[X]).eval r) (S^d) =
      ∑ i, b i*S^(p i+2)/(S^d)^2*depthIntegral (fun r => r^d) (fun r => r^(p i)) 1 := by
  let g := fun i r => r*(b i*r^(p i))/(S^d+r^d)^2
  have int (i : Fin n) : IntegrableOn (g i) (Ioi 0) := by
    apply ((depth_monomial_integrable_at (growth i) (pow_pos sp d)).const_mul (b i)).congr
    exact .of_forall fun r => by dsimp [g]; ring
  simp_rw [← depth_monomial_dilation d _ sp]
  change _ = ∑ i, ∫ r in Ioi 0, g i r
  rw [← integral_finsetSum Finset.univ (fun i _ => int i)]
  apply integral_congr_ae
  refine .of_forall fun r => ?_
  simp only [g,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum,Finset.sum_div]

private def alternatingCoeff (i : ℕ) (t : ℝ) := (-1:ℝ)^i*Real.exp (-t*(i:ℝ)^2)

/-- For every finite set of positive weights a common explicit polynomial
has alternating signs at increasing radii. The separation parameter tends
to infinity; all off-diagonal contributions then tend to zero. -/
private theorem alternating_sum_test {j : ℕ} (i : Fin (j+1)) (w : Fin (j+1) → ℝ)
    (positive : 0<w i) :
    ∀ᶠ t : ℝ in atTop, 0<(-1:ℝ)^i.val *
      ∑ k : Fin (j+1), alternatingCoeff k t*w k*(Real.exp (t*i.val))^(2*k.val) := by
  let D := fun (t : ℝ) (k : Fin (j+1)) => (-1:ℝ)^k.val*w k*Real.exp (-(t*((k:ℝ)-i)^2))
  have limit (k : Fin (j+1)) : Tendsto (fun t => D t k) atTop (𝓝 (if k=i then (-1:ℝ)^i.val*w i else 0)) := by
    by_cases eq : k=i
    · subst k; simp [D]
    · have ne : (k:ℝ)≠(i:ℝ) := by exact_mod_cast (Fin.val_ne_of_ne eq)
      have rate := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
      simpa [D,eq,Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const rate)).const_mul ((-1:ℝ)^k.val*w k)
  have vanish := tendsto_finsetSum Finset.univ (fun k _ => limit k)
  have sig : (-1:ℝ)^i.val*((-1:ℝ)^i.val*w i)=w i := by rw [← mul_assoc,← mul_pow]; norm_num
  have close : Tendsto (fun t => (-1:ℝ)^i.val*∑ k, D t k) atTop (𝓝 (w i)) := by
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,sig] using vanish.const_mul ((-1:ℝ)^i.val)
  filter_upwards [close.eventually (Ioi_mem_nhds positive)] with t good
  have identity (k : Fin (j+1)) :
      alternatingCoeff k t*w k*(Real.exp (t*i.val))^(2*k.val) = Real.exp (t*(i:ℝ)^2)*D t k := by
    dsimp only [alternatingCoeff,D]
    rw [← Real.exp_nat_mul]
    have ex : Real.exp (-t*(k:ℝ)^2)*Real.exp (↑(2*k.val)*(t*i.val)) =
        Real.exp (t*(i:ℝ)^2)*Real.exp (-(t*((k:ℝ)-i)^2)) := by
      rw [← Real.exp_add,← Real.exp_add]; congr 1; push_cast; ring
    linear_combination (-1:ℝ)^k.val*w k*ex
  simp_rw [identity]
  rw [← Finset.mul_sum,mul_left_comm]
  exact mul_pos (Real.exp_pos _) good

/-- Every prefix in the paper has its three simultaneous test lists for
the pure even monomial. `Q` has exactly the prescribed coefficients in the
displayed sum. Its first coefficient is one and each sign alternates. -/
theorem valley_prefix_tests {e j : ℕ} (he : 6≤e) (hj : j≤3) :
    ∃ (b : Fin (j+1) → ℝ) (S : Fin (j+1) → ℝ),
      b 0=1 ∧ (∀ k, 0<(-1:ℝ)^k.val*b k) ∧ StrictMono S ∧ (∀ i, 0<S i) ∧
      let Q : ℝ[X] := ∑ k, C (b k)*X^(e+1+2*k.val)
      Q.support=Finset.univ.image (fun k : Fin (j+1) => e+1+2*k.val) ∧
      ∀ i, 0<(-1:ℝ)^i.val*baseVariation e Q (S i) ∧
        0<(-1:ℝ)^i.val*depthIntegral (fun r => r^(e+2)) Q.eval ((S i)^(e+2)) := by
  let p := fun k : Fin (j+1) => e+1+2*k.val
  let A := fun k => ((e:ℝ)+2)*((p k:ℝ)-e)/((p k:ℝ)+e)
  let B := fun k => depthIntegral (fun r => r^(e+2)) (fun r => r^p k) 1
  have growth (k : Fin (j+1)) : p k+2<2*(e+2) := by dsimp [p]; omega
  have apos (k : Fin (j+1)) : 0<A k := by
    have pos : (e:ℝ)<p k := by exact_mod_cast (show e<p k by dsimp [p]; omega)
    dsimp only [A]; positivity [sub_pos.mpr pos]
  have bpos (k : Fin (j+1)) := depth_monomial_positive (growth k)
  obtain ⟨t,tp,test⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr fun i : Fin (j+1) =>
    (alternating_sum_test i A (apos i)).and (alternating_sum_test i B (bpos i)))).exists
  let S := fun i : Fin (j+1) => Real.exp (t*i.val)
  let b := fun i : Fin (j+1) => alternatingCoeff i t
  refine ⟨b,S,by simp [b,alternatingCoeff],?_,?_,fun i => Real.exp_pos _,?_⟩
  · intro k; dsimp only [b,alternatingCoeff]; rw [← mul_assoc,← mul_pow]; norm_num; positivity
  · intro i k lt
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by exact_mod_cast lt) tp)
  intro Q
  constructor
  · apply support_monomial_family
    · intro i k eq; apply Fin.ext; dsimp only at eq; omega
    · intro k; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)
  intro i
  let R := S i
  have rp : 0<R := Real.exp_pos _
  have act (k : Fin (j+1)) :
      baseVariation e (C (b k)*X^p k) R = R^(2*e+1)*(b k*A k*R^(2*k.val)) := by
    rw [baseVariation_monomial (by omega) (by dsimp [p]; omega)]
    rw [show e+p k=2*e+1+2*k.val by dsimp [p]; omega, pow_add]
    dsimp only [A]; ring
  have dscale (k : Fin (j+1)) :
      b k*R^(p k+2)/(R^(e+2))^2*B k =
        (R^(e+3)/(R^(e+2))^2)*(b k*B k*R^(2*k.val)) := by
    rw [show p k+2=(e+3)+2*k.val by dsimp [p]; omega,pow_add]; ring
  constructor
  · change 0<(-1:ℝ)^i.val*baseVariation e (∑ k, C (b k)*X^p k) R
    rw [baseVariation_sum]; simp_rw [act]
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_pos (pow_pos rp _) (test i).1
  · change 0<(-1:ℝ)^i.val*depthIntegral _ (fun r => (∑ k, C (b k)*X^p k : ℝ[X]).eval r) (R^(e+2))
    rw [depth_monomial_sum p growth b rp]
    change 0<(-1:ℝ)^i.val * ∑ k, b k*R^(p k+2)/(R^(e+2))^2*B k
    simp_rw [dscale]; rw [← Finset.mul_sum,mul_left_comm]
    exact mul_pos (div_pos (pow_pos rp _) (sq_pos_of_pos (pow_pos rp _))) (test i).2

end SparseLienard
