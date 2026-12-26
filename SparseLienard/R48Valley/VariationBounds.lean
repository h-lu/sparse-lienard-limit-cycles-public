module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.ActionNodes
public import SparseLienard.R48Valley.CriticalPair

public section

/-! The constant offset from skipping the valley must be compared with
the initial and exterior variation integrals. The six signs of the
normalized integral alone do not contain this comparison. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology

set_option maxRecDepth 12000

theorem U_small_bound (j : ℕ) : ∃ M>0, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (0:ℝ) 1,
    |U n j r|≤M*r^(2*e n+(1+2*j)) := by
  let a := evenOffset
  let b := oddOffset j
  let u := 1+2*j
  let term := fun n i k => variationFactor (e n) u (a i) (b k)*evenCoeff (η n) i*oddCoeff (q n) k
  let last := fun i k => ((u:ℝ)+b k-a i)*evenCoeff 0 i*oddCoeff 0 k
  have even (i : Fin 3) : Tendsto (fun n => evenCoeff (η n) i) atTop (𝓝 (evenCoeff 0 i)) := by
    fin_cases i <;> simp [evenCoeff]; simpa using η_limit.sub_const 3
  have odd (k : Fin 3) : Tendsto (fun n => oddCoeff (q n) k) atTop (𝓝 (oddCoeff 0 k)) := by
    fin_cases k <;> simp [oddCoeff]; simpa using (q_limit.const_add (9/8:ℝ)).neg
  let B := ∑ i, ∑ k, |last i k|
  have lim : Tendsto (fun n => ∑ i, ∑ k, |term n i k|) atTop (𝓝 B) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      ((((variationFactor_tendsto u (a i) (b k)).comp e_large).mul (even i)).mul (odd k)).abs
  have nn : 0≤B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨2*(B+1),by linarith,?_⟩
  filter_upwards [lim.eventually_lt_const (lt_add_one B),eventually_gt_atTop (0:ℕ)] with n bound hn
  intro r hr
  have small : |reduced n j r| ≤ B+1 := by
    change |∑ i, ∑ k, term n i k*r^(a i+b k)| ≤ _
    apply le_trans _ bound.le
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum; intro k _
    rw [abs_mul,abs_pow,abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr.1 hr.2)
  have eg : 0<e n := by dsimp [e]; omega
  have ep : (0:ℝ)<e n := by exact_mod_cast eg
  have up : (1:ℝ)≤(u:ℝ) := by exact_mod_cast (show 1≤u by dsimp [u]; omega)
  have dp : (0:ℝ)<2*e n+(u:ℝ) := by positivity
  have pref : ((e n:ℝ)+2)/(2*e n+(u:ℝ))≤2 := (div_le_iff₀ dp).mpr (by linarith)
  rw [U_exact hn,abs_mul,abs_mul,abs_of_pos (div_pos (by positivity) dp),abs_of_nonneg (pow_nonneg hr.1 _)]
  calc
    _ ≤ (2*r^(2*e n+u))*(B+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right pref (pow_nonneg hr.1 _)) small (abs_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hr.1 _))
    _ = _ := by ring

/-- At each of the last three frozen nodes, either signed variation
eventually exceeds any prescribed linear function of the degree. -/
theorem U_large_node {j : ℕ} (hj : j≤3) (i : Fin 6) (hi : 3 ≤ i.val) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B*((n:ℝ)+1)<nodeSign i*U n j (nodeRadius i) := by
  let r := nodeRadius i
  have zp : 1<node i := by fin_cases i <;> norm_num [node] at *
  have rp : 1<r := (Real.one_lt_rpow zp (by norm_num : (0:ℝ)<(258:ℝ)⁻¹))
  have pos : 0<nodeSign i*limiting j r := (by fin_cases i <;> norm_num [margin] : 0 ≤ margin i).trans_lt
    (limiting_node_margin hj i)
  let C := nodeSign i*limiting j r/2
  have cp : 0<C := half_pos pos
  have cv := ( (reduced_limit j (tendsto_const_nhds (x := r))).const_mul (nodeSign i))
  have dec : Tendsto (fun n : ℕ => B*((n:ℝ)+1)/r^n) atTop (𝓝 0) := by
    have one := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans rp.le)) ((inv_lt_one₀ (zero_lt_one.trans rp)).mpr rp)
    have sum := ((tendsto_pow_const_div_const_pow_of_one_lt 1 rp).add one).const_mul B
    simpa only [pow_one,inv_pow,div_eq_mul_inv,add_mul,one_mul,mul_add,mul_zero,add_zero,mul_assoc] using sum
  filter_upwards [eventually_ge_atTop (5:ℕ),dec.eventually_lt_const (show 0<C/3 by positivity),
    cv.eventually (Ioi_mem_nhds (show C<nodeSign i*limiting j r by dsimp [C]; linarith))] with n hn small good
  have eg : n≤e n := by dsimp [e]; omega
  have dg : (0:ℝ)<2*e n+(1+2*j:ℕ) := by positivity
  have fac : (1/3:ℝ) ≤ ((e n:ℝ)+2)/(2*e n+(1+2*j:ℕ)) := by
    apply (le_div_iff₀ dg).mpr
    push_cast
    have ej : (j:ℝ)≤3 := by exact_mod_cast hj
    have en : (5:ℝ)≤e n := by exact_mod_cast hn.trans eg
    linarith
  have pwr := pow_le_pow_right₀ rp.le (show n≤2*e n+(1+2*j) by omega)
  have ord := (div_lt_iff₀ (pow_pos (zero_lt_one.trans rp) n)).mp small
  rw [U_exact (by omega : 0<n),mul_left_comm]
  change _ < (((e n:ℝ)+2)/(2*e n+(1+2*j:ℕ))*r^(2*e n+(1+2*j)))*(nodeSign i*reduced n j r)
  apply ord.trans_le
  calc
    _ = (1/3*r^n)*C := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul fac pwr (pow_nonneg (zero_le_one.trans rp.le) _) (by positivity))
      good.le cp.le (by positivity)

end SparseLienard.R48Valley
