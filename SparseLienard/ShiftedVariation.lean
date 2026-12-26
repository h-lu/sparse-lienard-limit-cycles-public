module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.RadialVariation

@[expose] public section

/-! Factoring the common large power out of the action variation. The
finite profiles can have any fixed exponent offsets and changing coefficients. -/
noncomputable section
namespace SparseLienard
open Filter Set Polynomial
open scoped Topology

/-- Polynomial with a common shift in all exponents. -/
def shiftedProfile {ι : Type*} [Fintype ι] (e : ℕ) (a : ι → ℕ) (A : ι → ℝ) : ℝ[X] :=
  ∑ i, C (A i)*X^(e+a i)

/-- Radial slope of a polynomial whose smallest allowed degree is `e+2`. -/
def shiftedSlope {ι : Type*} [Fintype ι] (e : ℕ) (a : ι → ℕ) (A : ι → ℝ) : ℝ[X] :=
  shiftedProfile e a (fun i => ((e:ℝ)+2+a i)*A i)

theorem shiftedProfile_eval {ι : Type*} [Fintype ι] (e : ℕ) (a : ι → ℕ) (A : ι → ℝ) (r : ℝ) :
    (shiftedProfile e a A).eval r = r^e*∑ i, A i*r^(a i) := by
  simp only [shiftedProfile,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,pow_add,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem shiftedSlope_spec {ι : Type*} [Fintype ι] (e : ℕ) (a : ι → ℕ) (A : ι → ℝ) (r : ℝ) :
    (shiftedProfile (e+2) a A).derivative.eval r = r*(shiftedSlope e a A).eval r := by
  simp only [shiftedSlope,shiftedProfile,derivative_sum,derivative_C_mul_X_pow,eval_finsetSum,
    eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [show e+2+a i-1=(e+a i)+1 by omega,pow_succ]
  push_cast; ring

/-- Coefficient left after taking out the common power and leading degree factor. -/
def variationFactor (e : ℝ) (u a b : ℕ) : ℝ :=
  (1+a/(e+2))*(1-((a:ℝ)+b)/(2*e+u+a+b))*((u:ℝ)+b-a)

theorem shiftedVariation_exact {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ℕ} (he : 0<e) (u : ℕ) (a : ι → ℕ) (b : κ → ℕ)
    (A : ι → ℝ) (B : κ → ℝ) (r : ℝ) :
    radialVariation (shiftedSlope e a A) (shiftedProfile (e+u) b B) r =
      ((e:ℝ)+2)/(2*e+u)*r^(2*e+u)*
        ∑ i, ∑ k, variationFactor e u (a i) (b k)*A i*B k*r^(a i+b k) := by
  unfold shiftedSlope shiftedProfile
  rw [radialVariation_sparse Finset.univ Finset.univ _ _ _ _
    (fun i _ => by omega) (fun k _ => by omega)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show (e+a i)+(e+u+b k)=(2*e+u)+(a i+b k) by omega,pow_add]
  dsimp only [variationFactor]; push_cast
  have ep : (0:ℝ)<e := by exact_mod_cast he
  field_simp; ring

theorem variationFactor_tendsto (u a b : ℕ) :
    Tendsto (fun e : ℝ => variationFactor e u a b) atTop (𝓝 ((u:ℝ)+b-a)) := by
  have large : Tendsto (fun x : ℝ => x+2) atTop atTop :=
    tendsto_atTop_mono (fun x => by dsimp; linarith) tendsto_id
  have large' : Tendsto (fun x : ℝ => 2*x+u+a+b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop (max 0 M)] with x hx
    linarith [le_max_left (0:ℝ) M,le_max_right (0:ℝ) M,(Nat.cast_nonneg u : 0≤(u:ℝ)),(Nat.cast_nonneg a : 0≤(a:ℝ)),(Nat.cast_nonneg b : 0≤(b:ℝ))]
  have l := (tendsto_const_nhds (x := (a:ℝ))).div_atTop large
  have l' := (tendsto_const_nhds (x := (a:ℝ)+b)).div_atTop large'
  simpa [variationFactor] using (((l.const_add 1).mul (l'.const_sub 1)).mul_const ((u:ℝ)+b-a))

/-- Coefficientwise convergence controls the true normalized polynomial even at
moving radii. At radius zero it gives its polynomial extension. -/
theorem shiftedVariation_limit {ι κ τ : Type*} [Fintype ι] [Fintype κ] {l : Filter τ}
    {e : τ → ℝ} (large : Tendsto e l atTop) (u : ℕ) (a : ι → ℕ) (b : κ → ℕ)
    {A : τ → ι → ℝ} {B : τ → κ → ℝ} {α : ι → ℝ} {β : κ → ℝ} {r : τ → ℝ} {v : ℝ}
    (hA : ∀ i, Tendsto (fun n => A n i) l (𝓝 (α i)))
    (hB : ∀ k, Tendsto (fun n => B n k) l (𝓝 (β k))) (hr : Tendsto r l (𝓝 v)) :
    Tendsto (fun n => ∑ i, ∑ k, variationFactor (e n) u (a i) (b k)*A n i*B n k*(r n)^(a i+b k))
      l (𝓝 (∑ i, ∑ k, ((u:ℝ)+b k-a i)*α i*β k*v^(a i+b k))) := by
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
    (((variationFactor_tendsto u (a i) (b k)).comp large |>.mul (hA i)).mul (hB k)).mul (hr.pow _)

end SparseLienard
