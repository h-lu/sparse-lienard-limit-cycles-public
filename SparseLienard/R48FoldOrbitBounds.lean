module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48FoldOrbits
public import SparseLienard.R48FoldSupport
public import SparseLienard.ReflectedFlightDomain

public section

/-! Degree, reflected tails and separation of the terminal ascending
launch from any fixed set of inner launch heights. -/
noncomputable section
namespace SparseLienard.R48Fold
open Set Polynomial Filter
open scoped Topology
attribute [local irreducible] field lowerHit turnPotential
set_option maxHeartbeats 650000

theorem extension_leading {P : ℝ[X]} {d : ℕ} (hd : 0<d) (deg : P.natDegree≤d)
    {c R : ℝ} (cp : 0<c) (rp : 0<R) (u v : ℝ) :
    let W := extension P d c R u v
    W.natDegree=d+8 ∧ W.leadingCoeff= -(c*((d:ℝ)/(d+8:ℝ))/R^8) := by
  let A := P+C (u/R^2)*X^(d+1)
  let B := A+C (v/R^4)*X^(d+3)
  let t := -(c*((d:ℝ)/(d+8:ℝ))/R^8)
  have nz : t≠0 := neg_ne_zero.mpr (by dsimp [t]; positivity)
  have da : A.natDegree≤d+1 := natDegree_add_le_of_degree_le (by omega) (natDegree_C_mul_X_pow_le ..)
  have db : B.natDegree≤d+3 := natDegree_add_le_of_degree_le (by omega) (natDegree_C_mul_X_pow_le ..)
  have degV : (C t*X^(d+8)).natDegree=d+8 := by rw [C_mul_X_pow_eq_monomial,natDegree_monomial_eq _ nz]
  have endDeg := natDegree_add_eq_right_of_natDegree_lt (show B.natDegree<(C t*X^(d+8)).natDegree by rw [degV]; omega)
  change (B-C _*X^(d+8)).natDegree=d+8 ∧ (B-C _*X^(d+8)).leadingCoeff=t
  rw [sub_eq_add_neg,← neg_mul,← map_neg]
  refine ⟨endDeg.trans degV,?_⟩
  change (B+C t*X^(d+8)).coeff _=t
  rw [endDeg,degV,coeff_add,coeff_eq_zero_of_natDegree_lt (show B.natDegree<d+8 by omega),zero_add,
    C_mul_X_pow_eq_monomial,coeff_monomial_same]

theorem reflected_tails {W : ℝ[X]} (dp : 0<W.natDegree) (even : Even W.natDegree) (sign : W.leadingCoeff<0)
    (σ : ℝ) (side : σ=1 ∨ σ= -1) : Tendsto (fun x => (-W).eval (σ*x)) atTop atTop := by
  have unit : σ≠0 := by rcases side with rfl|rfl <;> norm_num
  let Q := rescaled (-W) σ 1
  have dq : Q.natDegree=W.natDegree := by rw [show Q=_ from rfl,natDegree_rescaled _ unit one_ne_zero,natDegree_neg]
  have pow : (σ⁻¹)^W.natDegree=1 := by rcases side with rfl|rfl <;> simp [even.neg_pow]
  have coeff : 0<Q.leadingCoeff := by
    rw [leadingCoeff,dq,show Q=_ from rfl,coeff_rescaled,coeff_neg,pow,one_mul,mul_one]
    exact neg_pos.mpr sign
  have grow := Q.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp (dq ▸ dp)) coeff.le
  apply grow.congr
  intro x
  rcases side with rfl|rfl <;> simp [Q,div_neg]

theorem ascent_above {P : ℝ[X]} {d m : ℕ} (hd : 1≤d) (degree : P.natDegree=d) (md : m<d-1)
    (ed : Even d) (cp : 0<P.leadingCoeff) {a : ℝ} (ap : 0<a) (a1 : a≤1) (lo hi M K : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ w∈controlBox lo hi M, K<(literal P d m R w).eval (R*a) := by
  let e := crest d P.leadingCoeff a
  have zero : crest d P.leadingCoeff 0=0 := by simp [crest,show d≠0 by omega]
  have ep : 0<e := zero ▸ crest_rises hd cp (left_mem_Icc.mpr zero_le_one) ⟨ap.le,a1⟩ ap
  have growth : Tendsto (fun R : ℝ => R^d*(e/2)) atTop atTop := (tendsto_pow_atTop (by omega : d≠0)).atTop_mul_const (half_pos ep)
  filter_upwards [normalized_uniform degree md ed lo hi M a (half_pos ep),growth.eventually_gt_atTop K,
    eventually_gt_atTop (0:ℝ)] with R uniform large rp
  intro w hw
  have err := uniform w hw 1 (.inl rfl) a (right_mem_Icc.mpr ap.le)
  rw [normalized,eval_rescaled,one_mul,div_inv_eq_mul,mul_comm a R,← div_eq_inv_mul] at err
  have lower : e/2<(literal P d m R w).eval (R*a)/R^d := by linarith only [(abs_lt.mp err).1]
  linarith only [large,(lt_div_iff₀ (pow_pos rp d)).mp lower,mul_comm (e/2) (R^d)]

end SparseLienard.R48Fold
