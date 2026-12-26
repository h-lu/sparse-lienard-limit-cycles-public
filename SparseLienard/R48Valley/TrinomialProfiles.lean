module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.SeedStationaryPair
public import SparseLienard.QuadraticWellMass
public import SparseLienard.SingularBalance

@[expose] public section

/-! The equal minima select a fixed terminal level with a strict
reciprocal-mass inequality. All parameters belong to the growing seed. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter Set
open scoped Topology

def trinomialBase (m : ℕ) (b : ℝ) : ℝ[X] := X^(2*m)+C b*X^(2*m-1)

theorem trinomialBase_double {m : ℕ} (hm : 2 ≤ m) (b : ℝ) : X^2∣trinomialBase m b :=
  dvd_add (pow_dvd_pow X (by omega)) (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)

theorem seed_radial_eval {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) (b a σ r : ℝ) (side : σ=1 ∨ σ= -1) :
    (trinomialBase m b+C (-a)*X^m).eval (σ*r)=(seedProfile m b a σ).eval r := by
  have ev := even_two_mul m
  have od : Odd (2*m-1) := ⟨m-1,by omega⟩
  rcases side with rfl|rfl <;> simp [trinomialBase,seedProfile,ev.neg_pow,od.neg_pow,odd.neg_pow] <;> ring

theorem seed_profile_tail {m : ℕ} (hm : 2 ≤ m) (b a σ : ℝ) :
    ∀ᶠ r : ℝ in atTop, (1/2:ℝ)*r^(2*m)≤(seedProfile m b a σ).eval r := by
  let Q : ℝ[X] := C σ*(C b*X^(2*m-1)-C a*X^m)
  have deg : Q.natDegree<2*m := (natDegree_C_mul_le ..).trans_lt (lt_of_le_of_lt (natDegree_sub_le ..)
    (max_lt ((natDegree_C_mul_le ..).trans_lt (by simp; omega)) ((natDegree_C_mul_le ..).trans_lt (by simp; omega))))
  filter_upwards [polynomial_remainder_on_tail (P := Q) deg (by norm_num : (0:ℝ)<1/2)] with r low
  change 1/2*r^(2*m)≤(X^(2*m)+Q).eval r
  simp only [eval_add,eval_pow,eval_X]
  linarith only [(abs_le.mp low).1]

theorem trinomialBase_tails {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) (b : ℝ) :
    ∃ K : ℝ, ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ r≥K, (1/2:ℝ)*r^((2*m:ℕ):ℝ)≤(trinomialBase m b).eval (σ*r) := by
  obtain ⟨K,hK⟩ := ((seed_profile_tail hm b 0 1).and (seed_profile_tail hm b 0 (-1))).exists_forall_of_atTop
  refine ⟨K,fun σ side r hr => ?_⟩
  have eq := seed_radial_eval hm odd b 0 σ r side
  simp only [neg_zero,map_zero,zero_mul,add_zero] at eq
  rw [eq,Real.rpow_natCast]
  rcases side with rfl|rfl
  · exact (hK r hr).1
  · exact (hK r hr).2

theorem seed_profile_growth {m : ℕ} (hm : 2 ≤ m) {b a σ s : ℝ} (neg : (seedProfile m b a σ).eval s≤0) :
    ∀ᶠ r : ℝ in atTop, r^3≤(seedProfile m b a σ).eval r-(seedProfile m b a σ).eval s := by
  filter_upwards [seed_profile_tail hm b a σ,eventually_ge_atTop (2:ℝ)] with r low large
  have power := pow_le_pow_right₀ (show 1≤r by linarith) (show 4≤2*m by omega)
  nlinarith only [low,large,power,neg,mul_nonneg (show 0≤r^3 by positivity) (sub_nonneg.mpr large)]

theorem minima_negative_mass_test {m : ℕ} (hm : 2 ≤ m) {b a v : ℝ} (vp : 0<v)
    (pc : (seedProfile m b a 1).derivative.eval 1=0) (qc : (seedProfile m b a (-1)).derivative.eval v=0)
    (eq : (seedProfile m b a 1).eval 1=(seedProfile m b a (-1)).eval v)
    (neg : (seedProfile m b a 1).eval 1<0)
    (leastP : ∀ r≥(0:ℝ), r≠1 → (seedProfile m b a 1).eval 1<(seedProfile m b a 1).eval r)
    (leastQ : ∀ r≥(0:ℝ), r≠v → (seedProfile m b a (-1)).eval v<(seedProfile m b a (-1)).eval r)
    (hp : 0<(seedProfile m b a 1).derivative.derivative.eval 1)
    (curv : v^2*(seedProfile m b a 1).derivative.derivative.eval 1<(seedProfile m b a (-1)).derivative.derivative.eval v) :
    ∃ k<(seedProfile m b a 1).eval 1, radialMass (seedProfile m b a (-1)).eval k<radialMass (seedProfile m b a 1).eval k := by
  let P := seedProfile m b a 1
  let Q := seedProfile m b a (-1)
  have qp : 0<Q.derivative.derivative.eval v := (mul_pos (sq_pos_of_pos vp) hp).trans curv
  have lp := quadratic_well_mass zero_lt_one pc hp leastP (seed_profile_growth hm neg.le)
  have lq := quadratic_well_mass vp qc qp leastQ (seed_profile_growth hm (eq ▸ neg.le))
  have lhs := Real.sqrt_pos.mpr (half_pos hp)
  have rhs := Real.sqrt_pos.mpr (half_pos qp)
  have sq1 := Real.sq_sqrt (half_pos hp).le
  have sq2 := Real.sq_sqrt (half_pos qp).le
  have roots : v*Real.sqrt (P.derivative.derivative.eval 1/2)<Real.sqrt (Q.derivative.derivative.eval v/2) := by
    apply lt_of_pow_lt_pow_left₀ 2 rhs.le
    rw [mul_pow,sq1,sq2]
    linarith only [curv]
  have coeff : v*(Real.pi/Real.sqrt (Q.derivative.derivative.eval v/2))<
      1*(Real.pi/Real.sqrt (P.derivative.derivative.eval 1/2)) := by
    rw [one_mul,← mul_div_assoc,div_lt_div_iff₀ rhs lhs]
    linarith only [mul_lt_mul_of_pos_left roots Real.pi_pos]
  obtain ⟨t,less,tp⟩ := ((lq.eventually_lt lp coeff).and self_mem_nhdsWithin).exists
  rw [← eq] at less
  exact ⟨P.eval 1-t^2,sub_lt_self _ (sq_pos_of_pos tp),lt_of_mul_lt_mul_left less tp.le⟩

end SparseLienard.R48Valley
