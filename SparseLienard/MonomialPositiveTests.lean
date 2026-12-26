module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.MarkedValleyStage
public import SparseLienard.PrefixTests

@[expose] public section

/-! Fixed-height witnesses for the ordinary and incoming action of a monomial
even prefix with arbitrary odd perturbation. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial MeasureTheory
open scoped Topology

theorem monomial_radial_variation (e : ℕ) (Q : ℝ[X]) (r : ℝ) :
    radialVariation ((X^(e+2) : ℝ[X]).derivative.divX) Q r=baseVariation e Q r := by
  have weight : (X^(e+2) : ℝ[X]).derivative.divX=C ((e:ℝ)+2)*X^e := by
    apply radialWeight_eq
    intro x
    rw [Polynomial.derivative_X_pow]
    simp only [eval_mul,eval_C,eval_X,eval_pow,show e+2-1=e+1 by omega,pow_succ,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [weight]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [derivative_C_mul_X_pow,eval_sub,eval_mul,eval_C,eval_pow,eval_X]

-- Public for module compatibility: SparseLienard.power_regular.
theorem power_regular (e : ℕ) {x : ℝ} (pos : 0<x) :
    (X^(e+2) : ℝ[X]).derivative.eval x≠0 := by
  rw [Polynomial.derivative_X_pow]
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  positivity

def monomial_rise_mark (e : ℕ) {r : ℝ} (rp : 0<r) : InitialRiseMark (X^(e+2)) (r^(e+2)) := by
  let b := r+1
  have rb : r<b := lt_add_one _
  have inc {x y : ℝ} (xn : 0≤x) (xy : x<y) : x^(e+2)<y^(e+2) := pow_lt_pow_left₀ xy xn (by omega)
  refine ⟨r,b,rp,rb,by simp,?_,fun x hx => power_regular _ hx.1,power_regular _ (rp.trans rb),?_⟩
  · intro x hx y _ xy; simpa only [eval_pow,eval_X] using inc hx.1 xy
  · intro y by'; simpa only [eval_pow,eval_X] using inc rp.le (rb.trans_le by')

theorem monomial_positive_stage {e k : ℕ} {Q : ℝ[X]} (R : Fin (k+1) → ℝ) (ord : StrictMono R)
    (pos : ∀ i, 0<R i) (signed : ∀ i, 0<(-1:ℝ)^i.val*baseVariation e Q (R i)) :
    PositiveValleyStage (X^(e+2)) Q k := by
  refine ⟨⟨0,⟨.axis⟩,fun _ xp => power_regular _ xp⟩,fun i => R i^(e+2),
    fun i j lt => pow_lt_pow_left₀ (ord lt) (pos i).le (by omega),fun i => pow_pos (pos i) _,?_⟩
  intro i
  refine .inl ⟨monomial_rise_mark e (pos i),?_⟩
  change 0<(-1:ℝ)^i.val*radialVariation _ Q (R i)
  rw [monomial_radial_variation]
  exact signed i

end SparseLienard
