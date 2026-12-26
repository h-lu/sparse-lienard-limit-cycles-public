module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.TrinomialPreparation
public import SparseLienard.MonomialPositiveTests
public import SparseLienard.OrdinaryCoefficientInterval

public section

/-! Large positive launches on a fixed balanced trinomial. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem trinomial_late_ordinary {m : ℕ} (hm : 2 ≤ m) (odd : Odd m) {b : ℝ} (bp : 0<b) (lam : ℝ)
    (balance : ordinaryGap (X^(2*m)+C b*X^(2*m-1)+C lam*X^m) 1=0) :
    ∀ᶠ A : ℝ in atTop, SignedOrdinaryHits (X^(2*m)+C b*X^(2*m-1)+C lam*X^m) (A^(2*m)) 1 := by
  let e := 2*m-2
  let p := 2*m-1
  have d : e+2=2*m := by dsimp [e]; omega
  have ep : 0<e := by dsimp [e]; omega
  have pp : 0<p := by dsimp [p]; omega
  have signed : 0<baseVariation e (X^p) 1 := by
    have eq := baseVariation_monomial ep pp (1:ℝ) 1
    simp only [map_one,one_mul,one_pow,mul_one] at eq
    rw [eq]
    have pe : (e:ℝ)<p := by exact_mod_cast (show e<p by dsimp [e,p]; omega)
    positivity [sub_pos.mpr pe]
  have stage : SignedArcMark (X^(e+2)) (X^p) (1^(e+2)) 1 := by
    refine .inl ⟨monomial_rise_mark e zero_lt_one,?_⟩
    change 0<1*radialVariation _ _ 1
    simpa only [one_mul,monomial_radial_variation] using signed
  rw [one_pow,d] at stage
  let profile := monomial_preparation_profile hm odd
  obtain ⟨vo,vi,⟨test⟩,so,si⟩ := stage.action_test profile.axis_data.2.1 profile.axis_data.2.2
  have jet (x : ℝ) : (X^(2*m) : ℝ[X]).derivative.eval x=x*(X^(2*m) : ℝ[X]).derivative.divX.eval x := by
    rw [divX_eval_sub_axis,profile.axis_data.2.1,sub_zero]
  have hits := test.prepared_hits profile jet zero_lt_one so si bp (abs_nonneg lam)
  filter_upwards [hits,eventually_gt_atTop (0:ℝ)] with A good ap
  have atA := good lam le_rfl
  rw [monomial_preparation_eq m ap,mul_one] at atA
  obtain ⟨r,l,_,_,R,L,_,_,sgn,_⟩ := atA (sub_eq_zero.mp balance)
  exact ⟨l,r,L,R,sgn⟩

end SparseLienard
