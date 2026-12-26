module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.FloorMass
public import SparseLienard.R48Valley.CoreProfile
public import SparseLienard.R48Valley.DepthSplit

@[expose] public section

/-! The centered odd part cancels to first order. The remaining signed
floor contribution is minus the small perturbation times a positive
mass of order (H+η)^(-3/2). -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial MeasureTheory
open scoped Topology
set_option maxRecDepth 8000
attribute [local irreducible] evenPoly oddPoly floorFactor oddFactor

def centeredOdd (n j : ℕ) (H x : ℝ) :=
  x*((1+x)^(258*n+2*j)*(oddFactor j).eval (1+x))/(H+(evenPoly n).eval (1+x))^2

def centeredBump (n j : ℕ) (H x : ℝ) :=
  (1+x)^(258*n+2*j+258)/(H+(evenPoly n).eval (1+x))^2

def oddMass (n j : ℕ) (H : ℝ) := ∫ x in -coreWidth n..coreWidth n, centeredOdd n j H x
def bumpMass (n j : ℕ) (H : ℝ) := ∫ x in -coreWidth n..coreWidth n, centeredBump n j H x

private theorem den_nonzero {n : ℕ} (hn : 0<n) {H : ℝ} (hp : 0<H) (x : ℝ) :
    (H+(evenPoly n).eval (1+x))^2≠0 := by
  apply pow_ne_zero 2
  rw [evenPoly_eval,show e n+2=2*(129*n) by dsimp [e]; omega,pow_mul]
  exact (add_pos_of_pos_of_nonneg hp (mul_nonneg (pow_nonneg (sq_nonneg _) _)
    (evenShape_pos (v := η n) (pow_pos (by norm_num : (0:ℝ)<2/3) _) (by positivity)).le)).ne'

private theorem centered_continuous {n : ℕ} (hn : 0<n) (j : ℕ) {H : ℝ} (hp : 0<H) :
    Continuous (centeredOdd n j H) ∧ Continuous (centeredBump n j H) := by
  let u := fun x : ℝ => 1+x
  have cu : Continuous u := continuous_const.add continuous_id
  have den : Continuous (fun x => (H+(evenPoly n).eval (u x))^2) :=
    (continuous_const.add ((evenPoly n).continuous.comp cu)).pow 2
  have num : Continuous (fun x : ℝ => x*((u x)^(258*n+2*j)*(oddFactor j).eval (u x))) :=
    continuous_id.mul ((cu.pow _).mul ((oddFactor j).continuous.comp cu))
  exact ⟨num.div den (den_nonzero hn hp),(cu.pow (258*n+2*j+258)).div den (den_nonzero hn hp)⟩

theorem center_integral {n : ℕ} (hn : 0<n) (j : ℕ) {H : ℝ} (hp : 0<H) :
    (∫ x in -coreWidth n..coreWidth n, radialDensity n j H (1+x))=oddMass n j H-q n*bumpMass n j H := by
  obtain ⟨oc,bc⟩ := centered_continuous hn j hp
  have eq : (fun x => radialDensity n j H (1+x))=(fun x => centeredOdd n j H x-q n*centeredBump n j H x) := by
    funext x
    rw [density_eq hn,centeredOdd,centeredBump,evenPoly_eval,show e n+2=258*n by dsimp [e]; omega]
    have b : oddShape (q n) j (1+x)=oddShape 0 j (1+x)-q n*(1+x)^258 := by unfold oddShape; ring
    rw [b,core_odd_identity,add_sub_cancel_left,pow_add _ (258*n+2*j) 258]; ring
  rw [eq,intervalIntegral.integral_sub (g := fun x => q n*centeredBump n j H x) (oc.intervalIntegrable ..)
    ((continuous_const.mul bc).intervalIntegrable ..),
    intervalIntegral.integral_const_mul]; rfl

/-- Both integral bounds use the same radius interval and the same
constant, uniformly in the test depth as it approaches the floor. -/
theorem center_mass_bounds {j : ℕ} (hj : j≤3) : ∃ C≥(1:ℝ), ∀ n, 0<n → ∀ H>0,
    let a := H+η n
    Real.sqrt a≤coreWidth n →
      |oddMass n j H|≤C*((n:ℝ)+1)*Real.pi/Real.sqrt a ∧
      1/(2*C)≤a*Real.sqrt a*bumpMass n j H ∧ a*Real.sqrt a*bumpMass n j H≤C*Real.pi := by
  obtain ⟨C,one,est⟩ := central_profile_estimates hj
  refine ⟨C,one,?_⟩
  intro n hn H hp
  dsimp only
  intro cut
  have cp := zero_lt_one.trans_le one
  have ap : 0<H+η n := add_pos hp (pow_pos (by norm_num : (0:ℝ)<2/3) n)
  have sp := Real.sqrt_pos.mpr ap
  obtain ⟨oc,bc⟩ := centered_continuous hn j hp
  have err := symmetric_remainder_mass ap (coreWidth_pos n).le
    (zero_le_one.trans (floorFactor_ge_one (zero_le_one : (0:ℝ)≤1))) (C := C*((n:ℝ)+1)) (by positivity)
    (oc.intervalIntegrable (-coreWidth n) (coreWidth n)) (fun x hx => (est n hn H hp x hx).1)
  have bump := symmetric_bump_mass ap cp cut (bc.intervalIntegrable (-coreWidth n) (coreWidth n))
    (fun x hx => (est n hn H hp x hx).2)
  change _≤bumpMass n j H ∧ bumpMass n j H≤_ at bump
  obtain ⟨lo,hi⟩ := bump
  rw [← div_div,div_le_iff₀ (mul_pos ap sp)] at lo
  rw [le_div_iff₀ (mul_pos ap sp)] at hi
  exact ⟨err,by linarith only [lo],by linarith only [hi]⟩

end SparseLienard.R48Valley
