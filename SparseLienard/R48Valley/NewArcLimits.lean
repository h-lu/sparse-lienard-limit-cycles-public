module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ScaledRadialAction
public import SparseLienard.ScaleLevelInverse
public import SparseLienard.R48Valley.InsertionScale
public import SparseLienard.R48Valley.PolynomialData

public section

/-! At a new-scale radius the full Wronskian integral, including the
part through zero, and the landing correction have the normalization
of (4.1). The sign of the leading odd coefficient is retained. -/
noncomputable section
namespace SparseLienard.R48Valley
open Polynomial Filter
open scoped Topology
set_option maxRecDepth 12000
attribute [local irreducible] evenPoly oddPoly slopePoly

/-- Exact exponent and normalization for the radial action, with either
sign of the odd factor. -/
theorem action_scale_factor {S α β : ℝ} {d p : ℕ} (sp : 0<S) (bn : β≠0) (deg : 2≤d+p) :
    (α*S^d/S^2)*(β*S^p)=(β/|β|)*(α*|β| *S^(d+p-2)) := by
  have eq : S^(d+p-2)*S^2=S^d*S^p := by
    rw [← pow_add,Nat.sub_add_cancel deg,pow_add]
  field_simp
  linear_combination -α*eq

/-- Every moving physical radius with a normalized limit has the correct
integral limit. Two different radii may enter the endpoint product. -/
theorem new_action_terms {n j : ℕ} {P Q : ℝ[X]} {α β : ℝ}
    (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j)) (ap : 0<α) (bn : β≠0)
    {R T : ℝ → ℝ} {r t : ℝ} (rl : Tendsto (fun S => R S/S) atTop (𝓝 r))
    (tl : Tendsto (fun S => T S/S) atTop (𝓝 t)) :
    let d := e n+2
    let p := e n+(1+2*j)
    let G := fun S => (insertedEvenPoly P α n S).derivative.divX
    let O := insertedOddPoly Q β n j
    let scale := fun S : ℝ => α*|β| *S^(d+p-2)
    Tendsto (fun S => radialVariation (G S) (O S) (R S)/scale S) atTop
      (𝓝 (β/|β| *U n j r)) ∧
    Tendsto (fun S => ((G S).eval (R S)*(O S).eval (T S))/scale S) atTop
      (𝓝 (β/|β| *((slopePoly n).eval r*(oddPoly n j).eval t))) := by
  let d := e n+2
  let p := e n+(1+2*j)
  let F := scaleFamily P (evenPoly n) d α
  let O := scaleFamily Q (oddPoly n j) p β
  let G := F.derivative.divX
  have baseG : specialize G 0=slopePoly n := by
    dsimp only [G]
    rw [← specialize_divX,← specialize_derivative,scaleFamily_zero de]
    exact radialWeight_eq (slopePoly_spec n)
  have baseO : specialize O 0=oddPoly n j := scaleFamily_zero dq ..
  have lU := (specialized_radialVariation_limit G O tendsto_inv_atTop_zero rl).const_mul (β/|β|)
  have lC := ((specialize_limit G tendsto_inv_atTop_zero rl).mul (specialize_limit O tendsto_inv_atTop_zero tl)).const_mul (β/|β|)
  rw [baseG,baseO] at lU lC
  have equal : ∀ᶠ S : ℝ in atTop,
      let scale := α*|β| *S^(d+p-2)
      let E := (insertedEvenPoly P α n S).derivative.divX
      let Q' := insertedOddPoly Q β n j S
      radialVariation E Q' (R S)/scale=(β/|β|)*radialVariation (specialize G S⁻¹) (specialize O S⁻¹) (R S/S) ∧
      (E.eval (R S)*Q'.eval (T S))/scale=(β/|β|)*((specialize G S⁻¹).eval (R S/S)*(specialize O S⁻¹).eval (T S/S)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S sp
    let E := (insertedEvenPoly P α n S).derivative.divX
    let Q' := insertedOddPoly Q β n j S
    have eg (x) : E.eval (S*x)=(α*S^d/S^2)*(specialize G S⁻¹).eval x := by
      simpa only [G,← specialize_divX,← specialize_derivative] using radialWeight_dilation sp (inserted_even_dilation de ap sp) x
    have oq (x) : Q'.eval (S*x)=(β*S^p)*(specialize O S⁻¹).eval x := inserted_odd_dilation dq bn sp x
    have sgn := action_scale_factor (α := α) (d := d) (p := p) sp bn (by dsimp [d,p]; omega)
    let M := α*|β| *S^(d+p-2)
    have mp : 0<M := by dsimp [M]; positivity
    have ur := radialVariation_dilation eg oq (R S/S)
    have gr := eg (R S/S)
    have wt := oq (T S/S)
    rw [mul_div_cancel₀ _ sp.ne',sgn] at ur
    rw [mul_div_cancel₀ _ sp.ne'] at gr wt
    change radialVariation E Q' (R S)/M=_ ∧ (E.eval (R S)*Q'.eval (T S))/M=_
    constructor
    · apply (div_eq_iff mp.ne').mpr
      rw [ur]; ring
    · apply (div_eq_iff mp.ne').mpr
      rw [gr,wt]
      calc
        _ = ((α*S^d/S^2)*(β*S^p))*((specialize G S⁻¹).eval (R S/S)*(specialize O S⁻¹).eval (T S/S)) := by ring
        _ = _ := by rw [sgn]; ring
  exact ⟨lU.congr' (equal.mono fun _ h => h.1.symm),lC.congr' (equal.mono fun _ h => h.2.symm)⟩

end SparseLienard.R48Valley
