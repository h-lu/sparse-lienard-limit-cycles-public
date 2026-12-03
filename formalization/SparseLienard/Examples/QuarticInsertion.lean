import SparseLienard.EscapingCritical

/-! Escape in a nonsymmetric quartic family with a genuine moving floor. -/
noncomputable section
namespace SparseLienard.Examples
open Filter Polynomial
open scoped Topology

def quarticShape : ℝ[X] := C 3*X^4-C 20*X^3+C 36*X^2

def quarticInsertion (S : ℝ) : ℝ[X] := C (3/S^2)*X^4-C (20/S)*X^3+C 36*X^2+X

/-- The physical peak and floor escape with distinct limiting radii.
The extra linear term displaces both roots at every finite positive scale. -/
theorem quartic_escaping_pair :
    ∃ P : EscapingCritical quarticInsertion (·^2) 2 32 (-24),
    ∃ V : EscapingCritical quarticInsertion (·^2) 3 27 36,
      ∀ᶠ S : ℝ in atTop, P.point S<V.point S ∧ 100<(quarticInsertion S).eval (V.point S) := by
  let F : ℝ[X][X] := quarticShape.map C+C X*X
  have spec (u : ℝ) : specialize F u=quarticShape+C u*X := by
    rw [show F=quarticShape.map C+C X*X from rfl,specialize_add,specialize_constant]
    simp [specialize]
  have eq (S : ℝ) (sp : 0<S) (x : ℝ) : (quarticInsertion S).eval (S*x)=S^2*(specialize F S⁻¹).eval x := by
    rw [spec]
    simp only [quarticInsertion,quarticShape,eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X]
    field_simp
  have es : specialize F 0=quarticShape := by simp [spec]
  have ev : ∀ r : ℝ, quarticShape.eval r=3*r^4-20*r^3+36*r^2 := by intro r; simp [quarticShape]
  have der : ∀ r : ℝ, quarticShape.derivative.eval r=12*r^3-60*r^2+72*r := by
    intro r; norm_num [quarticShape,derivative_C_mul_X_pow]; ring
  have curv : ∀ r : ℝ, quarticShape.derivative.derivative.eval r=36*r^2-120*r+72 := by
    intro r; norm_num [quarticShape,derivative_C_mul_X_pow]; ring
  have peak := escaping_critical_of_dilation F quarticInsertion (fun S => S^2) (tendsto_pow_atTop (by decide)) eq
    (by norm_num : (0:ℝ)<2) (by norm_num [es,ev]) (by norm_num [es,der]) (by norm_num [es,curv])
  have floor := escaping_critical_of_dilation F quarticInsertion (fun S => S^2) (tendsto_pow_atTop (by decide)) eq
    (by norm_num : (0:ℝ)<3) (by norm_num [es,ev]) (by norm_num [es,der]) (by norm_num [es,curv])
  norm_num [es,ev,curv] at peak floor
  obtain ⟨P⟩ := peak
  obtain ⟨V⟩ := floor
  exact ⟨P,V,(P.eventually_ordered V (by norm_num)).and (V.height_top.eventually_gt_atTop 100)⟩

end SparseLienard.Examples
