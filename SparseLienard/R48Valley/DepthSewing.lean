module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthInsertion
public import SparseLienard.R48Valley.DepthTests

public section

/-! Simultaneous transport of finite depth lists at one scale. This
includes actual sign tests on the two exterior depths of the new block. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 8000
attribute [local irreducible] evenPoly oddPoly

/-- Every nonzero old and local datum retains its sign at the same
finite scale, with the sign of the leading odd coefficient on the new
block. Every transported new depth exceeds all the old ones. -/
theorem simultaneous_depth_transport {m k n j : ℕ} (hn : 0<n) (hj : j≤3)
    {P Q : ℝ[X]} {α β : ℝ} (de : P.natDegree<e n+2) (dq : Q.natDegree<e n+(1+2*j))
    (ap : 0<α) (bn : β≠0) (old : ∀ r≥0, 0≤P.eval r+α*r^(e n+2))
    (h : Fin m → ℝ) (hp : ∀ i, 0<h i) (v : Fin k → ℝ) (vp : ∀ i, 0<v i) :
    let d := e n+2
    let J₀ := depthIntegral (fun r => P.eval r+α*r^d) (fun r => Q.eval r+β*r^(e n+(1+2*j)))
    let J₁ := depthIntegral (evenPoly n).eval (oddPoly n j).eval
    ∀ᶠ S : ℝ in atTop,
      let J := depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S)
      (∀ i, J₀ (h i)≠0 → 0<J₀ (h i)*J (h i)) ∧
      (∀ i, J₁ (v i)≠0 → 0<(β/|β| *J₁ (v i))*J (S^d*(α*v i))) ∧
      ∀ i l, h i<S^d*(α*v l) := by
  dsimp only
  have oldAll : ∀ᶠ S : ℝ in atTop, ∀ i,
      let a := depthIntegral (fun r => P.eval r+α*r^(e n+2)) (fun r => Q.eval r+β*r^(e n+(1+2*j))) (h i)
      a≠0 → 0<a*depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S) (h i) := by
    apply eventually_all.mpr; intro i
    let a := depthIntegral (fun r => P.eval r+α*r^(e n+2)) (fun r => Q.eval r+β*r^(e n+(1+2*j))) (h i)
    by_cases zero : a=0
    · exact .of_forall fun _ h' => (h' zero).elim
    · have lim := ((insertion_depth_limits n j hn hj de dq ap bn old (h i) (hp i)).1).const_mul a
      exact (lim.eventually_const_lt (show 0<a*a by exact mul_self_pos.mpr zero)).mono fun _ hh _ => hh
  have newAll : ∀ᶠ S : ℝ in atTop, ∀ i,
      let vJ := depthIntegral (evenPoly n).eval (oddPoly n j).eval (v i)
      vJ≠0 → 0<(β/|β| *vJ)*depthIntegral (insertedEven P α n S) (insertedOdd Q β n j S) (S^(e n+2)*(α*v i)) := by
    apply eventually_all.mpr; intro i
    let vJ := depthIntegral (evenPoly n).eval (oddPoly n j).eval (v i)
    let a := β/|β| *vJ
    by_cases zero : vJ=0
    · exact .of_forall fun _ h' => (h' zero).elim
    · have an : a≠0 := mul_ne_zero (div_ne_zero bn (abs_ne_zero.mpr bn)) zero
      have lim := ((insertion_depth_limits n j hn hj de dq ap bn old (v i) (vp i)).2).const_mul a
      filter_upwards [lim.eventually_const_lt (show 0<a*a from mul_self_pos.mpr an),eventually_gt_atTop (0:ℝ)] with S pos sp
      dsimp only; intro _
      let f := α^2/|β| *((S^(e n+2))^2/(S^(e n+(1+2*j))*S^2))
      have fp : 0<f := by dsimp only [f]; positivity
      change 0<a*(f*_) at pos
      rw [mul_left_comm] at pos
      exact pos_of_mul_pos_right pos fp.le
  have ordered : ∀ᶠ S : ℝ in atTop, ∀ i l, h i<S^(e n+2)*(α*v l) := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro l
    exact ((tendsto_pow_atTop (α := ℝ) (show e n+2≠0 by omega)).atTop_mul_const (mul_pos ap (vp l))).eventually_gt_atTop (h i)
  filter_upwards [oldAll,newAll,ordered] with S o v' h'
  exact ⟨o,v',h'⟩

end SparseLienard.R48Valley
