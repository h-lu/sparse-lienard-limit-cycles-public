module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.EscapingCritical
public import SparseLienard.R48Valley.InsertedPolynomials
public import SparseLienard.R48Valley.SimpleExtrema

public section

/-! Exact normalized families for the two literal polynomials of Lemma 4.1
and the physical crest and floor created at the new radius. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Polynomial
open scoped Topology
attribute [local irreducible] evenPoly oddPoly

theorem inserted_even_dilation {P : ℝ[X]} {n : ℕ} (deg : P.natDegree<e n+2)
    {α S : ℝ} (ap : 0<α) (sp : 0<S) (x : ℝ) :
    (insertedEvenPoly P α n S).eval (S*x)=(α*S^(e n+2))*
      (specialize (scaleFamily P (evenPoly n) (e n+2) α) S⁻¹).eval x := by
  rw [congrFun (insertedEvenPoly_eval P α n S) (S*x)]
  exact scaleFamily_dilates deg.le ap.ne' (evenPoly_eval n) sp x

theorem inserted_odd_dilation {Q : ℝ[X]} {n j : ℕ} (deg : Q.natDegree<e n+(1+2*j))
    {β S : ℝ} (bn : β≠0) (sp : 0<S) (x : ℝ) :
    (insertedOddPoly Q β n j S).eval (S*x)=(β*S^(e n+(1+2*j)))*
      (specialize (scaleFamily Q (oddPoly n j) (e n+(1+2*j)) β) S⁻¹).eval x := by
  rw [congrFun (insertedOddPoly_eval Q β n j S) (S*x)]
  exact scaleFamily_dilates deg.le bn (oddPoly_eval n j) sp x

/-- Both branches have the positive limiting heights of the isolated block.
Their physical radii, critical values and curvature signs refer to the
updated polynomial at every sufficiently large insertion scale. -/
theorem Landing.inserted_extrema {n : ℕ} (D : Landing n) (hn : 0<n) {P : ℝ[X]}
    (deg : P.natDegree<e n+2) {α : ℝ} (ap : 0<α) :
    let W := insertedEvenPoly P α n
    let A := fun S : ℝ => α*S^(e n+2)
    let B := evenPoly n
    Nonempty (EscapingCritical W A D.p (B.eval D.p) (B.derivative.derivative.eval D.p)) ∧
    Nonempty (EscapingCritical W A D.c (B.eval D.c) (B.derivative.derivative.eval D.c)) := by
  let F := scaleFamily P (evenPoly n) (e n+2) α
  have base : specialize F 0=evenPoly n := scaleFamily_zero deg ..
  have top : Tendsto (fun S : ℝ => α*S^(e n+2)) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop ap (tendsto_pow_atTop (by omega))
  obtain ⟨roots,peak,floor⟩ := D.simple_extrema hn
  have atRoot (r : ℝ) (rp : 0<r) (rr : r=D.p ∨ r=D.c) (curv : (evenPoly n).derivative.derivative.eval r≠0) :
      Nonempty (EscapingCritical (insertedEvenPoly P α n) (fun S : ℝ => α*S^(e n+2)) r
        ((specialize F 0).eval r) ((specialize F 0).derivative.derivative.eval r)) := by
    apply escaping_critical_of_dilation F (insertedEvenPoly P α n) (fun S : ℝ => α*S^(e n+2)) top
      (fun S sp => inserted_even_dilation deg ap sp) rp
    · rw [base]; exact evenPoly_pos n rp
    · rw [base]; exact (roots r rp).mpr rr
    · rwa [base]
  simpa only [base] using And.intro
    (atRoot D.p D.shape.crest_pos (Or.inl rfl) peak.ne)
    (atRoot D.c (D.shape.crest_pos.trans D.shape.crest_lt_floor) (Or.inr rfl) floor.ne')

end SparseLienard.R48Valley
