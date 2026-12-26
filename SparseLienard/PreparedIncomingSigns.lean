module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.ValleyCappedVariation
public import SparseLienard.PreparedActionTransfer

public section

/-! Signs of the differences of actual incoming gaps. Each ordinate is
measured relative to its own ordinary limit. At tail balance this gives
the sign of the raw difference of the two physical intercepts. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

/-- Every nonzero incoming first variation of a regular one-valley test
has the corresponding strict sign on the two physical relative gaps,
uniformly throughout the bounded seed interval. All ODE and action
estimates are derived from the given polynomials. -/
theorem OneValley.prepared_incoming_sign {E Q g : ℝ[X]} {m : ℕ} {p c a h sign b B : ℝ}
    (S : OneValley E.eval p c) (aa : a∈Ioo 0 p) (level : E.eval a=E.eval c)
    (base : ∀ x, E.derivative.eval x=x*g.eval x) (critical : E.derivative.eval c=0)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0 < E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree)
    (e2 : X^2∣E) (q2 : X^2∣Q) (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r)
    (hp : 0<h) (reg : h≠E.eval c) (positive : 0<sign*(oneValleyVariations E g Q p c h).2)
    (bp : 0<b) (bn : 0≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial E Q m T b lam
      ∃ yp ym : ℝ, PhysicalIncomingMark P 1 (T^(2*m)*h) yp ∧ PhysicalIncomingMark P (-1) (T^(2*m)*h) ym ∧
        0<sign*((yp-ordinaryLimit P 1 1)-(ym-ordinaryLimit P 1 (-1))) := by
  have zero {P : ℝ[X]} (dvd : X^2∣P) : P.eval 0=0 := by obtain ⟨U,rfl⟩ := dvd; simp
  have cz : g.eval c=0 := (mul_eq_zero.mp ((base c).symm.trans critical)).resolve_left (S.crest_pos.trans S.crest_lt_floor).ne'
  have tail : Tendsto E.eval atTop atTop := tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by omega)) lp.le
  apply physical_incoming_sign_of_variation base hm odd lp dp dq md e2 q2 ee oq hp positive bp bn
  intro k w A cut dk s sd sz
  exact S.incoming_action_variation aa level (zero e2) (zero q2) cz tail hp reg le_rfl cut base dk sd sz

end SparseLienard
