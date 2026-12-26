module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.PreparedCrossing
public import SparseLienard.ValleyOrdinaryVariation
public import SparseLienard.PreparedActionTransfer

public section

/-! A nonzero ordinary first variation at a regular launch controls
the difference of the two actual finite lower hits, measured from
their own infinite-launch limits. -/
noncomputable section
namespace SparseLienard
open Set Filter Polynomial
open scoped Topology

theorem OneValley.prepared_ordinary_sign {E Q g : ℝ[X]} {m : ℕ} {p c a h sign b B : ℝ}
    (S : OneValley E.eval p c) (aa : a∈Ioo 0 p) (land : E.eval a=E.eval c)
    (base : ∀ x, E.derivative.eval x=x*g.eval x) (crit : ∀ x>0, E.derivative.eval x=0 ↔ x=p ∨ x=c)
    (hm : 2 ≤ m) (odd : Odd m) (lp : 0<E.leadingCoeff) (dp : 2<E.natDegree)
    (dq : Q.natDegree<E.natDegree) (md : m<E.natDegree) (e2 : X^2∣E) (q2 : X^2∣Q)
    (ee : ∀ r, E.eval (-r)=E.eval r) (oq : ∀ r, Q.eval (-r)= -Q.eval r)
    (hp : 0<h) (hc : h≠E.eval c) (ht : h≠E.eval p)
    (signed : 0<sign*(oneValleyVariations E g Q p c h).1) (bp : 0<b) (bn : 0≤B) :
    ∀ᶠ T : ℝ in atTop, ∀ lam : ℝ, |lam|≤B →
      let P := preparedPolynomial E Q m T b lam
      ∃ yp ym : ℝ, Nonempty (HalfFlight (field P 1) 1 (T^(2*m)*h) yp) ∧
        Nonempty (HalfFlight (field P 1) (-1) (T^(2*m)*h) ym) ∧
        0<sign*((ym-ordinaryLimit P 1 (-1))-(yp-ordinaryLimit P 1 1)) := by
  have zero {P : ℝ[X]} (dvd : X^2∣P) : P.eval 0=0 := by obtain ⟨U,rfl⟩ := dvd; simp
  have tail : Tendsto E.eval atTop atTop := tendsto_atTop_of_leadingCoeff_nonneg
    (natDegree_pos_iff_degree_pos.mp (by omega)) lp.le
  have cz : g.eval c=0 := (mul_eq_zero.mp ((base c).symm.trans ((crit c (S.crest_pos.trans S.crest_lt_floor)).mpr (.inr rfl)))).resolve_left (S.crest_pos.trans S.crest_lt_floor).ne'
  obtain ⟨W,position⟩ := S.first_crossing_window aa land (zero e2) hp ht tail crit
  apply physical_ordinary_sign_of_variation (minCut := c) W base hm odd lp dp dq md e2 q2 ee oq hp signed bp bn
  intro k w A cut cA dA dk s sd sz
  exact S.ordinary_prefix_variation W position aa land (zero e2) (zero q2) cz tail hp hc ht cut cA dA base dk sd sz

end SparseLienard
