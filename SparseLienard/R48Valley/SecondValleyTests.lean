module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.InsertedActionTests

public section

/-! The two literal leading monomials and low seed data of a prepared
base specialize the second insertion's two directional derivatives. -/
noncomputable section
namespace SparseLienard.R48Valley
open Set Filter Polynomial
open scoped Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 400000
attribute [local irreducible] evenPoly oddPoly

private theorem old_leading_portrait {E : ℝ[X]} {d : ℕ} (de : E.natDegree=d) (O : CriticalPortrait E 2)
    (fall : E.eval (O.radius 1)<E.eval (O.radius 0)) :
    let F := E.eraseLead+C E.leadingCoeff*X^d
    ∃ T : CriticalPortrait F 2, F.eval (T.radius 1)<F.eval (T.radius 0) := by
  obtain rfl := de
  have eq := E.eraseLead_add_C_mul_X_pow
  exact ⟨O.changePolynomial eq.symm,by simpa only [CriticalPortrait.changePolynomial_radius,eq] using fall⟩

private theorem old_remainder_data {E Q : ℝ[X]} {n m : ℕ} (prep : PreparationProfile E Q m)
    (de : E.natDegree=e n+2) (dq : Q.natDegree=e n+1) :
    E.eraseLead.natDegree<e n+2 ∧ Q.eraseLead.natDegree<e n+1 ∧ Q.leadingCoeff≠0 ∧ E.eraseLead.eval 0=0 := by
  have hm := prep.seed_min
  have ed := (pow_dvd_pow X (by omega : 2 ≤ 2*m)).trans (dvd_X_pow_of_support_lower prep.even_low)
  exact ⟨by have := E.eraseLead_natDegree_le; omega,by have := Q.eraseLead_natDegree_le; omega,
    leadingCoeff_ne_zero.mpr (fun zero => by simp [zero] at dq),((double_zero_iff _).mp (eraseLead_preserves_zero_order ed)).1⟩

/-- A full-scale insertion into any compatible prepared one-valley base.
The coefficients are the directional derivatives of the ordinary-prefix and
incoming capped actions at the very same polynomial and the same seven heights. -/
theorem second_signed_action_tests :
    ∀ᶠ n : ℕ in atTop, ∀ (E Q : ℝ[X]) {m : ℕ}, PreparationProfile E Q m →
      E.natDegree=e n+2 → Q.natDegree=e n+1 → ∀ O : CriticalPortrait E 2,
      E.eval (O.radius 1)<E.eval (O.radius 0) →
      ∃ H : Fin 7 → ℝ, StrictMono H ∧ (∀ i, 0<H i) ∧
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff n S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff n 0 S
        let y := fun i => E.leadingCoeff*S^(e n+2)*H i
        let ω := Q.leadingCoeff/|Q.leadingCoeff|
        PreparationProfile F G m ∧ StrictMono y ∧
        (∀ i, F.eval 0<y i) ∧
        ∀ i, ∃ vo vi : ℝ, Nonempty (PositiveActionTest F G F.derivative.divX (y i) vo vi) ∧
          0<((-1:ℝ)^i.val*ω)*vo ∧ 0<((-1:ℝ)^i.val*ω)*vi := by
  filter_upwards [two_valley_regular_tests,eventually_gt_atTop (0:ℕ)] with n theoremN hn
  intro E Q m prep de dq O fall
  obtain ⟨old,oldFall⟩ := old_leading_portrait de O fall
  obtain ⟨er,qr,nz,axis⟩ := old_remainder_data prep de dq
  obtain ⟨H,inc,pos,tests⟩ := theoremN E.eraseLead Q.eraseLead E.leadingCoeff Q.leadingCoeff er qr prep.leading nz axis old oldFall
  refine ⟨H,inc,pos,?_⟩
  as_aux_lemma =>
    filter_upwards [tests,eventually_gt_atTop (0:ℝ)] with S test sp
    obtain ⟨positive,ord,above,each⟩ := test
    have profile := next_preparation_profile prep hn de dq sp positive
    obtain ⟨zero,grad,qz⟩ := profile.axis_data
    exact ⟨profile,ord,fun i => zero.trans_lt (above i),each qz grad⟩

end SparseLienard.R48Valley
