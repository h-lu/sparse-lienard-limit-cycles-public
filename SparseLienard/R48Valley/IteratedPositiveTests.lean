module
-- Modified for Lean modules: import and declaration visibility. See PROVENANCE.md.
public import SparseLienard.R48Valley.DepthStageStep

public section

/-! All three lists in Lemma 4.1 on a single pair with the literal odd prefix.
The old and new heights and both depth lists have one common insertion scale.
The initial degree threshold is independent of the number of valleys. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 16000

theorem signed_stage_step : ∀ᶠ t : ℕ in atTop,
    ∀ (n : ℕ) (j : Fin 4) (L : ℕ) (E Q : ℝ[X]), t=n+3*L → 0<L → DepthStage n j L E Q →
      PositiveValleyStage E Q (j.val+6*L) →
      ∀ᶠ S : ℝ in atTop, let F := insertedEvenPoly E.eraseLead E.leadingCoeff t S
        let G := insertedOddPoly Q.eraseLead Q.leadingCoeff t 0 S
        DepthStage n j (L+1) F G ∧ PositiveValleyStage F G (j.val+6*(L+1)) := by
  filter_upwards [depth_stage_step,positive_stage_insertion] with t depths positives
  intro n j L E Q eq hl old tests
  have de : E.natDegree=e t+2 := eq ▸ old.even_degree
  have dq : Q.natDegree=e t+1 := eq ▸ old.odd_degree
  have er : E.eraseLead.natDegree<e t+2 := by have := E.eraseLead_natDegree_le; omega
  have qr : Q.eraseLead.natDegree<e t+1 := by have := Q.eraseLead_natDegree_le; omega
  have ee : E.eraseLead+C E.leadingCoeff*X^(e t+2)=E := by rw [← de,eraseLead_add_C_mul_X_pow]
  have qq : Q.eraseLead+C Q.leadingCoeff*X^(e t+(1+2*(0 : Fin 4).val))=Q := by
    simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,dq] using Q.eraseLead_add_C_mul_X_pow
  have orientation : 0<(-1:ℝ)^(j.val+6*L)*Q.leadingCoeff := by
    simpa only [pow_add,pow_mul,show (-1:ℝ)^6=1 by norm_num,one_pow,mul_one] using old.leading_sign
  obtain ⟨O⟩ := old.critical
  have up := positives 0 E.eraseLead Q.eraseLead E.leadingCoeff Q.leadingCoeff er
    (by simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero] using qr) old.profile.leading orientation
    ⟨O.changePolynomial ee.symm⟩ (by rwa [ee,qq])
  filter_upwards [depths n j L E Q eq hl old,up] with S depth marks
  exact ⟨depth,by simpa only [Fin.val_zero,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using marks⟩

theorem iterated_signed_stages : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ E Q : ℝ[X], DepthStage n j L E Q ∧ PositiveValleyStage E Q (j.val+6*L) := by
  obtain ⟨N,next⟩ := signed_stage_step.exists_forall_of_atTop
  filter_upwards [first_signed_stage,eventually_ge_atTop N] with n first large
  intro on j L hl
  induction L, hl using Nat.le_induction with
  | base => simpa only [Nat.mul_one] using first on j
  | succ L hl ih =>
    obtain ⟨E,Q,depth,positive⟩ := ih
    obtain ⟨S,all⟩ := (next (n+3*L) (by omega) n j L E Q rfl hl depth positive).exists
    exact ⟨_,_,all⟩

end SparseLienard.R48Valley
