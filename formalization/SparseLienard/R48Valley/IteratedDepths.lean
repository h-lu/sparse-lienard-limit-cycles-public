import SparseLienard.BalancedDepthTests
import SparseLienard.R48Valley.DepthStageStep

/-! Negative-height sector of the general finite induction, with one
starting-degree threshold for every number of insertions and every
prefix. At the unique balance all pre-fold coefficients are nonzero. -/
noncomputable section
namespace SparseLienard.R48Valley
open Filter Set Polynomial
open scoped Topology
set_option maxRecDepth 15000

theorem iterated_depth_stages : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ E Q : ℝ[X], DepthStage n j L E Q := by
  obtain ⟨N,next⟩ := depth_stage_step.exists_forall_of_atTop
  filter_upwards [first_depth_stage,eventually_ge_atTop N] with n first large
  intro on j L hL
  induction L, hL using Nat.le_induction with
  | base => exact first on j
  | succ L hL ih =>
    obtain ⟨E,Q,old⟩ := ih
    have step := next (n+3*L) (by omega) n j L E Q rfl hL old
    obtain ⟨S,good⟩ := step.exists
    exact ⟨_,_,good⟩

/-- The literal (4.1) prefix and valley powers, before the terminal fold,
carry 4L+j changes of the physical incoming intercept at negative heights.
The cyclic conclusions of the paper also require the positive sectors and
the finite exterior matching. -/
theorem iterated_balanced_depth_returns : ∀ᶠ n : ℕ in atTop, Odd n → ∀ (j : Fin 4) (L : ℕ), 1≤L →
    ∃ (E Q : ℝ[X]) (H : Fin (j.val+4*L+1) → ℝ), DepthStage n j L E Q ∧
      StrictMono H ∧ (∀ i, 0<H i) ∧ (∀ i, 0<(-1:ℝ)^i.val*depthIntegral E.eval Q.eval (H i)) ∧
      ∀ b : ℝ, 0<b → ∀ᶠ T : ℝ in atTop,
        let m := 129*n
        let lam := preparedBalance E Q m T b
        let W := preparedPolynomial E Q m T b lam
        lam<0 ∧ W.support=(preparedDegrees n j L).toFinset ∧
        (∀ a, ordinaryLimit (preparedPolynomial E Q m T b a) 1 1=ordinaryLimit (preparedPolynomial E Q m T b a) 1 (-1)
          ↔ a=lam) ∧ ordinaryLimit W 1 1=ordinaryLimit W 1 (-1) ∧
        ∀ i, SignedIncomingHits W (-(T^(2*m)*H i)) ((-1:ℝ)^i.val) := by
  filter_upwards [iterated_depth_stages] with n all
  intro on j L hl
  obtain ⟨E,Q,stage⟩ := all on j L hl
  obtain ⟨H,inc,pos,signed⟩ := stage.depths
  refine ⟨E,Q,H,stage,inc,pos,signed,fun b bp => ?_⟩
  let P := stage.profile
  have support := P.balanced_support (stage.unit_odd.symm ▸ zero_lt_one) bp
  have marks := P.balanced_depth_list H _ pos signed bp
  obtain ⟨_,_,_,_,bal⟩ := prepared_balance_limit P.seed_min P.seed_odd P.even_low P.odd_low P.coefficient
    P.positive P.degree P.even_eval P.odd_eval b
  filter_upwards [support,marks,bal] with T data hits balance
  exact ⟨data.1,data.2.trans stage.support,balance.2,(balance.2 _).mpr rfl,hits⟩

end SparseLienard.R48Valley
