import SparseLienard
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command

-- Module-wide audit adapted from h-lu's pinned companion/TrustAudit.lean.
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for path in ← System.FilePath.walkDir "SparseLienard" do
    if path.extension == some "lean" then
      let mod := ".".intercalate (path.withExtension "").components
      unless env.header.moduleNames.contains mod.toName do
        throwError "Source module {mod} missing from SparseLienard imports"
  let mut count : Nat := 0
  let mut modules : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    unless mod.startsWith "SparseLienard." || mod == "SparseLienard" do continue
    if info.isAxiom then throwError "Project axiom {name} in {mod}"
    if let .thmInfo _ := info then
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
      count := count + 1
      unless modules.contains mod do modules := modules.push mod
  if count == 0 then throwError "No sparse Liénard theorem was audited"
  logInfo m!"Audited {count} sparse Liénard theorems in {modules.size} modules. Allowed axioms {allowed}."

#print axioms SparseLienard.R48Valley.general_classical_family
#print axioms SparseLienard.R48Valley.general_family_for_k
#print axioms SparseLienard.R48Valley.general_linear_bound
#print axioms SparseLienard.R48Valley.asymptotic_bounds

-- Expand the exported all-k assertion at the classical trajectory definition.
open SparseLienard SparseLienard.R48Valley Set Hilbert16Target in
example (k : ℕ) (hk : 10≤k) :
    ∃ (n L : ℕ) (j : Fin 4), Odd n ∧ 1≤L ∧ k=4*L+6+j.val ∧
      let K := (allDegrees n j L).toFinset
      K.card=k ∧ ∃ U : Set (K → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ c∈U,
        let P := primitive K c
        P.support=K ∧ (∀ i, c i≠0) ∧ ∃ O : Fin (4*k-17) → Set Plane,
          Function.Injective O ∧ ∀ i,
            (∃ V : Set Plane, IsOpen V ∧ O i⊆V ∧ ∀ O', PeriodicOrbit (field P 1) O' → O'⊆V → O'=O i) ∧
              ∃ (γ : ℝ → Plane) (T : ℝ), 0<T ∧ Function.Periodic γ T ∧
                (∀ t, HasDerivAt γ ![γ t 1-P.eval (γ t 0),-(γ t 0)] t) ∧ (∃ s t, γ s≠γ t) ∧
                range γ=O i ∧ Real.exp (∫ t in (0:ℝ)..T, -P.derivative.eval (γ t 0))≠1 :=
  general_family_for_k k hk

-- Check that the all-k export reaches the common balanced seed, physical
-- calibration, regularization and classical multiplier through stored terms.
run_cmd do
  let env ← getEnv
  let root := `SparseLienard.R48Valley.general_family_for_k
  let required := #[
    `SparseLienard.R48Valley.balanced_seed_brackets,
    `SparseLienard.R48Valley.seed_middle_action,
    `SparseLienard.regular_ordinary_cost,
    `SparseLienard.trinomial_late_ordinary,
    `SparseLienard.balanced_trinomial_small_sign,
    `SparseLienard.R48Valley.seed_near_incoming,
    `SparseLienard.quadratic_well_mass,
    `SparseLienard.incomingHit_monomial_mass,
    `SparseLienard.trinomial_deep_incoming,
    `SparseLienard.balance_tendsto_equal_minima,
    `SparseLienard.PreparationProfile.fixed_ordinary_sign,
    `SparseLienard.PreparationProfile.fixed_incoming_sign,
    `SparseLienard.MatchedOuter.on_exact_support_with_ordinary,
    `SparseLienard.PhysicalFoldFaces.simultaneous,
    `SparseLienard.R48Fold.both_matched_action_boxes,
    `SparseLienard.R48Fold.paired_ascent_action_rate,
    `SparseLienard.HalfFlight.reference_turn_action,
    `SparseLienard.R48Fold.matched_finite_tests,
    `SparseLienard.prepend_two_ordinary_brackets,
    `SparseLienard.regular_matches_in_windows,
    `SparseLienard.multiplier_of_actual_halves,
    `SparseLienard.classical_hyperbolic_orbit]
  let mut todo := [root]
  let mut seen : NameSet := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx.toNat]!.toString.startsWith "SparseLienard." do continue
    let some ci := env.find? n | continue
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  for dep in required do
    unless seen.contains dep do throwError "Missing {dep} in the proof of {root}"
  logInfo m!"The all-k classical export reaches all {required.size} checked proof dependencies."
