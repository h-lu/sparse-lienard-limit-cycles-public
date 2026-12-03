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
  if count == 0 then throwError "No R48 theorem was audited"
  logInfo m!"Audited {count} R48 theorems in {modules.size} modules. Allowed axioms {allowed}."

#print axioms SparseLienard.continue_half
#print axioms SparseLienard.cycle_of_matched_half_returns
#print axioms SparseLienard.periodicOrbit_of_halves
#print axioms SparseLienard.lower_hit_barrier
#print axioms SparseLienard.lower_hit_le_passed_value
#print axioms SparseLienard.Portrait26.B_mem
#print axioms SparseLienard.Portrait26.exact_support
#print axioms SparseLienard.Portrait26.classical_velocity
#print axioms SparseLienard.Portrait26.endpoint_inverses
#print axioms SparseLienard.Portrait26.endpoint_cost_separation
#print axioms SparseLienard.Portrait26.control_stationary_gaps
#print axioms SparseLienard.Portrait26.seed_cost_separation
#print axioms SparseLienard.Certificate.Terms.action_integral
#print axioms SparseLienard.general_support
#print axioms SparseLienard.liminf_of_realization

#print axioms SparseLienard.HalfFlight.unique_hit
#print axioms SparseLienard.smooth_lowerHit
#print axioms SparseLienard.orbit_in_bracket
#print axioms SparseLienard.upper_hit_ceiling
#print axioms SparseLienard.passed_value_le_upper_hit
#print axioms SparseLienard.Portrait26.classical_support
#print axioms SparseLienard.Portrait26.unique_seed_minimum
#print axioms SparseLienard.Portrait26.binary_endpoint_margins
#print axioms SparseLienard.Portrait26.reference_balance_of_flights
#print axioms SparseLienard.asymptotic_bounds_of_realization
#print axioms SparseLienard.Portrait26.small_classical_launches
#print axioms SparseLienard.multiplier_of_actual_halves
#print axioms SparseLienard.HalfFlight.unique_turn
#print axioms SparseLienard.Portrait26.eight_periodic_of_signed_windows
#print axioms SparseLienard.openRealization_of_simple_matches

#print axioms SparseLienard.halfFlight_of_radius_barrier
#print axioms SparseLienard.quadratic_periodic_launch
#print axioms SparseLienard.HalfFlight.potential
#print axioms SparseLienard.HalfFlight.lower_lt_of_profile
#print axioms SparseLienard.HalfFlight.lower_lt_of_launch
#print axioms SparseLienard.HalfFlight.inward_suffix
#print axioms SparseLienard.HalfFlight.outward_suffix
#print axioms SparseLienard.HalfFlight.inward_action_error
#print axioms SparseLienard.HalfFlight.squared_hits_in_turn
#print axioms SparseLienard.squared_deficit_integral
#print axioms SparseLienard.finite_laplace_bound
#print axioms SparseLienard.Portrait26.seed_halfFlight
#print axioms SparseLienard.Portrait26.reference_balance_unique
#print axioms SparseLienard.Portrait26.classical_reference_balance
#print axioms SparseLienard.Portrait26.first_classical_gap_negative
#print axioms SparseLienard.Portrait26.balanced_decimal_location
#print axioms SparseLienard.Portrait26.decimal_grid_valley
#print axioms SparseLienard.Portrait26.seed_deficit_integral
#print axioms SparseLienard.Portrait26.table_log_error_budget

#print axioms SparseLienard.Certificate.Terms.endpoint_variation
#print axioms SparseLienard.Portrait26.dimensionless_flight
#print axioms SparseLienard.Portrait26.table_inward_action_error

#print axioms SparseLienard.inwardAction_turn_shift
#print axioms SparseLienard.Certificate.Terms.positive_roots_bound
#print axioms SparseLienard.Portrait26.critical_exhaustion
#print axioms SparseLienard.Portrait26.table_turn_interval
#print axioms SparseLienard.Portrait26.table_physical_log_error
#print axioms SparseLienard.Portrait26.reached_endpoint_turn
#print axioms SparseLienard.Portrait26.least_shape_cost
#print axioms SparseLienard.Portrait26.endpoint_physical_log_separation
#print axioms SparseLienard.Portrait26.balanced_six_valley_orbits

#print axioms SparseLienard.finite_laplace_sandwich
#print axioms SparseLienard.Portrait26.seed_cut_physical_error
#print axioms SparseLienard.Portrait26.seed_endpoint_physical_cost
#print axioms SparseLienard.Portrait26.seed_physical_log_separation
#print axioms SparseLienard.Portrait26.all_classical_window_signs
#print axioms SparseLienard.Portrait26.balanced_eight_periodic_orbits
#print axioms SparseLienard.Portrait26.nearby_eight_windows

#print axioms SparseLienard.periodic_axis_extrema
#print axioms SparseLienard.matched_halves_of_periodic_orbit
#print axioms SparseLienard.isolated_orbit_of_isolated_match
#print axioms SparseLienard.isolated_orbit_of_analytic_gap
#print axioms SparseLienard.Portrait26.decimal_grid_excludes_periodic_orbits
#print axioms SparseLienard.Portrait26.marked_isolated_of_analytic

#print axioms SparseLienard.complex_flow_endpoint
#print axioms SparseLienard.analytic_lowerHit
#print axioms SparseLienard.Portrait26.classical_gap_analytic
#print axioms SparseLienard.Portrait26.classical_periodic_isolated
#print axioms SparseLienard.Portrait26.exact_ordinary_portrait
#print axioms SparseLienard.Portrait26.nearby_eight_isolated

#print axioms SparseLienard.HalfFlight.parabolic_lower_bound
#print axioms SparseLienard.ordinary_return_limit

#print axioms SparseLienard.HalfFlight.inward_graph
#print axioms SparseLienard.InwardGraphOn.transport
#print axioms SparseLienard.inward_unique_at_infinity

#print axioms SparseLienard.small_launch_normalization
#print axioms SparseLienard.lowerHit_tendsto_zero
#print axioms SparseLienard.full_return_below_balance
#print axioms SparseLienard.Portrait26.classical_upper_return
#print axioms SparseLienard.Portrait26.table_upper_return_sign

#print axioms SparseLienard.ordinary_hits_tendsto_of_turn_tails
#print axioms SparseLienard.ordinary_limits_tendsto
#print axioms SparseLienard.ordinaryLimit_strict_of_profiles
#print axioms SparseLienard.odd_ordinary_gap_continuous_strictMono
#print axioms SparseLienard.incoming_graph_exists
#print axioms SparseLienard.IncomingGraph.unique
#print axioms SparseLienard.InwardGraphOn.physical_segment
#print axioms SparseLienard.IncomingFamily.uniform_finite_cuts
#print axioms SparseLienard.IncomingFamily.intercept_atTop
#print axioms SparseLienard.IncomingFamily.intercept_atBot
#print axioms SparseLienard.IncomingFamily.intercept_hasDerivAt
#print axioms SparseLienard.incoming_intercepts_tendstoUniformlyOn
#print axioms SparseLienard.Examples.quartic_incoming
#print axioms SparseLienard.Examples.quartic_cubic_tail_gap
#print axioms SparseLienard.IncomingGraph.energy_tail
#print axioms SparseLienard.InwardGraphOn.energy_on_cut
#print axioms SparseLienard.IncomingFamily.log_deriv_energy
#print axioms SparseLienard.IncomingGraph.capped_envelope
#print axioms SparseLienard.InwardGraphOn.contract_on_strip
#print axioms SparseLienard.ordinaryLimit_rescale
#print axioms SparseLienard.incoming_rescale_eqOn
#print axioms SparseLienard.depth_monomial_positive
#print axioms SparseLienard.depth_monomial_dilation
#print axioms SparseLienard.InwardGraphOn.gap_le_on_rising_tail
#print axioms SparseLienard.exterior_axis_cutoff_bound
#print axioms SparseLienard.exterior_cutoffs_at_small_strength

#print axioms SparseLienard.double_zero_iff
#print axioms SparseLienard.valley_prefix_tests

#print axioms SparseLienard.prescribed_height_physical_solution

#print axioms SparseLienard.inwardWeightedAction_sub_le
#print axioms SparseLienard.InwardGraphOn.action_of_envelope
#print axioms SparseLienard.cappedInwardAction_height_lipschitz
#print axioms SparseLienard.IncomingFamily.log_deriv_capped_action
#print axioms SparseLienard.IncomingFamily.deriv_capped_bounds
#print axioms SparseLienard.IncomingFamily.deriv_intercept_antitone
#print axioms SparseLienard.IncomingFamily.intercept_increment_bounds
#print axioms SparseLienard.exterior_incoming_gap_at_small_strength
#print axioms SparseLienard.exterior_incoming_gap_capped_action
#print axioms SparseLienard.Examples.quartic_zero_cap_energy
#print axioms SparseLienard.Examples.quartic_incoming_gap

#print axioms SparseLienard.radialVariation_sparse
#print axioms SparseLienard.shiftedVariation_exact
#print axioms SparseLienard.OneValley.negative_band_test
#print axioms SparseLienard.insertedProfile_common_tail
#print axioms SparseLienard.inserted_old_depth
#print axioms SparseLienard.inserted_new_depth
#print axioms SparseLienard.depthIntegral_power_substitution
#print axioms SparseLienard.symmetric_bump_mass
#print axioms SparseLienard.R48Valley.Landing.simple_extrema
#print axioms SparseLienard.R48Valley.six_six_variation_changes
#print axioms SparseLienard.R48Valley.interior_regular_depth_limit
#print axioms SparseLienard.R48Valley.off_floor_depth_limit
#print axioms SparseLienard.R48Valley.center_mass_bounds
#print axioms SparseLienard.R48Valley.low_depth_expansion
#print axioms SparseLienard.R48Valley.four_depth_changes
#print axioms SparseLienard.R48Valley.isolated_valley_six_six_four
#print axioms SparseLienard.R48Valley.insertion_depth_limits
#print axioms SparseLienard.R48Valley.sewn_depth_tests
#print axioms SparseLienard.R48Valley.inserted_pair_support
#print axioms SparseLienard.R48Valley.first_inserted_depth_block
#print axioms SparseLienard.Examples.sextic_separated_depth_signs

#print axioms SparseLienard.IncomingGraph.intercept_drop
#print axioms SparseLienard.IncomingGraph.negative_depth_error
#print axioms SparseLienard.physical_negative_depth_variation
#print axioms SparseLienard.incoming_depth_sign
#print axioms SparseLienard.classical_negative_depth_sign
#print axioms SparseLienard.R48Valley.isolated_physical_depth_signs
#print axioms SparseLienard.prepared_negative_depth_signs
#print axioms SparseLienard.R48Valley.prepared_isolated_depth_signs
#print axioms SparseLienard.splice_alternating_tests
#print axioms SparseLienard.preparedPolynomial_support
#print axioms SparseLienard.R48Valley.first_prepared_physical_depth_block

#print axioms SparseLienard.rising_arc_loss
#print axioms SparseLienard.rising_arc_loss_div_tendsto
#print axioms SparseLienard.Examples.quadratic_initial_rise_loss
#print axioms SparseLienard.radialArc_moving_end
#print axioms SparseLienard.moving_floor_and_landing
#print axioms SparseLienard.one_valley_moving_actions
#print axioms SparseLienard.uniform_flat_central_sign
#print axioms SparseLienard.R48Valley.isolated_moving_arc_signs
#print axioms SparseLienard.uniform_exterior_cutoffs
#print axioms SparseLienard.InwardGraphOn.axis_square
#print axioms SparseLienard.ordinaryLimit_axis_gap_of_quadratic
#print axioms SparseLienard.uniform_capped_action_error
#print axioms SparseLienard.uniform_incoming_log_rate
#print axioms SparseLienard.polynomial_incoming_log_rate
#print axioms SparseLienard.prepared_positive_incoming_rate
#print axioms SparseLienard.R48Valley.prepared_isolated_positive_rates
#print axioms SparseLienard.suffixMin_variation
#print axioms SparseLienard.cappedInwardAction_variation
#print axioms SparseLienard.OneValley.incoming_action_variation
#print axioms SparseLienard.OneValley.prepared_incoming_sign
#print axioms SparseLienard.R48Valley.prepared_isolated_incoming_signs
#print axioms SparseLienard.Examples.sextic_positive_incoming_gap
#print axioms SparseLienard.inwardAction_tail_growth
#print axioms SparseLienard.finite_ordinary_log_rate
#print axioms SparseLienard.uniform_ordinary_log_rate
#print axioms SparseLienard.polynomial_ordinary_log_rate
#print axioms SparseLienard.HalfFlight.turnPotential_rescale
#print axioms SparseLienard.prepared_positive_ordinary_rate
#print axioms SparseLienard.R48Valley.prepared_isolated_tests
#print axioms SparseLienard.HalfFlight.outward_action_error
#print axioms SparseLienard.cappedInwardAction_le_inwardAction
#print axioms SparseLienard.turn_minimum_eq_postTurnAction
#print axioms SparseLienard.HalfFlight.postTurnHeight_rising_crossing
#print axioms SparseLienard.HalfFlight.postTurnHeight_later_valley

#print axioms SparseLienard.HalfFlight.postTurnHeight_fixed_cut
#print axioms SparseLienard.capped_action_prefix
#print axioms SparseLienard.OneValley.first_crossing_window
#print axioms SparseLienard.OneValley.ordinary_prefix_variation
#print axioms SparseLienard.prepared_ordinary_prefix_rate
#print axioms SparseLienard.OneValley.prepared_ordinary_sign
#print axioms SparseLienard.R48Valley.prepared_isolated_six_six_four
#print axioms SparseLienard.Examples.sextic_middle_ordinary_gap
#print axioms SparseLienard.radialVariation_coefficients_tendsto
#print axioms SparseLienard.continued_old_arc
#print axioms SparseLienard.R48Valley.old_arc_after_insertion
#print axioms SparseLienard.R48Valley.finite_old_arc_signs_after_insertion
#print axioms SparseLienard.Examples.sextic_old_arc_persists

#print axioms SparseLienard.escaping_critical_of_dilation
#print axioms SparseLienard.EscapingCritical.above_finite
#print axioms SparseLienard.sparse_critical_exhaustion
#print axioms SparseLienard.CriticalPortrait.insert_pair
#print axioms SparseLienard.le_cappedTailMinimum_iff
#print axioms SparseLienard.stable_old_cut
#print axioms SparseLienard.regular_inverse_along
#print axioms SparseLienard.inverse_after_dilation
#print axioms SparseLienard.radialWeight_dilation
#print axioms SparseLienard.radialVariation_dilation
#print axioms SparseLienard.continued_physical_hit
#print axioms SparseLienard.old_height_actions_on_cut
#print axioms SparseLienard.polynomial_family_physical_limits
#print axioms SparseLienard.PhysicalIncomingMark.on_graph
#print axioms SparseLienard.PhysicalIncomingMark.eq_incomingHit
#print axioms SparseLienard.ordinaryLimit_le_profile
#print axioms SparseLienard.unique_ordinary_balance
#print axioms SparseLienard.family_balance
#print axioms SparseLienard.uniform_monomial_tail
#print axioms SparseLienard.moving_physical_marks
#print axioms SparseLienard.balanced_physical_marks
#print axioms SparseLienard.preparation_profile_bounds
#print axioms SparseLienard.prepared_common_power_tail
#print axioms SparseLienard.prepared_side_tails
#print axioms SparseLienard.prepared_all_flights
#print axioms SparseLienard.prepared_balance_limit
#print axioms SparseLienard.trinomial_balance_negative
#print axioms SparseLienard.prepared_balance_negative_interval
#print axioms SparseLienard.isolated_cycles_of_alternating
#print axioms SparseLienard.R48Valley.Landing.inserted_extrema
#print axioms SparseLienard.R48Valley.Landing.insertion_branches
#print axioms SparseLienard.R48Valley.InsertionBranches.portrait
#print axioms SparseLienard.R48Valley.iterated_even_portrait
#print axioms SparseLienard.R48Valley.InsertionBranches.old_cap
#print axioms SparseLienard.R48Valley.InsertionBranches.shared_old_cut
#print axioms SparseLienard.R48Valley.Landing.new_arc_points
#print axioms SparseLienard.R48Valley.new_action_terms
#print axioms SparseLienard.R48Valley.old_offsets_vanish
#print axioms SparseLienard.R48Valley.new_variation_limit
#print axioms SparseLienard.R48Valley.new_six_six_arc_signs
#print axioms SparseLienard.R48Valley.old_physical_half_return
#print axioms SparseLienard.R48Valley.subleading_old_physical_limits
#print axioms SparseLienard.R48Valley.finite_old_physical_signs
#print axioms SparseLienard.R48Valley.balanced_insertion_marks
#print axioms SparseLienard.R48Valley.balanced_old_signs_after_insertion
#print axioms SparseLienard.R48Valley.balanced_isolated_six_six_four
#print axioms SparseLienard.R48Valley.second_insertion_old_cycles
#print axioms SparseLienard.R48Valley.balanced_unshifted_support
#print axioms SparseLienard.Examples.quartic_escaping_pair
#print axioms SparseLienard.Examples.quartic_balance_minus_two
#print axioms SparseLienard.ValleyHistory.capArc
#print axioms SparseLienard.ValleyHistory.rising_variation
#print axioms SparseLienard.ValleyHistory.skipped_variation
#print axioms SparseLienard.LastValley.action_test
#print axioms SparseLienard.TwoValleys.outer_action_test
#print axioms SparseLienard.physical_ordinary_sign_of_variation
#print axioms SparseLienard.physical_incoming_sign_of_variation
#print axioms SparseLienard.PreparationProfile.balanced_positive_list
#print axioms SparseLienard.R48Valley.InsertionBranches.first_landing
#print axioms SparseLienard.R48Valley.InsertionBranches.two_valleys
#print axioms SparseLienard.R48Valley.second_signed_action_tests
#print axioms SparseLienard.R48Valley.second_insertion_new_cycles
#print axioms SparseLienard.strictMono_translation_variation
#print axioms SparseLienard.Examples.two_valley_balanced_translation
#print axioms SparseLienard.descending_reference_flight
#print axioms SparseLienard.finite_upper_reference_difference
#print axioms SparseLienard.compact_crest_variation
#print axioms SparseLienard.exceptional_parameters_null
#print axioms SparseLienard.HalfFlight.affineVariation
#print axioms SparseLienard.HalfFlight.parameter_derivative_sign
#print axioms SparseLienard.ae_simple_physical_matches
#print axioms SparseLienard.openRealization_of_rotating_brackets
#print axioms SparseLienard.PreparationProfile.open_of_hits
#print axioms SparseLienard.R48Valley.second_prepared_support
#print axioms SparseLienard.R48Valley.secondInsertionSupport_card
#print axioms SparseLienard.R48Valley.second_insertion_open_six
#print axioms SparseLienard.R48Valley.secondInsertionSupport_degree
#print axioms SparseLienard.compact_flight_neighborhood
#print axioms SparseLienard.regular_matches_in_windows
#print axioms SparseLienard.openRealization_of_signed_windows
#print axioms SparseLienard.Portrait26.open_eight_from_ordinary_portrait
#print axioms SparseLienard.compact_inward_log_rate
#print axioms SparseLienard.compact_upper_log_rate
#print axioms SparseLienard.outwardAction_after_crest
#print axioms SparseLienard.HalfFlight.turn_radius_bounds
#print axioms SparseLienard.crest_descent_upper_gap
#print axioms SparseLienard.Examples.quartic_compact_upper_gap
#print axioms SparseLienard.ascending_mark
#print axioms SparseLienard.ascending_mark_gap_limit
#print axioms SparseLienard.Examples.quartic_prescribed_ascending_cycle
#print axioms SparseLienard.divergence_field
#print axioms SparseLienard.ValleyBend.action_test_before
#print axioms SparseLienard.TwoValleys.inner_action_test
#print axioms SparseLienard.specialized_ray_above_cap
#print axioms SparseLienard.specialized_valley_values_limit
#print axioms SparseLienard.ContinuedValleyHistory.snoc
#print axioms SparseLienard.ContinuedValleyHistory.before_height
#print axioms SparseLienard.ContinuedValleyHistory.terminal_test
#print axioms SparseLienard.retained_first_action_test
#print axioms SparseLienard.CriticalPortrait.valley_bend
#print axioms SparseLienard.R48Valley.InsertionBranches.old_bend
#print axioms SparseLienard.R48Valley.InsertionBranches.retained_cut
#print axioms SparseLienard.rescaled_scaledBlock
#print axioms SparseLienard.R48Valley.joint_balance_coordinates
#print axioms SparseLienard.PreparationProfile.balanced_hits
#print axioms SparseLienard.PreparationProfile.balanced_depth_list
#print axioms SparseLienard.PreparationProfile.balanced_support
#print axioms SparseLienard.persist_simple_matches_in
#print axioms SparseLienard.open_marked_neighborhood
#print axioms SparseLienard.joined_ordinary_windows
#print axioms SparseLienard.R48Valley.second_retained_action_tests
#print axioms SparseLienard.R48Valley.second_depth_integral_tests
#print axioms SparseLienard.R48Valley.second_insertion_joint_windows
#print axioms SparseLienard.R48Valley.second_insertion_open_twelve
#print axioms SparseLienard.R48Valley.second_classical_twelve
#print axioms SparseLienard.R48Valley.first_depth_stage
#print axioms SparseLienard.R48Valley.depth_stage_step
#print axioms SparseLienard.R48Valley.iterated_balanced_depth_returns
#print axioms SparseLienard.Examples.two_valley_continued_offset
#print axioms SparseLienard.Examples.two_valley_inner_outer_translation

#print axioms SparseLienard.RegularValleyHistory.actual
#print axioms SparseLienard.SignedArcMark.action_test
#print axioms SparseLienard.RegularRadiusMotion.history
#print axioms SparseLienard.RegularRadiusMotion.initial_mark
#print axioms SparseLienard.RegularRadiusMotion.terminal_mark
#print axioms SparseLienard.RegularRadiusMotion.signed_mark
#print axioms SparseLienard.criticalRadiusMotion
#print axioms SparseLienard.splice_ordered_marks
#print axioms SparseLienard.last_valley_of_outer_roots
#print axioms SparseLienard.monomial_positive_stage
#print axioms SparseLienard.amplitude_signed_mark
#print axioms SparseLienard.Examples.two_valley_outer_mark
#print axioms SparseLienard.Examples.two_valley_moving_amplitude
#print axioms SparseLienard.R48Valley.InsertionBranches.all_roots
#print axioms SparseLienard.R48Valley.InsertionBranches.radius_motion
#print axioms SparseLienard.R48Valley.InsertionBranches.outer_bend
#print axioms SparseLienard.R48Valley.new_offset_variation_limit
#print axioms SparseLienard.R48Valley.new_offset_six_six_signs
#print axioms SparseLienard.R48Valley.positive_stage_insertion
#print axioms SparseLienard.R48Valley.first_inserted_signed_data
#print axioms SparseLienard.R48Valley.first_signed_stage
#print axioms SparseLienard.R48Valley.signed_stage_step
#print axioms SparseLienard.R48Valley.iterated_signed_stages
#print axioms SparseLienard.ordinary_windows_of_alternation
#print axioms SparseLienard.R48Valley.iterated_balanced_sign_lists
#print axioms SparseLienard.R48Valley.iterated_prefold_open_cycles
#print axioms SparseLienard.classical_hyperbolic_orbit
#print axioms SparseLienard.openRealization.classical_family
#print axioms SparseLienard.R48Valley.prepared_support_data
#print axioms SparseLienard.R48Valley.iterated_prefold_classical
#print axioms SparseLienard.finite_incoming_shifts
#print axioms SparseLienard.ordinary_coefficient_interval
#print axioms SparseLienard.PreparationProfile.ordinary_interval
#print axioms SparseLienard.SignedOrdinaryHits.eventually
#print axioms SparseLienard.ascending_mark_of_scaled_error
#print axioms SparseLienard.R48Fold.scaled_profile
#print axioms SparseLienard.R48Fold.extension_ascending_mark
#print axioms SparseLienard.R48Fold.extension_local
#print axioms SparseLienard.R48Fold.extension_power_cut
#print axioms SparseLienard.R48Fold.ascent_residual_limit
#print axioms SparseLienard.R48Fold.uniform_ascent_residual
#print axioms SparseLienard.R48Fold.ascent_residual_face
#print axioms SparseLienard.R48Fold.retained_ordinary_box
#print axioms SparseLienard.PreparationProfile.prepared_leading
#print axioms SparseLienard.PreparationProfile.ordinary_fold_box
#print axioms SparseLienard.R48Valley.iterated_fold_sign_inputs
#print axioms SparseLienard.HalfFlight.turnRadius_eq
#print axioms SparseLienard.descending_mark
#print axioms SparseLienard.DescendingMark.potential_gap
#print axioms SparseLienard.DescendingCuts.realize
#print axioms SparseLienard.DescendingMark.rescale
#print axioms SparseLienard.compact_peak_upper_jet
#print axioms SparseLienard.SmoothPoly.compact_variation
#print axioms SparseLienard.compact_regular_crest
#print axioms SparseLienard.moving_level_observable
#print axioms SparseLienard.moving_descent_action_limit
#print axioms SparseLienard.uniform_moving_descent_action
#print axioms SparseLienard.R48Fold.normalized_eval
#print axioms SparseLienard.R48Fold.uniform_descending_marks_at
#print axioms SparseLienard.R48Fold.uniform_reference_residual
#print axioms SparseLienard.R48Fold.exact_reference_match
#print axioms SparseLienard.R48Fold.uniform_descent_gap
#print axioms SparseLienard.R48Fold.uniform_radial_action
#print axioms SparseLienard.R48Fold.OuterPair.literal_trajectories
#print axioms SparseLienard.R48Fold.uniform_outer_residuals
#print axioms SparseLienard.R48Fold.tangent_action_pos
#print axioms SparseLienard.R48Fold.calibrated_physical_box
#print axioms SparseLienard.PreparationProfile.physical_fold_faces
#print axioms SparseLienard.R48Valley.iterated_outer_faces
#print axioms SparseLienard.Examples.quartic_descending_zero
#print axioms SparseLienard.Examples.sextic_two_sided_match
#print axioms SparseLienard.CubicalSigns.common_cell
#print axioms SparseLienard.three_matches
#print axioms SparseLienard.HalfFlight.same_upper_at_point
#print axioms SparseLienard.HalfFlight.parametric_turn
#print axioms SparseLienard.HalfFlight.smooth_markedLaunch
#print axioms SparseLienard.upperAtLevel_continuousWithinAt
#print axioms SparseLienard.R48Fold.whole_box_ascending_mark
#print axioms SparseLienard.R48Fold.continuous_physical_residual
#print axioms SparseLienard.PhysicalFoldFaces.simultaneous
#print axioms SparseLienard.R48Valley.iterated_three_matches
#print axioms SparseLienard.R48Valley.iterated_calibrated_sign_inputs
#print axioms SparseLienard.R48Fold.matched_physical_orbits
#print axioms SparseLienard.Examples.quartic_moving_launch_smooth
#print axioms SparseLienard.compact_ordinary_windows
#print axioms SparseLienard.HalfFlight.below_of_reflected_tail
#print axioms SparseLienard.isolated_mark_of_reflected_tails
#print axioms SparseLienard.R48Fold.base_action_neg
#print axioms SparseLienard.R48Fold.small_calibrated_support
#print axioms SparseLienard.R48Fold.extension_support
#print axioms SparseLienard.R48Fold.extension_leading
#print axioms SparseLienard.R48Fold.reflected_tails
#print axioms SparseLienard.R48Fold.ascent_above
#print axioms SparseLienard.MatchedOuter.on_exact_support
#print axioms SparseLienard.R48Valley.DepthStage.terminal_data
#print axioms SparseLienard.R48Valley.iterated_matched_support
#print axioms SparseLienard.PhysicalOuterPortrait.isolated_cycles
#print axioms SparseLienard.R48Valley.iterated_matched_cycles
#print axioms SparseLienard.Examples.quartic_enclosed_flights

#print axioms SparseLienard.HalfFlight.upper_turn_graph
#print axioms SparseLienard.UpperTurnGraph.gap_lower
#print axioms SparseLienard.UpperTurnGraph.gap_upper
#print axioms SparseLienard.UpperTurnGraph.later_above
#print axioms SparseLienard.UpperTurnGraph.corrected_increment
#print axioms SparseLienard.UpperTurnGraph.reference_action_error
#print axioms SparseLienard.UpperTurnGraph.log_deficit_ratio
#print axioms SparseLienard.HalfFlight.log_deficit_ratio
#print axioms SparseLienard.DescendingMark.radial_log_deficit_ratio
#print axioms SparseLienard.Examples.quartic_physical_deficit_ratio
#print axioms SparseLienard.regular_small_level_slope
#print axioms SparseLienard.level_action_secant
#print axioms SparseLienard.R48Fold.uniform_relative_gap
#print axioms SparseLienard.R48Fold.physical_deficit_rate
#print axioms SparseLienard.DescendingMark.upper_continuous_at_height
#print axioms SparseLienard.DescendingMark.launch_lt_of_height_gt
#print axioms SparseLienard.exists_unique_descending_partner
#print axioms SparseLienard.R48Fold.matched_height_partners
#print axioms SparseLienard.MatchedOuter.on_exact_support_with_partners
#print axioms SparseLienard.R48Valley.iterated_matched_partners
#print axioms SparseLienard.InwardGraphOn.loss_to_height
#print axioms SparseLienard.HalfFlight.inward_turn_loss
#print axioms SparseLienard.HalfFlight.launch_lt_of_radius_lt
#print axioms SparseLienard.descending_strip_integral
#print axioms SparseLienard.DescendingMark.inward_strip_bound
#print axioms SparseLienard.inwardStripCost_tendsto
#print axioms SparseLienard.DescendingMark.scaled_inward_strip
#print axioms SparseLienard.R48Fold.literal_power_cut
#print axioms SparseLienard.R48Fold.uniform_inward_cut
#print axioms SparseLienard.finite_hits_tendsto_incoming
#print axioms SparseLienard.R48Fold.descending_lower_tendsto
#print axioms SparseLienard.R48Fold.moving_ascent_residual_limit
#print axioms SparseLienard.R48Fold.inner_limit_of_m1
#print axioms SparseLienard.R48Fold.incoming_test_at_m1
#print axioms SparseLienard.R48Fold.matched_height_map
#print axioms SparseLienard.PhysicalHeightTests.restrict
#print axioms SparseLienard.R48Fold.matched_finite_tests
#print axioms SparseLienard.MatchedOuter.on_exact_support_with_tests
#print axioms SparseLienard.R48Valley.iterated_finite_height_tests_with_deep
#print axioms SparseLienard.R48Valley.iterated_finite_height_tests
#print axioms SparseLienard.DisjointReturnWindows.join
#print axioms SparseLienard.DisjointReturnWindows.realization
#print axioms SparseLienard.PhysicalOuterPortrait.transferred_cycles
#print axioms SparseLienard.R48Valley.iterated_transferred_cycles
#print axioms SparseLienard.R48Valley.transferred_classical_family
#print axioms SparseLienard.openRealization.le_cycleSup
#print axioms SparseLienard.linear_count_liminf
#print axioms SparseLienard.R48Valley.transferred_count
#print axioms SparseLienard.R48Valley.transferred_linear_bound
#print axioms SparseLienard.R48Valley.asymptotic_bounds
#print axioms SparseLienard.HalfFlight.squared_lower_derivative
#print axioms SparseLienard.paired_turn_derivative
#print axioms SparseLienard.shared_lower_upper_derivative
#print axioms SparseLienard.shared_lower_simple_iff
#print axioms SparseLienard.hyperbolic_of_shared_lower_derivative
#print axioms SparseLienard.Examples.quartic_reference_multiplier_one

#print axioms SparseLienard.uniform_moving_descent_action_band
#print axioms SparseLienard.uniform_fixed_level_action
#print axioms SparseLienard.HalfFlight.reference_turn_action
#print axioms SparseLienard.R48Fold.uniform_radial_level_action
#print axioms SparseLienard.R48Fold.reference_action_rate
#print axioms SparseLienard.R48Fold.calibrated_center_coefficients
#print axioms SparseLienard.R48Fold.calibrated_exterior_action
#print axioms SparseLienard.HalfFlight.sideAction_rescale
#print axioms SparseLienard.shared_reference_signs
#print axioms SparseLienard.R48Fold.enclosing_reference_box
#print axioms SparseLienard.oriented_deep_incoming
#print axioms SparseLienard.R48Valley.iterated_oriented_fold_inputs
#print axioms SparseLienard.R48Valley.iterated_oriented_calibrated_inputs
#print axioms SparseLienard.R48Valley.iterated_oriented_height_tests
#print axioms SparseLienard.MatchedOuter.on_exact_support_in_box
#print axioms SparseLienard.R48Valley.DepthStage.terminal_oriented_data
#print axioms SparseLienard.ReturnWindowPrefix.append
#print axioms SparseLienard.PhysicalOuterPortrait.through_deep_windows
#print axioms SparseLienard.PhysicalOuterPortrait.enclosing_windows
#print axioms SparseLienard.R48Valley.iterated_split_mark_windows
#print axioms SparseLienard.R48Valley.split_mark_realizations
#print axioms SparseLienard.R48Valley.split_mark_classical_family
#print axioms SparseLienard.R48Valley.split_mark_family_for_k

#print axioms SparseLienard.uniform_rising_drop
#print axioms SparseLienard.HalfFlight.rising_turn_action
#print axioms SparseLienard.regular_rising_variation
#print axioms SparseLienard.R48Fold.calibrated_rising_action
#print axioms SparseLienard.R48Fold.rising_flight_tracking
#print axioms SparseLienard.R48Fold.paired_ascent_action_rate
#print axioms SparseLienard.R48Fold.both_matched_action_boxes
#print axioms SparseLienard.AscendingActionOrder.bridge
#print axioms SparseLienard.PhysicalOuterPortrait.hyperbolic_marks

#print axioms SparseLienard.small_launch_profile_sign
#print axioms SparseLienard.balanced_trinomial_small_sign
#print axioms SparseLienard.strict_minimum_on_ray_of_three_terms
#print axioms SparseLienard.R48Valley.seed_depth_equation
#print axioms SparseLienard.R48Valley.seed_stationary_pair
#print axioms SparseLienard.R48Valley.seed_equal_minima
#print axioms SparseLienard.R48Valley.split_mark_count
#print axioms SparseLienard.R48Valley.split_mark_linear_bound

#print axioms SparseLienard.radialMass_integrable
#print axioms SparseLienard.quadratic_well_mass
#print axioms SparseLienard.incoming_mass_limit
#print axioms SparseLienard.incomingHit_monomial_mass
#print axioms SparseLienard.ordinaryLimit_tendsto_minimum
#print axioms SparseLienard.balance_tendsto_equal_minima
#print axioms SparseLienard.trinomial_deep_incoming
#print axioms SparseLienard.trinomial_late_ordinary
#print axioms SparseLienard.radial_action_lower
#print axioms SparseLienard.radial_action_upper
#print axioms SparseLienard.positive_derivative_after_sparse_well
#print axioms SparseLienard.final_rise_window_action
#print axioms SparseLienard.continuousAt_profileCap_cost
#print axioms SparseLienard.regular_ordinary_cost
#print axioms SparseLienard.R48Valley.seed_radius_tendsto
#print axioms SparseLienard.R48Valley.seed_power_tendsto
#print axioms SparseLienard.R48Valley.seed_amplitude_limits
#print axioms SparseLienard.R48Valley.seed_middle_scales
#print axioms SparseLienard.R48Valley.seed_middle_action
#print axioms SparseLienard.R48Valley.seed_ordinary_cost
#print axioms SparseLienard.R48Valley.seed_near_incoming
#print axioms SparseLienard.R48Valley.monic_seed_dilation
#print axioms SparseLienard.R48Valley.balanced_seed_incoming_hits
#print axioms SparseLienard.R48Valley.balanced_seed_tests
#print axioms SparseLienard.R48Valley.balanced_seed_brackets
#print axioms SparseLienard.PreparationProfile.fixed_balanced_marks
#print axioms SparseLienard.PreparationProfile.fixed_incoming_sign
#print axioms SparseLienard.PreparationProfile.fixed_ordinary_sign
#print axioms SparseLienard.PreparationProfile.ordinary_signed_interval
#print axioms SparseLienard.SignedIncomingHits.shifts
#print axioms SparseLienard.MatchedOuter.on_exact_support_with_ordinary
#print axioms SparseLienard.prepend_two_ordinary_brackets
#print axioms SparseLienard.PhysicalOuterPortrait.through_prefix_height_windows
#print axioms SparseLienard.R48Valley.iterated_seed_windows
#print axioms SparseLienard.R48Valley.general_realizations
#print axioms SparseLienard.R48Valley.general_classical_family
#print axioms SparseLienard.R48Valley.general_family_for_k
#print axioms SparseLienard.R48Valley.general_realization
#print axioms SparseLienard.R48Valley.general_linear_bound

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
