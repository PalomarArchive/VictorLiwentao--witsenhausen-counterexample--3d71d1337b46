module
import Solution
public meta import SolvedProblems.Witsenhausen
public meta import Lean.Util.CollectAxioms

#print axioms Witsenhausen.estimation_split
#print axioms Witsenhausen.value_eq_reduced
#print axioms Witsenhausen.decoder_unique
#print axioms Witsenhausen.posterior_moment
#print axioms Witsenhausen.reduced_lsc
#print axioms Witsenhausen.exists_optimal
#print axioms Witsenhausen.optimal_representation
#print axioms Witsenhausen.inverse_threshold
#print axioms Witsenhausen.entireLoss_real
#print axioms Witsenhausen.entireLoss_differentiable
#print axioms Witsenhausen.entireLoss_growth
#print axioms Witsenhausen.threshold_growth
#print axioms Witsenhausen.curvature_center
#print axioms Witsenhausen.curvature_upper
#print axioms Witsenhausen.curvature_zeros
#print axioms Witsenhausen.partition_from_zeros
#print axioms Witsenhausen.counting_skipped_intervals
#print axioms Witsenhausen.optimal_clip
#print axioms Witsenhausen.integral_tailMajor
#print axioms Witsenhausen.clipping_error
#print axioms Witsenhausen.encoder_approximation
#print axioms Witsenhausen.normalized_slope_bound
#print axioms Witsenhausen.cost_approximation
#print axioms Witsenhausen.threshold_transfer
#print axioms Witsenhausen.coverage_from_thresholds
#print axioms Witsenhausen.Grid.approx
#print axioms Witsenhausen.Grid.contact_approximation
#print axioms Witsenhausen.Grid.contact_regular
#print axioms Witsenhausen.Grid.Control.build
#print axioms Witsenhausen.Grid.optimal_word
#print axioms Witsenhausen.Grid.uniform_approximation
#print axioms Witsenhausen.Grid.finite_admissible
#print axioms Witsenhausen.Grid.encode_admissible
#print axioms Witsenhausen.Grid.storage_precision
#print axioms Witsenhausen.Grid.description_bits
#print axioms Witsenhausen.Grid.catalogue_exists
#print axioms Witsenhausen.Grid.Catalogue.precision
#print axioms Witsenhausen.Grid.Catalogue.accurate
#print axioms Witsenhausen.Grid.covers_optima
#print axioms Witsenhausen.Grid.search_of_score_bound
#print axioms Witsenhausen.layer_moment
#print axioms Witsenhausen.layer_cross
#print axioms Witsenhausen.layer_second
#print axioms Witsenhausen.Score.series_error
#print axioms Witsenhausen.Score.Phi_bound
#print axioms Witsenhausen.Score.Window.pZero_error
#print axioms Witsenhausen.Score.Window.pOne_error
#print axioms Witsenhausen.Score.quotient_estimate
#print axioms Witsenhausen.Score.score_error
#print axioms Witsenhausen.Score.rational_score
#print axioms Witsenhausen.Score.decoder_error
#print axioms Witsenhausen.Score.decoder_cost
#print axioms Witsenhausen.Score.certified_minimum
#print axioms Witsenhausen.Score.certified_output
#print axioms Witsenhausen.Score.scores_eq
#print axioms Witsenhausen.Score.scores_accurate
#print axioms Witsenhausen.Score.Exact.val_integrate
#print axioms Witsenhausen.Score.Exact.Pieces.of_admissible
#print axioms Witsenhausen.Score.Exact.scan_eq
#print axioms Witsenhausen.Score.Exact.scoreQ_eq
#print axioms Witsenhausen.Score.Exact.normalizer_error
#print axioms Witsenhausen.Score.Exact.runScore_error
#print axioms Witsenhausen.Score.Exact.searchQ_correct
#print axioms Witsenhausen.Score.Exact.encoderQ_error
#print axioms Witsenhausen.Score.Exact.decoderQ_eq
#print axioms Witsenhausen.Score.Exact.rational_output
#print axioms Witsenhausen.value_selection
#print axioms Witsenhausen.positive_parameters
#print axioms Witsenhausen.strict_optimal
#print axioms Witsenhausen.Accurate.continuous_limit
#print axioms Witsenhausen.Accurate.test_sound
#print axioms Witsenhausen.Accurate.termination
#print axioms Witsenhausen.encode_ae
#print axioms Witsenhausen.encode_l2
#print axioms Witsenhausen.Tree.stabilizes
#print axioms Witsenhausen.Accurate.value_error
#print axioms Witsenhausen.Accurate.infinite
#print axioms Witsenhausen.search
#print axioms Witsenhausen.all_optima
#print axioms Witsenhausen.stopping
#print axioms Witsenhausen.precision
#print axioms Witsenhausen.area
#print axioms Witsenhausen.squared_area_bound
#print axioms Witsenhausen.word_formula
#print axioms Witsenhausen.quotient_error
#print axioms Witsenhausen.geometric_error
#print axioms Witsenhausen.mass_floor
#print axioms Witsenhausen.mass_close
#print axioms Witsenhausen.scoring_cell_bound
#print axioms Witsenhausen.observation_law
#print axioms Witsenhausen.integrate_mass_bound
#print axioms Witsenhausen.integrated_quotient

-- Small executable checks. The last check integrates the constant
-- quotient 1 on a single cell at the specified geometric degree.
open Witsenhausen.Score.Exact in
#guard (integrate (power (variableX : Uni) 3) 0 1 : ℚ) == 1/4
open Witsenhausen.Score.Exact in
#guard (Pieces.branch 0 (.leaf [1]) (.leaf [2,1])).run 0 == 2
open Witsenhausen.Score.Exact in
#guard bisect 1 0 (.leaf [0,1]) 10 == -1/512
open Witsenhausen.Score.Exact in
#guard scan (A := ℚ) id (.branch 0 (.leaf [-1,2]) (.leaf [2,1])) (-1) 2 == 4
open Witsenhausen.Score.Exact in
#guard normalizer 24 == 13386281/33554432
open Witsenhausen.Score.Exact in
#guard cellQ 2 0 [1] [1] 0 == boundary 2 0 1 - boundary 2 0 0

-- The six theorems of Challenge.lean.
#print axioms WitsenhausenProblem.construction_exists
#print axioms WitsenhausenProblem.minimum_cost
#print axioms WitsenhausenProblem.near_optimal_controls
#print axioms WitsenhausenProblem.selected_controls_optimal
#print axioms WitsenhausenProblem.infinite_path_optimal
#print axioms WitsenhausenProblem.optimal_controls_iff

-- Include generated declarations and private proofs in all the proof modules. The
-- modules are loaded afresh because an import from a module hides private declarations.
-- One walk visits everything that these declarations use, down to Lean core.
open Lean in
run_cmd do
  let env ← importModules #[{module := `Solution}] {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut todo : Array Name := #[]
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName == `Solution || modName.toString.startsWith "SolvedProblems.Witsenhausen" then
      todo := todo ++ data.constNames
  let checked := todo.size
  unless checked > 0 do throwError "No proof declarations found"
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing declaration {name}"
    if let .axiomInfo _ := info then
      unless allowed.contains name do throwError "Unexpected axiom {name}"
    todo := todo ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
    if let .inductInfo ind := info then todo := todo ++ ind.ctors.toArray
  logInfo m!"Checked axiom dependencies of {checked} declarations"
