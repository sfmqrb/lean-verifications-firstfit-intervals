import WordLift
import WordRun
import NamedGraph
import Endpoints
import GraphTests
import LocalChecks
import RealRows
import FlatCharge
import ColorWitness
import FirstFit
import Recurrence
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-!
Load the complete project, inspect the principal theorem signatures,
and fail on any nonstandard axiom in the transitive dependencies of
every safe declaration in a project module, including all theorems.
Compiler-generated unsafe executable stubs are not proof declarations.
-/

open FirstFit
#check FirstFit.grundy_bound
#check FirstFit.firstFit_bound
#check FirstFit.chiFF_bound
#check FirstFit.performance_bound
#check FirstFit.certificate_theorem
#check FirstFit.State.one_height_local
#check FirstFit.run_cert
#check FirstFit.perHeightCertificate_barrier
#check FirstFit.perHeightCertificate_minimum
#check FirstFit.asymmetricCertificate_barrier
#check FirstFit.finiteRangeCertificate_direct
#check FirstFit.finiteRangeCertificate_barrier
#check FirstFit.FiniteRange.average

#print axioms FirstFit.firstFit_bound
#print axioms FirstFit.grundy_bound
#print axioms FirstFit.performance_bound
#print axioms FirstFit.certificate_theorem
#print axioms FirstFit.perHeightCertificate_minimum
#print axioms FirstFit.asymmetricCertificate_barrier
#print axioms FirstFit.finiteRangeCertificate_barrier
#print axioms FirstFit.FigureOne.predecessor

#check FirstFit.GraphCheck.omega_eq
#check FirstFit.GraphCheck.exists_unique
#check FirstFit.GraphCheck.permutation_bound
#check FirstFit.GraphCheck.grundy_bound
#check FirstFit.GraphCheck.ratios_eq
#check FirstFit.GraphCheck.performance_bound
#check FirstFit.runRate_relabel
#check FirstFit.Wall.trajectory_witness
#check FirstFit.Wall.runProcess_witness
#check FirstFit.firstFit_runProcess_bound
#check FirstFit.Words.symmetric_iff
#check FirstFit.Words.asymmetric_iff
#check FirstFit.Words.finite_iff
#check FirstFit.SignTests.both_iff
#check FirstFit.SignTests.omit_safe
#check FirstFit.SignTests.omit_quiet
#check FirstFit.FiniteRange.stress_average
#check FirstFit.FiniteRange.stress_uniform

#print axioms FirstFit.GraphCheck.omega_eq
#print axioms FirstFit.GraphCheck.exists_unique
#print axioms FirstFit.GraphCheck.permutation_bound
#print axioms FirstFit.GraphCheck.grundy_bound
#print axioms FirstFit.GraphCheck.ratios_eq
#print axioms FirstFit.GraphCheck.performance_bound
#print axioms FirstFit.runRate_relabel
#print axioms FirstFit.Wall.trajectory_witness
#print axioms FirstFit.Wall.runProcess_witness
#print axioms FirstFit.firstFit_runProcess_bound
#print axioms FirstFit.Words.symmetric_iff
#print axioms FirstFit.Words.asymmetric_iff
#print axioms FirstFit.Words.finite_iff
#print axioms FirstFit.SignTests.both_iff
#print axioms FirstFit.SignTests.omit_safe
#print axioms FirstFit.SignTests.omit_quiet
#print axioms FirstFit.FiniteRange.stress_average
#print axioms FirstFit.FiniteRange.stress_uniform

#check FirstFit.Words.minimum
#check FirstFit.GraphCheck.certificate_bound
#check FirstFit.GraphAttacks.crown_counterexample
#check FirstFit.GraphAttacks.empty_counterexample
#print axioms FirstFit.Words.minimum
#print axioms FirstFit.GraphCheck.certificate_bound
#print axioms FirstFit.GraphAttacks.crown_counterexample
#print axioms FirstFit.GraphAttacks.empty_counterexample

#check FirstFit.Wall.trajectory_bound
#check FirstFit.State.final_potential
#check FirstFit.run_factor
#check FirstFit.half_credits
#check FirstFit.FiniteRange.Tests.dominate
#check FirstFit.FiniteRange.Tests.triangle_test
#check FirstFit.FiniteRange.paperEta_deriv
#check FirstFit.FiniteRange.paper_parameter_sum
#check FirstFit.FiniteRange.Tests.weighted_bound
#check FirstFit.AsymmetricCertificate.tilted_coefficient
#check FirstFit.DistanceWeights.term_le
#check FirstFit.perHeightCertificate_recurrence
#check FirstFit.asymmetricCertificate_recurrence

#check Spot.graph_of_fixed
#check Spot.graph_and_barrier
#check Spot.named_firstFit
#check Spot.run_trajectory_eq
#check Spot.all_final_maximizers
#check TiltProbe.restricted_iff
#check TiltProbe.sym
#check TiltProbe.asym
#check TiltProbe.longer_range
#check RefGraphs.permutation_max
#check RefGraphs.graph_max
#check RefGraphs.depth_original

#check FirstFit.GraphCheck.color_witness
#check FirstFit.GraphCheck.approximation
#check FirstFit.FlatCharge.flat_tests
#check FirstFit.FlatCharge.no_flat_charge
#check FirstFit.FlatCharge.run_drops
#check FirstFit.FlatCharge.geometric_identity
#print axioms FirstFit.FlatCharge.no_flat_charge
#print axioms FirstFit.FlatCharge.run_drops
#print axioms FirstFit.FlatCharge.geometric_identity

open Lean

/-- Follow the constants in types and proof terms, including private helpers. -/
private def checkTrace (env : Environment) (modules : Array Name)
    (root : Name) (required forbidden : List Name) : Elab.Command.CommandElabM Unit := do
  let localDecl := fun n => (env.getModuleIdxFor? n).any fun i =>
    modules.contains env.header.moduleNames[i]!
  for n in root :: required ++ forbidden do
    unless localDecl n do throwError "Unknown project declaration {n}"
  let mut todo := [root]
  let mut seen : NameSet := {}
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    for dep in ci.getUsedConstantsAsSet do
      if localDecl dep then todo := dep :: todo
  for n in required do
    unless seen.contains n do throwError "{root} does not depend on {n}"
  for n in forbidden do
    if seen.contains n then throwError "{root} unexpectedly depends on {n}"
  logInfo m!"Trace passed for {root}. Required {required}. Excluded {forbidden}."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `Shared, `Run, `Geometry, `Row, `Greedy, `Columns,
    `Barrier, `Closure, `Realization, `Offline, `Process, `Trajectory,
    `Main, `GraphCheck, `Example, `HalfCredits, `DistanceWeights, `Asymmetric,
    `RangeWeight, `ExactSum, `FiniteRange, `RangeBridge, `PaperTests, `PaperTent,
    `PaperTriangle, `PaperTilt, `PaperParameter, `PaperGeometric, `Direct, `Bridge,
    `Uniform, `SignTests, `WeightCheck, `GraphAttacks, `FirstFit, `Recurrence,
    `WordLift, `WordRun, `NamedGraph, `Endpoints, `GraphTests, `LocalChecks, `RealRows, `FlatCharge, `ColorWitness]
  let expected ← IO.getEnv "FIRSTFIT_MODULES"
  if let some names := expected then
    unless names == String.intercalate " " (modules.toList.map toString) do
      throwError "Build and audit module lists disagree"
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut allNames := #[]
  let mut n := 0
  for mod in modules do
    let some idx := env.header.moduleNames.findIdx? (· == mod)
      | throwError "Missing project module {mod}"
    let data := env.header.moduleData[idx]!
    for c in data.constants do
      if c.isTheorem && (c.isPartial || c.isUnsafe) then
        throwError "Unverified theorem {c.name}"
    allNames := allNames ++ ((data.constants.filter (fun c => !c.isUnsafe)).map (·.name))
    n := n + (data.constants.filter (fun c => c.isTheorem)).size
  let (_, s) := ((allNames.forM CollectAxioms.collect).run env).run {}
  for a in s.axioms do
    unless allowed.contains a do
      throwError "Unapproved axiom {a}"
  logInfo m!"Checked {modules.size} project modules, {allNames.size} safe declarations ({n} theorem declarations including generated ones)."
  logInfo m!"Axioms used across the project: {s.axioms}"

  -- Check proof terms, including their private helpers. Importing or
  -- printing a parallel lemma without using it cannot pass these checks.
  let recurrence := [``FirstFit.centered_barrier, ``FirstFit.PerHeightCertificate.sharp_inequality,
      ``FirstFit.PerHeightCertificate.centered, ``FirstFit.AsymmetricCertificate.centered]
  let trajectory := [``FirstFit.Wall.trajectory_bound, ``FirstFit.Wall.trajectory_witness,
      ``FirstFit.Wall.load_le, ``FirstFit.State.final_potential,
      ``FirstFit.State.one_height_local, ``FirstFit.State.neighbor_gain,
      ``FirstFit.Wall.close_pair, ``FirstFit.Wall.tall,
      ``FirstFit.run_cert, ``FirstFit.run_supported_lt,
      ``FirstFit.run_quiet_eq, ``FirstFit.run_factor,
      ``FirstFit.runK_star]
  let other := [``FirstFit.Wall.prefix_bound, ``FirstFit.Wall.stage,
      ``FirstFit.Wall.selectRate, ``FirstFit.perHeightCertificate_barrier,
      ``FirstFit.FiniteRange.Tests.weighted_bound]
  let weights := [``FirstFit.FiniteRange.average, ``FirstFit.FiniteRange.Tests.dominate,
      ``FirstFit.FiniteRange.Tests.tent_estimate, ``FirstFit.FiniteRange.Tests.triangle_test,
      ``FirstFit.FiniteRange.triangle_coefficient, ``FirstFit.FiniteRange.triangle_sum,
      ``FirstFit.FiniteRange.paper_parameter_sum, ``FirstFit.FiniteRange.paperEta_eq,
      ``FirstFit.FiniteRange.paper_parameter, ``FirstFit.FiniteRange.paperEta_zero,
      ``FirstFit.FiniteRange.paperEta_deriv, ``FirstFit.FiniteRange.geometric_test,
      ``FirstFit.FiniteRange.shape_pair, ``FirstFit.FiniteRange.exact_weight_sum,
      ``FirstFit.FiniteRange.exact_weight_limit_runK, ``FirstFit.runK_lower]
  checkTrace env modules ``FirstFit.firstFit_bound trajectory (other ++ recurrence)
  checkTrace env modules ``FirstFit.GraphCheck.permutation_bound trajectory (other ++ recurrence)
  checkTrace env modules ``FirstFit.performance_bound trajectory (other ++ recurrence)
  checkTrace env modules ``FirstFit.perHeightCertificate_barrier
    (weights ++ [``FirstFit.finiteRangeCertificate_one_iff, ``FirstFit.FiniteRange.mu_pos]) recurrence
  checkTrace env modules ``FirstFit.finiteRangeCertificate_barrier
    (weights ++ [``FirstFit.FiniteRange.mu_pos]) recurrence
  checkTrace env modules ``FirstFit.asymmetricCertificate_barrier
    (weights ++ [``FirstFit.AsymmetricCertificate.tilted_coefficient, ``FirstFit.AsymmetricCertificate.tilt_sum,
      ``FirstFit.AsymmetricCertificate.weights_pos]) recurrence
  checkTrace env modules ``FirstFit.certificate_theorem
    (weights ++ [``FirstFit.Wall.trajectory_bound, ``FirstFit.PerHeightCertificate.admits]) recurrence
  checkTrace env modules ``FirstFit.Words.minimum
    (weights ++ [``FirstFit.Words.symmetric_iff, ``FirstFit.run_perHeightCertificate]) recurrence
  checkTrace env modules ``FirstFit.perHeightCertificate_recurrence
    [``FirstFit.centered_barrier] [``FirstFit.FiniteRange.Tests.weighted_bound]

  let fixed := [``FirstFit.Spot.word_bound, ``FirstFit.Spot.lift_cert, ``FirstFit.Spot.lift,
      ``FirstFit.Wall.trajectory_bound, ``FirstFit.Wall.trajectory_witness,
      ``FirstFit.State.one_height_local, ``FirstFit.Wall.tall, ``FirstFit.Wall.load_le,
      ``FirstFit.GraphCheck.omega_eq, ``FirstFit.closed_subintervals]
  let bypass := [``FirstFit.GraphCheck.grundy_bound, ``FirstFit.grundy_bound,
      ``FirstFit.GraphCheck.certificate_bound, ``FirstFit.Words.minimum,
      ``FirstFit.Wall.selectRate, ``FirstFit.PerHeightCertificate.admits]
  checkTrace env modules ``FirstFit.Spot.graph_of_fixed fixed (bypass ++ other ++ recurrence)
  checkTrace env modules ``FirstFit.Spot.graph_and_barrier (fixed ++ weights)
    (bypass ++ recurrence)
  checkTrace env modules ``FirstFit.Spot.named_firstFit
    (fixed ++ trajectory ++ [``FirstFit.Spot.wordRun_all, ``FirstFit.Spot.wordRun_fixed,
      ``FirstFit.GraphCheck.follows_grundy]) (bypass ++ other ++ recurrence)
  checkTrace env modules ``FirstFit.Spot.run_trajectory_eq
    [``FirstFit.runRate_relabel, ``FirstFit.Spot.lift_wordRun] (bypass ++ other ++ recurrence)
  checkTrace env modules ``TiltProbe.restricted_iff
    [``TiltProbe.seen, ``TiltProbe.seen_only, ``FirstFit.realize_row] recurrence
  checkTrace env modules ``TiltProbe.sym (weights ++ [``TiltProbe.seen]) recurrence
  checkTrace env modules ``TiltProbe.asym
    (weights ++ [``TiltProbe.seen, ``FirstFit.AsymmetricCertificate.tilt_sum]) recurrence
  checkTrace env modules ``TiltProbe.longer_range (weights ++ [``TiltProbe.seen]) recurrence

  checkTrace env modules ``FirstFit.GraphCheck.color_witness
    [``FirstFit.Wall.runProcess_witness, ``FirstFit.Wall.trajectory_witness,
     ``FirstFit.closed_subintervals, ``FirstFit.run_cert, ``FirstFit.runK_star]
    (bypass ++ other ++ recurrence)
  checkTrace env modules ``FirstFit.FlatCharge.no_flat_charge
    [``FirstFit.FlatCharge.flat_drops, ``FirstFit.FlatCharge.flat_tests] []
  checkTrace env modules ``FirstFit.FlatCharge.run_drops
    [``FirstFit.FigureOne.at_three, ``FirstFit.FigureOne.payments] []
  checkTrace env modules ``FirstFit.GraphCheck.approximation
    [``FirstFit.Representation.omega_le_color_count, ``FirstFit.Representation.firstFit_le_chiFF,
     ``FirstFit.GraphCheck.follows_grundy, ``FirstFit.ratio_strict] (other ++ recurrence)
