module

import Lean
import Lake.Check.Util

/-!
# Audit the proof terms

Check dependencies of the public results and their analytic and geometric intermediate steps.
-/

open Lean

namespace ProofCheck

-- Each call still builds its own transitive closure. Cache only direct
-- edges, after rejecting unknown declarations and extra axioms. The cache
-- belongs to one immutable environment and is discarded after this run.
private abbrev Edges := IO.Ref (Std.HashMap Name (List Name))

private def dependencies (edges : Edges) (env : Environment) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut graph ← edges.swap {}
  let mut todo := [root]
  let mut seen : Std.HashSet Name := {}
  while let n :: names := todo do
    todo := names
    if seen.contains n then continue
    seen := seen.insert n
    if let some children := graph[n]? then
      todo := children ++ todo
      continue
    let some info := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if let .axiomInfo _ := info then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw <| IO.userError s!"Unexpected axiom {n} in {root}"
    let (_, children) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) info
      fun dependency => modify (dependency :: ·)).run []
    graph := graph.insert n children
    todo := children ++ todo
  edges.set graph
  return seen

private def audit (edges : Edges) (env : Environment) (root : Name) (required : List Name)
    (excluded : List Name := []) : IO Unit := do
  let seen ← dependencies edges env root
  let missing := required.filter fun n => !seen.contains n
  unless missing.isEmpty do throw <| IO.userError s!"{root} does not use {missing}"
  for n in excluded do
    unless (env.find? n).isSome do throw <| IO.userError s!"Unrecognized exclusion {n}"
    if seen.contains n then throw <| IO.userError s!"{root} uses {n}"
  IO.println s!"{root} uses {seen.size} declarations. All checks passed."
  (← IO.getStdout).flush

def verify (env : Environment) : IO Unit := do
  let edges : Edges ← IO.mkRef {}
  audit edges env `ArchimedeanHeightPairing.Appendices.examples
    [`ArchimedeanHeightPairing.explicit_K3,
      `ArchimedeanHeightPairing.Weierstrass.realization,
      `ArchimedeanHeightPairing.Weierstrass.applications,
      `ArchimedeanHeightPairing.K3.irregularity,
      `ArchimedeanHeightPairing.Kodaira.resolutionCycle,
      `ArchimedeanHeightPairing.Kodaira.central_action,
      `ArchimedeanHeightPairing.Tate.Family.obstruction,
      `ArchimedeanHeightPairing.Tate.Family.global_obstruction,
      `ArchimedeanHeightPairing.SemiFlat.Motion.example]
  audit edges env `ArchimedeanHeightPairing.appendix_C
    [`ArchimedeanHeightPairing.explicit_K3]
  audit edges env `ArchimedeanHeightPairing.remark_C2
    [`ArchimedeanHeightPairing.explicit_K3]
  audit edges env `ArchimedeanHeightPairing.explicit_K3
    [`ArchimedeanHeightPairing.Weierstrass.atlas,
      `ArchimedeanHeightPairing.Weierstrass.isK3,
      `ArchimedeanHeightPairing.Weierstrass.sections,
      `ArchimedeanHeightPairing.Weierstrass.nonconstant,
      `ArchimedeanHeightPairing.Shift.automorphism,
      `ArchimedeanHeightPairing.Cubic.Marked.exists_marked,
      `ArchimedeanHeightPairing.Cubic.Lifting.motion,
      `ArchimedeanHeightPairing.Kodaira.typeI,
      `ArchimedeanHeightPairing.Kodaira.critical_nodes,
      `ArchimedeanHeightPairing.Kodaira.Cycle.node_count]
  audit edges env `ArchimedeanHeightPairing.Weierstrass.isK3
    [`ArchimedeanHeightPairing.K3.irregularity,
      `ArchimedeanHeightPairing.K3.cousin,
      `ArchimedeanHeightPairing.Weierstrass.no_differential]
  audit edges env `ArchimedeanHeightPairing.Tate.Family.obstruction
    [`ArchimedeanHeightPairing.Tate.Family.component,
      `ArchimedeanHeightPairing.Tate.Compatible.formula,
      `ArchimedeanHeightPairing.Tate.HasOrder.modulus]
  audit edges env `ArchimedeanHeightPairing.Tate.Family.comparison
    [`ArchimedeanHeightPairing.normalized_potential,
      `ArchimedeanHeightPairing.Tate.Compatible.solution,
      `ArchimedeanHeightPairing.Tate.Compatible.integral]
  audit edges env `ArchimedeanHeightPairing.Tate.Family.global_obstruction
    [`ArchimedeanHeightPairing.Tate.Family.obstruction,
      `ArchimedeanHeightPairing.Tate.cutoff,
      `ArchimedeanHeightPairing.Tate.global_trivial]
  audit edges env `ArchimedeanHeightPairing.Tate.Cusp.family
    [`ArchimedeanHeightPairing.Tate.Cusp.annular]
  audit edges env `ArchimedeanHeightPairing.SemiFlat.Motion.example
    [`ArchimedeanHeightPairing.SemiFlat.Motion.infinite,
      `ArchimedeanHeightPairing.SemiFlat.even_power,
      `ArchimedeanHeightPairing.SemiFlat.Motion.dynamical,
      `ArchimedeanHeightPairing.SemiFlat.split,
      `ArchimedeanHeightPairing.SemiFlat.Motion.of_split] [`ArchimedeanHeightPairing.Hodge.Coordinates.dynamics]
  audit edges env `ArchimedeanHeightPairing.SemiFlat.Motion.of_split
    [`ArchimedeanHeightPairing.SemiFlat.differences,
      `ArchimedeanHeightPairing.Fibration.pairing,
      `ArchimedeanHeightPairing.SemiFlat.pair,
      `ArchimedeanHeightPairing.SemiFlat.Motion.harmonic,
      `ArchimedeanHeightPairing.SemiFlat.Match.current,
      `ArchimedeanHeightPairing.SemiFlat.second_average,
      `ArchimedeanHeightPairing.SemiFlat.Primitive.limit]
  audit edges env `ArchimedeanHeightPairing.SemiFlat.split
    [`ArchimedeanHeightPairing.Elliptic.Defect.global,
      `ArchimedeanHeightPairing.SemiFlat.trace,
      `ArchimedeanHeightPairing.SemiFlat.curvature,
      `ArchimedeanHeightPairing.SemiFlat.rigidity]
  audit edges env `ArchimedeanHeightPairing.height_exists
    []
  audit edges env `ArchimedeanHeightPairing.Height.unique
    []
  audit edges env `ArchimedeanHeightPairing.Height.symmetric
    []
  audit edges env `ArchimedeanHeightPairing.Height.positive
    []
  audit edges env `ArchimedeanHeightPairing.Height.cauchy
    []
  audit edges env `ArchimedeanHeightPairing.normalized_potential
    [`ArchimedeanHeightPairing.FibreTrivial.preferred]
  audit edges env `ArchimedeanHeightPairing.Height.extension
    [`ArchimedeanHeightPairing.Resolution.Family.Growth.finite_part,
      `ArchimedeanHeightPairing.Branches.logarithmic,
      `ArchimedeanHeightPairing.Resolution.Neutral.testing] [`ArchimedeanHeightPairing.PowerChange.descend,
      `ArchimedeanHeightPairing.Hodge.Coordinates.dynamics,
      `ArchimedeanHeightPairing.NonHolder.estimates]
  audit edges env `ArchimedeanHeightPairing.Height.removable_iff
    [`ArchimedeanHeightPairing.Height.extension]
  audit edges env `ArchimedeanHeightPairing.finite_components
    []
  audit edges env `ArchimedeanHeightPairing.intrinsic_degrees
    [`ArchimedeanHeightPairing.Branches.degree_iff]
  audit edges env `ArchimedeanHeightPairing.intrinsic_matrix
    [`ArchimedeanHeightPairing.Branches.intrinsic_iff,
      `ArchimedeanHeightPairing.VerticalOrder.reciprocity,
      `ArchimedeanHeightPairing.Branches.vertical_order] [`ArchimedeanHeightPairing.Height.matrix_formula]
  audit edges env `ArchimedeanHeightPairing.penrose_unique
    []
  audit edges env `ArchimedeanHeightPairing.intersection_properties
    [`ArchimedeanHeightPairing.Branches.original_kernel]
  audit edges env `ArchimedeanHeightPairing.Height.matrix_formula
    [`ArchimedeanHeightPairing.Height.intrinsic_formula,
      `ArchimedeanHeightPairing.Height.finite_part_value,
      `ArchimedeanHeightPairing.Branches.projection_solution,
      `ArchimedeanHeightPairing.Branches.coefficient_eq,
      `ArchimedeanHeightPairing.Branches.intrinsic_iff,
      `ArchimedeanHeightPairing.Branches.degree_iff]
  audit edges env `ArchimedeanHeightPairing.central_volume
    [`ArchimedeanHeightPairing.Central.volume_limit,
      `ArchimedeanHeightPairing.Central.Volume.unique]
  audit edges env `ArchimedeanHeightPairing.fiber_integral_of_Lp_bound
    [`ArchimedeanHeightPairing.fiber_integral_of_small_contribution,
      `ArchimedeanHeightPairing.Central.Volume.small_contribution,
      `ArchimedeanHeightPairing.Central.Volume.no_concentration,
      `ArchimedeanHeightPairing.Central.Volume.tube,
      `ArchimedeanHeightPairing.Central.tube_volume,
      `ArchimedeanHeightPairing.Central.critical_finite,
      `ArchimedeanHeightPairing.Central.missing_finite,
      `ArchimedeanHeightPairing.Central.area_bound]
  audit edges env `ArchimedeanHeightPairing.fiber_integral_of_small_contribution
    [`ArchimedeanHeightPairing.Central.SmallContribution.test,
      `ArchimedeanHeightPairing.Central.SmallContribution.tails,
      `ArchimedeanHeightPairing.Central.Joint.bounded_away,
      `ArchimedeanHeightPairing.Central.Volume.of_tails,
      `ArchimedeanHeightPairing.Central.Volume.tail,
      `ArchimedeanHeightPairing.Central.trace_test,
      `ArchimedeanHeightPairing.Central.trace_continuous]
  audit edges env `ArchimedeanHeightPairing.fiber_integral_away_from_critical
    [`ArchimedeanHeightPairing.Central.SmallContribution.of_vanish,
      `ArchimedeanHeightPairing.fiber_integral_of_small_contribution]
  audit edges env `ArchimedeanHeightPairing.Central.Volume.tube
    [`ArchimedeanHeightPairing.Central.Volume.open_bound,
      `ArchimedeanHeightPairing.Central.region_volume,
      `ArchimedeanHeightPairing.Central.zone_in_window,
      `ArchimedeanHeightPairing.FibreAnalysis.Sobolev.Ambient.volume_growth]
  audit edges env `ArchimedeanHeightPairing.Central.Volume.of_lp
    [`ArchimedeanHeightPairing.Central.Volume.of_moment,
      `ArchimedeanHeightPairing.Central.tails_of_moment,
      `ArchimedeanHeightPairing.Central.Volume.of_tails,
      `ArchimedeanHeightPairing.Central.Volume.tail,
      `ArchimedeanHeightPairing.Central.moment_bound,
      `ArchimedeanHeightPairing.Central.essential_bound]
  audit edges env `ArchimedeanHeightPairing.Central.joint_iff_chart
    [`ArchimedeanHeightPairing.Central.Joint.chart,
      `ArchimedeanHeightPairing.Central.moving_local,
      `ArchimedeanHeightPairing.Central.moving_chart,
      `ArchimedeanHeightPairing.Central.Joint.continuous]
  audit edges env `ArchimedeanHeightPairing.Central.Hypotheses.of_limits
    [`ArchimedeanHeightPairing.Central.trace_iff,
      `ArchimedeanHeightPairing.Central.moving_path,
      `ArchimedeanHeightPairing.Central.Joint.continuous]
  audit edges env `ArchimedeanHeightPairing.Central.hypotheses_iff
    [`ArchimedeanHeightPairing.Central.good_iff,
      `ArchimedeanHeightPairing.Central.energy_identity,
      `ArchimedeanHeightPairing.Central.SquaredDifferential.eq,
      `ArchimedeanHeightPairing.Central.trace_iff,
      `ArchimedeanHeightPairing.Central.Good.squared,
      `ArchimedeanHeightPairing.Potential.energy_integral]
  audit edges env `ArchimedeanHeightPairing.Central.Volume.gradient_power
    [`ArchimedeanHeightPairing.Central.Volume.power,
      `ArchimedeanHeightPairing.Central.Volume.lower_integral,
      `ArchimedeanHeightPairing.Central.Volume.fatou,
      `ArchimedeanHeightPairing.Central.differential]
  audit edges env `ArchimedeanHeightPairing.Central.neighborhood_basis
    [`ArchimedeanHeightPairing.Central.critical_finite]
  audit edges env `ArchimedeanHeightPairing.central_convergence_compactness
    [`ArchimedeanHeightPairing.Central.volume_limit,
      `ArchimedeanHeightPairing.Central.compactness,
      `ArchimedeanHeightPairing.Central.of_joint,
      `ArchimedeanHeightPairing.Central.component_constant,
      `ArchimedeanHeightPairing.Central.locally_constant,
      `ArchimedeanHeightPairing.Central.energy,
      `ArchimedeanHeightPairing.Central.tests] [`ArchimedeanHeightPairing.Height.spectral_limit,
      `ArchimedeanHeightPairing.Branches.coefficient_estimate]
  audit edges env `ArchimedeanHeightPairing.Central.compactness
    [`ArchimedeanHeightPairing.Central.subsequence,
      `ArchimedeanHeightPairing.Central.extract,
      `ArchimedeanHeightPairing.Central.diagonal,
      `ArchimedeanHeightPairing.Interior.simultaneous,
      `ArchimedeanHeightPairing.Central.DenseSamples.joint,
      `ArchimedeanHeightPairing.Central.Joint.local_limit,
      `ArchimedeanHeightPairing.Interior.Data.extract,
      `ArchimedeanHeightPairing.Interior.Data.interior,
      `ArchimedeanHeightPairing.Interior.Cube.estimate,
      `ArchimedeanHeightPairing.Interior.morrey,
      `ArchimedeanHeightPairing.Interior.triple,
      `ArchimedeanHeightPairing.Interior.interpolate,
      `ArchimedeanHeightPairing.Interior.equation,
      `ArchimedeanHeightPairing.Interior.weak,
      `ArchimedeanHeightPairing.Interior.lp_converge]
  audit edges env `ArchimedeanHeightPairing.Central.component_constant
    [`ArchimedeanHeightPairing.Central.constant,
      `ArchimedeanHeightPairing.Central.punctured_difference,
      `ArchimedeanHeightPairing.Central.harmonic_difference,
      `ArchimedeanHeightPairing.Central.weyl,
      `ArchimedeanHeightPairing.Central.harmonic_extension,
      `ArchimedeanHeightPairing.Central.extend_gradient,
      `ArchimedeanHeightPairing.Central.branch_constant]
  audit edges env `ArchimedeanHeightPairing.Central.energy
    [`ArchimedeanHeightPairing.Central.differential,
      `ArchimedeanHeightPairing.Central.Volume.fatou,
      `ArchimedeanHeightPairing.Central.smooth_lower,
      `ArchimedeanHeightPairing.Central.exhaustion,
      `ArchimedeanHeightPairing.Central.Volume.square]
  audit edges env `ArchimedeanHeightPairing.Central.tests
    [`ArchimedeanHeightPairing.fiber_integral_of_Lp_bound,
      `ArchimedeanHeightPairing.Central.trace_continuous,
      `ArchimedeanHeightPairing.Central.Volume.converge,
      `ArchimedeanHeightPairing.Central.Volume.fatou]
  audit edges env `ArchimedeanHeightPairing.fiber_integral_continuity_central_convergence
    [`ArchimedeanHeightPairing.central_convergence_compactness,
      `ArchimedeanHeightPairing.Central.continuity,
      `ArchimedeanHeightPairing.Central.Volume.unique,
      `ArchimedeanHeightPairing.Central.integral_eq,
      `ArchimedeanHeightPairing.Central.cancel] [`ArchimedeanHeightPairing.Height.reduced_limit,
      `ArchimedeanHeightPairing.Height.central_value,
      `ArchimedeanHeightPairing.Resolution.Neutral.tests]
  audit edges env `ArchimedeanHeightPairing.Central.harmonic_limit
    [`ArchimedeanHeightPairing.fiber_integral_continuity_central_convergence,
      `ArchimedeanHeightPairing.Central.Limit.zero,
      `ArchimedeanHeightPairing.Central.component_constant,
      `ArchimedeanHeightPairing.Central.integral_eq]
  audit edges env `ArchimedeanHeightPairing.Branches.extended_germs
    [`ArchimedeanHeightPairing.Branches.extended_near,
      `ArchimedeanHeightPairing.Branches.extended_above,
      `ArchimedeanHeightPairing.Branches.Bridge.constant_of_factor_eq_zero,
      `ArchimedeanHeightPairing.Branches.component_unique,
      `ArchimedeanHeightPairing.Branches.component_near]
  audit edges env `ArchimedeanHeightPairing.Branches.Selection.hypotheses
    [`ArchimedeanHeightPairing.Branches.Selection.continuous,
      `ArchimedeanHeightPairing.Branches.Selection.bounds,
      `ArchimedeanHeightPairing.Branches.extended_germs,
      `ArchimedeanHeightPairing.Correlation.residual_trace,
      `ArchimedeanHeightPairing.Correlation.residual_laplacian,
      `ArchimedeanHeightPairing.Correlation.residual_bounds,
      `ArchimedeanHeightPairing.Branches.Labels.approximate_eigenfunctions]
  audit edges env `ArchimedeanHeightPairing.Branches.scaled_residual_central
    [`ArchimedeanHeightPairing.Branches.Selection.uniform,
      `ArchimedeanHeightPairing.Branches.Selection.integral_limit,
      `ArchimedeanHeightPairing.Branches.Selection.hypotheses,
      `ArchimedeanHeightPairing.Central.harmonic_limit] [`ArchimedeanHeightPairing.Branches.scaled_residual,
      `ArchimedeanHeightPairing.Branches.coefficient_estimate,
      `ArchimedeanHeightPairing.Resolution.Neutral.tests]
  audit edges env `ArchimedeanHeightPairing.Branches.scaled_moment_central
    [`ArchimedeanHeightPairing.Branches.scaled_residual_central,
      `ArchimedeanHeightPairing.Branches.Labels.scaled_moment_of_residual,
      `ArchimedeanHeightPairing.Branches.Labels.model_rate,
      `ArchimedeanHeightPairing.Branches.Labels.moment] [`ArchimedeanHeightPairing.Branches.scaled_moment]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.small_modes
    [`ArchimedeanHeightPairing.Branches.scaled_moment_central,
      `ArchimedeanHeightPairing.Estimates.scales] [`ArchimedeanHeightPairing.Branches.scaled_moment]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.low_by_parts
    [`ArchimedeanHeightPairing.Resolution.Family.Modes.pairing_by_parts,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.small_preferred,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.small_modes] [`ArchimedeanHeightPairing.Resolution.Family.Modes.correlation_limit]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.high_hypotheses
    [`ArchimedeanHeightPairing.Central.good_of_bounds,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.high_equation,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.trace_continuous,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.source_small,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.high_bound,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.small_modes,
      `ArchimedeanHeightPairing.Central.trace_continuous]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.high_central_integral
    [`ArchimedeanHeightPairing.fiber_integral_continuity_central_convergence,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.high_hypotheses,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.integral_restrict] [`ArchimedeanHeightPairing.Estimates.high_pairing,
      `ArchimedeanHeightPairing.Resolution.Neutral.tests]
  audit edges env `ArchimedeanHeightPairing.Height.reduced_limit
    [`ArchimedeanHeightPairing.Resolution.Family.Modes.spectral_tail,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.high_central_integral,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.low_by_parts,
      `ArchimedeanHeightPairing.Branches.scaled_residual_central,
      `ArchimedeanHeightPairing.central_convergence_compactness,
      `ArchimedeanHeightPairing.fiber_integral_continuity_central_convergence] [`ArchimedeanHeightPairing.Height.extension,
      `ArchimedeanHeightPairing.Height.matrix_formula,
      `ArchimedeanHeightPairing.Height.central_value,
      `ArchimedeanHeightPairing.Estimates.high_pairing,
      `ArchimedeanHeightPairing.Resolution.Neutral.tests,
      `ArchimedeanHeightPairing.Branches.coefficient_estimate,
      `ArchimedeanHeightPairing.Resolution.Family.Growth.finite_part]
  audit edges env `ArchimedeanHeightPairing.Height.continuous_extension
    [`ArchimedeanHeightPairing.Height.spectral_limit,
      `ArchimedeanHeightPairing.Height.reduced_limit,
      `ArchimedeanHeightPairing.Height.extends_of_finite]
  audit edges env `ArchimedeanHeightPairing.smooth_potential
    [`ArchimedeanHeightPairing.Regular.family_exists,
      `ArchimedeanHeightPairing.Regular.Family.smooth,
      `ArchimedeanHeightPairing.Regular.Cover.Good.smooth_samples,
      `ArchimedeanHeightPairing.Regular.Sections.parametric,
      `ArchimedeanHeightPairing.Regular.Sections.smooth_solution,
      `ArchimedeanHeightPairing.Regular.Sections.compact,
      `ArchimedeanHeightPairing.Regular.Sections.invertible]
  audit edges env `ArchimedeanHeightPairing.Height.smooth
    [`ArchimedeanHeightPairing.Regular.Family.height,
      `ArchimedeanHeightPairing.Regular.Cover.Good.smooth_samples,
      `ArchimedeanHeightPairing.Regular.Sections.under_integral]
  audit edges env `ArchimedeanHeightPairing.Elliptic.calabi_sequence
    [`ArchimedeanHeightPairing.Elliptic.ricci_in_class,
      `ArchimedeanHeightPairing.Elliptic.Symplectic.solve,
      `ArchimedeanHeightPairing.Elliptic.Symplectic.prescribed,
      `CalabiYau.complexMongeAmpere_assembled,
      `ArchimedeanHeightPairing.Elliptic.ricci_sequence]
  audit edges env `ArchimedeanHeightPairing.Interior.Cube.estimate
    [`ArchimedeanHeightPairing.Interior.Cube.endpoint,
      `Homogenization.CubeCalderonZygmund.exists_scalarPoisson_hessianHilbertMat_normalizedCubeMeasure_le_two,
      `Homogenization.CubeCalderonZygmund.exists_scalarPoisson_hessianHilbertMat_normalizedCubeMeasure_le_of_two_lt]
  audit edges env `ArchimedeanHeightPairing.Central.weyl
    [`ArchimedeanHeightPairing.Central.weak_identity,
      `TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn]
  audit edges env `ArchimedeanHeightPairing.Height.spectral_limit
    [`ArchimedeanHeightPairing.Height.central_value,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.rates,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.correlation_limit] [`ArchimedeanHeightPairing.Height.extension,
      `ArchimedeanHeightPairing.Height.matrix_formula,
      `ArchimedeanHeightPairing.Resolution.Family.Growth.finite_part]
  audit edges env `ArchimedeanHeightPairing.Height.self_coefficient
    [`ArchimedeanHeightPairing.Branches.slope_zero_iff,
      `ArchimedeanHeightPairing.Branches.slope_nonpositive]
  audit edges env `ArchimedeanHeightPairing.Fibre.extend
    [`ArchimedeanHeightPairing.Holder.Value.extend]
  audit edges env `ArchimedeanHeightPairing.Fibre.smooth
    [`ArchimedeanHeightPairing.Fibre.extend]
  audit edges env `ArchimedeanHeightPairing.horizontal_log
    [`ArchimedeanHeightPairing.Holder.Value.extend]
  audit edges env `ArchimedeanHeightPairing.AppendixA.vertical_log
    [`ArchimedeanHeightPairing.AppendixA.Section.strict, `ArchimedeanHeightPairing.AppendixA.Section.model, `ArchimedeanHeightPairing.Branches.component_log]
  audit edges env `ArchimedeanHeightPairing.AppendixA.reduced_log
    [`ArchimedeanHeightPairing.AppendixA.vertical_log]
  audit edges env `ArchimedeanHeightPairing.Cartier.pairings
    [`ArchimedeanHeightPairing.Cartier.exists_pairings]
  audit edges env `ArchimedeanHeightPairing.Cartier.height_formula
    [`ArchimedeanHeightPairing.Cartier.extension,
      `ArchimedeanHeightPairing.Cartier.cycle_iff,
      `ArchimedeanHeightPairing.Cartier.identity]
  audit edges env `ArchimedeanHeightPairing.Hodge.Coordinates.dynamics
    [`ArchimedeanHeightPairing.Hodge.Action.finite_image,
      `ArchimedeanHeightPairing.Hodge.Coordinates.current,
      `ArchimedeanHeightPairing.Hodge.Marking.boundary,
      `ArchimedeanHeightPairing.Current.convergence,
      `ArchimedeanHeightPairing.Over.Equation.removable] [`ArchimedeanHeightPairing.Elliptic.twists,
      `ArchimedeanHeightPairing.Elliptic.nonstationary,
      `ArchimedeanHeightPairing.NonHolder.estimates]
  audit edges env `ArchimedeanHeightPairing.Elliptic.local_obstruction
    [`ArchimedeanHeightPairing.Elliptic.obstruction,
      `ArchimedeanHeightPairing.Elliptic.exists_nonflat,
      `ArchimedeanHeightPairing.Elliptic.Patch.Translation.local_flat,
      `ArchimedeanHeightPairing.Elliptic.nonstationary] [`ArchimedeanHeightPairing.Hodge.Coordinates.dynamics,
      `ArchimedeanHeightPairing.Elliptic.ricci_sequence]
  audit edges env `ArchimedeanHeightPairing.Elliptic.twists
    [`ArchimedeanHeightPairing.Elliptic.mass_pos,
      `ArchimedeanHeightPairing.Elliptic.ricci,
      `ArchimedeanHeightPairing.Elliptic.obstruction,
      `ArchimedeanHeightPairing.Hodge.Coordinates.finite_index]
  audit edges env `ArchimedeanHeightPairing.Elliptic.ricci_sequence
    [`ArchimedeanHeightPairing.Elliptic.twists]
  audit edges env `ArchimedeanHeightPairing.Height.finite_part_value
    [`ArchimedeanHeightPairing.Height.two_sided,
      `ArchimedeanHeightPairing.Resolution.Family.corrected_limit,
      `ArchimedeanHeightPairing.Branches.mixed_limit,
      `ArchimedeanHeightPairing.Branches.last_limit] [`ArchimedeanHeightPairing.Height.extension,
      `ArchimedeanHeightPairing.Resolution.Family.Growth.finite_part]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.corrected_limit
    [`ArchimedeanHeightPairing.Resolution.Family.against_split,
      `ArchimedeanHeightPairing.Resolution.Family.against_scaled,
      `ArchimedeanHeightPairing.Resolution.Family.against_error,
      `ArchimedeanHeightPairing.Resolution.Family.adjusted_potential] [`ArchimedeanHeightPairing.Resolution.Family.Growth.neutral_limit]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.against_scaled
    [`ArchimedeanHeightPairing.Branches.coefficient_symm,
      `ArchimedeanHeightPairing.Resolution.Family.Growth.scaled]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Growth.finite_part
    [`ArchimedeanHeightPairing.Resolution.Family.Growth.neutral_limit,
      `ArchimedeanHeightPairing.Branches.logarithmic]
  audit edges env `ArchimedeanHeightPairing.Resolution.Neutral.testing
    []
  audit edges env `ArchimedeanHeightPairing.Branches.logarithmic
    []
  audit edges env `ArchimedeanHeightPairing.Branches.Labels.approximate_eigenfunctions
    [`ArchimedeanHeightPairing.Correlation.approximate]
  audit edges env `ArchimedeanHeightPairing.Branches.scaled_residual
    [`ArchimedeanHeightPairing.Branches.coefficient_estimate]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.rates
    [`ArchimedeanHeightPairing.Estimates.low_pairing,
      `ArchimedeanHeightPairing.Estimates.high_pairing,
      `ArchimedeanHeightPairing.Resolution.Neutral.tests]
  audit edges env `ArchimedeanHeightPairing.Branches.degree_iff
    [`ArchimedeanHeightPairing.Branches.degree_limit]
  audit edges env `ArchimedeanHeightPairing.VerticalOrder.reciprocity
    [`ArchimedeanHeightPairing.CurvatureBound.compare]
  audit edges env `ArchimedeanHeightPairing.Branches.vertical_order
    []
  audit edges env `ArchimedeanHeightPairing.Branches.chern_iff
    [`ArchimedeanHeightPairing.Branches.intrinsic_iff]
  audit edges env `ArchimedeanHeightPairing.PowerChange.formula
    [`ArchimedeanHeightPairing.PowerChange.descend,
      `ArchimedeanHeightPairing.FinitePart.descend]
  audit edges env `ArchimedeanHeightPairing.Cartier.identity
    []
  audit edges env `ArchimedeanHeightPairing.Cartier.extension
    [`ArchimedeanHeightPairing.Cartier.comparison]
  audit edges env `ArchimedeanHeightPairing.Over.Equation.removable
    [`ArchimedeanHeightPairing.NonHolder.AppendixC.tate_birkhoff_bound,
      `ArchimedeanHeightPairing.Height.removable_iff]
  audit edges env `ArchimedeanHeightPairing.Fibration.pairing
    [`ArchimedeanHeightPairing.Over.Equation.extend]
  audit edges env `ArchimedeanHeightPairing.Current.convergence
    [`ArchimedeanHeightPairing.Current.Test.error,
      `ArchimedeanHeightPairing.Current.Test.second,
      `ArchimedeanHeightPairing.Fibration.pairing]
  audit edges env `ArchimedeanHeightPairing.Hodge.Action.finite_image
    []
  audit edges env `ArchimedeanHeightPairing.Hodge.Coordinates.current
    [`ArchimedeanHeightPairing.Fibration.Split.independent]
  audit edges env `ArchimedeanHeightPairing.Hodge.Marking.boundary
    [`ArchimedeanHeightPairing.Hodge.Marking.class_limit]
  audit edges env `ArchimedeanHeightPairing.Elliptic.nonstationary
    [`ArchimedeanHeightPairing.Elliptic.Atlas.square,
      `ArchimedeanHeightPairing.Square.vanish]
  audit edges env `ArchimedeanHeightPairing.Elliptic.exists_nonflat
    []
  audit edges env `ArchimedeanHeightPairing.Elliptic.Patch.Translation.local_flat
    []
  audit edges env `ArchimedeanHeightPairing.Elliptic.mass_pos
    [`ArchimedeanHeightPairing.Elliptic.Patch.Translation.energy,
      `ArchimedeanHeightPairing.Elliptic.nonstationary]
  audit edges env `ArchimedeanHeightPairing.Elliptic.obstruction
    [`ArchimedeanHeightPairing.Elliptic.exists_nonflat,
      `ArchimedeanHeightPairing.Elliptic.nonstationary]
  audit edges env `ArchimedeanHeightPairing.NonHolder.estimates
    [`ArchimedeanHeightPairing.NonHolder.logModulusConcaveAndCoordStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.local_estimates,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.algebraic_estimates,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.analytic_estimates,
      `ArchimedeanHeightPairing.NonHolder.nodal_example]
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.local_estimates
    [`ArchimedeanHeightPairing.NonHolder.AppendixB.nodalPeriodNormalizationStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.picardLefschetzTateParamStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.tubularInverseAndBaseCoordStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.lemK3InUniformization_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.propB2PotentialAndIntegrabilityStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixB.propNonHolderExample_proof]
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.algebraic_estimates
    [`ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants.appCWeierstrassK3Step_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2.appCA1BlowupI2Step_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier.appCSectionAndMultiplierStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2.remarkC2IrreducibleI1_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.FiniteIndexSubgroup.finiteIndexSubgroupStep_proof]
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.analytic_estimates
    [`ArchimedeanHeightPairing.NonHolder.AppendixC.semiFlatCurrentConvergenceStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.tateAndHarmonicExtensionStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.sncFiberIntegralHolderStep_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.propNonHolderDynamical_proof,
      `ArchimedeanHeightPairing.NonHolder.AppendixC.remarkC2DynamicalNonHolder_proof]
  audit edges env `ArchimedeanHeightPairing.NonHolder.nodal_example
    [`ArchimedeanHeightPairing.NonHolder.AppendixB.propNonHolderExample_proof]
  audit edges env `ArchimedeanHeightPairing.NonHolder.logModulusConcaveAndCoordStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.nodalPeriodNormalizationStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.picardLefschetzTateParamStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.tubularInverseAndBaseCoordStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.lemK3InUniformization_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.propB2PotentialAndIntegrabilityStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixB.propNonHolderExample_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.WeierstrassInvariants.appCWeierstrassK3Step_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.BlowupI2.appCA1BlowupI2Step_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.SectionAndMultiplier.appCSectionAndMultiplierStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.RemarkC2.remarkC2IrreducibleI1_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.FiniteIndexSubgroup.finiteIndexSubgroupStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.semiFlatCurrentConvergenceStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.tateAndHarmonicExtensionStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.sncFiberIntegralHolderStep_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.propNonHolderDynamical_proof
    []
  audit edges env `ArchimedeanHeightPairing.NonHolder.AppendixC.remarkC2DynamicalNonHolder_proof
    []
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.correlation_limit
    [`ArchimedeanHeightPairing.Branches.scaled_moment,
      `ArchimedeanHeightPairing.Estimates.low_product]
  audit edges env `ArchimedeanHeightPairing.Branches.scaled_moment
    [`ArchimedeanHeightPairing.Branches.Labels.approximate_eigenfunctions,
      `ArchimedeanHeightPairing.Branches.scaled_residual]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.general
    [`ArchimedeanHeightPairing.Estimates.low_le]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.little_o
    [`ArchimedeanHeightPairing.Resolution.Family.Modes.improved]
  audit edges env `ArchimedeanHeightPairing.Resolution.Family.Modes.uniform
    [`ArchimedeanHeightPairing.Resolution.Family.Modes.high_bound,
      `ArchimedeanHeightPairing.Resolution.Family.Modes.improved]

end ProofCheck

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {} (level := .private)
  ProofCheck.verify env
