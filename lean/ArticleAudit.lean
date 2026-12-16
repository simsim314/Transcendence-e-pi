module

import MixedPowers
import Lean.Util.CollectAxioms

-- The actual statements of the main result and its special cases.
#check MixedPowers.transcendental_e_pi
#check MixedPowers.transcendental_pi_mul_exp
#check MixedPowers.transcendental_e_div_pi
#check MixedPowers.transcendental_pi_div_e
#check MixedPowers.transcendental_e_mul_pi
#check MixedPowers.transcendental_pi
#check MixedPowers.FirstCase.transcendental_e
#check MixedPowers.FirstCase.transcendental_e_pow

#print axioms MixedPowers.transcendental_e_pi
#print axioms MixedPowers.transcendental_pi_mul_exp
#print axioms MixedPowers.transcendental_e_div_pi
#print axioms MixedPowers.transcendental_pi_div_e
#print axioms MixedPowers.transcendental_e_mul_pi
#print axioms MixedPowers.transcendental_pi
#print axioms MixedPowers.FirstCase.transcendental_e
#print axioms MixedPowers.FirstCase.transcendental_e_pow
#print axioms MixedPowers.Arithmetic.integral_coordinates
#print axioms MixedPowers.Derivatives.pairing
#print axioms MixedPowers.Derivatives.detects
#print axioms MixedPowers.Zeros.two_centers
#print axioms MixedPowers.FirstBounds.entry_bound
#print axioms MixedPowers.FirstBounds.sum_bound
#print axioms MixedPowers.FirstCase.choose_aux
#print axioms MixedPowers.from_two_cases
#print axioms MixedPowers.Box.collision
#print axioms MixedPowers.Interpolation.prescribe
#print axioms MixedPowers.Interpolation.separates
#print axioms MixedPowers.Columns.homogeneous
#print axioms MixedPowers.Columns.matching
#print axioms MixedPowers.Columns.inversion
#print axioms MixedPowers.Grouping.sum_of_ranks
#print axioms MixedPowers.ShortArc.covers
#print axioms MixedPowers.ShortArc.coefficients_vanish
#print axioms MixedPowers.ShortArc.invert_arc
#print axioms MixedPowers.ShortArc.no_early_coefficient
#print axioms MixedPowers.Eis.inv₂
#print axioms MixedPowers.Eis.inv₄
#print axioms MixedPowers.Eis.inv₆
#print axioms MixedPowers.Fit.g_series
#print axioms MixedPowers.Growth.from_algebraicity
#print axioms MixedPowers.Rows.rank_sum
#print axioms MixedPowers.Specialization.injective
#print axioms MixedPowers.Enlargement.size
#print axioms MixedPowers.Wron.nonvanishing
#print axioms MixedPowers.Cusp.originals
#print axioms MixedPowers.Cusp.descend
#print axioms MixedPowers.Det.adapted
#print axioms MixedPowers.Chain.determinant
#print axioms MixedPowers.Action.modulus
#print axioms MixedPowers.Circle.order
#print axioms MixedPowers.Upper.analytic_bound
#print axioms MixedPowers.Upper.order_bound

-- Reject any axiom beyond Lean's three usual logical principles.
open Lean

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``MixedPowers.transcendental_e_pi,
    ``MixedPowers.transcendental_pi_mul_exp,
    ``MixedPowers.transcendental_e_div_pi,
    ``MixedPowers.transcendental_pi_div_e,
    ``MixedPowers.transcendental_e_mul_pi,
    ``MixedPowers.transcendental_pi,
    ``MixedPowers.FirstCase.transcendental_e,
    ``MixedPowers.FirstCase.transcendental_e_pow,
    ``MixedPowers.Arithmetic.integral_coordinates,
    ``MixedPowers.Derivatives.pairing,
    ``MixedPowers.Derivatives.detects,
    ``MixedPowers.Zeros.two_centers,
    ``MixedPowers.FirstBounds.entry_bound,
    ``MixedPowers.FirstBounds.sum_bound,
    ``MixedPowers.FirstCase.choose_aux,
    ``MixedPowers.from_two_cases,
    ``MixedPowers.Box.collision,
    ``MixedPowers.Interpolation.prescribe,
    ``MixedPowers.Interpolation.separates,
    ``MixedPowers.Columns.homogeneous,
    ``MixedPowers.Columns.matching,
    ``MixedPowers.Columns.inversion,
    ``MixedPowers.Grouping.sum_of_ranks,
    ``MixedPowers.ShortArc.covers,
    ``MixedPowers.ShortArc.coefficients_vanish,
    ``MixedPowers.ShortArc.invert_arc,
    ``MixedPowers.ShortArc.no_early_coefficient,
    ``MixedPowers.Eis.inv₂,
    ``MixedPowers.Eis.inv₄,
    ``MixedPowers.Eis.inv₆,
    ``MixedPowers.Fit.g_series,
    ``MixedPowers.Growth.from_algebraicity,
    ``MixedPowers.Rows.rank_sum,
    ``MixedPowers.Specialization.injective,
    ``MixedPowers.Enlargement.size,
    ``MixedPowers.Wron.nonvanishing,
    ``MixedPowers.Cusp.originals,
    ``MixedPowers.Cusp.descend,
    ``MixedPowers.Det.adapted,
    ``MixedPowers.Chain.determinant,
    ``MixedPowers.Action.modulus,
    ``MixedPowers.Circle.order,
    ``MixedPowers.Upper.analytic_bound,
    ``MixedPowers.Upper.order_bound]
  for decl in targets do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo m!"All {targets.length} audited declarations use only the allowed axioms."
