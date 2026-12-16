module

meta import Lean.Replay
import Lean.Elab.Command
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replay the project against a library-only environment

There is no import of MixedPowers above. Read the project's compiled
declarations, including the private part containing theorem bodies.
Use the same kernel replay API as Lean's leanchecker. Reject local
axioms, unsafe code, partial definitions and missing theorem bodies.
-/

open Lean

run_cmd do
  let env ← getEnv
  let base := env.toKernelEnv
  let target := `MixedPowers.transcendental_e_pi
  if (base.find? target).isSome then
    throwError "The target is present before replay"
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut seen : NameSet := {}
  let mut todo := [`MixedPowers]
  let mut nmods : Nat := 0
  let mut nthms : Nat := 0
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.drop 1
    if seen.contains m then continue
    seen := seen.insert m
    nmods := nmods + 1
    let path ← findOLean m
    let paths := #[path, OLeanLevel.server.adjustFileName path,
      OLeanLevel.private.adjustFileName path]
    let parts ← readModuleDataParts paths
    let some (md, _) := parts.back? | throwError "Empty module {m}"
    for i in md.imports do
      if (`MixedPowers).isPrefixOf i.module then
        todo := i.module :: todo
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        throwError "Cannot replay unsafe or partial declaration {ci.name}"
      match ci with
      | .axiomInfo _ => throwError "Local axiom {ci.name}"
      | .thmInfo _ => nthms := nthms + 1
      | _ => pure ()
      data := data.insert ci.name ci
  unless data.contains target do throwError "Missing main theorem"
  let mut direct : NameSet := {}
  let mut externalTrans : Nat := 0
  for (_, ci) in data.toList do
    for u in ci.getUsedConstantsAsSet do
      if u == `sorryAx then throwError "Incomplete declaration {ci.name}"
      if data.contains u || direct.contains u then continue
      direct := direct.insert u
      if let some (.thmInfo th) := base.find? u then
        if th.type.getUsedConstants.contains `Transcendental then
          externalTrans := externalTrans + 1
          logInfo m!"Direct reference to {u} mentions Transcendental in its type."
  logInfo m!"Inspected {direct.size} direct external references."
  logInfo m!"Direct external theorems mentioning Transcendental in their type: {externalTrans}."
  logInfo m!"Replaying {data.size} declarations from {nmods} project modules."
  let checked ← base.replay data
  let some (.thmInfo _) := checked.find? target | throwError "Missing replayed theorem"
  logInfo m!"Replay accepted {target}. Read {nthms} theorem entries including auxiliary lemmas."
