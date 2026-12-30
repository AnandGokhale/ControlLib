# Migrating from ControlLib 1.0

Two changes after release 1.0 break code that builds on it: some files moved, and the system
object was redesigned. This page lists what to change. The mathematical content of the library
is the same: every old statement follows from the new one.

The tables are generated from a list of every declaration before and after each change.

## 1. Files that moved

Norms, and the matrix facts about Hurwitz and Schur matrices, moved to the foundation folders.
Declaration names did not change; only `import` lines do.

| Old module | New module |
|---|---|
| `ControlLib.Contraction.Norms.ComplexNorms` | `ControlLib.Norms.ComplexNorms` |
| `ControlLib.Contraction.Norms.CompositeNorm` | `ControlLib.Norms.CompositeNorm` |
| `ControlLib.Contraction.Norms.CurveNormDerivative` | `ControlLib.Norms.CurveNormDerivative` |
| `ControlLib.Contraction.Norms.Defs` | `ControlLib.Norms.Defs` |
| `ControlLib.Contraction.Norms.Dual` | `ControlLib.Norms.Dual` |
| `ControlLib.Contraction.Norms.LipschitzAlmostEverywhere` | `ControlLib.Norms.LipschitzAlmostEverywhere` (22 declarations); `ControlLib.Contraction.Systems.LocallyLipschitz` (4 declarations) |
| `ControlLib.Contraction.Norms.LogNorm` | `ControlLib.Norms.LogNorm` |
| `ControlLib.Contraction.Norms.Lp` | `ControlLib.Norms.Lp` |
| `ControlLib.Contraction.Norms.LpPairings` | `ControlLib.Norms.LpPairings` |
| `ControlLib.Contraction.Norms.NormDesign.DiagonalStability` | `ControlLib.Norms.NormDesign.DiagonalStability` |
| `ControlLib.Contraction.Norms.NormDesign.HurwitzSchur` | `ControlLib.Norms.NormDesign.HurwitzSchur` |
| `ControlLib.Contraction.Norms.NormDesign.NormalForms` | `ControlLib.Norms.NormDesign.NormalForms` |
| `ControlLib.Contraction.Norms.NormDesign.Perron` | `ControlLib.Norms.NormDesign.Perron` |
| `ControlLib.Contraction.Norms.NormDesign.Quasiconvex` | `ControlLib.Norms.NormDesign.Quasiconvex` |
| `ControlLib.Contraction.Norms.OneSidedLipschitz` | `ControlLib.Norms.OneSidedLipschitz` |
| `ControlLib.Contraction.Norms.Polyhedral` | `ControlLib.Norms.Polyhedral` |
| `ControlLib.Contraction.Norms.RegularPairing` | `ControlLib.Norms.RegularPairing` |
| `ControlLib.Contraction.Norms.WeightedNorm` | `ControlLib.Norms.WeightedNorm` |
| `ControlLib.LinearSystems.Stability.Continuous.Hurwitz` | `ControlLib.MatrixAlgebra.Stability.Continuous.Hurwitz` |
| `ControlLib.LinearSystems.Stability.Continuous.HurwitzLogNorm` | `ControlLib.MatrixAlgebra.Stability.Continuous.HurwitzLogNorm` |
| `ControlLib.LinearSystems.Stability.Continuous.InstabilityCertificate` | `ControlLib.MatrixAlgebra.Stability.Continuous.InstabilityCertificate` |
| `ControlLib.LinearSystems.Stability.Continuous.LyapunovEquation` | `ControlLib.MatrixAlgebra.Stability.Continuous.LyapunovEquation` |
| `ControlLib.LinearSystems.Stability.DefsStability` | `ControlLib.MatrixAlgebra.Stability.Defs` |
| `ControlLib.LinearSystems.Stability.Discrete.LyapunovEquation` | `ControlLib.MatrixAlgebra.Stability.Discrete.LyapunovEquation` |
| `ControlLib.LinearSystems.Stability.Discrete.Schur` | `ControlLib.MatrixAlgebra.Stability.Discrete.Schur` |

## 2. Systems

### What changed

- **A system is its dynamics only.** `ContinuousSystem E U` holds `F : ℝ → E → U → E`. A system
  with a readout `y = h(t, x, u)` is a `ContinuousSystemWithOutput E U Y`, and everything defined
  for systems applies to it directly.
- **Each kind of system has one constructor.** "Autonomous" means "no controls" (input type
  `Unit`); TI and TV stand for time-invariant and time-varying.
- **An input signal is applied once.** `s.forcedBy u` is the system with no controls
  `ẋ = F(t, x, u(t))`. Trajectories, invariance, completeness, flows and contraction are defined
  for systems with no controls and take no signal.
- **Theorems name the system by its constructor.** There is no hypothesis tying an arbitrary
  system to a function.

`DiscreteSystem` changed in the same way, with `ℕ` for `ℝ`.

### How to update a statement

| Mathematics | 1.0 | Now |
|---|---|---|
| `ẋ = f(t, x, u)` | `s : ContinuousSystem E U Y` | `s : ContinuousSystem E U` |
| `ẋ = f(t, x, u)`, `y = h(t, x, u)` | `s : ContinuousSystem E U Y` | `s : ContinuousSystemWithOutput E U Y` |
| `ẋ = f(x, u)` | `timeInvariant f g` | `controlledTI f` |
| `ẋ = f(t, x)` | `autonomous f g`, `ode f` | `autonomousTV f` |
| `ẋ = f(x)` | `autonomous (fun _ => f) g` | `autonomousTI f` |
| `ẋ = F(t, x, u(t))` for a signal `u` | the signal is an argument of each property | `s.forcedBy u` |
| `ẋ = F(t, x, 0)` | `s.zeroInput` | `s.forcedBy 0` |
| `x` solves `ẋ = f(t, x)` on `I` | `s.IsTrajectoryOn (fun _ => ()) x I` | `s.IsTrajectoryOn x I` |
| `x` solves `ẋ = F(t, x, u(t))` on `I` | `s.IsTrajectoryOn u x I` | `(s.forcedBy u).IsTrajectoryOn x I` |
| the same for forward invariance, completeness, uniqueness, the flow, contraction | `s.P (fun _ => ()) …`, `s.P u …` | `s.P …`, `(s.forcedBy u).P …` |
| the field of a system with no controls | `s.F t x ()` | `s.vectorField t x` |
| a linear system under a signal | `sys.IsTrajectoryOn u x I`, `sys.zeroInput` | `(sys.forcedBy u).IsTrajectoryOn x I`, `sys.forcedBy 0` |
| "for `ẋ = f(x)`, …" | `{s} (hF : ∀ t x, s.F t x () = f x) … : s.P` | `… : (autonomousTI f).P` |

To use a theorem stated on a constructor for a system `s` given otherwise, rewrite once with
`eq_autonomousTI_iff : s = autonomousTI f ↔ ∀ t x, s.F t x () = f x`, or with
`eq_autonomousTV_iff`, `eq_controlledTI_iff`, `forcedBy_eq_autonomousTI_iff`.

About 1,200 declarations keep their name and changed only in these ways. They are not listed.

### Renamed and deleted declarations

| 1.0 | Now |
|---|---|
| `ContinuousSystem.F_eq_of_timeInvariant` | deleted: holds by `rfl` for `autonomousTI f` |
| `ContinuousSystem.IsAutonomous` | deleted: a system with no controls is one whose input type is `Unit` |
| `ContinuousSystem.IsAutonomous.exists_eq` | deleted: a system with no controls is one whose input type is `Unit` |
| `ContinuousSystem.IsStrictUniformLyapunovFunctionOn.of_timeInvariant_of_neg` | `ContinuousSystem.IsStrictUniformLyapunovFunctionOn.of_autonomousTI_of_neg` |
| `ContinuousSystem.IsTimeInvariant.linearization` | `ContinuousSystemWithOutput.IsTimeInvariant.linearization` |
| `ContinuousSystem.autonomous` | `ContinuousSystem.autonomousTV`; for a field that does not depend on time: `ContinuousSystem.autonomousTI` |
| `ContinuousSystem.autonomous_F` | `ContinuousSystem.autonomousTV_F` |
| `ContinuousSystem.autonomous_h` | deleted: a system has no output |
| `ContinuousSystem.cascade_h` | deleted: a system has no output |
| `ContinuousSystem.constInput` | `s.forcedBy fun _ => u₀` (`ContinuousSystem.forcedBy`) |
| `ContinuousSystem.constInput_F` | `ContinuousSystem.forcedBy_F` |
| `ContinuousSystem.constInput_h` | deleted: a system has no output |
| `ContinuousSystem.constInput_isTrajectoryOn_iff` | deleted: both sides are now the same expression |
| `ContinuousSystem.continuous_uncurry_vectorField_of_timeInvariant` | `ContinuousSystem.continuous_uncurry_vectorField_of_autonomousTI` |
| `ContinuousSystem.exists_decayBound_family` | split: the family is `ContinuousSystem.decayBound`, with `decayBound_pos`, `antitoneOn_decayBound`, `tendsto_decayBound`, `monotoneOn_decayBound_add_one`, `norm_sub_le_decayBound` |
| `ContinuousSystem.h` | `ContinuousSystemWithOutput.h` |
| `ContinuousSystem.hasUniqueSolutionsOn_of_locallyLipschitzOn_timeInvariant` | `ContinuousSystem.hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI` |
| `ContinuousSystem.isAutonomous_autonomous` | deleted: a system with no controls is one whose input type is `Unit` |
| `ContinuousSystem.isAutonomous_constInput` | deleted: a system with no controls is one whose input type is `Unit` |
| `ContinuousSystem.isAutonomous_zeroInput` | deleted: a system with no controls is one whose input type is `Unit` |
| `ContinuousSystem.isLittleO_deviation_h_sub_linearization` | `ContinuousSystemWithOutput.isLittleO_deviation_h_sub_linearization` |
| `ContinuousSystem.isTimeInvariant_linearization_timeInvariant` | `ContinuousSystemWithOutput.isTimeInvariant_linearization_controlledTI` |
| `ContinuousSystem.isTimeInvariant_timeInvariant` | `ContinuousSystem.isTimeInvariant_controlledTI` |
| `ContinuousSystem.isTrajectory_timeInvariant_const_iff` | `ContinuousSystem.isTrajectory_controlledTI_const_iff` |
| `ContinuousSystem.linearization_A` | `ContinuousSystemWithOutput.linearization_A` (the linearized dynamics alone: `ContinuousSystem.linearization_F`) |
| `ContinuousSystem.linearization_B` | `ContinuousSystemWithOutput.linearization_B` (the linearized dynamics alone: `ContinuousSystem.linearization_F`) |
| `ContinuousSystem.linearization_C` | `ContinuousSystemWithOutput.linearization_C` (the linearized dynamics alone: `ContinuousSystem.linearization_F`) |
| `ContinuousSystem.linearization_D` | `ContinuousSystemWithOutput.linearization_D` (the linearized dynamics alone: `ContinuousSystem.linearization_F`) |
| `ContinuousSystem.outputMap` | `ContinuousSystemWithOutput.outputMap` |
| `ContinuousSystem.outputMap_apply` | `ContinuousSystemWithOutput.outputMap_apply` |
| `ContinuousSystem.timeInvariant` | `ContinuousSystem.controlledTI`; with a readout: `ContinuousSystemWithOutput.controlledTI` |
| `ContinuousSystem.timeInvariant_F` | `ContinuousSystem.controlledTI_F` |
| `ContinuousSystem.timeInvariant_h` | `ContinuousSystemWithOutput.controlledTI_h` |
| `ContinuousSystem.vectorField_eq_of_timeInvariant` | `ContinuousSystem.vectorField_autonomousTI` |
| `ContinuousSystem.zeroInput` | `s.forcedBy 0` (`ContinuousSystem.forcedBy`) |
| `ContinuousSystem.zeroInput_F` | `ContinuousSystem.forcedBy_F` |
| `ContinuousSystem.zeroInput_h` | deleted: a system has no output |
| `ContinuousSystem.zeroInput_isTrajectoryOn_iff` | deleted: both sides are now the same expression |
| `DiscreteSystem.IsAutonomous` | deleted: a system with no controls is one whose input type is `Unit` |
| `DiscreteSystem.IsAutonomous.exists_eq` | deleted: a system with no controls is one whose input type is `Unit` |
| `DiscreteSystem.IsTimeInvariant.linearization` | `DiscreteSystemWithOutput.IsTimeInvariant.linearization` |
| `DiscreteSystem.autonomous` | `DiscreteSystem.autonomousTV`; for a field that does not depend on time: `DiscreteSystem.autonomousTI` |
| `DiscreteSystem.autonomous_F` | `DiscreteSystem.autonomousTV_F` |
| `DiscreteSystem.autonomous_h` | deleted: a system has no output |
| `DiscreteSystem.h` | `DiscreteSystemWithOutput.h` |
| `DiscreteSystem.isAutonomous_autonomous` | deleted: a system with no controls is one whose input type is `Unit` |
| `DiscreteSystem.isTimeInvariant_linearization_timeInvariant` | `DiscreteSystemWithOutput.isTimeInvariant_linearization_controlledTI` |
| `DiscreteSystem.isTimeInvariant_timeInvariant` | `DiscreteSystem.isTimeInvariant_controlledTI` |
| `DiscreteSystem.linearization_A` | `DiscreteSystemWithOutput.linearization_A` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.linearization_A_apply` | `DiscreteSystemWithOutput.linearization_A_apply` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.linearization_B` | `DiscreteSystemWithOutput.linearization_B` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.linearization_B_apply` | `DiscreteSystemWithOutput.linearization_B_apply` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.linearization_C` | `DiscreteSystemWithOutput.linearization_C` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.linearization_D` | `DiscreteSystemWithOutput.linearization_D` (the linearized dynamics alone: `DiscreteSystem.linearization_F`) |
| `DiscreteSystem.outputMap` | `DiscreteSystemWithOutput.outputMap` |
| `DiscreteSystem.outputMap_apply` | `DiscreteSystemWithOutput.outputMap_apply` |
| `DiscreteSystem.timeInvariant` | `DiscreteSystem.controlledTI`; with a readout: `DiscreteSystemWithOutput.controlledTI` |
| `DiscreteSystem.timeInvariant_F` | `DiscreteSystem.controlledTI_F` |
| `DiscreteSystem.timeInvariant_h` | `DiscreteSystemWithOutput.controlledTI_h` |
| `DiscreteSystem.vectorField_eq_of_timeInvariant` | `DiscreteSystem.vectorField_autonomousTI` |
| `DiscreteSystem.zeroInput` | `s.forcedBy 0` (`DiscreteSystem.forcedBy`) |
| `DiscreteSystem.zeroInput_F` | `DiscreteSystem.forcedBy_F` |
| `DiscreteSystem.zeroInput_h` | deleted: a system has no output |
| `DiscreteSystem.zeroInput_isTrajectoryOn_iff` | deleted: both sides are now the same expression |
| `LinearSystems.ContinuousLTI.IsTrajectory` | deleted: write `(sys.forcedBy u).IsTrajectory x …` (`LinearSystems.ContinuousLTI.forcedBy`) |
| `LinearSystems.ContinuousLTI.IsTrajectoryOn` | deleted: write `(sys.forcedBy u).IsTrajectoryOn x …` (`LinearSystems.ContinuousLTI.forcedBy`) |
| `LinearSystems.ContinuousLTI.toContinuousSystem_eq_timeInvariant` | `LinearSystems.ContinuousLTI.toContinuousSystem_eq_controlledTI` |
| `LinearSystems.ContinuousLTI.vectorField` | deleted: write `(sys.forcedBy u).vectorField` (`LinearSystems.ContinuousLTI.forcedBy`) |
| `LinearSystems.ContinuousLTI.zeroInput` | `sys.forcedBy 0` (`LinearSystems.ContinuousLTI.forcedBy`) |
| `LinearSystems.ContinuousLTV.IsTrajectory` | deleted: write `(sys.forcedBy u).IsTrajectory x …` (`LinearSystems.ContinuousLTV.forcedBy`) |
| `LinearSystems.ContinuousLTV.IsTrajectoryOn` | deleted: write `(sys.forcedBy u).IsTrajectoryOn x …` (`LinearSystems.ContinuousLTV.forcedBy`) |
| `LinearSystems.ContinuousLTV.vectorField` | deleted: write `(sys.forcedBy u).vectorField` (`LinearSystems.ContinuousLTV.forcedBy`) |
| `LinearSystems.ContinuousLTV.zeroInput` | `sys.forcedBy 0` (`LinearSystems.ContinuousLTV.forcedBy`) |
| `LinearSystems.DiscreteLTI.IsTrajectory` | deleted: write `(sys.forcedBy u).IsTrajectory x …` (`LinearSystems.DiscreteLTI.forcedBy`) |
| `LinearSystems.DiscreteLTI.IsTrajectoryOn` | deleted: write `(sys.forcedBy u).IsTrajectoryOn x …` (`LinearSystems.DiscreteLTI.forcedBy`) |
| `LinearSystems.DiscreteLTI.toDiscreteSystem_eq_timeInvariant` | `LinearSystems.DiscreteLTI.toDiscreteSystem_eq_controlledTI` |
| `LinearSystems.DiscreteLTI.vectorField` | deleted: write `(sys.forcedBy u).vectorField` (`LinearSystems.DiscreteLTI.forcedBy`) |
| `LinearSystems.DiscreteLTI.zeroInput` | `sys.forcedBy 0` (`LinearSystems.DiscreteLTI.forcedBy`) |
| `LinearSystems.DiscreteLTV.IsTrajectory` | deleted: write `(sys.forcedBy u).IsTrajectory x …` (`LinearSystems.DiscreteLTV.forcedBy`) |
| `LinearSystems.DiscreteLTV.IsTrajectoryOn` | deleted: write `(sys.forcedBy u).IsTrajectoryOn x …` (`LinearSystems.DiscreteLTV.forcedBy`) |
| `LinearSystems.DiscreteLTV.vectorField` | deleted: write `(sys.forcedBy u).vectorField` (`LinearSystems.DiscreteLTV.forcedBy`) |
| `LinearSystems.DiscreteLTV.zeroInput` | `sys.forcedBy 0` (`LinearSystems.DiscreteLTV.forcedBy`) |
| `Semicontraction.isTrajectoryOn_sub_of_ode_neg_mulVec` | `Semicontraction.isTrajectoryOn_sub_of_autonomousTI_neg_mulVec` |
| `Semicontraction.ode` | `ContinuousSystem.autonomousTV`; for a field that does not depend on time: `ContinuousSystem.autonomousTI` |

### Renamed and deleted blueprint labels

| 1.0 | Now |
|---|---|
| `def:continuousLTI-zeroInput` | `def:continuousLTI-forcedBy` |
| `def:continuousLTV-isTrajectory` | `def:continuousLTV-forcedBy` |
| `def:continuousLTV-isTrajectoryOn` | `def:continuousLTV-forcedBy` |
| `def:continuousLTV-vectorField` | `lem:continuousLTV-vectorField-apply` |
| `def:continuousLTV-zeroInput` | `def:continuousLTV-forcedBy` |
| `def:continuousSystem-autonomous` | `def:continuousSystem-autonomousTV` |
| `def:continuousSystem-constInput` | `def:continuousSystem-forcedBy` |
| `def:continuousSystem-isAutonomous` | deleted with its declaration |
| `def:continuousSystem-outputMap` | `def:continuousSystemWithOutput-outputMap` |
| `def:continuousSystem-timeInvariant` | `def:continuousSystem-controlledTI` |
| `def:continuousSystem-zeroInput` | `def:continuousSystem-forcedBy` |
| `def:discreteLTI-zeroInput` | `def:discreteLTI-forcedBy` |
| `def:discreteLTV-isTrajectory` | `def:discreteLTV-forcedBy` |
| `def:discreteLTV-isTrajectoryOn` | `def:discreteLTV-forcedBy` |
| `def:discreteLTV-vectorField` | `lem:discreteLTV-vectorField-apply` |
| `def:discreteLTV-zeroInput` | `def:discreteLTV-forcedBy` |
| `def:discreteSystem-autonomous` | `def:discreteSystem-autonomousTV` |
| `def:discreteSystem-isAutonomous` | deleted with its declaration |
| `def:discreteSystem-outputMap` | `def:discreteSystemWithOutput-outputMap` |
| `def:discreteSystem-timeInvariant` | `def:discreteSystem-controlledTI` |
| `def:discreteSystem-zeroInput` | `def:discreteSystem-forcedBy` |
| `def:semicontraction-ode` | `def:continuousSystem-autonomousTV` |
| `lem:continuousLTI-toContinuousSystem-eq-timeInvariant` | `lem:continuousLTI-toContinuousSystem-eq-controlledTI` |
| `lem:continuousSystem-F-eq-of-timeInvariant` | deleted with its declaration |
| `lem:continuousSystem-constInput-isTrajectoryOn-iff` | deleted with its declaration |
| `lem:continuousSystem-continuous-uncurry-vectorField-of-timeInvariant` | `lem:continuousSystem-continuous-uncurry-vectorField-of-autonomousTI` |
| `lem:continuousSystem-exists-decayBound-family` | `def:continuousSystem-decayBound` |
| `lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-timeInvariant` | `lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI` |
| `lem:continuousSystem-isAutonomous-autonomous` | deleted with its declaration |
| `lem:continuousSystem-isAutonomous-constInput` | deleted with its declaration |
| `lem:continuousSystem-isAutonomous-exists` | deleted with its declaration |
| `lem:continuousSystem-isAutonomous-zeroInput` | deleted with its declaration |
| `lem:continuousSystem-isStrictUniformLyapunovFunction-of-timeInvariant-of-neg` | `lem:continuousSystem-isStrictUniformLyapunovFunction-of-autonomousTI-of-neg` |
| `lem:continuousSystem-isTimeInvariant-linearization` | `lem:continuousSystemWithOutput-isTimeInvariant-linearization` |
| `lem:continuousSystem-isTimeInvariant-linearization-timeInvariant` | `lem:continuousSystemWithOutput-isTimeInvariant-linearization-controlledTI` |
| `lem:continuousSystem-isTimeInvariant-timeInvariant` | `lem:continuousSystem-isTimeInvariant-controlledTI` |
| `lem:continuousSystem-zeroInput-isTrajectoryOn-iff` | deleted with its declaration |
| `lem:discreteLTI-toDiscreteSystem-eq-timeInvariant` | `lem:discreteLTI-toDiscreteSystem-eq-controlledTI` |
| `lem:discreteSystem-isAutonomous-autonomous` | deleted with its declaration |
| `lem:discreteSystem-isAutonomous-exists` | deleted with its declaration |
| `lem:discreteSystem-isTimeInvariant-linearization` | `lem:discreteSystemWithOutput-isTimeInvariant-linearization` |
| `lem:discreteSystem-isTimeInvariant-linearization-timeInvariant` | `lem:discreteSystemWithOutput-isTimeInvariant-linearization-controlledTI` |
| `lem:discreteSystem-isTimeInvariant-timeInvariant` | `lem:discreteSystem-isTimeInvariant-controlledTI` |
| `lem:discreteSystem-vectorField-eq-of-timeInvariant` | deleted with its declaration |
| `lem:discreteSystem-zeroInput-isTrajectoryOn-iff` | deleted with its declaration |
| `lem:semicontraction-isTrajectoryOn-sub-of-ode-neg-mulVec` | `lem:semicontraction-isTrajectoryOn-sub-of-autonomousTI-neg-mulVec` |
| `thm:continuousSystem-isLittleO-deviation-h-sub-linearization` | `thm:continuousSystemWithOutput-isLittleO-deviation-h-sub-linearization` |
| `thm:continuousSystem-isTrajectory-timeInvariant-const-iff` | `thm:continuousSystem-isTrajectory-controlledTI-const-iff` |
| `thm:discreteSystem-linearization-A-apply` | `thm:discreteSystemWithOutput-linearization-A-apply` |
| `thm:discreteSystem-linearization-B-apply` | `thm:discreteSystemWithOutput-linearization-B-apply` |
