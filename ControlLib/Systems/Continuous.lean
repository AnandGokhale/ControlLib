/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Analysis.AbsolutelyContinuous
public import ControlLib.Analysis.Brouwer
public import ControlLib.Analysis.DiniDeriv
public import ControlLib.Analysis.LieDerivative
public import ControlLib.Analysis.IntegralCurves
public import ControlLib.Analysis.Jacobian
public import ControlLib.Analysis.TangentCone
public import ControlLib.MatrixAlgebra.Metzler
public import ControlLib.ODEs.PicardLindelof
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Architect

/-!
# `Systems.Continuous` — the general continuous-time system

The most general continuous-time system the library considers,

* `ContinuousSystem E U` — `ẋ = F(t, x, u)`, with `t ∈ ℝ`,

with state space `E` and input space `U`.  `ContinuousSystemWithOutput E U Y` adds an output
equation `y = h(t, x, u)` with output space `Y`.  The linear systems of
`LinearSystems.Continuous` are special cases.  The discrete-time counterpart is
`DiscreteSystem` in `Systems.Discrete`, which carries the same API under the same names.

## Special cases

Each kind of system has one constructor:

* `controlledTI f` — `ẋ = f(x, u)`, time-invariant with controls;
* `autonomousTV f` — `ẋ = f(t, x)`, no controls;
* `autonomousTI f` — `ẋ = f(x)`, time-invariant with no controls.

"Autonomous" here means *with no controls*: the input space is `Unit`.  Much of the
dynamical-systems literature, including Khalil, uses it for *time-invariant* instead.
`IsTimeInvariant` says that `F` does not depend on time.

## Input signals

An input signal `u : ℝ → U` is applied once: `s.forcedBy u` is the system with no controls
`ẋ = F(t, x, u(t))`.  Everything about solutions — trajectories, completeness, uniqueness, the
state transition map, invariance — is defined for a system with no controls, so for a system with
controls it is a statement about `s.forcedBy u`.

## Trajectories

A trajectory is a solution in the sense of Carathéodory.  **`IsTrajectoryOn s x I`** says that
for every segment `[a, b] ⊆ I`, `τ ↦ F(τ, x(τ))` is integrable on it and
`x(b) - x(a) = ∫ₐᵇ F(τ, x(τ)) dτ`.  It needs `E` complete but not `x` differentiable, so it
admits the solutions produced by piecewise-constant, sampled-data, bang-bang and merely measurable
inputs, which have corners where the input jumps.  A trajectory is continuous on an interval and
has derivative `F(t, x(t))` almost everywhere.

The classical notion is Mathlib's `IsIntegralCurveOn x s.vectorField I`.  A classical
solution along which the field is integrable on every segment of `I` is a trajectory
(`isTrajectoryOn_of_isIntegralCurveOn`), also when the derivative is missing at countably many
times, such as the jumps of a piecewise-continuous input
(`isTrajectoryOn_of_hasDerivWithinAt_off_countable`).  Conversely, on an interval a trajectory has
derivative `F(t, x(t))` at every time at which the field along it is continuous
(`IsTrajectoryOn.hasDerivWithinAt`), so it is classical if that holds at every time
(`IsTrajectoryOn.isIntegralCurveOn`).  On an interval the two notions
therefore agree when the field is continuous along `x` (`isTrajectoryOn_iff_isIntegralCurveOn`),
in particular when it is jointly continuous
(`isTrajectoryOn_iff_isIntegralCurveOn_of_continuous`).  On a segment, a trajectory is exactly an
integral solution (`isTrajectoryOn_Icc_iff_isIntegralSolution`), so the integral-form tools of
`Analysis.IntegralCurves` and `ODEs.ODE_properties` (re-anchoring, time reflection, Grönwall) apply
to trajectories with no continuity assumption.  Neither notion handles discontinuity in the
*state*, such as discontinuous feedback, which needs Filippov solutions.

A trajectory is absolutely continuous on the segments of its set
(`IsTrajectoryOn.absolutelyContinuousOnInterval`), and a function `V(t, x)` has derivative
`s.lieDerivative V t (x t)` along it at almost every time at which `V` is differentiable
(`IsTrajectoryOn.ae_hasDerivAt_lieDerivative`).  The Lyapunov arguments built on this, for `V`
locally Lipschitz near the graph of the trajectory — integrated bound, monotonicity, level bound,
exponential decay — are `IsTrajectoryOn.sub_le_integral_of_lieDerivative_le` and its neighbours;
`IsTrajectoryOn.sub_le_integral_of_fderiv_le` and `IsTrajectoryOn.antitoneOn_of_fderiv_nonpos` are
the forms for a time-invariant `V(x)`.  A continuous linear functional that vanishes on the field
is constant along every trajectory (`IsTrajectoryOn.map_eq_of_map_vectorField_eq_zero`).

## Why separate continuous- and discrete-time objects

The same reasons as for `ContinuousLTV` and `DiscreteLTV`: the data is the same
shape, but its reading is not.  A continuous trajectory is an integral curve and needs a normed
space; a discrete one is a recursion and needs nothing.  A change of coordinates picks up a
time-derivative term in continuous time and none in discrete time.  Separate files also keep the
analysis imports out of discrete-time developments, and leave room for further classes, such as
hybrid systems, as files of their own.

## Conventions

* The structures carry no typeclasses: structure on `E`, `U`, `Y` goes on the operations that
  need it.
* The API lives in the namespace `ContinuousSystem`, so dot notation resolves; the little that
  concerns outputs is in `ContinuousSystemWithOutput`.
-/

@[expose] public section

/-- A continuous-time system `ẋ(t) = F(t, x(t), u(t))`, with states in `E` and inputs in `U`.  The
structure is only the data. -/
@[ext, blueprint "def:continuousSystem"
  (title := "Continuous-time system")
  (statement := /-- A \emph{continuous-time system} with state space $E$ and input space $U$ is
    the data of a map
    \[
      F : \mathbb{R} \times E \times U \to E,
    \]
    to be read as $\dot x = F(t, x, u)$.  The structure is only the data. -/)]
structure ContinuousSystem (E U : Type*) where
  /-- State equation: `ẋ = F(t, x, u)`. -/
  F : ℝ → E → U → E

/-- A continuous-time system with outputs: a system and an output equation,

    ẋ(t) = F(t, x(t), u(t)),    y(t) = h(t, x(t), u(t))

with states in `E`, inputs in `U` and outputs in `Y`.  The structure is only the data. -/
@[ext, blueprint "def:continuousSystemWithOutput"
  (title := "Continuous-time system with outputs")
  (statement := /-- A \emph{continuous-time system with outputs} in $Y$ is a continuous-time
    system $\dot x = F(t, x, u)$ (\cref{def:continuousSystem}) together with a map
    \[
      h : \mathbb{R} \times E \times U \to Y,
    \]
    to be read as $y = h(t, x, u)$.  The structure is only the data. -/)]
structure ContinuousSystemWithOutput (E U Y : Type*) extends ContinuousSystem E U where
  /-- Output equation: `y = h(t, x, u)`. -/
  h : ℝ → E → U → Y

namespace ContinuousSystem

variable {E U : Type*}

/-- The time-invariant system with controls `ẋ = f(x, u)`. -/
@[blueprint "def:continuousSystem-controlledTI"
  (title := "Time-invariant continuous-time system")
  (statement := /-- The continuous-time system $\dot x = f(x, u)$, whose equation does not depend
    on time. -/)]
def controlledTI (f : E → U → E) : ContinuousSystem E U where
  F := fun _ => f

@[simp] lemma controlledTI_F (f : E → U → E) (t : ℝ) : (controlledTI f).F t = f := rfl

/-- The system `ẋ = f(t, x)` with no controls: its input space is `Unit`. -/
@[blueprint "def:continuousSystem-autonomousTV"
  (title := "Autonomous continuous-time system")
  (statement := /-- The continuous-time system $\dot x = f(t, x)$, which has no controls: its
    input space is the one-point type. -/)]
def autonomousTV (f : ℝ → E → E) : ContinuousSystem E Unit where
  F := fun t x _ => f t x

@[simp] lemma autonomousTV_F (f : ℝ → E → E) (t : ℝ) (x : E) (v : Unit) :
    (autonomousTV f).F t x v = f t x := rfl

/-- The time-invariant system `ẋ = f(x)` with no controls: its input space is `Unit`. -/
@[blueprint "def:continuousSystem-autonomousTI"
  (title := "Time-invariant autonomous continuous-time system")
  (statement := /-- The continuous-time system $\dot x = f(x)$, which has no controls and whose
    equation does not depend on time. -/)]
def autonomousTI (f : E → E) : ContinuousSystem E Unit where
  F := fun _ x _ => f x

@[simp] lemma autonomousTI_F (f : E → E) (t : ℝ) (x : E) (v : Unit) :
    (autonomousTI f).F t x v = f x := rfl

/-- The system with no controls obtained by applying the input signal `u`: `ẋ = F(t, x, u(t))`.

With `u = 0` this is the system forced by the zero input: stability of a system with controls is
stability of this system.  A constant signal `fun _ => u₀` is the operating point of a system whose
equilibrium is not at the zero input. -/
@[blueprint "def:continuousSystem-forcedBy"
  (title := "The system forced by an input signal")
  (statement := /-- For a continuous-time system $\dot x = F(t, x, u)$ and an input signal
    $u : \mathbb{R} \to U$, the system \emph{forced by} $u$ is the system with no controls
    (\cref{def:continuousSystem-autonomousTV}) $\dot x = F(t, x, u(t))$. -/)]
def forcedBy (s : ContinuousSystem E U) (u : ℝ → U) : ContinuousSystem E Unit :=
  autonomousTV fun t x => s.F t x (u t)

@[simp] lemma forcedBy_F (s : ContinuousSystem E U) (u : ℝ → U) (t : ℝ) (x : E) (v : Unit) :
    (s.forcedBy u).F t x v = s.F t x (u t) := rfl

/-- A system with controls is `controlledTI f` exactly when its equation is `ẋ = f(x, u)` at every
time. -/
@[blueprint "lem:continuousSystem-eq-controlledTI-iff"
  (title := "Recognizing a time-invariant system")
  (latexEnv := "lemma")
  (statement := /-- A continuous-time system is the time-invariant system $\dot x = f(x, u)$
    (\cref{def:continuousSystem-controlledTI}) if and only if $F(t, x, v) = f(x, v)$ for all
    $t$, $x$ and $v$. -/)]
lemma eq_controlledTI_iff {s : ContinuousSystem E U} {f : E → U → E} :
    s = controlledTI f ↔ ∀ t x v, s.F t x v = f x v := by
  refine ⟨fun h t x v => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [controlledTI, mk.injEq]
  funext t x v
  exact h t x v

/-- A system with no controls is `autonomousTV f` exactly when its field is `f`. -/
@[blueprint "lem:continuousSystem-eq-autonomousTV-iff"
  (title := "Recognizing an autonomous system")
  (latexEnv := "lemma")
  (statement := /-- A system with no controls is $\dot x = f(t, x)$
    (\cref{def:continuousSystem-autonomousTV}) if and only if $F(t, x) = f(t, x)$ for all $t$ and
    $x$. -/)]
lemma eq_autonomousTV_iff {s : ContinuousSystem E Unit} {f : ℝ → E → E} :
    s = autonomousTV f ↔ ∀ t x, s.F t x () = f t x := by
  refine ⟨fun h t x => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [autonomousTV, mk.injEq]
  funext t x v
  exact h t x

/-- A system with no controls is `autonomousTI f` exactly when its field is `f` at every time. -/
@[blueprint "lem:continuousSystem-eq-autonomousTI-iff"
  (title := "Recognizing a time-invariant autonomous system")
  (latexEnv := "lemma")
  (statement := /-- A system with no controls is $\dot x = f(x)$
    (\cref{def:continuousSystem-autonomousTI}) if and only if $F(t, x) = f(x)$ for all $t$ and
    $x$. -/)]
lemma eq_autonomousTI_iff {s : ContinuousSystem E Unit} {f : E → E} :
    s = autonomousTI f ↔ ∀ t x, s.F t x () = f x := by
  refine ⟨fun h t x => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [autonomousTI, mk.injEq]
  funext t x v
  exact h t x

/-- A system forced by the input signal `u` is `autonomousTI f` exactly when its field is then `f`
at every time. -/
@[blueprint "lem:continuousSystem-forcedBy-eq-autonomousTI-iff"
  (title := "Recognizing a time-invariant forced system")
  (latexEnv := "lemma")
  (statement := /-- The system forced by $u$ (\cref{def:continuousSystem-forcedBy}) is
    $\dot x = f(x)$ (\cref{def:continuousSystem-autonomousTI}) if and only if
    $F(t, x, u(t)) = f(x)$ for all $t$ and $x$. -/)
  (proof := /-- \cref{lem:continuousSystem-eq-autonomousTI-iff}. -/)]
lemma forcedBy_eq_autonomousTI_iff {s : ContinuousSystem E U} {u : ℝ → U} {f : E → E} :
    s.forcedBy u = autonomousTI f ↔ ∀ t x, s.F t x (u t) = f x :=
  eq_autonomousTI_iff

/-- The system `ẋ = f(x)` is the system `ẋ = f(t, x)` whose field does not depend on `t`. -/
@[blueprint "lem:continuousSystem-autonomousTI-eq-autonomousTV"
  (title := "A time-invariant system with no controls as a time-varying one")
  (latexEnv := "lemma")
  (statement := /-- The system $\dot x = f(x)$ (\cref{def:continuousSystem-autonomousTI}) is the
    system with no controls (\cref{def:continuousSystem-autonomousTV}) whose field
    $(t, x) \mapsto f(x)$ does not depend on $t$. -/)]
lemma autonomousTI_eq_autonomousTV (f : E → E) : autonomousTI f = autonomousTV fun _ => f :=
  rfl

/-- The system `ẋ = f(x, u)` forced by the input `u` is `ẋ = f(x, u(t))`. -/
@[blueprint "lem:continuousSystem-controlledTI-forcedBy"
  (title := "A time-invariant system with controls, forced by an input")
  (latexEnv := "lemma")
  (statement := /-- The system $\dot x = f(x, u)$ (\cref{def:continuousSystem-controlledTI})
    forced by the input $u$ (\cref{def:continuousSystem-forcedBy}) is the system with no controls
    $\dot x = f(x, u(t))$ (\cref{def:continuousSystem-autonomousTV}). -/)]
lemma controlledTI_forcedBy (f : E → U → E) (u : ℝ → U) :
    (controlledTI f).forcedBy u = autonomousTV fun t x => f x (u t) :=
  rfl

/-- A system with no controls, forced by the only signal there is, is the system itself. -/
@[simp, blueprint "lem:continuousSystem-forcedBy-unit"
  (title := "Forcing a system with no controls")
  (latexEnv := "lemma")
  (statement := /-- A system with no controls, forced by its only input signal
    (\cref{def:continuousSystem-forcedBy}), is the system itself. -/)]
lemma forcedBy_unit (s : ContinuousSystem E Unit) : s.forcedBy (fun _ => ()) = s :=
  rfl

/-- The system is *time-invariant*: its equation takes the same form at every time. -/
@[blueprint "def:continuousSystem-isTimeInvariant"
  (title := "Time invariance, continuous-time system")
  (statement := /-- A continuous-time system is \emph{time-invariant} when $F(t, \cdot, \cdot)$
    is the same for every $t$. -/)]
def IsTimeInvariant (s : ContinuousSystem E U) : Prop :=
  ∀ t t' : ℝ, s.F t = s.F t'

/-- A system built by `controlledTI` is time-invariant. -/
@[simp, blueprint "lem:continuousSystem-isTimeInvariant-controlledTI"
  (title := "Time-invariant continuous-time systems are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:continuousSystem-controlledTI} is time-invariant
    (\cref{def:continuousSystem-isTimeInvariant}). -/)]
theorem isTimeInvariant_controlledTI (f : E → U → E) : (controlledTI f).IsTimeInvariant :=
  fun _ _ => rfl

/-- A system built by `autonomousTI` is time-invariant. -/
@[simp, blueprint "lem:continuousSystem-isTimeInvariant-autonomousTI"
  (title := "Time-invariant continuous-time systems with no controls are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:continuousSystem-autonomousTI} is time-invariant
    (\cref{def:continuousSystem-isTimeInvariant}). -/)]
theorem isTimeInvariant_autonomousTI (f : E → E) : (autonomousTI f).IsTimeInvariant :=
  fun _ _ => rfl

/-- A time-invariant system is built by `controlledTI`. -/
@[blueprint "lem:continuousSystem-isTimeInvariant-exists-eq"
  (title := "Time-invariant continuous-time systems come from time-free data")
  (latexEnv := "lemma")
  (statement := /-- A time-invariant continuous-time system
    (\cref{def:continuousSystem-isTimeInvariant}) is $\dot x = f(x, u)$ for some $f$.  The
    converse of \cref{lem:continuousSystem-isTimeInvariant-controlledTI}. -/)
  (proof := /-- Read $f$ off at $t = 0$; time invariance says every other time agrees with
    it. -/)]
theorem IsTimeInvariant.exists_eq {s : ContinuousSystem E U} (hs : s.IsTimeInvariant) :
    ∃ f : E → U → E, s = controlledTI f :=
  ⟨s.F 0, ContinuousSystem.ext (funext fun t => hs t 0)⟩

/-! ### Semantics -/

/-- The right-hand side of the state equation of a system with no controls, `(t, x) ↦ F(t, x)`: a
time-dependent vector field on the state space, the shape the ODE machinery consumes.  For a
system with controls, it is the field of `s.forcedBy u`, `(t, x) ↦ F(t, x, u(t))`. -/
@[blueprint "def:continuousSystem-vectorField"
  (title := "State equation of a continuous-time system")
  (statement := /-- The right-hand side of the state equation of a system with no controls is the
    time-dependent vector field $(t, x) \mapsto F(t, x)$. -/)]
def vectorField (s : ContinuousSystem E Unit) : ℝ → E → E :=
  fun t x => s.F t x ()

@[simp] lemma vectorField_apply (s : ContinuousSystem E Unit) (t : ℝ) (x : E) :
    s.vectorField t x = s.F t x () := rfl

@[simp] lemma vectorField_autonomousTI (f : E → E) (t : ℝ) :
    (autonomousTI f).vectorField t = f := rfl

@[simp] lemma vectorField_autonomousTV (f : ℝ → E → E) : (autonomousTV f).vectorField = f := rfl

lemma forcedBy_vectorField (s : ContinuousSystem E U) (u : ℝ → U) (t : ℝ) (x : E) :
    (s.forcedBy u).vectorField t x = s.F t x (u t) := rfl

section Trajectory

open MeasureTheory Set Topology
open scoped Pointwise

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `x` is a trajectory of the system `s` with no controls on the set `I`: on every segment
`[a, b] ⊆ I`, the map `τ ↦ F(τ, x(τ))` is integrable and `x(b) - x(a) = ∫ₐᵇ F(τ, x(τ)) dτ`.  This
is the Carathéodory notion of solution.  A trajectory of a system with controls under the input
signal `u` is a trajectory of `s.forcedBy u`.

It does not ask `x` to be differentiable, so it admits the solutions produced by discontinuous
inputs (piecewise-constant, sampled-data, bang-bang, or merely measurable and bounded), which have
corners where the input jumps.  A trajectory is continuous on an interval
(`IsTrajectoryOn.continuousOn`) and has derivative `F(t, x(t))` at almost every time
(`IsTrajectoryOn.ae_hasDerivAt`).  When `τ ↦ F(τ, x(τ))` is continuous it is exactly a
classical solution, Mathlib's `IsIntegralCurveOn` (`isTrajectoryOn_iff_isIntegralCurveOn`).

Stated on a set rather than on all of `ℝ`, because a map can satisfy the equation on an interval
without being defined for all time.  Only segments inside `I` are used, so the predicate depends
only on `x` on `I`: on an interval it links every two of its times, and on a set with gaps it says
that `x` is a trajectory on each piece separately, with no relation across a gap.

Integrability is part of the definition, and `E` is complete: without completeness the Bochner
integral is `0` by convention, and the definition would silently say that `x` is constant. -/
@[blueprint "def:continuousSystem-isTrajectoryOn"
  (title := "Trajectory of a continuous-time system")
  (statement := /-- A map $x : \mathbb{R} \to E$, with $E$ a Banach space, is a
    \emph{trajectory} of a system $\dot x = F(t, x)$ with no controls on a set
    $I \subseteq \mathbb{R}$ when, for every segment $[a, b] \subseteq I$, the map
    $\tau \mapsto F(\tau, x(\tau))$ is integrable on $[a, b]$ and
    \[
      x(b) - x(a) = \int_{a}^{b} F(\tau, x(\tau))\,\mathrm{d}\tau .
    \]
    This is the Carath\'eodory notion of solution: $x$ need not be differentiable, so it admits
    the solutions produced by discontinuous or merely measurable inputs.  Stated on a set: a map
    can satisfy the equation on an interval without being defined for all time.  Integrability is
    part of the definition, and completeness of $E$ is what makes the integral meaningful. -/),
  -- `CompleteSpace E` is unused in the body on purpose: see the docstring
  nolint unusedArguments]
def IsTrajectoryOn [CompleteSpace E] (s : ContinuousSystem E Unit) (x : ℝ → E)
    (I : Set ℝ) : Prop :=
  ∀ a b, a ≤ b → Icc a b ⊆ I →
    IntervalIntegrable (fun τ => s.vectorField τ (x τ)) volume a b ∧
      x b - x a = ∫ τ in a..b, s.vectorField τ (x τ)

variable [CompleteSpace E]

/-- `x` is a trajectory of the system `s` with no controls for all time. -/
@[blueprint "def:continuousSystem-isTrajectory"
  (title := "Trajectory for all time of a continuous-time system")
  (statement := /-- A trajectory (\cref{def:continuousSystem-isTrajectoryOn}) defined on all of
    $\mathbb{R}$. -/)]
def IsTrajectory (s : ContinuousSystem E Unit) (x : ℝ → E) : Prop :=
  s.IsTrajectoryOn x univ

@[blueprint "lem:continuousSystem-isTrajectoryOn-univ"
  (title := "Trajectories of a continuous-time system on the whole line")
  (latexEnv := "lemma")
  (statement := /-- \cref{def:continuousSystem-isTrajectoryOn} at $I = \mathbb{R}$ is
    \cref{def:continuousSystem-isTrajectory}. -/)]
lemma isTrajectoryOn_univ {s : ContinuousSystem E Unit} {x : ℝ → E} :
    s.IsTrajectoryOn x Set.univ ↔ s.IsTrajectory x :=
  Iff.rfl

variable {s : ContinuousSystem E Unit} {x y : ℝ → E} {I J : Set ℝ}

/-- A trajectory on `I` is one on every subset of `I`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-mono"
  (title := "Restriction of a trajectory")
  (latexEnv := "lemma")
  (statement := /-- A trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}) is one on
    every subset of $I$. -/)]
lemma IsTrajectoryOn.mono (h : s.IsTrajectoryOn x I) (hJI : J ⊆ I) : s.IsTrajectoryOn x J :=
  fun a b hab hJ => h a b hab (hJ.trans hJI)

@[blueprint "lem:continuousSystem-isTrajectory-isTrajectoryOn"
  (title := "Restriction of a trajectory of a continuous-time system")
  (latexEnv := "lemma")
  (statement := /-- A trajectory for all time is a trajectory on every set. -/)]
lemma IsTrajectory.isTrajectoryOn (h : s.IsTrajectory x) (I : Set ℝ) : s.IsTrajectoryOn x I :=
  IsTrajectoryOn.mono h (subset_univ I)

/-- On a set with at most one point every map is a trajectory: the equation only relates a time to
itself.  In particular every map is a trajectory on `[t, t]`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-of-subsingleton"
  (title := "Trajectories on a single point")
  (latexEnv := "lemma")
  (statement := /-- Every map is a trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on a
    set with at most one point, for instance on $[t, t]$. -/)]
lemma isTrajectoryOn_of_subsingleton (hI : I.Subsingleton) : s.IsTrajectoryOn x I := by
  intro a b hab hJ
  obtain rfl := hI (hJ (left_mem_Icc.2 hab)) (hJ (right_mem_Icc.2 hab))
  simp

/-- **On a segment, a trajectory is an integral solution**, anchored at its own initial value:
the equation between any two times is the equation from the left end, re-anchored.  No continuity
is needed, so the integral-form tools of `Analysis.IntegralCurves` (re-anchoring, time reflection,
continuous dependence) apply to trajectories directly. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-Icc-iff-isIntegralSolution"
  (title := "Trajectories on a segment are integral solutions")
  (statement := /-- For $t_0 \le t_1$, $x$ is a trajectory on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) if and only if it is an integral solution of
    $\dot x = F(t, x)$ on $[t_0, t_1]$ with initial value $x(t_0)$
    (\cref{def:isIntegralSolution}). -/)
  (proof := /-- The equation between $t_0$ and $t$ is a special case.  Conversely, re-anchoring
    the integral solution at $a$ (\cref{lem:isIntegralSolution-reanchor}) gives the equation
    between $a$ and $b$. -/)]
theorem isTrajectoryOn_Icc_iff_isIntegralSolution {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁) :
    s.IsTrajectoryOn x (Icc t₀ t₁) ↔ IsIntegralSolution t₀ t₁ x (x t₀) s.vectorField := by
  constructor
  · intro h t ht
    rw [uIcc_of_le hle] at ht
    obtain ⟨h_int, h_eq⟩ := h t₀ t ht.1 (Icc_subset_Icc_right ht.2)
    exact ⟨h_int, by rw [← h_eq]; abel⟩
  · intro h a b hab hJ
    rw [← uIcc_of_le hle] at hJ
    obtain ⟨h_int, h_eq⟩ := h.reanchor (hJ (left_mem_Icc.2 hab)) (hJ (right_mem_Icc.2 hab)) b
      right_mem_uIcc
    exact ⟨h_int, by rw [h_eq]; abel⟩

/-- **A trajectory is an integral solution in both directions of time**: between any two times
`t₀` and `t₁` whose segment lies in `I`, with `t₀ ≤ t₁` or `t₁ ≤ t₀`, it is the integral solution
from its own value at `t₀`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-isIntegralSolution"
  (title := "Trajectories are integral solutions in both directions of time")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}) and let the segment between $t_0$ and $t_1$ be
    contained in $I$.  Then $x$ is an integral solution of $\dot x = F(t, x)$ between $t_0$
    and $t_1$ with initial value $x(t_0)$ (\cref{def:isIntegralSolution}), whether
    $t_0 \le t_1$ or $t_1 \le t_0$. -/)
  (proof := /-- Forward in time this is the definition.  Backward, reverse the sign of the integral
    from $t$ to $t_0$. -/)]
lemma IsTrajectoryOn.isIntegralSolution {t₀ t₁ : ℝ} (h : s.IsTrajectoryOn x I)
    (hI : uIcc t₀ t₁ ⊆ I) : IsIntegralSolution t₀ t₁ x (x t₀) s.vectorField := fun t ht => by
  have ht' : uIcc t₀ t ⊆ I := (uIcc_subset_uIcc_left ht).trans hI
  rcases le_total t₀ t with htz | hzt
  · obtain ⟨h_int, h_sub⟩ := h t₀ t htz (uIcc_of_le htz ▸ ht')
    exact ⟨h_int, by rw [← h_sub, add_sub_cancel]⟩
  · obtain ⟨h_int, h_sub⟩ := h t t₀ hzt (uIcc_of_ge hzt ▸ ht')
    exact ⟨h_int.symm, by rw [intervalIntegral.integral_symm, ← h_sub, neg_sub, add_sub_cancel]⟩

/-- A trajectory is continuous on an interval. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-continuousOn"
  (title := "Trajectories are continuous")
  (latexEnv := "lemma")
  (statement := /-- A trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on an interval $I$
    is continuous on $I$. -/)
  (proof := /-- Near $t \in I$, $I$ agrees with a segment $[a, b] \subseteq I$
    (\cref{lem:exists-Icc-mem-nhdsWithin}), on which $x$ is an integral solution
    (\cref{thm:continuousSystem-isTrajectoryOn-Icc-iff-isIntegralSolution}), hence continuous
    (\cref{lem:isIntegralSolution-continuousOn}). -/)]
lemma IsTrajectoryOn.continuousOn (h : s.IsTrajectoryOn x I) (hI : I.OrdConnected) :
    ContinuousOn x I := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab, h_near⟩ := exists_Icc_mem_nhdsWithin ht
  have h_sol := (isTrajectoryOn_Icc_iff_isIntegralSolution (hab.1.trans hab.2)).1
    (h.mono (hI.out ha hb))
  have h_cont := h_sol.continuousOn
  rw [uIcc_of_le (hab.1.trans hab.2)] at h_cont
  exact (h_cont t hab).mono_of_mem_nhdsWithin h_near

/-- **A trajectory has derivative `F(t, x(t))` at almost every time** of the interior of its
set.  This is the sense in which a trajectory solves `ẋ = F(t, x)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt"
  (title := "Trajectories solve the equation almost everywhere")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}),
    then for almost every $t$ in the interior of $I$, $x$ is differentiable at $t$ with
    $\dot x(t) = F(t, x(t))$. -/)
  (proof := /-- On a segment $[a, b] \subseteq I$, $x$ is $x(a)$ plus a primitive of an integrable
    function, which has that function as derivative almost everywhere
    (\cref{lem:ae-hasDerivAt-of-sub-eq-integral}).  This passes to the interior of $I$
    (\cref{lem:ae-mem-interior-imp-of-forall-Icc-subset}). -/)]
lemma IsTrajectoryOn.ae_hasDerivAt (h : s.IsTrajectoryOn x I) :
    ∀ᵐ t, t ∈ interior I → HasDerivAt x (s.vectorField t (x t)) t :=
  ae_mem_interior_imp_of_forall_Icc_subset fun a b hab hI =>
    ae_hasDerivAt_of_sub_eq_integral (h a b hab.le hI).1 fun t ht =>
      (h a t (uIcc_of_le hab.le ▸ ht).1
        ((Icc_subset_Icc_right (uIcc_of_le hab.le ▸ ht).2).trans hI)).2

/-- **Trajectories are absolutely continuous** on every segment of the set on which they are
trajectories. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval"
  (title := "Trajectories are absolutely continuous")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn})
    and the segment between $a$ and $b$ is contained in $I$, then $x$ is absolutely continuous
    on that segment. -/)
  (proof := /-- On that segment $x$ is $x(a)$ plus the primitive of the integrable function
    $\tau \mapsto F(\tau, x(\tau))$
    (\cref{lem:absolutelyContinuousOnInterval-of-sub-eq-integral}). -/)]
lemma IsTrajectoryOn.absolutelyContinuousOnInterval {a b : ℝ} (h : s.IsTrajectoryOn x I)
    (hI : uIcc a b ⊆ I) : AbsolutelyContinuousOnInterval x a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (uIcc_comm a b ▸ hI) (le_of_not_ge hab)).symm
  rw [uIcc_of_le hab] at hI
  exact absolutelyContinuousOnInterval_of_sub_eq_integral (h a b hab hI).1 fun t ht =>
    (h a t (uIcc_of_le hab ▸ ht).1 ((Icc_subset_Icc_right (uIcc_of_le hab ▸ ht).2).trans hI)).2

/-- Trajectories are determined by their values on `I`: a map agreeing on `I` with a trajectory on
`I` is one. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-congr"
  (title := "Maps agreeing with a trajectory")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $y = x$ on $I$, then $y$ is a trajectory on
    $I$. -/)]
lemma IsTrajectoryOn.congr (h : s.IsTrajectoryOn x I) (hxy : EqOn x y I) :
    s.IsTrajectoryOn y I := by
  intro a b hab hJ
  have h_eq : EqOn (fun τ => s.vectorField τ (x τ)) (fun τ => s.vectorField τ (y τ))
      (uIcc a b) := fun τ hτ => by
    simp only [hxy (hJ (uIcc_of_le hab ▸ hτ))]
  obtain ⟨h_int, h_eq'⟩ := h a b hab hJ
  exact ⟨h_int.congr fun τ hτ => h_eq (uIoc_subset_uIcc hτ), by
    rw [← hxy (hJ (left_mem_Icc.2 hab)), ← hxy (hJ (right_mem_Icc.2 hab)), h_eq',
      intervalIntegral.integral_congr h_eq]⟩

/-- A trajectory only sees the field along itself: if the field of `s'` agrees with the field of `s`
along `x` on `I`, a trajectory of `s` on `I` is one of `s'`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-congr-vectorField"
  (title := "Systems whose fields agree along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory of $s$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}).  If
    $F(\tau, x(\tau)) = F'(\tau, x(\tau))$ for every $\tau \in I$, then $x$ is a trajectory of
    $s'$ on $I$. -/)
  (proof := /-- The two integrands agree on every segment contained in $I$. -/)]
lemma IsTrajectoryOn.congr_vectorField {s' : ContinuousSystem E Unit}
    (h : s.IsTrajectoryOn x I)
    (hF : ∀ τ ∈ I, s.vectorField τ (x τ) = s'.vectorField τ (x τ)) :
    s'.IsTrajectoryOn x I := by
  intro a b hab hJ
  have h_eq : EqOn (fun τ => s.vectorField τ (x τ)) (fun τ => s'.vectorField τ (x τ))
      (uIcc a b) := fun τ hτ => hF τ (hJ (uIcc_of_le hab ▸ hτ))
  obtain ⟨h_int, h_eq'⟩ := h a b hab hJ
  exact ⟨h_int.congr fun τ hτ => h_eq (uIoc_subset_uIcc hτ), by
    rw [h_eq', intervalIntegral.integral_congr h_eq]⟩

/-- **Gluing.** Trajectories on `[a, b]` and on `[b, c]` make one on `[a, c]`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-glue-Icc"
  (title := "Gluing trajectories")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on
    $[a, b]$ and on $[b, c]$, it is a trajectory on $[a, c]$. -/)
  (proof := /-- For $p \le b \le q$, add the equations on $[p, b]$ and $[b, q]$; the integrals
    over adjacent intervals add up. -/)]
lemma IsTrajectoryOn.glue_Icc {a b c : ℝ} (h₁ : s.IsTrajectoryOn x (Icc a b))
    (h₂ : s.IsTrajectoryOn x (Icc b c)) : s.IsTrajectoryOn x (Icc a c) := by
  intro p q hpq hJ
  have hp := hJ (left_mem_Icc.2 hpq)
  have hq := hJ (right_mem_Icc.2 hpq)
  rcases le_total q b with hqb | hbq
  · exact h₁ p q hpq (Icc_subset_Icc hp.1 hqb)
  rcases le_total b p with hbp | hpb
  · exact h₂ p q hpq (Icc_subset_Icc hbp hq.2)
  obtain ⟨hi₁, he₁⟩ := h₁ p b hpb (Icc_subset_Icc hp.1 le_rfl)
  obtain ⟨hi₂, he₂⟩ := h₂ b q hbq (Icc_subset_Icc le_rfl hq.2)
  refine ⟨hi₁.trans hi₂, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← he₁, ← he₂]
  abel

/-- A trajectory on `[t₀, ∞)` is one on every segment `[t₀, t]`, and conversely. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-Ici-iff"
  (title := "Trajectories on a ray")
  (latexEnv := "lemma")
  (statement := /-- $x$ is a trajectory on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) if and only if it is one on $[t_0, t]$ for
    every $t$. -/)]
lemma isTrajectoryOn_Ici_iff {t₀ : ℝ} :
    s.IsTrajectoryOn x (Ici t₀) ↔ ∀ t, s.IsTrajectoryOn x (Icc t₀ t) :=
  ⟨fun h _ => h.mono Icc_subset_Ici_self,
    fun h a b hab hJ => h b a b hab (Icc_subset_Icc (hJ (left_mem_Icc.2 hab)) le_rfl)⟩

/-- **Time shift.**  If the field of `s'` at time `t` is the field of `s` at time `t + T`, then
shifting a trajectory of `s` by `T` gives a trajectory of `s'` on `I - T`.  With `s' = s` this is
the shift of a trajectory of a `T`-periodic field by one period; for a state equation that does not
depend on time it is `comp_add`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-comp-add-of-vectorField-eq"
  (title := "Time shift of a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $s$, $s'$ be systems with no controls with vector fields $F$, $F'$.  If
    $F'(t, x) = F(t + T, x)$ for all $t$ and $x$, and $x$ is a trajectory of $s$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), then $t \mapsto x(t + T)$ is a trajectory of
    $s'$ on $I - T$.  In particular, if $t \mapsto F(t, \cdot)$ is $T$-periodic,
    $t \mapsto x(t + T)$ is a trajectory of $s$ on $I - T$. -/)
  (proof := /-- Substitute $\tau \mapsto \tau + T$ in the integral; by hypothesis the field
    of $s'$ at $\tau$ is the field of $s$ at $\tau + T$. -/)]
lemma IsTrajectoryOn.comp_add_of_vectorField_eq {s' : ContinuousSystem E Unit} {T : ℝ}
    (hT : ∀ t, s'.vectorField t = s.vectorField (t + T))
    (h : s.IsTrajectoryOn x I) :
    s'.IsTrajectoryOn (fun t => x (t + T)) (-T +ᵥ I) := by
  intro a b hab hJ
  obtain ⟨h_int, h_eq⟩ := h (a + T) (b + T) (by linarith) fun τ hτ => by
    have := hJ (show τ - T ∈ Icc a b from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    rwa [mem_neg_vadd_set_iff, vadd_eq_add, add_sub_cancel] at this
  -- the field of `s'` at `τ` is the field of `s` at `τ + T`
  have h_fun : (fun τ => s'.vectorField τ (x (τ + T))) =
      fun τ => s.vectorField (τ + T) (x (τ + T)) := funext fun τ => by rw [hT]
  rw [h_fun, intervalIntegral.integral_comp_add_right (fun τ => s.vectorField τ (x τ))]
  refine ⟨?_, h_eq⟩
  simpa using h_int.comp_add_right T

/-- **Time invariance.** If the state equation of a system with no controls does not depend on
time (`IsTimeInvariant`), shifting a trajectory in time gives a trajectory on the shifted set.  For
`autonomousTI f` the hypothesis is `isTimeInvariant_autonomousTI f`.  For a system with controls
the input is
shifted as well: `IsTrajectoryOn.forcedBy_comp_add`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-comp-add"
  (title := "Time shift of a trajectory")
  (latexEnv := "lemma")
  (statement := /-- If a system with no controls is time-invariant
    (\cref{def:continuousSystem-isTimeInvariant}) and $x$ is a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), then $t \mapsto x(t + d)$ is a trajectory on
    $I - d$. -/)
  (proof := /-- Apply \cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-vectorField-eq} with
    $s' = s$: the equation is the same at $\tau$ and $\tau + d$. -/)]
lemma IsTrajectoryOn.comp_add (hs : ∀ t t', s.F t = s.F t') (h : s.IsTrajectoryOn x I) (d : ℝ) :
    s.IsTrajectoryOn (fun t => x (t + d)) (-d +ᵥ I) :=
  h.comp_add_of_vectorField_eq fun t => funext fun x => by
    simp only [vectorField_apply, hs t (t + d)]

/-- **Time invariance, with an input.**  If the state equation does not depend on time
(`IsTimeInvariant`), shifting a trajectory and its input signal in time gives a trajectory on the
shifted set. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-forcedBy-comp-add"
  (title := "Time shift of a trajectory and its input")
  (latexEnv := "lemma")
  (statement := /-- If a system is time-invariant (\cref{def:continuousSystem-isTimeInvariant})
    and $x$ is a trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on $I$ of the system
    forced by $u$ (\cref{def:continuousSystem-forcedBy}), then $t \mapsto x(t + d)$ is a
    trajectory on $I - d$ of the system forced by $t \mapsto u(t + d)$. -/)
  (proof := /-- Apply \cref{lem:continuousSystem-isTrajectoryOn-comp-add-of-vectorField-eq} to the
    systems forced by $u$ and by $u(\cdot + d)$: the equation is the same at $\tau$ and
    $\tau + d$. -/)]
lemma IsTrajectoryOn.forcedBy_comp_add {s : ContinuousSystem E U} {u : ℝ → U}
    (hs : ∀ t t', s.F t = s.F t') (h : (s.forcedBy u).IsTrajectoryOn x I) (d : ℝ) :
    (s.forcedBy fun t => u (t + d)).IsTrajectoryOn (fun t => x (t + d)) (-d +ᵥ I) :=
  h.comp_add_of_vectorField_eq fun t => funext fun x => by
    simp only [vectorField_apply, forcedBy_F, hs t (t + d)]

/-- **Time shift of a trajectory onto an interval.**  If `F(t, ·)` is the same for every `t` and
`x` is a trajectory on `I`, then `t ↦ x(t + d)` is a trajectory on every `J` that `t ↦ t + d` maps
into `I`.  This is `IsTrajectoryOn.comp_add` restricted to `J`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-comp-add-of-mapsTo"
  (title := "Time shift of a trajectory onto an interval")
  (latexEnv := "lemma")
  (statement := /-- If $F(t, \cdot)$ is the same for every $t$, $x$ is a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), and $t + d \in I$ for every $t \in J$, then
    $t \mapsto x(t + d)$ is a trajectory on $J$. -/)
  (proof := /-- It is a trajectory on $I - d$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}),
    and $J \subseteq I - d$. -/)]
lemma IsTrajectoryOn.comp_add_of_mapsTo
    (hs : ∀ t t', s.F t = s.F t')
    (h : s.IsTrajectoryOn x I)
    (d : ℝ)
    (hJ : MapsTo (· + d) J I) :
    s.IsTrajectoryOn (fun t => x (t + d)) J :=
  (h.comp_add hs d).mono fun t ht => by
    rw [mem_neg_vadd_set_iff, vadd_eq_add, add_comm]
    exact hJ ht

/-- **Time rescaling.**  Let `ε > 0`.  If the field of `s'` at time `t` is `ε` times the field of
`s` at time `ε t`, then rescaling time in a trajectory of `s` gives a trajectory of `s'`:
`t ↦ x(ε t)`, on the times `t` with `ε t ∈ I`.  For a time-invariant field: if `x` solves
`ẋ = F(x)`, then `t ↦ x(ε t)` solves `ẋ = ε F(x)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-comp-mul-of-vectorField-eq"
  (title := "Time rescaling of a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $s$, $s'$ be systems with no controls with vector fields $F$, $F'$,
    $\varepsilon > 0$, and $F'(t, x) = \varepsilon\,F(\varepsilon t, x)$ for all $t$ and $x$.
    If $x$ is a trajectory of $s$ on $I$ (\cref{def:continuousSystem-isTrajectoryOn}),
    then $t \mapsto x(\varepsilon t)$ is a trajectory of $s'$ on
    $\{t : \varepsilon t \in I\}$.  In particular, if $x$ solves $\dot x = F(x)$ on $I$, then
    $t \mapsto x(\varepsilon t)$ solves $\dot x = \varepsilon F(x)$ on
    $\{t : \varepsilon t \in I\}$. -/)
  (proof := /-- Let $a \le b$ with $[a, b] \subseteq \{t : \varepsilon t \in I\}$; as
    $\varepsilon > 0$, $[\varepsilon a, \varepsilon b] \subseteq I$.  Substitute
    $\tau = \varepsilon \sigma$:
    \[ x(\varepsilon b) - x(\varepsilon a)
      = \int_{\varepsilon a}^{\varepsilon b} F(\tau, x(\tau))\,d\tau
      = \int_a^b \varepsilon\,F(\varepsilon \sigma, x(\varepsilon \sigma))\,d\sigma, \]
    whose integrand is the field of $s'$ along $t \mapsto x(\varepsilon t)$.  The same
    substitution carries integrability on $[\varepsilon a, \varepsilon b]$ to integrability on
    $[a, b]$. -/)]
lemma IsTrajectoryOn.comp_mul_of_vectorField_eq {s' : ContinuousSystem E Unit} {ε : ℝ}
    (hε : 0 < ε)
    (hF : ∀ t, s'.vectorField t = ε • s.vectorField (ε * t))
    (h : s.IsTrajectoryOn x I) :
    s'.IsTrajectoryOn (fun t => x (ε * t)) ((fun t => ε * t) ⁻¹' I) := by
  intro a b hab hJ
  obtain ⟨h_int, h_eq⟩ := h (ε * a) (ε * b) (mul_le_mul_of_nonneg_left hab hε.le) fun τ hτ => by
    have := hJ (show τ / ε ∈ Icc a b from
      ⟨(le_div_iff₀' hε).2 hτ.1, (div_le_iff₀' hε).2 hτ.2⟩)
    rwa [mem_preimage, mul_div_cancel₀ _ hε.ne'] at this
  -- the field of `s'` at `σ` is `ε` times the field of `s` at `ε σ`
  have h_fun : (fun σ => s'.vectorField σ (x (ε * σ))) =
      fun σ => ε • s.vectorField (ε * σ) (x (ε * σ)) := funext fun σ => by rw [hF]; rfl
  rw [h_fun, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun τ => s.vectorField τ (x τ))]
  refine ⟨?_, h_eq⟩
  have h_int' := IntervalIntegrable.smul (h_int.comp_mul_left (c := ε)) ε
  rwa [mul_div_cancel_left₀ _ hε.ne', mul_div_cancel_left₀ _ hε.ne'] at h_int'

/-- **Change of coordinates.**  An affine map `x ↦ c + e x`, with `e` linear and continuous, that
carries the field of `s` to the field of `s'` carries the trajectories of `s` to trajectories of
`s'`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-semiconj"
  (title := "Trajectories under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $e : E \to E'$ be a bounded linear map and $c \in E'$ with
    $F'(t, c + e\,x) = e\,F(t, x)$ for all $t$ and $x$.  If $x$ is a trajectory of $s$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), then $t \mapsto c + e\,x(t)$ is a trajectory of
    $s'$ on $I$. -/)
  (proof := /-- A bounded linear map commutes with the integral. -/)]
lemma IsTrajectoryOn.semiconj {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {s' : ContinuousSystem E' Unit} (e : E →L[ℝ] E') (c : E')
    (he : ∀ t x, s'.vectorField t (c + e x) = e (s.vectorField t x)) (h : s.IsTrajectoryOn x I) :
    s'.IsTrajectoryOn (fun t => c + e (x t)) I := fun a b hab hJ => by
  obtain ⟨h_int, h_eq⟩ := h a b hab hJ
  simp only [he]
  refine ⟨⟨e.integrable_comp h_int.1, e.integrable_comp h_int.2⟩, ?_⟩
  rw [e.intervalIntegral_comp_comm h_int, ← h_eq, map_sub]
  abel

/-- **An equilibrium is a constant trajectory**: if `F(t, p) = 0` for all `t`, the constant
map at `p` is a trajectory on every set. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-const"
  (title := "Constant trajectories at equilibria")
  (latexEnv := "lemma")
  (statement := /-- If $F(t, p) = 0$ for every $t$, the constant map $t \mapsto p$ is a
    trajectory (\cref{def:continuousSystem-isTrajectoryOn}) on every set. -/)]
lemma isTrajectoryOn_const {p : E} (h : ∀ t, s.vectorField t p = 0) :
    s.IsTrajectoryOn (fun _ => p) I := fun _ _ _ _ => by
  simp only [h, sub_self, intervalIntegral.integral_zero]
  exact ⟨intervalIntegrable_const, trivial⟩

/-- **Bounded speed**: along a trajectory whose field is bounded by `B` on `[a, b]`, the state moves
at most `B (b - a)` between `a` and `b`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-norm-sub-le"
  (title := "Trajectories of a bounded field move at bounded speed")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}),
    $[a, b] \subseteq I$ and $\|F(\tau, x(\tau))\| \le B$ for $\tau \in [a, b]$, then
    $\|x(b) - x(a)\| \le B\,(b - a)$. -/)]
lemma IsTrajectoryOn.norm_sub_le (h : s.IsTrajectoryOn x I) {a b B : ℝ} (hab : a ≤ b)
    (hJ : Icc a b ⊆ I) (hB : ∀ τ ∈ Icc a b, ‖s.vectorField τ (x τ)‖ ≤ B) :
    ‖x b - x a‖ ≤ B * (b - a) := by
  rw [(h a b hab hJ).2]
  exact intervalIntegral.norm_integral_le_const_mul hab hB

/-- Along a trajectory of a continuous-time system, a continuous linear functional `ℓ` satisfies
`ℓ(x(b) - x(a)) = ∫ₐᵇ ℓ(f(τ, x(τ))) dτ`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-map-sub-eq-integral"
  (title := "Linear functionals along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory of a continuous-time system
    $\dot x = f(t, x)$ with state space $E$ on $I \subseteq \mathbb{R}$
    (\cref{def:continuousSystem-isTrajectoryOn}), let $\ell : E \to \mathbb{R}$ be a continuous
    linear functional and let $a \le b$ with $[a, b] \subseteq I$. Then
    \[ \ell\bigl(x(b) - x(a)\bigr) = \int_a^b \ell\bigl(f(\tau, x(\tau))\bigr)\, d\tau. \]
    -/)
  (proof := /-- The trajectory satisfies $x(b) - x(a) = \int_a^b f(\tau, x(\tau))\, d\tau$
    with an integrable integrand, and the continuous linear map $\ell$ commutes with the
    integral. -/)]
theorem IsTrajectoryOn.map_sub_eq_integral
    (hx : s.IsTrajectoryOn x I)
    (ℓ : E →L[ℝ] ℝ)
    {a b : ℝ}
    (hab : a ≤ b)
    (hI : Icc a b ⊆ I) :
    ℓ (x b - x a) = ∫ τ in a..b, ℓ (s.vectorField τ (x τ)) := by
  obtain ⟨hint, heq⟩ := hx a b hab hI
  rw [heq]
  exact (ℓ.intervalIntegral_comp_comm hint).symm

/-- A continuous linear functional `ℓ` that vanishes on the vector field of a continuous-time
system is constant along its trajectories. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-map-eq-of-map-vectorField-eq-zero"
  (title := "Linear conserved quantities")
  (latexEnv := "lemma")
  (statement := /-- Let $\ell : E \to \mathbb{R}$ be a continuous linear functional on the state
    space of a continuous-time system $\dot x = f(t, x)$ with
    $\ell\bigl(f(t, z)\bigr) = 0$ for all $t$ and $z$. Then every trajectory $x$ on
    $I \subseteq \mathbb{R}$ (\cref{def:continuousSystem-isTrajectoryOn}) satisfies
    $\ell(x(b)) = \ell(x(a))$ for all $a \le b$ with $[a, b] \subseteq I$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-map-sub-eq-integral} with a zero
    integrand. -/)]
theorem IsTrajectoryOn.map_eq_of_map_vectorField_eq_zero
    (hx : s.IsTrajectoryOn x I)
    {ℓ : E →L[ℝ] ℝ}
    (hℓ : ∀ τ z, ℓ (s.vectorField τ z) = 0)
    {a b : ℝ}
    (hab : a ≤ b)
    (hI : Icc a b ⊆ I) :
    ℓ (x b) = ℓ (x a) := by
  have h := hx.map_sub_eq_integral ℓ hab hI
  simp only [hℓ, intervalIntegral.integral_zero] at h
  rwa [map_sub, sub_eq_zero] at h

/-! ### Classical solutions -/

/-- **A continuous curve with the right derivative off a countable set is a trajectory.**  Let `x`
be continuous on `I` with derivative `F(t, x(t))` within `I` at every `t ∈ I` outside a
countable set `S`, and let the field along `x` be integrable on every segment of `I`.  Then `x` is a
trajectory on `I`.

This is how the classical solutions for piecewise-continuous coefficients and inputs enter: `S` is
the set of their jumps. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-of-hasDerivWithinAt-off-countable"
  (title := "Solutions off a countable set of times are trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be countable and $x$ continuous on $I$, with
    $\dot x(t) = F(t, x(t))$ within $I$ for every $t \in I \setminus S$, and let
    $\tau \mapsto F(\tau, x(\tau))$ be integrable on every $[a, b] \subseteq I$.  Then
    $x$ is a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}). -/)
  (proof := /-- The fundamental theorem of calculus on $[a, b] \subseteq I$ holds for a continuous
    function differentiable off a countable set, with integrable derivative. -/)]
lemma isTrajectoryOn_of_hasDerivWithinAt_off_countable {S : Set ℝ} (hS : S.Countable)
    (hx : ContinuousOn x I)
    (hd : ∀ t ∈ I \ S, HasDerivWithinAt x (s.vectorField t (x t)) I t)
    (h_int : ∀ a b, a ≤ b → Icc a b ⊆ I →
      IntervalIntegrable (fun τ => s.vectorField τ (x τ)) volume a b) :
    s.IsTrajectoryOn x I := fun a b hab hI =>
  ⟨h_int a b hab hI, (MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le x _ hab hS
    (hx.mono hI) (fun t ht => (hd t ⟨hI (Ioo_subset_Icc_self ht.1), ht.2⟩).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds ht.1.1 ht.1.2) hI)) (h_int a b hab hI)).symm⟩

/-- **Classical solutions are trajectories**: an integral curve of
`(t, x) ↦ F(t, x)` along which the field is integrable is a trajectory.  Integrability holds
in particular when the field is continuous along `x` (`isTrajectoryOn_iff_isIntegralCurveOn`). -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-of-isIntegralCurveOn"
  (title := "Classical solutions are trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be differentiable within $I$ with
    $\dot x(t) = F(t, x(t))$ for $t \in I$, and $\tau \mapsto F(\tau, x(\tau))$
    integrable on every $[a, b] \subseteq I$.  Then $x$ is a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}). -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-of-hasDerivWithinAt-off-countable} with
    no exceptional times. -/)]
lemma isTrajectoryOn_of_isIntegralCurveOn (h : IsIntegralCurveOn x s.vectorField I)
    (h_int : ∀ a b, a ≤ b → Icc a b ⊆ I →
      IntervalIntegrable (fun τ => s.vectorField τ (x τ)) volume a b) :
    s.IsTrajectoryOn x I :=
  isTrajectoryOn_of_hasDerivWithinAt_off_countable countable_empty h.continuousOn
    (fun t ht => h t ht.1) h_int

/-- **A trajectory is differentiable wherever the field along it is continuous.**  On an interval
`I`, a trajectory has derivative `F(t, x(t))` within `I` at every `t ∈ I` at which
`τ ↦ F(τ, x(τ))` is continuous within `I`.  Continuity at other times is not needed, so this
applies between the jumps of a piecewise-continuous input. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt"
  (title := "Derivative of a trajectory at a time of continuity")
  (latexEnv := "lemma")
  (statement := /-- Let $I$ be an interval, $x$ a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $t \in I$.  If the restriction to $I$ of
    $\tau \mapsto F(\tau, x(\tau))$ is continuous at $t$, then $x$ has derivative
    $F(t, x(t))$ within $I$ at $t$. -/)
  (proof := /-- On $I$, $x$ is $x(t)$ plus the primitive from $t$ of
    $\tau \mapsto F(\tau, x(\tau))$, which is differentiable at $t$
    (\cref{lem:hasDerivWithinAt-integral-of-continuousWithinAt}). -/)]
lemma IsTrajectoryOn.hasDerivWithinAt {t : ℝ} (h : s.IsTrajectoryOn x I) (hI : I.OrdConnected)
    (ht : t ∈ I) (hg : ContinuousWithinAt (fun τ => s.vectorField τ (x τ)) I t) :
    HasDerivWithinAt x (s.vectorField t (x t)) I t := by
  have h_eq : ∀ z ∈ I, IntervalIntegrable (fun τ => s.vectorField τ (x τ)) volume t z ∧
      x z = x t + ∫ τ in t..z, s.vectorField τ (x τ) := fun z hz =>
    h.isIntegralSolution (hI.uIcc_subset ht hz) z right_mem_uIcc
  exact ((hasDerivWithinAt_integral_of_continuousWithinAt hI (fun z hz => (h_eq z hz).1) ht
    hg).const_add (x t)).congr (fun z hz => (h_eq z hz).2) (h_eq t ht).2

/-- **Trajectories with a continuous field are classical solutions**: on an interval, if
`τ ↦ F(τ, x(τ))` is continuous, a trajectory is differentiable within the interval with
`ẋ(t) = F(t, x(t))`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-isIntegralCurveOn"
  (title := "Trajectories with a continuous field are classical")
  (latexEnv := "lemma")
  (statement := /-- Let $I$ be an interval, $x$ a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), and $\tau \mapsto F(\tau, x(\tau))$
    continuous on $I$.  Then $x$ is differentiable within $I$, with
    $\dot x(t) = F(t, x(t))$ for every $t \in I$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt} at every time. -/)]
lemma IsTrajectoryOn.isIntegralCurveOn (h : s.IsTrajectoryOn x I) (hI : I.OrdConnected)
    (hg : ContinuousOn (fun τ => s.vectorField τ (x τ)) I) :
    IsIntegralCurveOn x s.vectorField I :=
  fun t ht => h.hasDerivWithinAt hI ht (hg t ht)

/-- **Trajectories with a continuous field are locally Lipschitz**: on an interval, if
`τ ↦ F(τ, x(τ))` is continuous, a trajectory is locally Lipschitz there.  Its derivative is
the field along it, which is continuous, hence locally bounded. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-locallyLipschitzOn"
  (title := "Trajectories with a continuous field are locally Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $I$ be an interval, $x$ a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}), and $\tau \mapsto F(\tau, x(\tau))$
    continuous on $I$.  Then $x$ is locally Lipschitz on $I$. -/)
  (proof := /-- $x$ is differentiable within $I$ with derivative $F(t, x(t))$
    (\cref{lem:continuousSystem-isTrajectoryOn-isIntegralCurveOn}), which is continuous, so $x$ is
    locally Lipschitz (\cref{lem:locallyLipschitzOn-of-hasDerivWithinAt}). -/)]
lemma IsTrajectoryOn.locallyLipschitzOn (h : s.IsTrajectoryOn x I) (hI : I.OrdConnected)
    (hg : ContinuousOn (fun τ => s.vectorField τ (x τ)) I) :
    LocallyLipschitzOn I x :=
  locallyLipschitzOn_of_hasDerivWithinAt hI.convex (h.isIntegralCurveOn hI hg) hg

/-- **On an interval, trajectories and classical solutions agree** when `τ ↦ F(τ, x(τ))` is
continuous there.

The interval may be closed, open, half-open, a ray, all of `ℝ`, or a single point.
Order-connectedness is what the proof needs: the integral form only sees segments inside `I`,
while the derivative form looks near each point, and on a set containing no segment, such as the
rationals, the integral form says nothing and the derivative form does not. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn"
  (title := "Trajectories and classical solutions agree for continuous fields")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval (order-connected) and let
    $\tau \mapsto F(\tau, x(\tau))$ be continuous on $I$.  Then $x$ is a trajectory on
    $I$ (\cref{def:continuousSystem-isTrajectoryOn}) if and only if it is differentiable within
    $I$ with $\dot x(t) = F(t, x(t))$ for every $t \in I$.

    Order-connectedness cannot be dropped: on $\mathbb{Q}$, which contains no segment, every map
    is a trajectory, but not every map is differentiable within $\mathbb{Q}$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-isIntegralCurveOn} and
    \cref{lem:continuousSystem-isTrajectoryOn-of-isIntegralCurveOn}; a continuous function is
    integrable on every segment. -/)]
theorem isTrajectoryOn_iff_isIntegralCurveOn (hI : I.OrdConnected)
    (hg : ContinuousOn (fun τ => s.vectorField τ (x τ)) I) :
    s.IsTrajectoryOn x I ↔ IsIntegralCurveOn x s.vectorField I :=
  ⟨fun h => h.isIntegralCurveOn hI hg, fun h => isTrajectoryOn_of_isIntegralCurveOn h
    fun _ _ hab hJ => (hg.mono hJ).intervalIntegrable_of_Icc hab⟩

/-- **For a continuous field, trajectories on an interval are the classical solutions**: if
`(t, x) ↦ F(t, x)` is jointly continuous, the field is continuous along every trajectory and
along every classical solution, so `isTrajectoryOn_iff_isIntegralCurveOn` needs no hypothesis on
`x`. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous"
  (title := "Trajectories of a continuous field are the classical solutions")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $(t, x) \mapsto F(t, x)$ be continuous.  Then $x$ is a trajectory on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}) if and only if it is differentiable within $I$
    with $\dot x(t) = F(t, x(t))$ for every $t \in I$. -/)
  (proof := /-- A trajectory is continuous on $I$
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}), and so is a classical solution; in
    both cases $\tau \mapsto F(\tau, x(\tau))$ is continuous on $I$, and
    \cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn} applies. -/)]
theorem isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (hF : Continuous (Function.uncurry s.vectorField)) (hI : I.OrdConnected) :
    s.IsTrajectoryOn x I ↔ IsIntegralCurveOn x s.vectorField I :=
  ⟨fun h => (isTrajectoryOn_iff_isIntegralCurveOn hI
      (hF.comp_continuousOn (continuousOn_id.prodMk (h.continuousOn hI)))).1 h,
    fun h => (isTrajectoryOn_iff_isIntegralCurveOn hI
      (hF.comp_continuousOn (continuousOn_id.prodMk h.continuousOn))).2 h⟩

open Matrix in
/-- A trajectory on an interval `I` of `ẋ = A x + u(t)` with a continuous signal `u` is a classical
solution: it has derivative `A x(t) + u(t)` within `I` at every `t ∈ I`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt-mulVec-add"
  (title := "Trajectories of a linear system are classical solutions")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n \times n}$, let $u : \mathbb{R} \to \mathbb{R}^n$
    be continuous and let $I \subseteq \mathbb{R}$ be an interval. Every trajectory $x$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}) of $\dot x = A x + u(t)$, the time-invariant
    system $\dot x = A x + w$ (\cref{def:continuousSystem-controlledTI}) forced by $u$
    (\cref{def:continuousSystem-forcedBy}), has derivative $A x(t) + u(t)$ within $I$ at every
    $t \in I$. -/)
  (proof := /-- The field $(t, y) \mapsto A y + u(t)$ is jointly continuous, so
    \cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous} applies. -/)]
theorem IsTrajectoryOn.hasDerivWithinAt_mulVec_add {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {x u : ℝ → ι → ℝ} {I : Set ℝ}
    (hx : ((ContinuousSystem.controlledTI fun y w ↦ A *ᵥ y + w).forcedBy u).IsTrajectoryOn x I)
    (hu : Continuous u)
    (hI : I.OrdConnected) :
    ∀ t ∈ I, HasDerivWithinAt x (A *ᵥ x t + u t) I t := by
  have hF : Continuous (Function.uncurry
      ((ContinuousSystem.controlledTI fun y w ↦ A *ᵥ y + w).forcedBy u).vectorField) := by
    rw [ContinuousSystem.controlledTI_forcedBy, ContinuousSystem.vectorField_autonomousTV]
    change Continuous fun z : ℝ × (ι → ℝ) => A *ᵥ z.2 + u z.1
    exact (continuous_const.matrix_mulVec continuous_snd).add (hu.comp continuous_fst)
  have hcurve := (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF hI).1 hx
  rw [ContinuousSystem.controlledTI_forcedBy, ContinuousSystem.vectorField_autonomousTV] at hcurve
  exact fun t ht => hcurve t ht

/-! ### The derivative of a function along the system -/

/-- The derivative of `V(t, x)` along a system with no controls, `∂V/∂t + ∂V/∂x · F(t, x)`: the
rate of change of `V` along a trajectory through `x` at time `t`.  It is the Lie derivative
(`_root_.lieDerivative`) of `V` along the field `F`, so the lemmas of `Analysis.LieDerivative`
apply to it directly: where the field is continuous along it, a trajectory is an integral curve of
`s.vectorField` (`IsTrajectoryOn.isIntegralCurveOn`).

For a system with controls, the derivative while the input takes the value `v` is
`(s.forcedBy fun _ => v).lieDerivative V t x`.  Along a signal `u` it is
`(s.forcedBy u).lieDerivative V t x`, which only uses the value `u t`. -/
@[blueprint "def:continuousSystem-lieDerivative"
  (title := "Derivative along the system")
  (statement := /-- For $V : \mathbb{R} \times E \to \mathbb{R}$, the \emph{derivative of $V$
    along the system} $\dot x = F(t, x)$ with no controls is
    \[
      \dot V(t, x) = \frac{\partial V}{\partial t}(t, x)
        + \frac{\partial V}{\partial x}(t, x)\, F(t, x),
    \]
    the Lie derivative of $V$ along the field $F$ (\cref{def:lieDerivative}).  For a system
    $\dot x = F(t, x, u)$ with controls and an input value $v \in U$, $\dot V(t, x, v)$ is the
    derivative of $V$ along the system forced by the constant signal $v$
    (\cref{def:continuousSystem-forcedBy}). -/)]
noncomputable def lieDerivative (s : ContinuousSystem E Unit) (V : ℝ → E → ℝ) (t : ℝ) (x : E) :
    ℝ :=
  _root_.lieDerivative V s.vectorField t x

omit [CompleteSpace E] in
/-- The derivative along the system is the Lie derivative along its field `F`. -/
lemma lieDerivative_def (s : ContinuousSystem E Unit) (V : ℝ → E → ℝ) (t : ℝ) (x : E) :
    s.lieDerivative V t x = _root_.lieDerivative V s.vectorField t x :=
  rfl

omit [CompleteSpace E] in
/-- For `V` independent of time, the derivative along the system is `DV(x) F(t, x)`. -/
lemma lieDerivative_eq_fderiv (s : ContinuousSystem E Unit) {V : E → ℝ} {t : ℝ} {x : E}
    (hV : DifferentiableAt ℝ V x) :
    s.lieDerivative (fun _ => V) t x = fderiv ℝ V x (s.vectorField t x) :=
  _root_.lieDerivative_const hV

/-! ### Functions along trajectories

A trajectory is absolutely continuous, so a function `V(t, x)` that is locally Lipschitz on a set
containing its graph is absolutely continuous along it, with derivative the derivative along the
system `s.lieDerivative V t (x t)` at almost every time where `V` is differentiable.  The
consequences below are the Lyapunov arguments along trajectories: an almost-everywhere
bound on the derivative along the system integrates to a bound on the increment of `V`, to
monotonicity, to a level bound and to exponential decay.  They hold with no continuity of the
field in time, so they cover discontinuous and merely measurable inputs. -/

section AlongTrajectory

variable {V : ℝ → E → ℝ} {S : Set (ℝ × E)} {a b : ℝ}

/-- **Chain rule along a trajectory**: at almost every time of the interior of `I` at which `V`
is differentiable along the trajectory, `t ↦ V(t, x(t))` has derivative
`s.lieDerivative V t (x t)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt-lieDerivative"
  (title := "Chain rule along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $I$ (\cref{def:continuousSystem-isTrajectoryOn}).
    Then for almost every $t$ in the interior of $I$, if $V$ is differentiable at $(t, x(t))$,
    \[
      \frac{d}{dt}\, V(t, x(t)) = \dot V(t, x(t))
    \]
    (\cref{def:continuousSystem-lieDerivative}). -/)
  (proof := /-- At almost every such $t$, $\dot x(t) = F(t, x(t))$
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}); apply the chain rule. -/)]
lemma IsTrajectoryOn.ae_hasDerivAt_lieDerivative (h : s.IsTrajectoryOn x I) :
    ∀ᵐ t, t ∈ interior I → DifferentiableAt ℝ (Function.uncurry V) (t, x t) →
      HasDerivAt (fun τ => V τ (x τ)) (s.lieDerivative V t (x t)) t := by
  filter_upwards [h.ae_hasDerivAt] with t ht hmem hV
  exact hasDerivWithinAt_univ.mp ((ht hmem).hasDerivWithinAt.hasDerivWithinAt_lieDerivative hV)

/-- **Derivative along a trajectory**: on a segment, at almost every time at which `V` is
differentiable along the trajectory, the derivative of `t ↦ V(t, x(t))` is
`s.lieDerivative V t (x t)`.  The form of the chain rule that the bounds below consume. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-ae-deriv-eq-lieDerivative"
  (title := "Derivative along a trajectory on a segment")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $V$ differentiable at $(t, x(t))$ for almost
    every $t \in (a, b)$.  Then for almost every $t \in (a, b)$ the derivative of
    $\tau \mapsto V(\tau, x(\tau))$ at $t$ is $\dot V(t, x(t))$
    (\cref{def:continuousSystem-lieDerivative}). -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt-lieDerivative}; the
    interior of $[a, b]$ is $(a, b)$. -/)]
lemma IsTrajectoryOn.ae_deriv_eq_lieDerivative (hx : s.IsTrajectoryOn x (Icc a b))
    (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry V) (t, x t)) :
    ∀ᵐ t, t ∈ Ioo a b → deriv (fun τ => V τ (x τ)) t = s.lieDerivative V t (x t) := by
  filter_upwards [hx.ae_hasDerivAt_lieDerivative (V := V), hVd] with t ht hVt hmem
  exact (ht (by rwa [interior_Icc]) (hVt hmem)).deriv

/-- A function `V(t, x)` locally Lipschitz on a set containing the graph of a trajectory on
`[a, b]` is absolutely continuous along it. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval-comp"
  (title := "Locally Lipschitz functions along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}), $a \le b$, and $V$ locally Lipschitz on a set
    containing $\{(t, x(t)) : t \in [a, b]\}$.  Then $t \mapsto V(t, x(t))$ is absolutely
    continuous on $[a, b]$. -/)
  (proof := /-- The graph $t \mapsto (t, x(t))$ is absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval},
    \cref{lem:absolutelyContinuousOnInterval-graph}); apply
    \cref{lem:locallyLipschitzOn-comp-absolutelyContinuousOnInterval}. -/)]
lemma IsTrajectoryOn.absolutelyContinuousOnInterval_comp (hx : s.IsTrajectoryOn x (Icc a b))
    (hab : a ≤ b) (hV : LocallyLipschitzOn S (Function.uncurry V))
    (hxS : ∀ t ∈ Icc a b, (t, x t) ∈ S) :
    AbsolutelyContinuousOnInterval (fun t => V t (x t)) a b :=
  hV.comp_absolutelyContinuousOnInterval (γ := fun t => (t, x t)) (by rwa [uIcc_of_le hab])
    (hx.absolutelyContinuousOnInterval (uIcc_of_le hab).subset).graph

/-- **Integrated Lyapunov inequality along a trajectory.**  If the derivative along the system is
at most `h t` at almost every time of `(a, b)`, then `V` increases by at most `∫ₐᵇ h`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le"
  (title := "Integrated Lyapunov inequality along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}), $a \le b$, and $V$ locally Lipschitz on a set
    containing $\{(t, x(t)) : t \in [a, b]\}$ and differentiable at $(t, x(t))$ for
    almost every $t \in (a, b)$.  If $\dot V(t, x(t)) \le h(t)$
    (\cref{def:continuousSystem-lieDerivative}) for almost every $t \in (a, b)$, with $h$
    integrable, then
    \[
      V(b, x(b)) - V(a, x(a)) \le \int_a^b h(t)\,\mathrm{d}t.
    \] -/)
  (proof := /-- $t \mapsto V(t, x(t))$ is absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval-comp}) with
    derivative $\dot V(t, x(t))$ almost everywhere
    (\cref{lem:continuousSystem-isTrajectoryOn-ae-deriv-eq-lieDerivative}); apply
    \cref{lem:absolutelyContinuousOnInterval-sub-le-integral-of-deriv-le}. -/)]
lemma IsTrajectoryOn.sub_le_integral_of_lieDerivative_le (hx : s.IsTrajectoryOn x (Icc a b))
    (hab : a ≤ b) (hV : LocallyLipschitzOn S (Function.uncurry V))
    (hxS : ∀ t ∈ Icc a b, (t, x t) ∈ S)
    (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry V) (t, x t)) {h : ℝ → ℝ}
    (hh : IntervalIntegrable h volume a b)
    (h_le : ∀ᵐ t, t ∈ Ioo a b → s.lieDerivative V t (x t) ≤ h t) :
    V b (x b) - V a (x a) ≤ ∫ t in a..b, h t := by
  refine (hx.absolutelyContinuousOnInterval_comp hab hV hxS).sub_le_integral_of_deriv_le hab hh ?_
  filter_upwards [hx.ae_deriv_eq_lieDerivative hVd, h_le] with t ht hle hmem
  exact (ht hmem).trans_le (hle hmem)

/-- **Nonpositive derivative along a trajectory**: if the derivative along the system is
nonpositive at almost every time of `(a, b)`, then `V` does not increase along the trajectory on
`[a, b]`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-antitoneOn-of-lieDerivative-nonpos"
  (title := "Nonpositive derivative along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $V$ locally Lipschitz on a set containing
    $\{(t, x(t)) : t \in [a, b]\}$ and differentiable at $(t, x(t))$ for almost every
    $t \in (a, b)$.  If
    $\dot V(t, x(t)) \le 0$ (\cref{def:continuousSystem-lieDerivative}) for almost every
    $t \in (a, b)$, then $t \mapsto V(t, x(t))$ is nonincreasing on $[a, b]$. -/)
  (proof := /-- As in
    \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le},
    with \cref{lem:absolutelyContinuousOnInterval-antitoneOn-of-deriv-nonpos}. -/)]
lemma IsTrajectoryOn.antitoneOn_of_lieDerivative_nonpos (hx : s.IsTrajectoryOn x (Icc a b))
    (hV : LocallyLipschitzOn S (Function.uncurry V)) (hxS : ∀ t ∈ Icc a b, (t, x t) ∈ S)
    (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry V) (t, x t))
    (h_nonpos : ∀ᵐ t, t ∈ Ioo a b → s.lieDerivative V t (x t) ≤ 0) :
    AntitoneOn (fun t => V t (x t)) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · exact fun _ hs _ _ _ => absurd (hs.1.trans hs.2) (not_le.2 hba)
  refine (hx.absolutelyContinuousOnInterval_comp hab hV hxS).antitoneOn_of_deriv_nonpos ?_
  filter_upwards [hx.ae_deriv_eq_lieDerivative hVd, h_nonpos] with t ht hle hmem
  exact (ht hmem).trans_le (hle hmem)

/-- **Level form**: if the derivative along the system is nonpositive at almost every time of
`(a, b)` at which `V` exceeds the level `η`, then `V` never exceeds `max (V a (x a)) η` along the
trajectory on `[a, b]`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-le-max-of-lieDerivative-nonpos"
  (title := "Nonpositive derivative above a level, along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}) and $V$ locally Lipschitz on a set containing
    $\{(t, x(t)) : t \in [a, b]\}$ and differentiable at $(t, x(t))$ for almost every
    $t \in (a, b)$.  If
    $\dot V(t, x(t)) \le 0$ (\cref{def:continuousSystem-lieDerivative}) for almost every
    $t \in (a, b)$ with $V(t, x(t)) > \eta$, then
    $V(t, x(t)) \le \max\{V(a, x(a)), \eta\}$ for all $t \in [a, b]$. -/)
  (proof := /-- As in
    \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le},
    with \cref{lem:absolutelyContinuousOnInterval-le-max-of-deriv-nonpos}. -/)]
lemma IsTrajectoryOn.le_max_of_lieDerivative_nonpos (hx : s.IsTrajectoryOn x (Icc a b))
    (hV : LocallyLipschitzOn S (Function.uncurry V)) (hxS : ∀ t ∈ Icc a b, (t, x t) ∈ S)
    (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry V) (t, x t)) {η : ℝ}
    (h_dec : ∀ᵐ t, t ∈ Ioo a b → η < V t (x t) → s.lieDerivative V t (x t) ≤ 0) :
    ∀ t ∈ Icc a b, V t (x t) ≤ max (V a (x a)) η := by
  intro t ht
  refine (hx.absolutelyContinuousOnInterval_comp (ht.1.trans ht.2) hV hxS
    ).le_max_of_deriv_nonpos ?_ t ht
  filter_upwards [hx.ae_deriv_eq_lieDerivative hVd, h_dec] with t ht hle hmem hη
  exact (ht hmem).trans_le (hle hmem hη)

/-- **Exponential decay along a trajectory**: if the derivative along the system is at most
`-c V` at almost every time of `(a, b)`, then `V(t, x(t)) ≤ V(a, x(a)) e^{-c(t - a)}` on
`[a, b]`.  With `c < 0` this is a growth bound. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-le-mul-exp-of-lieDerivative-le"
  (title := "Exponential bound along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}), $V$ locally Lipschitz on a set containing
    $\{(t, x(t)) : t \in [a, b]\}$ and differentiable at $(t, x(t))$ for almost every
    $t \in (a, b)$, and $c \in \mathbb{R}$.  If $\dot V(t, x(t)) \le -c\, V(t, x(t))$
    (\cref{def:continuousSystem-lieDerivative}) for almost every $t \in (a, b)$, then
    $V(t, x(t)) \le V(a, x(a))\, e^{-c(t - a)}$ for all $t \in [a, b]$. -/)
  (proof := /-- As in
    \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le},
    with \cref{lem:absolutelyContinuousOnInterval-le-mul-exp-of-deriv-le}. -/)]
lemma IsTrajectoryOn.le_mul_exp_of_lieDerivative_le (hx : s.IsTrajectoryOn x (Icc a b))
    (hV : LocallyLipschitzOn S (Function.uncurry V)) (hxS : ∀ t ∈ Icc a b, (t, x t) ∈ S)
    (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (Function.uncurry V) (t, x t)) {c : ℝ}
    (h_rate : ∀ᵐ t, t ∈ Ioo a b → s.lieDerivative V t (x t) ≤ -c * V t (x t)) :
    ∀ t ∈ Icc a b, V t (x t) ≤ V a (x a) * Real.exp (-c * (t - a)) := by
  intro t ht
  refine (hx.absolutelyContinuousOnInterval_comp (ht.1.trans ht.2) hV hxS
    ).le_mul_exp_of_deriv_le ?_ t ht
  filter_upwards [hx.ae_deriv_eq_lieDerivative hVd, h_rate] with t ht hle hmem
  exact (ht hmem).trans_le (hle hmem)

/-- **Integrated Lyapunov inequality, time-invariant form.**  For `V : E → ℝ` locally Lipschitz on
a set containing the trajectory, a bound `DV(x(t)) F(t, x(t)) ≤ h t` at almost every time of
`(a, b)` integrates to `V(x(b)) - V(x(a)) ≤ ∫ₐᵇ h`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-fderiv-le"
  (title := "Integrated Lyapunov inequality, time-invariant function")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}), $a \le b$, with values in $D$ on $[a, b]$, and
    $V : E \to \mathbb{R}$ locally Lipschitz on $D$ and differentiable at $x(t)$ for almost every
    $t \in (a, b)$.  If $DV(x(t))\, F(t, x(t)) \le h(t)$ for almost every $t \in (a, b)$,
    with $h$ integrable, then
    \[
      V(x(b)) - V(x(a)) \le \int_a^b h(t)\,\mathrm{d}t.
    \] -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-lieDerivative-le}
    for $(t, x) \mapsto V(x)$, which is locally Lipschitz
    (\cref{lem:locallyLipschitzOn-comp-snd}) and whose derivative along the system is
    $DV(x)\, F(t, x)$ (\cref{lem:lieDerivative-const}). -/)]
lemma IsTrajectoryOn.sub_le_integral_of_fderiv_le {V : E → ℝ} {D : Set E}
    (hx : s.IsTrajectoryOn x (Icc a b)) (hab : a ≤ b) (hV : LocallyLipschitzOn D V)
    (hxD : ∀ t ∈ Icc a b, x t ∈ D) (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ V (x t))
    {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a b)
    (h_le : ∀ᵐ t, t ∈ Ioo a b → fderiv ℝ V (x t) (s.vectorField t (x t)) ≤ h t) :
    V (x b) - V (x a) ≤ ∫ t in a..b, h t :=
  hx.sub_le_integral_of_lieDerivative_le (V := fun _ => V) hab hV.comp_snd hxD
    (hVd.mono fun t ht hmem => (ht hmem).comp (t, x t) differentiableAt_snd) hh (by
      filter_upwards [hVd, h_le] with t hVt hle hmem
      exact (lieDerivative_const (hVt hmem)).trans_le (hle hmem))

/-- **Nonpositive derivative along a trajectory, time-invariant form.**  For `V : E → ℝ` locally
Lipschitz on a set containing the trajectory, if `DV(x(t)) F(t, x(t)) ≤ 0` at almost every
time of `(a, b)`, then `V` does not increase along the trajectory on `[a, b]`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-antitoneOn-of-fderiv-nonpos"
  (title := "Nonpositive derivative along a trajectory, time-invariant function")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $D$ on $[a, b]$, and
    $V : E \to \mathbb{R}$ locally Lipschitz on $D$ and differentiable at $x(t)$ for almost every
    $t \in (a, b)$.  If $DV(x(t))\, F(t, x(t)) \le 0$ for almost every $t \in (a, b)$,
    then $t \mapsto V(x(t))$ is nonincreasing on $[a, b]$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-antitoneOn-of-lieDerivative-nonpos}
    for $(t, x) \mapsto V(x)$, as in
    \cref{lem:continuousSystem-isTrajectoryOn-sub-le-integral-of-fderiv-le}. -/)]
lemma IsTrajectoryOn.antitoneOn_of_fderiv_nonpos {V : E → ℝ} {D : Set E}
    (hx : s.IsTrajectoryOn x (Icc a b)) (hV : LocallyLipschitzOn D V)
    (hxD : ∀ t ∈ Icc a b, x t ∈ D) (hVd : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ V (x t))
    (h_nonpos : ∀ᵐ t, t ∈ Ioo a b → fderiv ℝ V (x t) (s.vectorField t (x t)) ≤ 0) :
    AntitoneOn (fun t => V (x t)) (Icc a b) :=
  hx.antitoneOn_of_lieDerivative_nonpos (V := fun _ => V) hV.comp_snd hxD
    (hVd.mono fun t ht hmem => (ht hmem).comp (t, x t) differentiableAt_snd) (by
      filter_upwards [hVd, h_nonpos] with t hVt hle hmem
      exact (lieDerivative_const (hVt hmem)).trans_le (hle hmem))

end AlongTrajectory

/-! ### Well-posedness

Solutions here are trajectories in the sense of Carathéodory (`IsTrajectoryOn`), so existence,
uniqueness and completeness are statements about absolutely continuous solutions, classical or
not. -/

/-- Every solution segment starting at time `t₀` in the set `S` extends to a solution on
`[t₀, ∞)`: such solutions do not escape in finite time.

Forward completeness is kept apart from the notions that need it.  Statements about limits as
`t → ∞` quantify over solutions on `[t₀, ∞)`, and without it a solution that escapes in finite
time would be silently left out of them. -/
@[blueprint "def:continuousSystem-isForwardCompleteOn"
  (title := "Forward completeness from a set")
  (statement := /-- A system with no controls is \emph{forward complete} from a set $S$ at time
    $t_0$ when every trajectory on a segment $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in S$ agrees on that segment with
    a trajectory on $[t_0, \infty)$. -/)]
def IsForwardCompleteOn (s : ContinuousSystem E Unit) (t₀ : ℝ) (S : Set E) : Prop :=
  ∀ (t₁ : ℝ) (x : ℝ → E), t₀ ≤ t₁ → s.IsTrajectoryOn x (Set.Icc t₀ t₁) → x t₀ ∈ S →
    ∃ y : ℝ → E, s.IsTrajectoryOn y (Set.Ici t₀) ∧ Set.EqOn y x (Set.Icc t₀ t₁)

/-- Every solution segment, from any initial time and state, extends to a solution on
`[t₀, ∞)`. -/
@[blueprint "def:continuousSystem-isForwardComplete"
  (title := "Forward completeness")
  (statement := /-- A system with no controls is \emph{forward complete} when it is forward
    complete (\cref{def:continuousSystem-isForwardCompleteOn}) from every state at every initial
    time. -/)]
def IsForwardComplete (s : ContinuousSystem E Unit) : Prop :=
  ∀ t₀ : ℝ, s.IsForwardCompleteOn t₀ Set.univ

/-- **Solutions from a forward complete set exist for all forward time**: if the system is
forward complete from `S` at time `t₀`, from every `p ∈ S` there is a trajectory on `[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-exists-isTrajectoryOn"
  (title := "Solutions from a forward complete set exist for all forward time")
  (latexEnv := "lemma")
  (statement := /-- If the system is forward complete from $S$ at time $t_0$
    (\cref{def:continuousSystem-isForwardCompleteOn}), then for every $p \in S$ there is a
    trajectory $y$ on $[t_0, \infty)$ (\cref{def:continuousSystem-isTrajectoryOn}) with
    $y(t_0) = p$. -/)
  (proof := /-- The constant map at $p$ is a trajectory on $[t_0, t_0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-of-subsingleton}); forward completeness extends
    it to $[t_0, \infty)$. -/)]
lemma IsForwardCompleteOn.exists_isTrajectoryOn {t₀ : ℝ} {S : Set E} {p : E}
    (h : s.IsForwardCompleteOn t₀ S)
    (hp : p ∈ S) :
    ∃ y : ℝ → E, s.IsTrajectoryOn y (Set.Ici t₀) ∧ y t₀ = p := by
  obtain ⟨y, hy, hyp⟩ := h t₀ (fun _ => p) le_rfl
    (isTrajectoryOn_of_subsingleton (Set.subsingleton_Icc_of_ge le_rfl)) hp
  exact ⟨y, hy, hyp ⟨le_rfl, le_rfl⟩⟩

/-- Solutions are *unique* forward in time in the set `D`: two solution segments on `[t₀, t₁]`
that stay in `D` and agree at `t₀` agree on the whole segment.

This is the uniqueness that a vector field locally Lipschitz on an open set `D` gives.
`HasUniqueSolutions` is the case `D = univ`. -/
@[blueprint "def:continuousSystem-hasUniqueSolutionsOn"
  (title := "Uniqueness of solutions on a region")
  (statement := /-- A system with no controls has \emph{unique solutions} in a set $D$ when any
    two trajectories on a segment $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) that stay in $D$ and agree at $t_0$ agree on
    all of $[t_0, t_1]$. -/)]
def HasUniqueSolutionsOn (s : ContinuousSystem E Unit) (D : Set E) : Prop :=
  ∀ (t₀ t₁ : ℝ) (x y : ℝ → E), s.IsTrajectoryOn x (Set.Icc t₀ t₁) →
    s.IsTrajectoryOn y (Set.Icc t₀ t₁) → Set.MapsTo x (Set.Icc t₀ t₁) D →
    Set.MapsTo y (Set.Icc t₀ t₁) D → x t₀ = y t₀ → Set.EqOn x y (Set.Icc t₀ t₁)

/-- Solutions are *unique* forward in time: two solution segments on `[t₀, t₁]` that agree at
`t₀` agree on the whole segment.  This is `HasUniqueSolutionsOn` with `D = univ`.

Kept apart from the stability notions, which quantify over every solution and so need no
uniqueness: theorems that use it assume it.  Uniqueness is among all trajectories, classical or
not: for a continuous field, a classical solution is then unique among all trajectories. -/
@[blueprint "def:continuousSystem-hasUniqueSolutions"
  (title := "Uniqueness of solutions")
  (statement := /-- A system with no controls has \emph{unique solutions} when it has unique
    solutions on all of $E$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}). -/)]
abbrev HasUniqueSolutions (s : ContinuousSystem E Unit) : Prop :=
  s.HasUniqueSolutionsOn Set.univ

/-- **Grönwall separation of trajectories, with a time-varying rate.**  If `x ↦ F(t, x)` is
`K(t)`-Lipschitz on a set `S` for every `t ∈ (t₀, t₁)`, with `K` integrable on `[t₀, t₁]`, two
trajectories on `[t₀, t₁]` that stay in `S` satisfy
`‖x(t) - y(t)‖ ≤ ‖x(t₀) - y(t₀)‖ exp (∫ K)`, the integral running from `t₀` to `t`. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp-integral"
  (title := "Grönwall separation of trajectories with a time-varying rate")
  (statement := /-- Let $K$ be integrable on $[t_0, t_1]$ and $x \mapsto F(t, x)$ be
    $K(t)$-Lipschitz on a set $S$ for every $t \in (t_0, t_1)$.  If $x, y$ are trajectories on
    $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) that stay in $S$, then
    \[
      \|x(t) - y(t)\| \le \|x(t_0) - y(t_0)\|\,
        \exp\Bigl(\int_{t_0}^{t} K(\tau)\,\mathrm{d}\tau\Bigr)
      \qquad \forall\, t \in [t_0, t_1].
    \] -/)
  (proof := /-- Both are integral solutions on $[t_0, t_1]$
    (\cref{thm:continuousSystem-isTrajectoryOn-Icc-iff-isIntegralSolution}), and since both stay
    in $S$, the Lipschitz bound is the hypothesis of
    \cref{thm:isIntegralSolution-norm-sub-le-mul-exp-integral}. -/)]
theorem IsTrajectoryOn.dist_le_mul_exp_integral {K : ℝ → NNReal} {t₀ t₁ : ℝ} {S : Set E}
    (hK : IntervalIntegrable (fun t => (K t : ℝ)) volume t₀ t₁)
    (hx : s.IsTrajectoryOn x (Icc t₀ t₁)) (hy : s.IsTrajectoryOn y (Icc t₀ t₁))
    (hL : ∀ t ∈ Ioo t₀ t₁, LipschitzOnWith (K t) (s.vectorField t) S)
    (hxS : MapsTo x (Icc t₀ t₁) S) (hyS : MapsTo y (Icc t₀ t₁) S) :
    ∀ t ∈ Icc t₀ t₁, dist (x t) (y t) ≤ dist (x t₀) (y t₀) * Real.exp (∫ τ in t₀..t, K τ) := by
  intro t ht
  have hle := ht.1.trans ht.2
  simpa only [dist_eq_norm] using IsIntegralSolution.norm_sub_le_mul_exp_integral hK
    ((isTrajectoryOn_Icc_iff_isIntegralSolution hle).1 hx)
    ((isTrajectoryOn_Icc_iff_isIntegralSolution hle).1 hy)
    (fun r hr => (hL r hr).norm_sub_le (hxS (Ioo_subset_Icc_self hr))
      (hyS (Ioo_subset_Icc_self hr))) t ht

/-- **Grönwall separation of trajectories.**  If `x ↦ F(t, x)` is `K`-Lipschitz on a set
`S` for every `t ∈ (t₀, t₁)`, two trajectories on `[t₀, t₁]` that stay in `S` separate at most
exponentially: `‖x(t) - y(t)‖ ≤ ‖x(t₀) - y(t₀)‖ e^{K(t - t₀)}`.  No regularity in time is
assumed; `S = univ` is the globally Lipschitz case.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), continuous dependence on initial conditions, in
the unperturbed case. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp"
  (title := "Grönwall separation of trajectories")
  (statement := /-- If $x \mapsto F(t, x)$ is $K$-Lipschitz on a set $S$ for every
    $t \in (t_0, t_1)$ and $x, y$ are trajectories on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) that stay in $S$, then
    \[
      \|x(t) - y(t)\| \le \|x(t_0) - y(t_0)\|\,e^{K(t - t_0)} \qquad \forall\, t \in [t_0, t_1].
    \]

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), continuous dependence on initial
    conditions, in the unperturbed case. -/)
  (proof := /-- \cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp-integral} with a constant
    rate. -/)]
theorem IsTrajectoryOn.dist_le_mul_exp {K : NNReal} {t₀ t₁ : ℝ} {S : Set E}
    (hx : s.IsTrajectoryOn x (Icc t₀ t₁)) (hy : s.IsTrajectoryOn y (Icc t₀ t₁))
    (hL : ∀ t ∈ Ioo t₀ t₁, LipschitzOnWith K (s.vectorField t) S)
    (hxS : MapsTo x (Icc t₀ t₁) S) (hyS : MapsTo y (Icc t₀ t₁) S) :
    ∀ t ∈ Icc t₀ t₁, dist (x t) (y t) ≤ dist (x t₀) (y t₀) * Real.exp (K * (t - t₀)) :=
  fun t ht => by
    simpa [mul_comm (K : ℝ)] using
      hx.dist_le_mul_exp_integral (K := fun _ => K) intervalIntegrable_const hy hL hxS hyS t ht

/-- **Locally Lipschitz systems have unique solutions on a region.**  If every point of `D` has a
neighbourhood within `D` on which `x ↦ F(t, x)` is Lipschitz, with a constant uniform in
`t`, solutions are unique in `D`.  `D` need not be open.

For a time-invariant field `f`, the hypothesis is exactly `LocallyLipschitzOn D f`.  The constant
is uniform in `t` because no regularity in time is assumed: a constant varying with `t` need not
be integrable along a trajectory, as Grönwall's inequality requires. -/
@[blueprint "thm:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn"
  (title := "Locally Lipschitz systems have unique solutions on a region")
  (statement := /-- If every $p \in D$ has a neighbourhood $V$ within $D$ and a constant $K$ such
    that $x \mapsto F(t, x)$ is $K$-Lipschitz on $V$ for every $t$, the system has unique
    solutions in $D$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}). -/)
  (proof := /-- Let $x, y$ be trajectories on $[t_0, t_1]$ that stay in $D$ and agree at $t_0$.
    The set of times in $[t_0, t_1]$ at which they agree contains $t_0$ and is closed, since
    trajectories are continuous.  Let $\tau < t_1$ be such a time, $p = x(\tau) = y(\tau)$, and
    $K$, $V$ as in the hypothesis.  Both trajectories are continuous and stay in $D$, so on some
    $[\tau, \tau + \varepsilon]$ both lie in $V$, where Gr\"onwall separation
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) with $S = V$ gives $x = y$.  So
    the set contains a right neighbourhood of each of its points below $t_1$, and is all of
    $[t_0, t_1]$. -/)]
theorem hasUniqueSolutionsOn_of_locallyLipschitzOn {D : Set E}
    (hL : ∀ x ∈ D, ∃ K : NNReal, ∃ V ∈ 𝓝[D] x, ∀ t, LipschitzOnWith K (s.vectorField t) V) :
    s.HasUniqueSolutionsOn D := by
  intro t₀ t₁ x y hx hy hxD hyD h₀
  have hxc := hx.continuousOn ordConnected_Icc
  have hyc := hy.continuousOn ordConnected_Icc
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {t | x t = y t}) ?_ h₀ ?_
  · rw [inter_comm]
    exact (hxc.prodMk hyc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
  rintro τ ⟨hτ : x τ = y τ, hτI⟩
  obtain ⟨K, V, hV, hKV⟩ := hL (x τ) (hxD (Ico_subset_Icc_self hτI))
  have hI : Icc t₀ t₁ ∈ 𝓝[≥] τ := Icc_mem_nhdsGE_of_mem hτI
  -- a trajectory through `x τ` at `τ` stays in `V` for a while
  have hstay : ∀ z : ℝ → E, ContinuousOn z (Icc t₀ t₁) → MapsTo z (Icc t₀ t₁) D →
      z τ = x τ → z ⁻¹' V ∈ 𝓝[≥] τ := fun z hzc hzD hz =>
    tendsto_nhdsWithin_iff.2 ⟨by
      rw [← hz]; exact (hzc τ (Ico_subset_Icc_self hτI)).mono_of_mem_nhdsWithin hI,
      Filter.mem_of_superset hI hzD⟩ hV
  obtain ⟨b, hτb, hb⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (Filter.inter_mem hI (Filter.inter_mem (hstay x hxc hxD rfl) (hstay y hyc hyD hτ.symm)))
  have hsub : Icc τ b ⊆ Icc t₀ t₁ := fun r hr => (hb hr).1
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT hτb) fun r hr => dist_le_zero.mp ?_
  simpa [hτ] using IsTrajectoryOn.dist_le_mul_exp (hx.mono hsub) (hy.mono hsub)
    (fun t _ => hKV t) (fun r hr => (hb hr).2.1) (fun r hr => (hb hr).2.2) r
    (Ioo_subset_Icc_self hr)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- **A continuous time-invariant field is jointly continuous**: if `f` is continuous, the field
`(t, x) ↦ f(x)` of the system `ẋ = f(x)` is continuous. -/
@[blueprint "lem:continuousSystem-continuous-uncurry-vectorField-of-autonomousTI"
  (title := "A continuous time-invariant field is jointly continuous")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is continuous, the vector field $(t, x) \mapsto f(x)$
    (\cref{def:continuousSystem-vectorField}) of the system $\dot x = f(x)$
    (\cref{def:continuousSystem-autonomousTI}) is continuous. -/)
  (proof := /-- It is $f$ composed with the projection $(t, x) \mapsto x$. -/)]
lemma continuous_uncurry_vectorField_of_autonomousTI {f : E → E} (hf : Continuous f) :
    Continuous (Function.uncurry (autonomousTI f).vectorField) := by
  rw [autonomousTI_eq_autonomousTV, vectorField_autonomousTV]
  change Continuous fun q : ℝ × E => f q.2
  exact hf.comp continuous_snd

/-- **Time-invariant locally Lipschitz systems have unique solutions on a region.**  If `f` is
locally Lipschitz on `D`, solutions of `ẋ = f(x)` are unique in `D`.  `D` need not be open. -/
@[blueprint "lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI"
  (title := "Time-invariant locally Lipschitz systems have unique solutions on a region")
  (latexEnv := "lemma")
  (statement := /-- If $f$ is locally Lipschitz on $D$, the system $\dot x = f(x)$
    (\cref{def:continuousSystem-autonomousTI}) has unique solutions in $D$
    (\cref{def:continuousSystem-hasUniqueSolutionsOn}). -/)
  (proof := /-- The field does not depend on $t$, so the Lipschitz constant of $f$ near a point is
    uniform in $t$: this is
    \cref{thm:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn}. -/)]
theorem hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI
    {f : E → E}
    {D : Set E}
    (hf : LocallyLipschitzOn D f) :
    (autonomousTI f).HasUniqueSolutionsOn D :=
  hasUniqueSolutionsOn_of_locallyLipschitzOn fun y hy => by
    obtain ⟨K, V, hV, hKV⟩ := hf hy
    exact ⟨K, V, hV, fun _ => by rw [vectorField_autonomousTI]; exact hKV⟩

/-- **Uniqueness backward in time at an equilibrium**: for the system `ẋ = f(x)` with `f` locally
Lipschitz, a trajectory on `[a, b]` that is at an equilibrium `p`, `f(p) = 0`, at time `b` was at
`p` on all of `[a, b]`.  A trajectory that does not start at an equilibrium never reaches one. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-eqOn-const-of-eq-equilibrium"
  (title := "A trajectory that reaches an equilibrium was there all along")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ be locally Lipschitz with $f(p) = 0$.  If $x$ is a trajectory
    (\cref{def:continuousSystem-isTrajectoryOn}) of $\dot x = f(x)$
    (\cref{def:continuousSystem-autonomousTI}) on $[a, b]$ with $x(b) = p$, then $x(t) = p$ for
    every $t \in [a, b]$. -/)
  (proof := /-- The field is continuous, so $x$ is a classical solution
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}), and so is
    the constant $p$.  On the compact set $\{p\} \cup x([a, b])$ the locally Lipschitz $f$ is
    Lipschitz, and Gr\"onwall's uniqueness estimate, run backward in time from $b$, where the two
    solutions agree, gives $x = p$ on $[a, b]$. -/)]
theorem IsTrajectoryOn.eqOn_const_of_eq_equilibrium {f : E → E} {p : E} {a b : ℝ}
    (hf : LocallyLipschitz f)
    (hp : f p = 0)
    (hx : (autonomousTI f).IsTrajectoryOn x (Icc a b))
    (hxb : x b = p) :
    EqOn x (fun _ => p) (Icc a b) := by
  have hxc := hx.continuousOn ordConnected_Icc
  -- `f` is Lipschitz on the compact set `{p} ∪ x([a, b])`, which holds both solutions
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hxc).insert p)
  -- `x` is a classical solution, from the left at every `t ∈ (a, b]`
  have hcurve := (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous
    (continuous_uncurry_vectorField_of_autonomousTI hf.continuous) ordConnected_Icc).1 hx
  refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (fun _ _ => hK) hxc
    (fun t ht => ?_) (fun t ht => subset_insert _ _ ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
    continuousOn_const (fun t _ => by simpa [hp] using hasDerivWithinAt_const t (Iic t) p)
    (fun _ _ => mem_insert _ _) hxb
  simpa only [vectorField_autonomousTI] using
    (hcurve t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsLE ht.1) (Icc_subset_Icc_right ht.2))

/-- **Lipschitz right-hand sides have unique solutions.**  If `x ↦ F(t, x)` is
`K`-Lipschitz for every `t`, solutions are unique forward in time.  No regularity in time is
assumed. -/
@[blueprint "thm:continuousSystem-hasUniqueSolutions-of-lipschitz"
  (title := "Lipschitz systems have unique solutions")
  (statement := /-- If $x \mapsto F(t, x)$ is $K$-Lipschitz for every $t$, the system has
    unique solutions (\cref{def:continuousSystem-hasUniqueSolutions}). -/)
  (proof := /-- The case $D = E$ of
    \cref{thm:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn}, with $V = E$ for
    every point. -/)]
theorem hasUniqueSolutions_of_lipschitz {K : NNReal}
    (hL : ∀ t, LipschitzWith K (s.vectorField t)) : s.HasUniqueSolutions :=
  hasUniqueSolutionsOn_of_locallyLipschitzOn fun _ _ =>
    ⟨K, univ, Filter.univ_mem, fun t => (hL t).lipschitzOnWith⟩

/-- **Globally Lipschitz systems are forward complete.**  If `(t, x) ↦ F(t, x)` is
continuous and `K`-Lipschitz in `x` uniformly in `t`, every trajectory segment extends to
`[t₀, ∞)`.

Global Lipschitz is what rules out escape in finite time here; a local Lipschitz condition
alone does not (`ẋ = x²`). -/
@[blueprint "thm:continuousSystem-isForwardComplete-of-lipschitz"
  (title := "Globally Lipschitz systems are forward complete")
  (statement := /-- If $(t, x) \mapsto F(t, x)$ is continuous and $K$-Lipschitz in $x$
    uniformly in $t$, the system is forward complete
    (\cref{def:continuousSystem-isForwardComplete}). -/)
  (proof := /-- From the endpoint $x(t_0)$ of a segment, Picard--Lindel\"of gives a classical
    solution on $[t_0, \infty)$ (\cref{thm:exists-isIntegralCurveOn-Ici}), which is a trajectory
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}) and agrees
    with the segment by uniqueness
    (\cref{thm:continuousSystem-hasUniqueSolutions-of-lipschitz}). -/)]
theorem isForwardComplete_of_lipschitz {K : NNReal}
    (hF : Continuous (Function.uncurry s.vectorField))
    (hL : ∀ t, LipschitzWith K (s.vectorField t)) : s.IsForwardComplete := by
  intro t₀ t₁ x _ hx _
  obtain ⟨y, hy₀, hy, -⟩ := exists_isIntegralCurveOn_Ici hF hL t₀ (x t₀)
  have hy' : s.IsTrajectoryOn y (Ici t₀) :=
    (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF ordConnected_Ici).2 hy
  exact ⟨y, hy', hasUniqueSolutions_of_lipschitz hL t₀ t₁ y x (hy'.mono Icc_subset_Ici_self) hx
    (mapsTo_univ _ _) (mapsTo_univ _ _) hy₀⟩

/-- **Continuation from an a priori bound**: if solutions cannot escape to infinity in finite
time, they exist for all time.

Let `(t, x) ↦ F(t, x)`, on a finite-dimensional `E`, be continuous on `[t₀, ∞) × E`.  If,
for every `x₀ ∈ S` and every horizon `T`, the trajectory segments from `x₀` at `t₀` that end
before `T` all stay in one compact set `K_T`, the system is forward complete from `S` at `t₀`.

The compact set may grow with the horizon, so unbounded solutions are covered: `ẋ = x` has
`x(t) = x₀ e^{t - t₀}`, which stays in the ball of radius `‖x₀‖ e^{T - t₀}` up to time `T`.  Why
it holds: continuity gives local solutions (Peano); up to time `T` the field is bounded near
`K_T`, so every extension step can be taken with one length `δ`, and a trajectory cannot stall
before `T`.  No uniqueness is assumed: each segment is extended on its own. -/
@[blueprint "thm:continuousSystem-isForwardCompleteOn-of-forall-mapsTo-isCompact"
  (title := "Continuation of solutions from an a priori bound")
  (statement := /-- Let $E$ be finite-dimensional and $(t, x) \mapsto F(t, x)$
    continuous on $[t_0, \infty) \times E$.  Suppose that for every $x_0 \in S$ and every $T$
    there is a compact $K \subseteq E$ containing every trajectory on a segment $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $t_1 \le T$ and $x(t_0) = x_0$.  Then the
    system is forward complete from $S$ at $t_0$
    (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- Let $x$ be a trajectory on $[t_0, t_1]$ with $x(t_0) = x_0 \in S$.  First, for
    $c \le T$, a trajectory from $x_0$ on $[t_0, c]$ extends to one on $[t_0, T]$.  Let $K$ be
    the compact set for $x_0$ and $T$, and $M \ge 0$ a bound for $\|F\|$ on the compact set
    $[t_0, T + 1] \times \{y : d(y, K) \le 1\}$; put $\delta = \min(1, 1/(M+1))$.  A
    trajectory from $x_0$ on $[t_0, e]$ with $e \le T$ ends at a point $x(e) \in K$, so $\|F\| \le
    M$ on $[e, e + 1] \times \bar B(x(e), 1)$, and
    \cref{thm:exists-isIntegralCurveOn-Icc-of-norm-le} gives a solution from $x(e)$ on
    $[e, e + \delta]$; it is a trajectory
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}), and
    appended to the first (\cref{lem:continuousSystem-isTrajectoryOn-glue-Icc}) it extends it to
    $[t_0, e + \delta]$.  Finitely many such steps reach $T$.

    Applying this with $c = t_1 + k$ and $T = t_1 + k + 1$ for $k = 0, 1, 2, \dots$ gives
    trajectories $y_k$ on $[t_0, t_1 + k]$, with $y_0 = x$ and each $y_{k+1}$ extending $y_k$.
    The map equal to $y_k$ on $[t_0, t_1 + k]$ for every $k$ is a trajectory on $[t_0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-Ici-iff}) that extends $x$. -/)]
theorem isForwardCompleteOn_of_forall_mapsTo_isCompact [FiniteDimensional ℝ E]
    {t₀ : ℝ}
    (hF : ContinuousOn (Function.uncurry s.vectorField) (Ici t₀ ×ˢ univ))
    {S : Set E}
    (hbound : ∀ x₀ ∈ S, ∀ T, ∃ K, IsCompact K ∧ ∀ t₁ ≤ T, ∀ x : ℝ → E,
      s.IsTrajectoryOn x (Icc t₀ t₁) → x t₀ = x₀ → MapsTo x (Icc t₀ t₁) K) :
    s.IsForwardCompleteOn t₀ S := by
  intro t₁ x ht₁ hx hx₀
  -- A trajectory from `x t₀` on `[t₀, c]` with `c ≤ T` extends to one on `[t₀, T]`.
  have hreach : ∀ c T, t₀ ≤ c → c ≤ T → ∀ y : ℝ → E, s.IsTrajectoryOn y (Icc t₀ c) →
      y t₀ = x t₀ → ∃ z : ℝ → E, s.IsTrajectoryOn z (Icc t₀ T) ∧ z t₀ = x t₀ ∧
        EqOn z y (Icc t₀ c) := by
    intro c T htc hcT y hy hy₀
    obtain ⟨K, hK, hKT⟩ := hbound (x t₀) hx₀ T
    -- `‖F‖ ≤ M` on `[t₀, T + 1] × cthickening 1 K`, and the step `δ` this bound allows
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀) (b := T + 1)).prod (hK.cthickening (r := 1))
      |>.exists_bound_of_continuousOn (hF.mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    set δ := min 1 (1 / (max M 0 + 1))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    -- one step: a trajectory from `x t₀` on `[t₀, e]` with `e ≤ T` extends to `[t₀, e + δ]`
    have hstep : ∀ e, t₀ ≤ e → e ≤ T → ∀ z : ℝ → E, s.IsTrajectoryOn z (Icc t₀ e) →
        z t₀ = x t₀ → ∃ w : ℝ → E, s.IsTrajectoryOn w (Icc t₀ (e + δ)) ∧
          EqOn w z (Icc t₀ e) := by
      intro e hte heT z hz hz₀
      -- it ends in `K`; Peano's theorem from its endpoint, on `[e, e + 1] × B̄(z e, 1)`
      have hzK : z e ∈ K := hKT e heT z hz hz₀ (right_mem_Icc.2 hte)
      obtain ⟨α, hα₀, hα⟩ := exists_isIntegralCurveOn_Icc_of_norm_le (f := s.vectorField)
        one_pos (hF.mono (prod_mono (fun t ht => hte.trans ht.1) (subset_univ _))) fun t ht w hw =>
          (hM (t, w) ⟨⟨hte.trans ht.1, by linarith [ht.2]⟩,
            Metric.mem_cthickening_of_dist_le w (z e) 1 K hzK (Metric.mem_closedBall.1 hw)⟩).trans
            (le_max_left M 0)
      -- the solution is a trajectory: the field is continuous along it
      have hαtraj : s.IsTrajectoryOn α (Icc e (e + δ)) :=
        (isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Icc (hF.comp
          (continuousOn_id.prodMk hα.continuousOn)
          fun t ht => ⟨hte.trans ht.1, mem_univ _⟩)).2 hα
      refine ⟨fun t => if t ≤ e then z t else α t,
        (hz.congr fun t ht => ?_).glue_Icc (hαtraj.congr fun t ht => ?_),
        fun t ht => by simp [ht.2]⟩
      · simp [ht.2]
      · rcases ht.1.eq_or_lt with rfl | het
        · simp [hα₀]
        · simp [not_le.2 het]
    -- `m` steps reach `min (c + m δ) T`
    have hchain : ∀ m : ℕ, ∃ z : ℝ → E, s.IsTrajectoryOn z (Icc t₀ (min (c + m * δ) T)) ∧
        z t₀ = x t₀ ∧ EqOn z y (Icc t₀ c) := by
      intro m
      induction m with
      | zero => exact ⟨y, by simpa [min_eq_left hcT] using hy, hy₀, fun _ _ => rfl⟩
      | succ m ih =>
        obtain ⟨z, hz, hz₀, hzy⟩ := ih
        have hc : c ≤ min (c + m * δ) T :=
          le_min (le_add_of_nonneg_right (mul_nonneg m.cast_nonneg hδ.le)) hcT
        obtain ⟨w, hw, hwz⟩ := hstep _ (htc.trans hc) (min_le_right _ _) z hz hz₀
        refine ⟨w, hw.mono (Icc_subset_Icc_right ?_),
          (hwz (left_mem_Icc.2 (htc.trans hc))).trans hz₀,
          fun t ht => (hwz ⟨ht.1, ht.2.trans hc⟩).trans (hzy ht)⟩
        calc min (c + (m + 1 : ℕ) * δ) T ≤ min (c + m * δ + δ) (T + δ) :=
              min_le_min (by push_cast; linarith) (by linarith)
          _ = min (c + m * δ) T + δ := min_add_add_right _ _ _
    obtain ⟨m, hm⟩ := exists_nat_ge ((T - c) / δ)
    obtain ⟨z, hz, hz₀, hzy⟩ := hchain m
    rw [div_le_iff₀ hδ] at hm
    rw [min_eq_right (by linarith)] at hz
    exact ⟨z, hz, hz₀, hzy⟩
  -- Extending `[t₀, t₁ + k]` to `[t₀, t₁ + k + 1]`, chosen once for all `k` and segments.
  have hnext : ∀ (k : ℕ) (y : ℝ → E), ∃ z : ℝ → E, s.IsTrajectoryOn y (Icc t₀ (t₁ + k)) →
      y t₀ = x t₀ → s.IsTrajectoryOn z (Icc t₀ (t₁ + (k + 1 : ℕ))) ∧ z t₀ = x t₀ ∧
        EqOn z y (Icc t₀ (t₁ + k)) := by
    intro k y
    by_cases h : s.IsTrajectoryOn y (Icc t₀ (t₁ + k)) ∧ y t₀ = x t₀
    · obtain ⟨z, hz⟩ := hreach (t₁ + k) (t₁ + (k + 1 : ℕ)) (by linarith [k.cast_nonneg (α := ℝ)])
        (by push_cast; linarith) y h.1 h.2
      exact ⟨z, fun _ _ => hz⟩
    · exact ⟨y, fun hy hy₀ => absurd ⟨hy, hy₀⟩ h⟩
  choose next hnext using hnext
  -- the chain of segments: `ys k` on `[t₀, t₁ + k]`, each extending the previous one
  let ys : ℕ → ℝ → E := fun k => Nat.rec (motive := fun _ => ℝ → E) x (fun k y => next k y) k
  have hys : ∀ k, s.IsTrajectoryOn (ys k) (Icc t₀ (t₁ + k)) ∧ ys k t₀ = x t₀ := by
    intro k
    induction k with
    | zero => exact ⟨by simpa [ys] using hx, rfl⟩
    | succ k ih => exact ⟨(hnext k (ys k) ih.1 ih.2).1, (hnext k (ys k) ih.1 ih.2).2.1⟩
  have hagree : ∀ m n, m ≤ n → EqOn (ys n) (ys m) (Icc t₀ (t₁ + m)) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih =>
      exact fun t ht => ((hnext n (ys n) (hys n).1 (hys n).2).2.2
        ⟨ht.1, ht.2.trans (by gcongr)⟩).trans (ih ht)
  -- together they form a trajectory on `[t₀, ∞)` extending `x`
  refine ⟨fun t => ys ⌈t - t₁⌉₊ t, isTrajectoryOn_Ici_iff.2 fun c =>
    ((hys ⌈c - t₁⌉₊).1.mono (Icc_subset_Icc_right ?_)).congr fun t ht => ?_, fun t ht => ?_⟩
  · linarith [Nat.le_ceil (c - t₁)]
  · exact hagree _ _ (Nat.ceil_mono (by linarith [ht.2]))
      ⟨ht.1, by linarith [Nat.le_ceil (t - t₁)]⟩
  · change ys _ t = x t
    rw [Nat.ceil_eq_zero.2 (by linarith [ht.2])]
    rfl

/-- **Exponential bounds on the distance of a trajectory to a point**: if
`‖F(t, x(t))‖ ≤ L ‖x(t) - x_c‖` at almost every time of a trajectory on `[t₀, t₁]`, then
`‖x(t₀) - x_c‖ e^{-L(t - t₀)} ≤ ‖x(t) - x_c‖ ≤ ‖x(t₀) - x_c‖ e^{L(t - t₀)}` there.  For a field
`L`-Lipschitz in the state with an equilibrium at `x_c`, the hypothesis holds everywhere.

The bound is only needed along the trajectory, and the state space is any Banach space.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), the exercise on exponential bounds for the
solutions of a system with a Lipschitz right-hand side. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-norm-exp-bounds"
  (title := "Exponential bounds on a trajectory")
  (statement := /-- If $x$ is a trajectory on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with
    $\|F(t, x(t))\| \le L\|x(t) - x_c\|$ for almost every $t \in (t_0, t_1)$, then for
    every $t \in [t_0, t_1]$
    \[
      \|x(t_0) - x_c\|\,e^{-L(t - t_0)} \le \|x(t) - x_c\| \le \|x(t_0) - x_c\|\,e^{L(t - t_0)}.
    \]

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), the exercise on exponential bounds for
    the solutions of a system with a Lipschitz right-hand side. -/)
  (proof := /-- $v(t) = \|x(t) - x_c\|$ is absolutely continuous
    (\cref{lem:continuousSystem-isTrajectoryOn-absolutelyContinuousOnInterval},
    \cref{lem:absolutelyContinuousOnInterval-norm}), and at almost every $t$,
    $|v'(t)| \le \|\dot x(t)\| = \|F(t, x(t))\| \le L\, v(t)$
    (\cref{lem:hasDerivAt-abs-le-norm-of-norm},
    \cref{lem:continuousSystem-isTrajectoryOn-ae-hasDerivAt}).  Apply
    \cref{lem:absolutelyContinuousOnInterval-le-mul-exp-of-deriv-le} to $v$ and to $-v$. -/)]
theorem IsTrajectoryOn.norm_exp_bounds {x_c : E} {t₀ t₁ L : ℝ}
    (hx : s.IsTrajectoryOn x (Icc t₀ t₁))
    (hL : ∀ᵐ t, t ∈ Ioo t₀ t₁ → ‖s.vectorField t (x t)‖ ≤ L * ‖x t - x_c‖) {t : ℝ}
    (ht : t ∈ Icc t₀ t₁) :
    ‖x t₀ - x_c‖ * Real.exp (-L * (t - t₀)) ≤ ‖x t - x_c‖ ∧
      ‖x t - x_c‖ ≤ ‖x t₀ - x_c‖ * Real.exp (L * (t - t₀)) := by
  have hle := ht.1.trans ht.2
  have hv : AbsolutelyContinuousOnInterval (fun r => ‖x r - x_c‖) t₀ t₁ :=
    ((IsometryEquiv.subRight x_c).isometry.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hx.absolutelyContinuousOnInterval (uIcc_of_le hle).subset)).norm
  -- almost everywhere, `|v'| ≤ ‖ẋ‖ ≤ L v`
  have hv' : ∀ᵐ r, r ∈ Ioo t₀ t₁ → |deriv (fun r => ‖x r - x_c‖) r| ≤ L * ‖x r - x_c‖ := by
    filter_upwards [hx.ae_hasDerivAt, hv.ae_differentiableAt, hL] with r hr hvr hLr hmem
    exact (((hr (by rwa [interior_Icc])).sub_const x_c).abs_le_norm_of_norm
      (hvr (Icc_subset_uIcc (Ioo_subset_Icc_self hmem))).hasDerivAt).trans (hLr hmem)
  have h_up := hv.le_mul_exp_of_deriv_le (c := -L) (hv'.mono fun r hr hmem => by
    rw [neg_neg]; exact (le_abs_self _).trans (hr hmem)) t ht
  have h_down := hv.neg.le_mul_exp_of_deriv_le (c := L) (hv'.mono fun r hr hmem => by
    rw [deriv.neg, Pi.neg_apply]; linarith [neg_abs_le (deriv (fun r => ‖x r - x_c‖) r), hr hmem])
    t ht
  rw [neg_neg] at h_up
  simp only [Pi.neg_apply, neg_mul, neg_le_neg_iff] at h_down
  exact ⟨by rwa [neg_mul], h_up⟩

/-! ### The state transition map -/

/-- The **existence interval** of the trajectory from `x₀` at time `t₀`: the times `t ≥ t₀` up to
which a trajectory from `x₀` exists, that is, the maximal interval of existence `[t₀, T)`. -/
@[blueprint "def:continuousSystem-existenceInterval"
  (title := "Existence interval")
  (statement := /-- The \emph{existence interval} of the trajectory of $s$ from $x_0$
    at time $t_0$ is the set of $t \ge t_0$ for which a trajectory on $[t_0, t]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) = x_0$ exists: the maximal interval
    of existence. -/)]
def existenceInterval (s : ContinuousSystem E Unit) (t₀ : ℝ) (x₀ : E) : Set ℝ :=
  {t | t₀ ≤ t ∧ ∃ x : ℝ → E, x t₀ = x₀ ∧ s.IsTrajectoryOn x (Set.Icc t₀ t)}

open scoped Classical in
/-- The **state transition map** `φ(t; t₀, x₀)`: the value at `t` of a trajectory from `x₀` at
time `t₀` that exists up to `t`, and `x₀` outside the existence interval (before `t₀`, or past a
finite escape time).

It is meant for systems with unique solutions (`HasUniqueSolutions`), which the results about its
trajectories assume.  Without uniqueness the trajectory is chosen separately for each `t`, so
`t ↦ φ(t; t₀, x₀)` may splice different solutions and need not be a trajectory; there the honest
object is the set of solutions from `x₀`, which is how the stability definitions are stated. -/
@[blueprint "def:continuousSystem-stateTransitionMap"
  (title := "State transition map")
  (statement := /-- The \emph{state transition map} $\varphi(t; t_0, x_0)$ of $s$ is
    the value at time $t$ of a trajectory from $x_0$ at time $t_0$, for $t$ in the existence
    interval (\cref{def:continuousSystem-existenceInterval}); with unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}) it does not depend on the trajectory chosen.
    Outside the existence interval it is $x_0$, by convention. -/)]
noncomputable def stateTransitionMap (s : ContinuousSystem E Unit)
    (t t₀ : ℝ) (x₀ : E) : E :=
  if h : t ∈ s.existenceInterval t₀ x₀ then h.2.choose t else x₀

/-- In the existence interval, `φ(t; t₀, x₀)` is the value at `t` of a trajectory on `[t₀, t]`
from `x₀`. -/
lemma exists_isTrajectoryOn_stateTransitionMap_eq {t₀ t : ℝ} {x₀ : E}
    (ht : t ∈ s.existenceInterval t₀ x₀) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ s.IsTrajectoryOn x (Set.Icc t₀ t) ∧
      s.stateTransitionMap t t₀ x₀ = x t :=
  ⟨ht.2.choose, ht.2.choose_spec.1, ht.2.choose_spec.2, dite_eq_left ht⟩

/-- Outside the existence interval, `φ(t; t₀, x₀) = x₀`. -/
lemma stateTransitionMap_of_notMem {t₀ t : ℝ} {x₀ : E} (ht : t ∉ s.existenceInterval t₀ x₀) :
    s.stateTransitionMap t t₀ x₀ = x₀ :=
  dite_eq_right ht

/-- The initial time is in the existence interval: a trajectory on `[t₀, t₀]` is trivial. -/
@[blueprint "lem:continuousSystem-mem-existenceInterval-self"
  (title := "The initial time is in the existence interval")
  (latexEnv := "lemma")
  (statement := /-- $t_0$ is in the existence interval from $(t_0, x_0)$
    (\cref{def:continuousSystem-existenceInterval}). -/)
  (proof := /-- Every map is a trajectory on $[t_0, t_0]$
    (\cref{lem:continuousSystem-isTrajectoryOn-of-subsingleton}). -/)]
lemma mem_existenceInterval_self (t₀ : ℝ) (x₀ : E) : t₀ ∈ s.existenceInterval t₀ x₀ :=
  ⟨le_rfl, fun _ => x₀, rfl, isTrajectoryOn_of_subsingleton (Set.subsingleton_Icc_of_ge le_rfl)⟩

/-- The existence interval is an interval: with `t`, it contains every time between `t₀` and
`t`. -/
@[blueprint "lem:continuousSystem-mem-existenceInterval-of-le"
  (title := "The existence interval is an interval")
  (latexEnv := "lemma")
  (statement := /-- If $t$ is in the existence interval from $(t_0, x_0)$
    (\cref{def:continuousSystem-existenceInterval}) and $t_0 \le \tau \le t$, then $\tau$ is in
    it. -/)
  (proof := /-- Restrict a trajectory on $[t_0, t]$ to $[t_0, \tau]$
    (\cref{lem:continuousSystem-isTrajectoryOn-mono}). -/)]
lemma mem_existenceInterval_of_le {t₀ t τ : ℝ} {x₀ : E} (ht : t ∈ s.existenceInterval t₀ x₀)
    (h₀ : t₀ ≤ τ) (h₁ : τ ≤ t) : τ ∈ s.existenceInterval t₀ x₀ :=
  ⟨h₀, ht.2.choose, ht.2.choose_spec.1, ht.2.choose_spec.2.mono (Set.Icc_subset_Icc_right h₁)⟩

/-- `φ(t₀; t₀, x₀) = x₀`. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-self"
  (title := "The state transition map at the initial time")
  (latexEnv := "lemma")
  (statement := /-- $\varphi(t_0; t_0, x_0) = x_0$
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- $t_0$ is in the existence interval
    (\cref{lem:continuousSystem-mem-existenceInterval-self}), and the trajectory chosen there
    starts at $x_0$. -/),
  simp]
lemma stateTransitionMap_self (t₀ : ℝ) (x₀ : E) : s.stateTransitionMap t₀ t₀ x₀ = x₀ := by
  obtain ⟨x, hx₀, -, hφ⟩ :=
    exists_isTrajectoryOn_stateTransitionMap_eq (mem_existenceInterval_self (s := s) t₀ x₀)
  rw [hφ, hx₀]

/-- **Forward completeness means global existence**: if every trajectory extends to `[t₀, ∞)`,
the existence interval is all of `[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-existenceInterval-eq-Ici"
  (title := "Existence intervals of a forward complete system")
  (latexEnv := "lemma")
  (statement := /-- If $s$ is forward complete
    (\cref{def:continuousSystem-isForwardComplete}), the existence interval
    (\cref{def:continuousSystem-existenceInterval}) from every $(t_0, x_0)$ is $[t_0, \infty)$. -/)
  (proof := /-- Every map is a trajectory on $[t_0, t_0]$; forward completeness extends it to
    $[t_0, \infty)$. -/)]
lemma existenceInterval_eq_Ici (hfc : s.IsForwardComplete) (t₀ : ℝ) (x₀ : E) :
    s.existenceInterval t₀ x₀ = Set.Ici t₀ := by
  refine Set.Subset.antisymm (fun t ht => ht.1) fun t ht => ⟨ht, ?_⟩
  obtain ⟨y, hy, hy₀⟩ := (hfc t₀).exists_isTrajectoryOn (Set.mem_univ x₀)
  exact ⟨y, hy₀, hy.mono Set.Icc_subset_Ici_self⟩

/-! ### Invariance -/

/-- `S` is **forward invariant** (positively invariant) for the system `s` with no controls: every
trajectory segment that starts in `S` stays in `S` for as long as it is defined.  For a system with
controls, forward invariance under one input signal `u` is about `s.forcedBy u`; robust and
controlled invariance quantify over `u`.

Stated on segments `[t₀, t₁]` and for every initial time, so it constrains solutions that escape
in finite time up to their escape, and it makes sense for time-varying systems. -/
@[blueprint "def:continuousSystem-isForwardInvariant"
  (title := "Forward invariant set")
  (statement := /-- A set $S \subseteq E$ is \emph{forward invariant} (or positively invariant)
    for a system $s$ with no controls when every trajectory on a segment $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) that starts in $S$ stays in $S$:
    \[
      x(t_0) \in S \;\Rightarrow\; x(t) \in S \quad \forall\, t \in [t_0, t_1].
    \] -/)]
def IsForwardInvariant (s : ContinuousSystem E Unit) (S : Set E) : Prop :=
  ∀ (t₀ t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn x (Set.Icc t₀ t₁) → x t₀ ∈ S →
    ∀ t ∈ Set.Icc t₀ t₁, x t ∈ S

/-- `S` is **forward invariant relative to** `D`: every trajectory segment that starts in `S` and
stays in `D` stays in `S`.  This is forward invariance for the system with
state space `D`, whose solutions exist only while they remain in `D`; trajectories that leave `D`
are not constrained.

At `D = univ` it is `IsForwardInvariant`, and forward invariance implies it for every `D`
(`IsForwardInvariant.isForwardInvariantWithin`).  For a closed `S` inside an open `D` the two
agree (`IsForwardInvariantWithin.isForwardInvariant`). -/
@[blueprint "def:continuousSystem-isForwardInvariantWithin"
  (title := "Forward invariant set relative to a set")
  (statement := /-- A set $S \subseteq E$ is \emph{forward invariant relative to} $D \subseteq E$
    for a system $s$ with no controls when every trajectory on a segment $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) that starts in $S$ and takes its values in $D$
    stays in $S$:
    \[
      x(t_0) \in S,\ x([t_0, t_1]) \subseteq D \;\Rightarrow\; x(t) \in S \quad
      \forall\, t \in [t_0, t_1].
    \]
    For $D = E$ this is forward invariance (\cref{def:continuousSystem-isForwardInvariant}). -/)]
def IsForwardInvariantWithin (s : ContinuousSystem E Unit) (D S : Set E) : Prop :=
  ∀ (t₀ t₁ : ℝ) (x : ℝ → E), s.IsTrajectoryOn x (Set.Icc t₀ t₁) → x t₀ ∈ S →
    (∀ t ∈ Set.Icc t₀ t₁, x t ∈ D) → ∀ t ∈ Set.Icc t₀ t₁, x t ∈ S

/-- `S` is **invariant relative to** `D`: along every trajectory segment `[t₀, t₁]`, `t₀ ≤ t₁`,
that stays in `D`, `x(t₀) ∈ S` iff `x(t₁) ∈ S`.  Forward in time this is
`IsForwardInvariantWithin` (`IsInvariantWithin.isForwardInvariantWithin`); backward in time it
says a segment that ends in `S` started in `S`, so trajectories inside `D` neither enter nor
leave `S`.  At `D = univ` it is invariance in both time directions.  No existence of solutions is
required.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Definition 9.8. -/
@[blueprint "def:continuousSystem-isInvariantWithin"
  (title := "Invariant set relative to a set")
  (statement := /-- A set $S \subseteq E$ is \emph{invariant relative to} $D \subseteq E$ for a
    system $s$ with no controls when every trajectory on a segment $[t_0, t_1]$ with $t_0 \le t_1$
    (\cref{def:continuousSystem-isTrajectoryOn}) that takes its values in $D$ satisfies
    \[
      x(t_0) \in S \iff x(t_1) \in S .
    \]
    The forward implication for all segments is forward invariance relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}); the backward one is the same for
    reversed time.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~9.8. -/)]
def IsInvariantWithin (s : ContinuousSystem E Unit) (D S : Set E) : Prop :=
  ∀ (t₀ t₁ : ℝ) (x : ℝ → E), t₀ ≤ t₁ → s.IsTrajectoryOn x (Set.Icc t₀ t₁) →
    (∀ t ∈ Set.Icc t₀ t₁, x t ∈ D) → (x t₀ ∈ S ↔ x t₁ ∈ S)

/-- An invariant set is forward invariant. -/
@[blueprint "lem:continuousSystem-isInvariantWithin-isForwardInvariantWithin"
  (title := "Invariant sets are forward invariant")
  (latexEnv := "lemma")
  (statement := /-- A set invariant relative to $D$
    (\cref{def:continuousSystem-isInvariantWithin}) is forward invariant relative to $D$
    (\cref{def:continuousSystem-isForwardInvariantWithin}). -/)
  (proof := /-- Apply invariance to the segment $[t_0, t]$, on which the trajectory still takes
    its values in $D$. -/)]
lemma IsInvariantWithin.isForwardInvariantWithin {D S : Set E}
    (h : s.IsInvariantWithin D S) : s.IsForwardInvariantWithin D S :=
  fun t₀ _ x hx hx₀ hxD t ht =>
    (h t₀ t x ht.1 (hx.mono (Set.Icc_subset_Icc_right ht.2))
      (fun τ hτ => hxD τ ⟨hτ.1, hτ.2.trans ht.2⟩)).1 hx₀

/-- **Trajectories stay in a forward invariant set**: a trajectory on `[t₀, ∞)` that starts in a
forward invariant set `C` takes its values in `C`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-mapsTo-of-isForwardInvariant"
  (title := "Trajectories stay in a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Every trajectory $x$ on $[t_0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in C$ satisfies $x(t) \in C$ for
    every $t \ge t_0$. -/)
  (proof := /-- For $t \ge t_0$, apply forward invariance to the restriction of $x$ to
    $[t_0, t]$ (\cref{lem:continuousSystem-isTrajectoryOn-mono}) at its endpoint $t$. -/)]
lemma IsTrajectoryOn.mapsTo_of_isForwardInvariant {C : Set E} {t₀ : ℝ}
    (hx : s.IsTrajectoryOn x (Set.Ici t₀))
    (hC : s.IsForwardInvariant C)
    (hx₀ : x t₀ ∈ C) :
    MapsTo x (Set.Ici t₀) C := fun t ht =>
  hC t₀ t x (hx.mono Set.Icc_subset_Ici_self) hx₀ t ⟨ht, le_rfl⟩

/-- A forward invariant set is forward invariant relative to every set `D`. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-isForwardInvariantWithin"
  (title := "Forward invariance implies forward invariance relative to a set")
  (latexEnv := "lemma")
  (statement := /-- A forward invariant set $S$ (\cref{def:continuousSystem-isForwardInvariant})
    is forward invariant relative to every $D \subseteq E$
    (\cref{def:continuousSystem-isForwardInvariantWithin}). -/)
  (proof := /-- The extra hypothesis $x([t_0, t_1]) \subseteq D$ is not used. -/)]
theorem IsForwardInvariant.isForwardInvariantWithin {S D : Set E}
    (h : s.IsForwardInvariant S) :
    s.IsForwardInvariantWithin D S :=
  fun t₀ t₁ x hx hx₀ _ => h t₀ t₁ x hx hx₀

/-- **A closed set inside an open state space.**  If `S ⊆ D` is closed, `D` is open, and `S` is
forward invariant relative to `D`, then `S` is forward invariant: a trajectory from `S` cannot
leave `D` without first leaving `S`. -/
@[blueprint "lem:continuousSystem-isForwardInvariantWithin-isForwardInvariant"
  (title := "Invariance relative to an open set, for a closed subset")
  (latexEnv := "lemma")
  (statement := /-- Let $D \subseteq E$ be open and $S \subseteq D$ closed.  If $S$ is forward
    invariant relative to $D$ (\cref{def:continuousSystem-isForwardInvariantWithin}), then $S$
    is forward invariant (\cref{def:continuousSystem-isForwardInvariant}). -/)
  (proof := /-- Let $x$ be a trajectory on $[t_0, t_1]$ with $x(t_0) \in S$.  The set of
    times in $[t_0, t_1]$ at which $x$ is in $S$ contains $t_0$ and is closed, since $x$ is
    continuous and $S$ is closed.  Let $\tau < t_1$ be such a time.  Then
    $x(\tau) \in S \subseteq D$ and $D$ is open, so $x$ stays in $D$ on $[\tau, \tau']$ for
    some $\tau' \in (\tau, t_1]$, and invariance relative to $D$ on that segment puts it in $S$
    there.  So the set contains a right neighbourhood of each of its points below $t_1$, and is
    all of $[t_0, t_1]$. -/)]
theorem IsForwardInvariantWithin.isForwardInvariant {S D : Set E}
    (hD : IsOpen D)
    (hS : IsClosed S)
    (hSD : S ⊆ D)
    (h : s.IsForwardInvariantWithin D S) :
    s.IsForwardInvariant S := by
  intro t₀ t₁ x hx hx₀
  have hcont := hx.continuousOn ordConnected_Icc
  -- the set of times in `[t₀, t₁]` at which `x` is in `S` contains `t₀`, is closed, and
  -- contains a right neighbourhood of each of its points below `t₁`
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := x ⁻¹' S) ?_ hx₀ fun τ hτ => ?_
  · simpa [inter_comm] using hcont.preimage_isClosed_of_isClosed isClosed_Icc hS
  -- `x` stays in the open set `D` on some `[τ, τ']`, so in `S` there by invariance relative to `D`
  have hxD : x ⁻¹' D ∈ 𝓝[≥] τ := by
    rw [← nhdsWithin_Icc_eq_nhdsGE hτ.2.2]
    exact nhdsWithin_mono _ (Icc_subset_Icc_left hτ.2.1)
      ((hcont τ (Ico_subset_Icc_self hτ.2)).preimage_mem_nhdsWithin (hD.mem_nhds (hSD hτ.1)))
  obtain ⟨τ', hτ', hτ'D⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hxD
  have hτS := h τ (min τ' t₁) x
    (hx.mono (Icc_subset_Icc hτ.2.1 (min_le_right _ _))) hτ.1
    (fun r hr => hτ'D ⟨hr.1, hr.2.trans (min_le_left _ _)⟩)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hτ' hτ.2.2)] with r hr
  exact hτS r ⟨hr.1.le, hr.2.le⟩

/-! ### The state transition map on a forward invariant set

From a forward invariant set `C` every trajectory stays in `C`, so uniqueness in `C`
(`HasUniqueSolutionsOn C`) is enough for the flow lemmas.  With `C = univ` they give the flow
lemmas under unique solutions on all of `E` (`HasUniqueSolutions`), which follow. -/

/-- **Trajectories from a forward invariant set are given by the state transition map**: with
unique solutions in a forward invariant set `C`, a trajectory on `[t₀, t₁]` starting in `C` is
`t ↦ φ(t; t₀, x(t₀))` there. -/
@[blueprint "lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant"
  (title := "Trajectories from a forward invariant set are given by the state transition map")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    with unique solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}).
    Every trajectory $x$ on $[t_0, t_1]$ with $x(t_0) \in C$ satisfies
    $x(t) = \varphi(t; t_0, x(t_0))$ there (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- $x$ itself witnesses that $t$ is in the existence interval, and the trajectory
    chosen by $\varphi$ agrees with $x$ on $[t_0, t]$ by uniqueness in $C$, both trajectories
    staying in $C$ by forward invariance. -/)]
lemma eq_stateTransitionMap_of_isForwardInvariant {C : Set E}
    (hu : s.HasUniqueSolutionsOn C)
    (hC : s.IsForwardInvariant C)
    {t₀ t₁ : ℝ}
    (hx : s.IsTrajectoryOn x (Set.Icc t₀ t₁))
    (hx₀ : x t₀ ∈ C) :
    ∀ t ∈ Set.Icc t₀ t₁, x t = s.stateTransitionMap t t₀ (x t₀) := by
  intro t ht
  have hx_t : s.IsTrajectoryOn x (Set.Icc t₀ t) := hx.mono (Set.Icc_subset_Icc_right ht.2)
  obtain ⟨y, hy₀, hy, hφ⟩ :=
    exists_isTrajectoryOn_stateTransitionMap_eq (show t ∈ s.existenceInterval t₀ (x t₀) from
      ⟨ht.1, x, rfl, hx_t⟩)
  rw [hφ]
  -- both trajectories stay in `C`, where solutions are unique
  exact (hu t₀ t y x hy hx_t (fun r hr => hC t₀ t y hy (hy₀ ▸ hx₀) r hr)
    (fun r hr => hC t₀ t x hx_t hx₀ r hr) hy₀ ⟨ht.1, le_rfl⟩).symm

/-- **The state transition map from a forward invariant set is a trajectory**: with unique
solutions in a forward invariant set `C` and `x₀ ∈ C`, `t ↦ φ(t; t₀, x₀)` is a trajectory on the
existence interval. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-stateTransitionMap-of-isForwardInvariant"
  (title := "The state transition map from a forward invariant set is a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    with unique solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}),
    and $x_0 \in C$.  Then $t \mapsto \varphi(t; t_0, x_0)$
    (\cref{def:continuousSystem-stateTransitionMap}) is a trajectory on the existence interval
    (\cref{def:continuousSystem-existenceInterval}). -/)
  (proof := /-- For a segment $[a, b]$ contained in the existence interval, $\varphi$ agrees on
    $[t_0, b]$ with a trajectory from $x_0$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}), so it satisfies
    the equation between $a$ and $b$ (\cref{lem:continuousSystem-isTrajectoryOn-congr}). -/)]
lemma isTrajectoryOn_stateTransitionMap_of_isForwardInvariant {C : Set E}
    (hu : s.HasUniqueSolutionsOn C)
    (hC : s.IsForwardInvariant C)
    {t₀ : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ C) :
    s.IsTrajectoryOn (fun t => s.stateTransitionMap t t₀ x₀)
      (s.existenceInterval t₀ x₀) := by
  intro a b hab hJ
  have ha := hJ (left_mem_Icc.2 hab)
  have hb := hJ (right_mem_Icc.2 hab)
  -- On `[t₀, b]`, `φ` is a trajectory `x` from `x₀`.
  obtain ⟨x, hx₀', hx⟩ := hb.2
  have h_eq := eq_stateTransitionMap_of_isForwardInvariant hu hC hx (hx₀' ▸ hx₀)
  rw [hx₀'] at h_eq
  exact (hx.congr fun τ hτ => h_eq τ hτ) a b hab (Icc_subset_Icc_left ha.1)

/-- **The state transition map from a forward invariant, forward complete set is a trajectory for
all forward time**: with unique solutions in a forward invariant set `C`, forward completeness from
`C` at time `t₀`, and `x₀ ∈ C`, `t ↦ φ(t; t₀, x₀)` is a trajectory on `[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-stateTransitionMap-Ici-of-isForwardInvariant"
  (title := "The state transition map from a forward invariant, forward complete set")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    with unique solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}),
    and let the system be forward complete from $C$ at time $t_0$
    (\cref{def:continuousSystem-isForwardCompleteOn}).  For $x_0 \in C$,
    $t \mapsto \varphi(t; t_0, x_0)$ (\cref{def:continuousSystem-stateTransitionMap}) is a
    trajectory on $[t_0, \infty)$. -/)
  (proof := /-- From $x_0$ there is a trajectory on $[t_0, \infty)$
    (\cref{lem:continuousSystem-isForwardCompleteOn-exists-isTrajectoryOn}), so the existence
    interval (\cref{def:continuousSystem-existenceInterval}) contains $[t_0, \infty)$; apply
    \cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap-of-isForwardInvariant}. -/)]
lemma isTrajectoryOn_stateTransitionMap_Ici_of_isForwardInvariant {C : Set E}
    (hu : s.HasUniqueSolutionsOn C)
    (hC : s.IsForwardInvariant C)
    {t₀ : ℝ} {x₀ : E}
    (hcomplete : s.IsForwardCompleteOn t₀ C)
    (hx₀ : x₀ ∈ C) :
    s.IsTrajectoryOn (fun t => s.stateTransitionMap t t₀ x₀) (Set.Ici t₀) := by
  obtain ⟨y, hy, hy₀⟩ := hcomplete.exists_isTrajectoryOn hx₀
  exact (isTrajectoryOn_stateTransitionMap_of_isForwardInvariant hu hC hx₀).mono fun t ht =>
    ⟨ht, y, hy₀, hy.mono Set.Icc_subset_Ici_self⟩

/-- **The semigroup property on a forward invariant set**: with unique solutions in a forward
invariant set `C` and `x₀ ∈ C`, `φ(t; τ, φ(τ; t₀, x₀)) = φ(t; t₀, x₀)` for `t₀ ≤ τ ≤ t` in the
existence interval. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-semigroup-of-isForwardInvariant"
  (title := "The semigroup property on a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    with unique solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}),
    and $x_0 \in C$.  For $t_0 \le \tau \le t$ with $t$ in the existence interval from
    $(t_0, x_0)$,
    \[
      \varphi(t; \tau, \varphi(\tau; t_0, x_0)) = \varphi(t; t_0, x_0)
    \]
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- $\varphi(\cdot; t_0, x_0)$ is a trajectory on $[\tau, t]$
    (\cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap-of-isForwardInvariant}) with
    $\varphi(\tau; t_0, x_0) \in C$ by forward invariance, so it is given by $\varphi$ from
    $(\tau, \varphi(\tau; t_0, x_0))$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}). -/)]
lemma stateTransitionMap_semigroup_of_isForwardInvariant {C : Set E}
    (hu : s.HasUniqueSolutionsOn C)
    (hC : s.IsForwardInvariant C)
    {t₀ τ t : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ C)
    (hτ : t₀ ≤ τ)
    (hτt : τ ≤ t)
    (ht : t ∈ s.existenceInterval t₀ x₀) :
    s.stateTransitionMap t τ (s.stateTransitionMap τ t₀ x₀) =
      s.stateTransitionMap t t₀ x₀ := by
  have hy : s.IsTrajectoryOn (fun r => s.stateTransitionMap r t₀ x₀) (Set.Icc t₀ t) :=
    (isTrajectoryOn_stateTransitionMap_of_isForwardInvariant hu hC hx₀).mono
      fun r hr => mem_existenceInterval_of_le ht hr.1 hr.2
  -- `φ(τ; t₀, x₀) ∈ C` by forward invariance
  have hτC : s.stateTransitionMap τ t₀ x₀ ∈ C :=
    hC t₀ t _ hy (by simpa using hx₀) τ ⟨hτ, hτt⟩
  exact (eq_stateTransitionMap_of_isForwardInvariant hu hC (hy.mono (Set.Icc_subset_Icc_left hτ))
    hτC t ⟨hτt, le_rfl⟩).symm

/-- **An equilibrium in a forward invariant set stays put**: with unique solutions in a forward
invariant set `C`, if `x_eq ∈ C` and `F(t, x_eq) = 0` for all `t`, then
`φ(t; t₀, x_eq) = x_eq` for `t ≥ t₀`. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-of-equilibrium-of-isForwardInvariant"
  (title := "The state transition map at an equilibrium in a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- Let $C$ be forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    with unique solutions in $C$ (\cref{def:continuousSystem-hasUniqueSolutionsOn}).
    If $x_{\mathrm{eq}} \in C$ and $F(t, x_{\mathrm{eq}}) = 0$ for every $t$, then
    $\varphi(t; t_0, x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ for $t \ge t_0$
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- The constant map is a trajectory (\cref{lem:continuousSystem-isTrajectoryOn-const})
    starting in $C$, so it is given by $\varphi$
    (\cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant}). -/)]
lemma stateTransitionMap_of_equilibrium_of_isForwardInvariant {C : Set E}
    (hu : s.HasUniqueSolutionsOn C)
    (hC : s.IsForwardInvariant C)
    {x_eq : E}
    (hx_eq : x_eq ∈ C)
    (h_eq : ∀ t, s.vectorField t x_eq = 0)
    {t₀ t : ℝ}
    (ht : t₀ ≤ t) :
    s.stateTransitionMap t t₀ x_eq = x_eq := by
  exact (eq_stateTransitionMap_of_isForwardInvariant hu hC (isTrajectoryOn_const h_eq) hx_eq t
    ⟨ht, le_rfl⟩).symm

/-- **Every trajectory is given by the state transition map**: with unique solutions, a
trajectory on `[t₀, t₁]` is `t ↦ φ(t; t₀, x(t₀))` there.  This is
`eq_stateTransitionMap_of_isForwardInvariant` with `C = univ`. -/
@[blueprint "lem:continuousSystem-eq-stateTransitionMap"
  (title := "Trajectories are given by the state transition map")
  (latexEnv := "lemma")
  (statement := /-- If $s$ has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}), every trajectory $x$ on $[t_0, t_1]$
    satisfies $x(t) = \varphi(t; t_0, x(t_0))$ there
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- Apply \cref{lem:continuousSystem-eq-stateTransitionMap-of-isForwardInvariant} with
    $C = E$, which is forward invariant. -/)]
lemma eq_stateTransitionMap (hu : s.HasUniqueSolutions) {t₀ t₁ : ℝ} {x : ℝ → E}
    (hx : s.IsTrajectoryOn x (Set.Icc t₀ t₁)) :
    ∀ t ∈ Set.Icc t₀ t₁, x t = s.stateTransitionMap t t₀ (x t₀) :=
  eq_stateTransitionMap_of_isForwardInvariant hu (fun _ _ _ _ _ _ _ => mem_univ _) hx (mem_univ _)

/-- **The state transition map is a trajectory**: with unique solutions,
`t ↦ φ(t; t₀, x₀)` is a trajectory on the existence interval.  This is
`isTrajectoryOn_stateTransitionMap_of_isForwardInvariant` with `C = univ`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-stateTransitionMap"
  (title := "The state transition map is a trajectory")
  (latexEnv := "lemma")
  (statement := /-- If $s$ has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}), $t \mapsto \varphi(t; t_0, x_0)$
    (\cref{def:continuousSystem-stateTransitionMap}) is a trajectory on the existence interval
    (\cref{def:continuousSystem-existenceInterval}). -/)
  (proof := /-- Apply
    \cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap-of-isForwardInvariant} with
    $C = E$, which is forward invariant. -/)]
lemma isTrajectoryOn_stateTransitionMap (hu : s.HasUniqueSolutions) (t₀ : ℝ) (x₀ : E) :
    s.IsTrajectoryOn (fun t => s.stateTransitionMap t t₀ x₀)
      (s.existenceInterval t₀ x₀) :=
  isTrajectoryOn_stateTransitionMap_of_isForwardInvariant hu
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ x₀)

/-- With forward completeness and unique solutions, `t ↦ φ(t; t₀, x₀)` is a trajectory on
`[t₀, ∞)`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-stateTransitionMap-Ici"
  (title := "The state transition map of a forward complete system is a trajectory")
  (latexEnv := "lemma")
  (statement := /-- If $s$ is forward complete (\cref{def:continuousSystem-isForwardComplete})
    and has unique solutions (\cref{def:continuousSystem-hasUniqueSolutions}), then
    $t \mapsto \varphi(t; t_0, x_0)$ (\cref{def:continuousSystem-stateTransitionMap}) is a
    trajectory on $[t_0, \infty)$. -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap}; the existence
    interval is $[t_0, \infty)$ (\cref{lem:continuousSystem-existenceInterval-eq-Ici}). -/)]
lemma isTrajectoryOn_stateTransitionMap_Ici (hfc : s.IsForwardComplete)
    (hu : s.HasUniqueSolutions) (t₀ : ℝ) (x₀ : E) :
    s.IsTrajectoryOn (fun t => s.stateTransitionMap t t₀ x₀) (Set.Ici t₀) := by
  simpa [existenceInterval_eq_Ici hfc] using isTrajectoryOn_stateTransitionMap hu t₀ x₀

/-- **For a continuous field, the state transition map is a classical solution**: with forward
completeness, unique solutions and `(t, x) ↦ F(t, x)` jointly continuous,
`t ↦ φ(t; t₀, x₀)` is differentiable within `[t₀, ∞)` with derivative
`F(t, φ(t; t₀, x₀))`. -/
@[blueprint "lem:continuousSystem-isIntegralCurveOn-stateTransitionMap-Ici"
  (title := "The state transition map of a continuous field is a classical solution")
  (latexEnv := "lemma")
  (statement := /-- Let $s$ be forward complete
    (\cref{def:continuousSystem-isForwardComplete}) with unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}), and let $(t, x) \mapsto F(t, x)$ be
    continuous.  Then $t \mapsto \varphi(t; t_0, x_0)$
    (\cref{def:continuousSystem-stateTransitionMap}) is differentiable within $[t_0, \infty)$,
    with derivative $F(t, \varphi(t; t_0, x_0))$ at every $t \ge t_0$. -/)
  (proof := /-- It is a trajectory on $[t_0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap},
    \cref{lem:continuousSystem-existenceInterval-eq-Ici}), and trajectories of a continuous field
    on an interval are classical solutions
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn-of-continuous}). -/)]
lemma isIntegralCurveOn_stateTransitionMap_Ici
    (hF : Continuous (Function.uncurry s.vectorField)) (hfc : s.IsForwardComplete)
    (hu : s.HasUniqueSolutions) (t₀ : ℝ) (x₀ : E) :
    IsIntegralCurveOn (fun t => s.stateTransitionMap t t₀ x₀) s.vectorField (Set.Ici t₀) :=
  (isTrajectoryOn_iff_isIntegralCurveOn_of_continuous hF Set.ordConnected_Ici).1
    (isTrajectoryOn_stateTransitionMap_Ici hfc hu t₀ x₀)

/-- **The semigroup property**: `φ(t; τ, φ(τ; t₀, x₀)) = φ(t; t₀, x₀)` for `t₀ ≤ τ ≤ t` in the
existence interval.  The state transition matrix satisfies the linear case,
`Φ(t, τ) Φ(τ, t₀) = Φ(t, t₀)`.  This is `stateTransitionMap_semigroup_of_isForwardInvariant`
with `C = univ`. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-semigroup"
  (title := "The semigroup property")
  (latexEnv := "lemma")
  (statement := /-- If $s$ has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}), then for $t_0 \le \tau \le t$ with $t$ in
    the existence interval from $(t_0, x_0)$,
    \[
      \varphi(t; \tau, \varphi(\tau; t_0, x_0)) = \varphi(t; t_0, x_0).
    \] -/)
  (proof := /-- Apply
    \cref{lem:continuousSystem-stateTransitionMap-semigroup-of-isForwardInvariant} with $C = E$,
    which is forward invariant. -/)]
lemma stateTransitionMap_semigroup (hu : s.HasUniqueSolutions) {t₀ τ t : ℝ} {x₀ : E}
    (hτ : t₀ ≤ τ) (hτt : τ ≤ t) (ht : t ∈ s.existenceInterval t₀ x₀) :
    s.stateTransitionMap t τ (s.stateTransitionMap τ t₀ x₀) =
      s.stateTransitionMap t t₀ x₀ :=
  stateTransitionMap_semigroup_of_isForwardInvariant hu
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ x₀) hτ hτt ht

/-- **An equilibrium stays put**: if `F(t, x_eq) = 0` for all `t`, then
`φ(t; t₀, x_eq) = x_eq` for `t ≥ t₀`.  This is
`stateTransitionMap_of_equilibrium_of_isForwardInvariant` with `C = univ`. -/
@[blueprint "lem:continuousSystem-stateTransitionMap-of-equilibrium"
  (title := "The state transition map at an equilibrium")
  (latexEnv := "lemma")
  (statement := /-- If $s$ has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}) and $F(t, x_{\mathrm{eq}}) = 0$ for
    every $t$, then $\varphi(t; t_0, x_{\mathrm{eq}}) = x_{\mathrm{eq}}$ for $t \ge t_0$
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- Apply
    \cref{lem:continuousSystem-stateTransitionMap-of-equilibrium-of-isForwardInvariant} with
    $C = E$, which is forward invariant. -/)]
lemma stateTransitionMap_of_equilibrium (hu : s.HasUniqueSolutions) {x_eq : E}
    (h_eq : ∀ t, s.vectorField t x_eq = 0) {t₀ t : ℝ} (ht : t₀ ≤ t) :
    s.stateTransitionMap t t₀ x_eq = x_eq :=
  stateTransitionMap_of_equilibrium_of_isForwardInvariant hu
    (fun _ _ _ _ _ _ _ => mem_univ _) (mem_univ x_eq) h_eq ht

/-- **Solutions separate at most exponentially in the initial state**: for a field `L`-Lipschitz
in the state, uniformly in time, `‖φ(t; t₀, x₀) - φ(t; t₀, y₀)‖ ≤ ‖x₀ - y₀‖ e^{L(t - t₀)}`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), continuous dependence on initial conditions,
without perturbation. -/
@[blueprint "thm:continuousSystem-dist-stateTransitionMap-le"
  (title := "Lipschitz dependence on the initial state")
  (statement := /-- If the system is forward complete
    (\cref{def:continuousSystem-isForwardComplete}) and $x \mapsto F(t, x)$ is
    $L$-Lipschitz for every $t$, then for $t \ge t_0$
    \[
      \|\varphi(t; t_0, x_0) - \varphi(t; t_0, y_0)\| \le \|x_0 - y_0\|\, e^{L(t - t_0)}
    \]
    (\cref{def:continuousSystem-stateTransitionMap}).

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), continuous dependence on initial
    conditions, without perturbation. -/)
  (proof := /-- Both maps are trajectories on $[t_0, \infty)$
    (\cref{thm:continuousSystem-hasUniqueSolutions-of-lipschitz}); apply Gr\"onwall separation
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) on $[t_0, t]$. -/)]
theorem dist_stateTransitionMap_le (hfc : s.IsForwardComplete) {L : NNReal}
    (hL : ∀ t, LipschitzWith L (s.vectorField t)) {t₀ t : ℝ} (ht : t₀ ≤ t) (x₀ y₀ : E) :
    dist (s.stateTransitionMap t t₀ x₀) (s.stateTransitionMap t t₀ y₀) ≤
      dist x₀ y₀ * Real.exp (L * (t - t₀)) := by
  have hu := hasUniqueSolutions_of_lipschitz hL
  simpa using IsTrajectoryOn.dist_le_mul_exp
    ((isTrajectoryOn_stateTransitionMap_Ici hfc hu t₀ x₀).mono Set.Icc_subset_Ici_self)
    ((isTrajectoryOn_stateTransitionMap_Ici hfc hu t₀ y₀).mono Set.Icc_subset_Ici_self)
    (fun t _ => (hL t).lipschitzOnWith) (mapsTo_univ _ _) (mapsTo_univ _ _) t ⟨ht, le_rfl⟩

/-- **Solutions depend Lipschitz-continuously on the initial time and state**: for a field
`L`-Lipschitz in the state and bounded by `B`, the solutions from `(t₀, x₀)` and `(t₀', x₀')`,
compared after the same elapsed time `σ`, differ by at most `(2B + 1) e^{Lσ}` times the distance
between the initial data.  Run the earlier one to the later initial time (speed `B`), then apply
`dist_stateTransitionMap_le`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), continuous dependence on initial conditions
and parameters. -/
@[blueprint "thm:continuousSystem-norm-stateTransitionMap-sub-le"
  (title := "Lipschitz dependence on the initial time and state")
  (statement := /-- If the system is forward complete
    (\cref{def:continuousSystem-isForwardComplete}), and $x \mapsto F(t, x)$ is
    $L$-Lipschitz and bounded by $B$ for every $t$, then for $\sigma \ge 0$
    \[
      \|\varphi(t_0 + \sigma; t_0, x_0) - \varphi(t_0' + \sigma; t_0', x_0')\|
        \le (2B + 1)\,e^{L\sigma}\,\|(t_0, x_0) - (t_0', x_0')\|
    \]
    (\cref{def:continuousSystem-stateTransitionMap}), the norm on $\mathbb{R} \times E$ being the
    maximum.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), continuous dependence on initial
    conditions and parameters. -/)
  (proof := /-- Say $t_0 \le t_0'$.  The first solution moves at most $B|t_0 - t_0'|$ between
    the two initial times and between the two final times; from $t_0'$ on, the two solutions
    separate at most like $e^{L\sigma}$
    (\cref{thm:continuousSystem-dist-stateTransitionMap-le}). -/)]
theorem norm_stateTransitionMap_sub_le (hfc : s.IsForwardComplete) {L : NNReal}
    (hL : ∀ t, LipschitzWith L (s.vectorField t)) {B : ℝ}
    (hB : ∀ t y, ‖s.vectorField t y‖ ≤ B) (z z' : ℝ × E) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖s.stateTransitionMap (z.1 + σ) z.1 z.2 - s.stateTransitionMap (z'.1 + σ) z'.1 z'.2‖ ≤
      (2 * B + 1) * Real.exp (L * σ) * dist z z' := by
  have hu := hasUniqueSolutions_of_lipschitz hL
  let φ : ℝ × E → ℝ → E := fun p τ => s.stateTransitionMap τ p.1 p.2
  have hφ0 : ∀ p, φ p p.1 = p.2 := fun p => stateTransitionMap_self p.1 p.2
  have hφ : ∀ p, s.IsTrajectoryOn (φ p) (Set.Ici p.1) := fun p =>
    isTrajectoryOn_stateTransitionMap_Ici hfc hu p.1 p.2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 z.2)
  have h_exp : 1 ≤ Real.exp (L * σ) := Real.one_le_exp (by positivity)
  -- The case where `z` starts first.
  have h_one : ∀ z z' : ℝ × E, z.1 ≤ z'.1 →
      ‖φ z (z.1 + σ) - φ z' (z'.1 + σ)‖ ≤ (2 * B + 1) * Real.exp (L * σ) * dist z z' := by
    intro z z' h
    set d := dist z z'
    have hdt : z'.1 - z.1 ≤ d := by
      have := le_max_left (dist z.1 z'.1) (dist z.2 z'.2)
      rw [← Prod.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at this
      exact this
    have hdx : ‖z.2 - z'.2‖ ≤ d := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_eq Prod.dist_eq.symm
    have hd : 0 ≤ d := dist_nonneg
    -- `φ z` runs from `z.1` to `z'.1` at speed `B`.
    have h_speed : ∀ a b, z.1 ≤ a → a ≤ b → ‖φ z b - φ z a‖ ≤ B * (b - a) :=
      fun a b h₁ h₂ => (hφ z).norm_sub_le h₂ (fun _ hτ => h₁.trans hτ.1) fun _ _ => hB _ _
    have h_gron : ‖φ z (z'.1 + σ) - φ z' (z'.1 + σ)‖ ≤
        ‖φ z z'.1 - z'.2‖ * Real.exp (L * σ) := by
      have h := IsTrajectoryOn.dist_le_mul_exp
        ((hφ z).mono (Set.Icc_subset_Ici_iff (by linarith) |>.2 h))
        ((hφ z').mono Set.Icc_subset_Ici_self) (fun t _ => (hL t).lipschitzOnWith)
        (mapsTo_univ _ _) (mapsTo_univ _ _) (z'.1 + σ) ⟨by linarith, le_rfl⟩
      rwa [dist_eq_norm, dist_eq_norm, hφ0 z', add_sub_cancel_left] at h
    calc ‖φ z (z.1 + σ) - φ z' (z'.1 + σ)‖
        ≤ ‖φ z (z.1 + σ) - φ z (z'.1 + σ)‖ + ‖φ z (z'.1 + σ) - φ z' (z'.1 + σ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B * d + (B * d + d) * Real.exp (L * σ) := by
          gcongr
          · calc ‖φ z (z.1 + σ) - φ z (z'.1 + σ)‖
                = ‖φ z (z'.1 + σ) - φ z (z.1 + σ)‖ := norm_sub_rev _ _
              _ ≤ B * (z'.1 + σ - (z.1 + σ)) := h_speed _ _ (by linarith) (by linarith)
              _ ≤ B * d := by gcongr; linarith
          · refine h_gron.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
            calc ‖φ z z'.1 - z'.2‖
                ≤ ‖φ z z'.1 - z.2‖ + ‖z.2 - z'.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ B * d + d := by
                  gcongr
                  calc ‖φ z z'.1 - z.2‖
                      = ‖φ z z'.1 - φ z z.1‖ := by rw [hφ0 z]
                    _ ≤ B * (z'.1 - z.1) := h_speed _ _ le_rfl h
                    _ ≤ B * d := by gcongr
      _ ≤ (2 * B + 1) * Real.exp (L * σ) * d := by nlinarith [mul_nonneg hB0 hd]
  rcases le_total z.1 z'.1 with h | h
  · exact h_one z z' h
  · rw [norm_sub_rev, dist_comm]
    exact h_one z' z h

/-- **The state transition map preserves a forward invariant set**: if `C` is forward invariant,
`x₀ ↦ φ(t; t₀, x₀)` maps `C` into itself, for all times `t` and `t₀`.  No uniqueness is needed:
in the existence interval `φ(t; t₀, x₀)` is the value of a trajectory from `x₀ ∈ C`, and outside
it `φ(t; t₀, x₀) = x₀`. -/
@[blueprint "lem:continuousSystem-isForwardInvariant-mapsTo-stateTransitionMap"
  (title := "The state transition map preserves a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- If $C$ is forward invariant (\cref{def:continuousSystem-isForwardInvariant})
    then $\varphi(t; t_0, x_0) \in C$ for every $x_0 \in C$ and all $t, t_0$
    (\cref{def:continuousSystem-stateTransitionMap}). -/)
  (proof := /-- If $t$ is in the existence interval from $(t_0, x_0)$
    (\cref{def:continuousSystem-existenceInterval}), $\varphi(t; t_0, x_0)$ is the value at $t$ of
    a trajectory on $[t_0, t]$ starting at $x_0 \in C$, which stays in $C$.  Otherwise
    $\varphi(t; t_0, x_0) = x_0 \in C$. -/)]
lemma IsForwardInvariant.mapsTo_stateTransitionMap {C : Set E}
    (hC : s.IsForwardInvariant C)
    (t t₀ : ℝ) :
    MapsTo (s.stateTransitionMap t t₀) C C := by
  intro x₀ hx₀
  by_cases ht : t ∈ s.existenceInterval t₀ x₀
  · -- `φ(t; t₀, x₀)` is the value at `t` of a trajectory on `[t₀, t]` from `x₀ ∈ C`
    obtain ⟨x, hx₀', hx, hφ⟩ := exists_isTrajectoryOn_stateTransitionMap_eq ht
    exact hφ ▸ hC t₀ t x hx (hx₀' ▸ hx₀) t ⟨ht.1, le_rfl⟩
  · rwa [stateTransitionMap_of_notMem ht]

end Trajectory

/-! ### Time-invariant systems: existence, continuation, the flow

The time-invariant system with no controls `ẋ = f(x)` is `autonomousTI f`.  For `f` locally
Lipschitz on an open set `D`, solutions exist for a time that is uniform over a compact `K ⊆ D`, a
solution confined to a compact subset of `D` exists for all forward time, and solutions depend
continuously on their initial state.  The flow of a system `s` is the state transition map from
initial time `0`, written `φ[s]_t x`. -/

section TimeInvariant

open Set Filter Topology

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E}

/-- The **flow** of a system with no controls, `φ[s]_t x = φ(t; 0, x)`: the value at time `t ≥ 0`
of the trajectory from `x` at time `0` (`stateTransitionMap`).  Meant for time-invariant systems
with unique solutions. -/
scoped notation:max "φ[" s "]_" t:max x:max =>
  ContinuousSystem.stateTransitionMap s t 0 x

/-- **Uniform existence time on compact sets.**  Let `f` be locally Lipschitz on an open set `D`
and `K ⊆ D` compact.  There is one `T > 0` such that from every `x₀ ∈ K` a trajectory exists on
`[0, T]`.

Local existence is the case `K = {x₀}`.  Other initial times follow by a time shift
(`IsTrajectoryOn.comp_add`). -/
@[blueprint "thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact"
  (title := "Uniform existence time on compact sets")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, and let
    $K \subseteq D$ be compact.  There is $T > 0$ such that from every $x_0 \in K$ a trajectory
    (\cref{def:continuousSystem-isTrajectoryOn}) exists on $[0, T]$.  For $K = \{x_0\}$ this
    is local existence. -/)
  (proof := /-- Every point of $K$ has a ball in $D$ on which $f$ is Lipschitz.  Finitely many
    of these balls cover $K$; with a Lebesgue number $\delta$ of that finite cover and the largest
    of their Lipschitz constants, $f$ is $L$-Lipschitz on the closed ball
    $\bar B(x_0, r) \subseteq D$, $r = \delta/2$, for every $x_0 \in K$.  Since $\|f\|$ is bounded
    on $K$, it is bounded on these balls by some $M > 0$.  Let $T = r/(2M)$.  The
    Picard--Lindel\"of theorem on $\bar B(x_0, r)$ gives a classical solution $x$ on $[0, T]$.  It
    stays in $\bar B(x_0, r)$: $\|x(t) - x_0\| \le 2Mt$, because at a time where equality holds
    $x(t)$ lies in the ball, where $\|\dot x\| = \|f(x)\| < 2M$.  So $f$ is continuous along $x$,
    and the classical solution is a trajectory
    (\cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}). -/)]
theorem exists_existenceTime_of_isCompact
    {D K : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hK : IsCompact K)
    (hKD : K ⊆ D) :
    ∃ T > 0, ∀ x₀ ∈ K, ∃ x : ℝ → E,
      (autonomousTI f).IsTrajectoryOn x (Icc 0 T) ∧ x 0 = x₀ := by
  -- One radius `r` and one constant `L`: `f` is `L`-Lipschitz on `B̄(x₀, r) ⊆ D` for `x₀ ∈ K`.
  obtain ⟨r, hr, L, hrD, hL⟩ : ∃ r : NNReal, 0 < r ∧ ∃ L : NNReal,
      (∀ x₀ ∈ K, Metric.closedBall x₀ r ⊆ D) ∧
      ∀ x₀ ∈ K, LipschitzOnWith L f (Metric.closedBall x₀ r) := by
    -- every point of `K` has a ball in `D` on which `f` is Lipschitz
    have hloc : ∀ x ∈ K, ∃ L : NNReal, ∃ ε > 0,
        Metric.ball x ε ⊆ D ∧ LipschitzOnWith L f (Metric.ball x ε) := fun x hx => by
      obtain ⟨L, V, hV, hLV⟩ := hf (hKD hx)
      rw [hD.nhdsWithin_eq (hKD hx)] at hV
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (hD.mem_nhds (hKD hx)))
      exact ⟨L, ε, hε, hεV.trans inter_subset_right, hLV.mono (hεV.trans inter_subset_left)⟩
    choose L ε hε hεD hLε using hloc
    -- finitely many of these balls cover `K`; a Lebesgue number `δ` of that finite cover and the
    -- largest of its Lipschitz constants are uniform
    obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun i : K => Metric.ball (i : E) (ε i i.2))
      (fun _ => Metric.isOpen_ball) fun x hx =>
        mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε x hx)⟩
    obtain ⟨δ, hδ, hδS⟩ := lebesgue_number_lemma_of_metric hK
      (c := fun i : S => Metric.ball ((i : K) : E) (ε i i.1.2)) (fun _ => Metric.isOpen_ball)
      (by simpa [iUnion_subtype] using hS)
    have hsub : ∀ x₀ ∈ K, ∃ i ∈ S, Metric.closedBall x₀ (δ / 2) ⊆ Metric.ball (i : E) (ε i i.2) :=
      fun x₀ hx₀ => by
        obtain ⟨i, hi⟩ := hδS x₀ hx₀
        exact ⟨i, i.2, (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hi⟩
    refine ⟨⟨δ / 2, by positivity⟩, NNReal.coe_pos.1 (half_pos hδ), S.sup fun i => L i i.2,
      fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_⟩ <;> obtain ⟨i, hiS, hi⟩ := hsub x₀ hx₀
    · exact hi.trans (hεD _ _)
    · exact ((hLε _ _).mono hi).weaken (Finset.le_sup (f := fun i : K => L i i.2) hiS)
  -- `‖f‖` is bounded on `K`, hence by some `M > 0` on every ball `B̄(x₀, r)`.
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKD)
  set M : NNReal := C.toNNReal + L * r + 1 with hM
  have hMpos : (0 : ℝ) < M := by rw [hM]; positivity
  have hfM : ∀ x₀ ∈ K, ∀ y ∈ Metric.closedBall x₀ r, ‖f y‖ < M := fun x₀ hx₀ y hy => by
    calc ‖f y‖ ≤ ‖f y - f x₀‖ + ‖f x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖y - x₀‖ + max C 0 := by
          gcongr
          · exact (hL x₀ hx₀).norm_sub_le hy (Metric.mem_closedBall_self r.2)
          · exact (hC x₀ hx₀).trans (le_max_left _ _)
      _ ≤ L * r + max C 0 := by gcongr; rwa [← dist_eq_norm]
      _ < M := by rw [hM]; push_cast [Real.coe_toNNReal']; linarith
  -- `T = r / (2M)`: the time a solution moving at speed below `M` needs to leave `B̄(x₀, r)`
  -- is at least twice that.
  set T : ℝ := r / (2 * M) with hT
  have hTpos : 0 < T := by positivity
  have hMT : 2 * M * T = r := by rw [hT]; field_simp
  refine ⟨T, hTpos, fun x₀ hx₀ => ?_⟩
  -- Picard--Lindelöf on `B̄(x₀, r)` over `[0, T]`.
  obtain ⟨α, hα0, hα⟩ := (IsPicardLindelof.of_time_independent (f := f)
    (tmin := 0) (tmax := T) (t₀ := ⟨0, left_mem_Icc.2 hTpos.le⟩) (x₀ := x₀) (r := 0)
    (fun y hy => (hfM x₀ hx₀ y hy).le) (hL x₀ hx₀) (by
      simp only [sub_zero, NNReal.coe_zero, max_eq_left hTpos.le]
      nlinarith)).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcurve : IsIntegralCurveOn α (fun _ => f) (Icc 0 T) := hα
  -- The solution stays in `B̄(x₀, r)`: `‖α t - x₀‖ ≤ 2Mt`, because at a time where equality holds
  -- `α t` is in the ball, where its speed `‖f (α t)‖` is below `M < 2M`.
  have hball : MapsTo α (Icc 0 T) (Metric.closedBall x₀ r) := fun t ht => by
    have hfence := image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (f := fun t => α t - x₀) (B := fun t => 2 * M * t) (B' := fun _ => 2 * M)
      (hcurve.continuousOn.sub continuousOn_const)
      (fun t ht => (hasDerivWithinAt_Ici_of_isIntegralCurveOn hcurve t ht).sub_const x₀)
      (by simp [hα0]) (fun t => by simpa using (hasDerivAt_id t).const_mul (2 * (M : ℝ)))
      (fun t ht heq => by
        refine (hfM x₀ hx₀ _ ?_).trans (by linarith)
        rw [Metric.mem_closedBall, dist_eq_norm, heq, ← hMT]
        exact mul_le_mul_of_nonneg_left ht.2.le (by positivity))
    rw [Metric.mem_closedBall, dist_eq_norm, ← hMT]
    exact (hfence ht).trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  refine ⟨α, ?_, hα0⟩
  -- A classical solution along which `f` is continuous is a trajectory.
  rw [isTrajectoryOn_iff_isIntegralCurveOn ordConnected_Icc]
  · rw [autonomousTI_eq_autonomousTV, vectorField_autonomousTV]
    exact hcurve
  · simp only [vectorField_autonomousTI]
    exact hf.continuousOn.comp hcurve.continuousOn fun t ht => hrD x₀ hx₀ (hball ht)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The first hitting time of a closed set: a curve, continuous on `[a, b]`, that meets a closed
set `C` there meets it at a first time `τ`, before which it is outside `C`. -/
private lemma exists_first_hitting_time {a b : ℝ} {x : ℝ → E} (hx : ContinuousOn x (Icc a b))
    {C : Set E} (hC : IsClosed C) (h : ∃ t ∈ Icc a b, x t ∈ C) :
    ∃ τ ∈ Icc a b, x τ ∈ C ∧ ∀ σ ∈ Ico a τ, x σ ∉ C := by
  set A := {σ ∈ Icc a b | x σ ∈ C}
  have hA : BddBelow A := ⟨a, fun σ hσ => hσ.1.1⟩
  have hτA : sInf A ∈ A :=
    (hx.preimage_isClosed_of_isClosed isClosed_Icc hC).csInf_mem h hA
  exact ⟨sInf A, hτA.1, hτA.2, fun σ hσ hσC =>
    not_le.2 hσ.2 (csInf_le hA ⟨⟨hσ.1, hσ.2.le.trans hτA.1.2⟩, hσC⟩)⟩

/-- **Trajectories from a compact set stay in `D` for a uniform time.**  Let `f` be continuous on
an open set `D` and `K ⊆ D` compact.  There is one `T > 0` such that every trajectory from
`x₀ ∈ K` on `[0, t]` with `t ≤ T` stays in `D`. -/
@[blueprint "thm:continuousSystem-exists-time-mapsTo-of-isCompact"
  (title := "Trajectories from a compact set stay in $D$ for a uniform time")
  (statement := /-- Let $\dot x = f(x)$ with $f$ continuous on an open set $D$, and let
    $K \subseteq D$ be compact.  There is $T > 0$ such that every trajectory
    (\cref{def:continuousSystem-isTrajectoryOn}) on $[0, t]$ with $t \le T$ and
    $x(0) \in K$ stays in $D$. -/)
  (proof := /-- By continuity $\|f\| < M$ on $K$ for some $M > 0$.  The points of $D$ where
    $\|f\| < M$ form an open set containing $K$, so it contains the $r$-thickening of $K$ for some
    $r > 0$.  Take $T = r/(2M)$.  Let $x$ be a trajectory on $[0, t]$, $t \le T$, with
    $x(0) = x_0 \in K$, and suppose that it reaches distance $r$ from $x_0$; let $\tau$ be the
    first such time.  Before $\tau$ the trajectory lies in the ball $B(x_0, r)$, where
    $\|f\| \le M$, so
    $r \le \|x(\tau) - x_0\| = \|\int_0^\tau f(x(\sigma))\, d\sigma\| \le M\tau \le r/2$,
    a contradiction.  So $x$ stays in $B(x_0, r) \subseteq D$. -/)]
theorem exists_time_mapsTo_of_isCompact
    {D K : Set E}
    (hD : IsOpen D)
    (hf : ContinuousOn f D)
    (hK : IsCompact K)
    (hKD : K ⊆ D) :
    ∃ T > 0, ∀ t ≤ T, ∀ x : ℝ → E,
      (autonomousTI f).IsTrajectoryOn x (Icc 0 t) → x 0 ∈ K → MapsTo x (Icc 0 t) D := by
  -- `‖f‖ < M` on `K`; the points of `D` where `‖f‖ < M` form an open set containing `K`, so the
  -- `r`-thickening of `K` lies in `D` and `‖f‖ < M` on it, for some `r > 0`.
  obtain ⟨M, hMpos, hfM⟩ : ∃ M > 0, ∀ y ∈ K, ‖f y‖ < M := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKD)
    exact ⟨max C 0 + 1, by positivity, fun y hy => by linarith [hC y hy, le_max_left C 0]⟩
  obtain ⟨r, hr, hrW⟩ := hK.exists_thickening_subset_open
    (hf.isOpen_inter_preimage hD (Metric.isOpen_ball (x := (0 : E)) (ε := M)))
    fun y hy => ⟨hKD hy, mem_ball_zero_iff.2 (hfM y hy)⟩
  have hball : ∀ x₀ ∈ K, ∀ y ∈ Metric.ball x₀ r, y ∈ D ∧ ‖f y‖ ≤ M := fun x₀ hx₀ y hy => by
    obtain ⟨hyD, hyM⟩ := hrW (Metric.ball_subset_thickening hx₀ r hy)
    exact ⟨hyD, (mem_ball_zero_iff.1 hyM).le⟩
  -- `T = r / (2M)`: moving at speed at most `M`, a trajectory needs time `r / M > T` to reach
  -- distance `r` from its initial state.
  refine ⟨r / (2 * M), by positivity, fun t ht x hx hx₀ => ?_⟩
  -- The trajectory never reaches distance `r` from `x₀ = x 0`: take the first time `τ` it does.
  suffices h : ∀ τ ∈ Icc 0 t, ‖x τ - x 0‖ < r from
    fun τ hτ => (hball _ hx₀ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact h τ hτ)).1
  by_contra! hreach
  obtain ⟨τ, hτ, hτr, hfirst⟩ := exists_first_hitting_time (hx.continuousOn ordConnected_Icc)
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm) hreach
  -- before `τ` the trajectory is in the ball `B(x₀, r)`, where `‖f‖ ≤ M`
  have hbefore : ∀ σ ∈ Ico 0 τ, ‖f (x σ)‖ ≤ M := fun σ hσ =>
    (hball _ hx₀ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 (hfirst σ hσ))).2
  -- so `r ≤ ‖x τ - x₀‖ = ‖∫₀^τ f (x σ) dσ‖ ≤ M τ ≤ M T = r / 2`, impossible
  have hint := (hx 0 τ hτ.1 (Icc_subset_Icc le_rfl hτ.2)).2
  simp only [vectorField_autonomousTI] at hint
  have : r ≤ r / 2 := calc
    r ≤ ‖x τ - x 0‖ := hτr
    _ ≤ M * |τ - 0| := by
      rw [hint]
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume τ] with σ hστ hσ
      rw [uIoc_of_le hτ.1] at hσ
      exact hbefore σ ⟨hσ.1.le, lt_of_le_of_ne hσ.2 hστ⟩
    _ ≤ M * (r / (2 * M)) := by
      rw [sub_zero, abs_of_nonneg hτ.1]
      gcongr
      exact hτ.2.trans ht
    _ = r / 2 := by field_simp
  linarith

/-- **Continuation in a compact set.**  Let `f` be locally Lipschitz on an open set `D` and
`K ⊆ D` compact.  If every trajectory segment from `S ⊆ K` at `t₀` that stays in `D` stays in
`K`, the system is forward complete from `S` at `t₀`: solutions confined to a compact subset of
`D` do not escape in finite time. -/
@[blueprint "thm:continuousSystem-isForwardCompleteOn-of-mapsTo-isCompact"
  (title := "Continuation in a compact set")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, let
    $K \subseteq D$ be compact and $S \subseteq K$.  Suppose that every trajectory on a segment
    $[t_0, t_1]$ (\cref{def:continuousSystem-isTrajectoryOn}) with $x(t_0) \in S$ that stays in
    $D$ stays in $K$.  Then the system is forward complete from $S$ at $t_0$
    (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- A trajectory from $S$ cannot leave $D$: at a first exit time it would be a limit
    of points of $K$, which is closed and contained in $D$.  So every segment from $S$ stays in
    $K$.  Let $T$ be the uniform existence time on $K$
    (\cref{thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact}).  A trajectory
    from $x(t_0)$ on $[t_0, t_0 + nT]$ ends in $K$; appending a trajectory on
    $[t_0 + nT, t_0 + (n + 1)T]$ from its endpoint
    (\cref{lem:continuousSystem-isTrajectoryOn-glue-Icc}) gives one on $[t_0, t_0 + (n + 1)T]$.
    By induction, from $x(t_0)$ a trajectory exists on $[t_0, t]$ for every $t$.  These
    trajectories stay in $K \subseteq D$, where solutions are unique
    (\cref{lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI}),
    so any two of them agree where both are defined, and each agrees with the given segment.
    Together they form one trajectory on $[t_0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-Ici-iff}) that extends the segment. -/)]
theorem isForwardCompleteOn_of_mapsTo_isCompact
    {D K S : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hK : IsCompact K)
    (hKD : K ⊆ D)
    (hSK : S ⊆ K)
    {t₀ : ℝ}
    (hbound : ∀ (t₁ : ℝ) (x : ℝ → E), (autonomousTI f).IsTrajectoryOn x (Icc t₀ t₁) → x t₀ ∈ S →
      MapsTo x (Icc t₀ t₁) D → MapsTo x (Icc t₀ t₁) K) :
    (autonomousTI f).IsForwardCompleteOn t₀ S := by
  -- A trajectory segment from `S` cannot leave `D`, so it stays in `K`.
  have hstay : ∀ (t₁ : ℝ) (x : ℝ → E), (autonomousTI f).IsTrajectoryOn x (Icc t₀ t₁) →
      x t₀ ∈ S → MapsTo x (Icc t₀ t₁) K := by
    intro t₁ x hx hx₀
    refine hbound t₁ x hx hx₀ fun t ht => ?_
    by_contra hxt
    -- the first time `τ ∈ [t₀, t]` at which the trajectory is outside `D`
    obtain ⟨τ, hτ, hτD, hfirst⟩ := exists_first_hitting_time
      ((hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right ht.2)) hD.isClosed_compl
      ⟨t, ⟨ht.1, le_rfl⟩, hxt⟩
    have hτt₁ : τ ≤ t₁ := hτ.2.trans ht.2
    -- before `τ` the trajectory is in `D`, hence in `K`
    have hbefore : MapsTo x (Ico t₀ τ) K := fun σ hσ =>
      hbound σ x (hx.mono (Icc_subset_Icc_right (hσ.2.le.trans hτt₁))) hx₀
        (fun ρ hρ => not_not.1 (hfirst ρ ⟨hρ.1, hρ.2.trans_lt hσ.2⟩)) (right_mem_Icc.2 hσ.1)
    -- so `x τ ∈ K ⊆ D` by continuity, `K` being closed: a contradiction
    have hτ₀ : t₀ ≠ τ := fun h => hτD (h ▸ hKD (hSK hx₀))
    refine hτD (hKD (hK.isClosed.closure_eq ▸ hbefore.closure_of_continuousOn ?_ ?_))
    · rw [closure_Ico hτ₀]
      exact (hx.continuousOn ordConnected_Icc).mono (Icc_subset_Icc_right hτt₁)
    · rw [closure_Ico hτ₀]
      exact right_mem_Icc.2 hτ.1
  -- Solutions are unique in `D`.
  have huniq : (autonomousTI f).HasUniqueSolutionsOn D :=
    hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI hf
  -- `T`: the uniform existence time on `K`.
  obtain ⟨T, hT, hex⟩ := exists_existenceTime_of_isCompact hD hf hK hKD
  intro t₁ x ht₁ hx hx₀
  -- From `x t₀` a trajectory exists on `[t₀, t₀ + n T]` for every `n`, extending by `T`
  -- at each step.
  have hstep : ∀ n : ℕ, ∃ y : ℝ → E,
      (autonomousTI f).IsTrajectoryOn y (Icc t₀ (t₀ + n * T)) ∧ y t₀ = x t₀ := by
    intro n
    induction n with
    | zero => exact ⟨x, hx.mono (by simp [ht₁]), rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy₀⟩ := ih
      set c := t₀ + n * T
      -- the segment ends in `K`; append a trajectory `z` on `[0, T]` from its endpoint
      have hc : t₀ ≤ c := le_add_of_nonneg_right (by positivity)
      obtain ⟨z, hz, hz₀⟩ := hex (y c) (hstay c y hy (hy₀ ▸ hx₀) (right_mem_Icc.2 hc))
      have hzc : (autonomousTI f).IsTrajectoryOn (fun t => z (t + -c)) (Icc c (c + T)) :=
        hz.comp_add_of_mapsTo (isTimeInvariant_autonomousTI f) (-c) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨fun t => if t ≤ c then y t else z (t + -c), ?_, by simp [hc, hy₀]⟩
      rw [show t₀ + (n + 1 : ℕ) * T = c + T by push_cast; ring]
      refine (hy.congr fun t ht => ?_).glue_Icc (hzc.congr fun t ht => ?_)
      · simp [ht.2]
      · rcases ht.1.eq_or_lt with rfl | hct
        · simp [hz₀]
        · simp [not_le.2 hct]
  -- hence on `[t₀, c]` for every `c`
  have hext : ∀ c : ℝ, ∃ y : ℝ → E, (autonomousTI f).IsTrajectoryOn y (Icc t₀ c) ∧
      y t₀ = x t₀ := fun c => by
    obtain ⟨n, hn⟩ := exists_nat_ge ((c - t₀) / T)
    obtain ⟨y, hy, hy₀⟩ := hstep n
    refine ⟨y, hy.mono (Icc_subset_Icc_right ?_), hy₀⟩
    rw [div_le_iff₀ hT] at hn
    linarith
  choose y hy hy₀ using hext
  -- These trajectories stay in `K ⊆ D`, so by uniqueness they agree with each other and with `x`.
  have hagree : ∀ (c : ℝ) (w : ℝ → E), (autonomousTI f).IsTrajectoryOn w (Icc t₀ c) →
      w t₀ = x t₀ → EqOn (y c) w (Icc t₀ c) := fun c w hw hw₀ =>
    huniq t₀ c (y c) w (hy c) hw ((hstay c _ (hy c) (by rwa [hy₀ c])).mono_right hKD)
      ((hstay c w hw (by rwa [hw₀])).mono_right hKD) ((hy₀ c).trans hw₀.symm)
  -- So `t ↦ y t t` is a trajectory on `[t₀, ∞)`, and it extends `x`.
  refine ⟨fun t => y t t, isTrajectoryOn_Ici_iff.2 fun c => (hy c).congr fun σ hσ => ?_,
    fun σ hσ => hagree σ x (hx.mono (Icc_subset_Icc_right hσ.2)) rfl (right_mem_Icc.2 hσ.1)⟩
  exact (hagree σ (y c) ((hy c).mono (Icc_subset_Icc_right hσ.2)) (hy₀ c)
    (right_mem_Icc.2 hσ.1)).symm

/-- **Continuous dependence on the initial state, for trajectories in a compact set.**  Let `f`
be locally Lipschitz on a compact set `Ω`.  If trajectories `x k` and `y` on `[t₀, t₁]` stay in
`Ω` and `x k t₀ → y t₀`, then `x k → y` uniformly on `[t₀, t₁]`.  Existence and confinement of
the `x k` are hypotheses, not conclusions. -/
@[blueprint "thm:continuousSystem-tendstoUniformlyOn-of-tendsto-initial"
  (title := "Continuous dependence on the initial state in a compact set")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on a compact set $\Omega$.
    Let $x_k$ and $y$ be trajectories on $[t_0, t_1]$
    (\cref{def:continuousSystem-isTrajectoryOn}) that stay in $\Omega$, with
    $x_k(t_0) \to y(t_0)$.  Then $x_k \to y$ uniformly on $[t_0, t_1]$. -/)
  (proof := /-- A locally Lipschitz function is Lipschitz on a compact set, with some constant
    $L$.  Gr\"onwall separation on $\Omega$
    (\cref{thm:continuousSystem-isTrajectoryOn-dist-le-mul-exp}) gives
    $\|x_k(t) - y(t)\| \le \|x_k(t_0) - y(t_0)\|\,e^{L(t_1 - t_0)}$ on $[t_0, t_1]$, and the right
    side tends to $0$. -/)]
theorem tendstoUniformlyOn_of_tendsto_initial
    {Ω : Set E}
    (hΩ : IsCompact Ω)
    (hf : LocallyLipschitzOn Ω f)
    {t₀ t₁ : ℝ}
    {x : ℕ → ℝ → E}
    {y : ℝ → E}
    (hx : ∀ k, (autonomousTI f).IsTrajectoryOn (x k) (Icc t₀ t₁))
    (hxΩ : ∀ k, MapsTo (x k) (Icc t₀ t₁) Ω)
    (hy : (autonomousTI f).IsTrajectoryOn y (Icc t₀ t₁))
    (hyΩ : MapsTo y (Icc t₀ t₁) Ω)
    (h₀ : Tendsto (fun k => x k t₀) atTop (𝓝 (y t₀))) :
    TendstoUniformlyOn x y atTop (Icc t₀ t₁) := by
  -- `f` is `L`-Lipschitz on the compact set `Ω`
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith_of_compact hΩ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- the initial gap times the Grönwall factor `e^{L (t₁ - t₀)}` eventually drops below `ε`
  have hgap : Tendsto (fun k => dist (x k t₀) (y t₀) * Real.exp (L * (t₁ - t₀))) atTop
      (𝓝 (0 * Real.exp (L * (t₁ - t₀)))) :=
    (tendsto_iff_dist_tendsto_zero.1 h₀).mul_const _
  rw [zero_mul] at hgap
  filter_upwards [hgap.eventually (gt_mem_nhds hε)] with k hk t ht
  -- Grönwall separation on `Ω`
  calc dist (y t) (x k t) = dist (x k t) (y t) := dist_comm _ _
    _ ≤ dist (x k t₀) (y t₀) * Real.exp (L * (t - t₀)) :=
      IsTrajectoryOn.dist_le_mul_exp (hx k) hy
        (fun _ _ => by rw [vectorField_autonomousTI]; exact hL) (hxΩ k) hyΩ t ht
    _ ≤ dist (x k t₀) (y t₀) * Real.exp (L * (t₁ - t₀)) := by
      gcongr
      exact ht.2
    _ < ε := hk

/-- **Forward completeness at time `0` is enough** for the time-invariant system `ẋ = f(x)`: it
gives forward completeness from the same set at every initial time. -/
@[blueprint "lem:continuousSystem-isForwardCompleteOn-of-isForwardCompleteOn-zero"
  (title := "Forward completeness at the initial time zero")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$.  If the system is forward complete from $S$ at time $0$
    (\cref{def:continuousSystem-isForwardCompleteOn}), it is forward complete from $S$ at every
    initial time $t_0$. -/)
  (proof := /-- Shift a segment on $[t_0, t_1]$ by $t_0$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), extend the shifted segment to
    $[0, \infty)$, and shift back. -/)]
lemma IsForwardCompleteOn.of_zero
    {S : Set E}
    (h : (autonomousTI f).IsForwardCompleteOn 0 S)
    (t₀ : ℝ) :
    (autonomousTI f).IsForwardCompleteOn t₀ S := by
  intro t₁ x ht₁ hx hx₀
  -- the segment shifted by `t₀` starts at time `0`
  have hz : (autonomousTI f).IsTrajectoryOn (fun t => x (t + t₀)) (Icc 0 (t₁ - t₀)) :=
    hx.comp_add_of_mapsTo (isTimeInvariant_autonomousTI f) t₀ fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- extend it to `[0, ∞)`
  obtain ⟨y, hy, hyz⟩ := h (t₁ - t₀) _ (by linarith) hz (by simpa using hx₀)
  -- and shift the extension back
  refine ⟨fun t => y (t + -t₀), ?_, fun t ht => ?_⟩
  · exact hy.comp_add_of_mapsTo (isTimeInvariant_autonomousTI f) (-t₀) fun t ht =>
      mem_Ici.2 (by linarith [mem_Ici.1 ht])
  · simpa using hyz (show t + -t₀ ∈ Icc 0 (t₁ - t₀) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end TimeInvariant

/-! ### The upper Dini derivative along the flow

For a continuous `V` that need not be differentiable, the rate of change of `V` along the
solutions of `ẋ = f(x)` is the upper right Dini derivative of `h ↦ V(φ[autonomousTI f]_h x)` at
`0`.  Along a trajectory it is the upper Dini derivative of `t ↦ V(x(t))`, and for `V`
differentiable at `x` it is the Lie derivative `DV(x) f(x)`. -/

section DiniAlong

open Set Filter Topology

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {s : ContinuousSystem E Unit} {f : E → E}

/-- The **upper Dini derivative of `V` along the flow** of a system with no controls,
`D⁺[s] V x = limsup_{h → 0⁺} (V(φ[s]_h x) − V(x)) / h`, in the extended reals.  Meant for
time-invariant systems with unique solutions near `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.5. -/
@[blueprint "ctds:sec:lyap-stab-criteria:dini-along"
  (title := "Upper Dini derivative along a vector field")
  (statement := /-- For $V : E \to \mathbb{R}$ and a system with no controls with flow
    $\varphi_t$ (\cref{def:continuousSystem-stateTransitionMap}, from initial time $0$), the
    \emph{upper Dini derivative of $V$ along $F$} at $x$ is
    \[
      D^{+}_{F} V(x) \;=\; \limsup_{h \to 0^{+}} \frac{V(\varphi_h(x)) - V(x)}{h}
        \in [-\infty, +\infty],
    \]
    the upper right Dini derivative (\cref{def:diniDerivRight}) of $h \mapsto V(\varphi_h(x))$
    at $0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.5. -/)]
noncomputable def diniDerivAlong (s : ContinuousSystem E Unit) (V : E → ℝ) (x : E) : EReal :=
  D⁺ (fun h => V (φ[s]_h x)) 0

/-- Notation `D⁺[s] V` for the upper Dini derivative of `V` along the flow of `s`. -/
scoped notation:max "D⁺[" s "]" => ContinuousSystem.diniDerivAlong s

/-- A trajectory is the flow when solutions are unique in `D` and the trajectories from its
initial state stay in `D`: `x(h) = φ[s]_h (x(0))`. -/
private lemma eq_flow_of_mapsTo {D : Set E} (hu : s.HasUniqueSolutionsOn D)
    {x : ℝ → E} {h : ℝ} (hh : 0 ≤ h) (hx : s.IsTrajectoryOn x (Icc 0 h))
    (hD : ∀ y : ℝ → E, s.IsTrajectoryOn y (Icc 0 h) → y 0 = x 0 →
      MapsTo y (Icc 0 h) D) :
    x h = φ[s]_h (x 0) := by
  have hmem : h ∈ s.existenceInterval 0 (x 0) := ⟨hh, x, rfl, hx⟩
  obtain ⟨w, hw₀, hw, hφ⟩ := exists_isTrajectoryOn_stateTransitionMap_eq hmem
  rw [hφ]
  exact hu 0 h x w hx hw (hD x hx rfl) (hD w hw hw₀) hw₀.symm ⟨hh, le_rfl⟩

/-- **The Dini derivative along a trajectory**: for `f` locally Lipschitz on an open set `D`, the
upper Dini derivative of `t ↦ V(x(t))` along a trajectory of `ẋ = f(x)` is
`D⁺[autonomousTI f] V` at the current state, at every time before the end of the segment at which
the state lies in `D`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.5. -/
@[blueprint "ctds:sec:lyap-stab-criteria:dini-along-trajectory"
  (title := "The Dini derivative along a trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, let $x$
    be a trajectory on $[a, b]$ (\cref{def:continuousSystem-isTrajectoryOn}), and let
    $t \in [a, b)$ with $x(t) \in D$.  Then
    \[
      D^{+} (V \circ x)(t) = D^{+}_{F} V(x(t))
    \]
    (\cref{def:diniDerivRight}, \cref{ctds:sec:lyap-stab-criteria:dini-along}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.5. -/)
  (proof := /-- Both sides are $\limsup$s over $h \to 0^{+}$, so it suffices that
    $x(t + h) = \varphi_h(x(t))$ for all small $h > 0$.  The map $h \mapsto x(t + h)$ is a
    trajectory from $x(t)$ at time $0$ on $[0, b - t]$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), so $h$ is in the existence interval
    of $x(t)$ and $\varphi_h(x(t))$ is the value at $h$ of some trajectory from $x(t)$.  There is
    $T > 0$ such that every trajectory from $x(t)$ on $[0, h]$ with $h \le T$ stays in $D$
    (\cref{thm:continuousSystem-exists-time-mapsTo-of-isCompact}), where solutions are unique
    (\cref{lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI});
    so for $0 < h < \min(T, b - t)$ the two trajectories agree at $h$. -/)]
theorem IsTrajectoryOn.diniDerivRight_eq_diniDerivAlong
    {D : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    {V : E → ℝ}
    {x : ℝ → E}
    {a b t : ℝ}
    (hx : (autonomousTI f).IsTrajectoryOn x (Icc a b))
    (ht : t ∈ Ico a b)
    (hxt : x t ∈ D) :
    D⁺ (fun τ => V (x τ)) t = D⁺[autonomousTI f] V (x t) := by
  -- solutions are unique in `D`
  have hu : (autonomousTI f).HasUniqueSolutionsOn D :=
    hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI hf
  -- trajectories from `x t` stay in `D` up to some time `T`
  obtain ⟨T, hT, hTD⟩ := exists_time_mapsTo_of_isCompact hD hf.continuousOn
    isCompact_singleton (singleton_subset_iff.2 hxt)
  -- `h ↦ x (h + t)` is a trajectory from `x t` at time `0`
  have hz : (autonomousTI f).IsTrajectoryOn (fun h => x (h + t)) (Icc 0 (b - t)) :=
    hx.comp_add_of_mapsTo (isTimeInvariant_autonomousTI f) t fun h hh =>
      ⟨by linarith [hh.1, ht.1], by linarith [hh.2]⟩
  -- for small `h > 0` it is the flow from `x t`
  have hflow : ∀ h ∈ Ioo 0 (min T (b - t)), x (t + h) = φ[autonomousTI f]_h (x t) := by
    intro h hh
    have hzh := hz.mono (Icc_subset_Icc_right (hh.2.le.trans (min_le_right _ _)))
    simpa [add_comm] using eq_flow_of_mapsTo hu hh.1.le hzh fun w hw hw₀ =>
      hTD h (hh.2.le.trans (min_le_left _ _)) w hw (by simp [hw₀])
  rw [diniDerivAlong]
  refine diniDerivRight_congr ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hT (sub_pos.2 ht.2))] with h hh
  rw [zero_add, stateTransitionMap_self, hflow h hh]

/-- **The Dini derivative of a differentiable function is its Lie derivative**: for `f` locally
Lipschitz on an open set `D` and `V` differentiable at `x ∈ D`,
`D⁺[autonomousTI f] V x = DV(x) f(x)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 2.5. -/
@[blueprint "ctds:sec:lyap-stab-criteria:dini-along-lie"
  (title := "The Dini derivative of a differentiable function along a vector field")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, and let
    $V$ be differentiable at $x \in D$.  Then $D^{+}_{F} V(x) = DV(x)\, f(x)$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along}), the Lie derivative of $V$ along $f$ at $x$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Section~2.5. -/)
  (proof := /-- A trajectory $z$ from $x$ exists on some $[0, T]$
    (\cref{thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact}) and, for $T$
    small, stays in $D$ (\cref{thm:continuousSystem-exists-time-mapsTo-of-isCompact}).  So
    $D^{+}_{F} V(x) = D^{+}(V \circ z)(0)$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-trajectory}).  Since $f$ is continuous on $D$,
    $z$ is a classical solution (\cref{lem:continuousSystem-isTrajectoryOn-isIntegralCurveOn})
    with right derivative $f(x)$ at $0$.  By the chain rule $V \circ z$ has right derivative
    $DV(x)\, f(x)$ at $0$, and the upper Dini derivative of a right-differentiable function is
    its right derivative (\cref{lem:diniDerivRight-of-hasDerivWithinAt}). -/)]
theorem diniDerivAlong_eq_fderiv
    {D : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    {V : E → ℝ}
    {x : E}
    (hx : x ∈ D)
    (hV : DifferentiableAt ℝ V x) :
    D⁺[autonomousTI f] V x = ((fderiv ℝ V x (f x) : ℝ) : EReal) := by
  -- a trajectory `z` from `x` on some `[0, T]` that stays in `D`
  obtain ⟨T₁, hT₁, hex⟩ := exists_existenceTime_of_isCompact hD hf isCompact_singleton
    (singleton_subset_iff.2 hx)
  obtain ⟨T₂, hT₂, hTD⟩ := exists_time_mapsTo_of_isCompact hD hf.continuousOn
    isCompact_singleton (singleton_subset_iff.2 hx)
  obtain ⟨z, hz, rfl⟩ := hex x rfl
  have hzT := hz.mono (Icc_subset_Icc_right (min_le_left T₁ T₂))
  have h0 : (0 : ℝ) ∈ Ico 0 (min T₁ T₂) := ⟨le_rfl, lt_min hT₁ hT₂⟩
  rw [← hzT.diniDerivRight_eq_diniDerivAlong hD hf h0 hx]
  -- `f` is continuous along `z`, so `z` has right derivative `f (z 0)` at `0`
  have hcurve := hzT.isIntegralCurveOn ordConnected_Icc <| by
    simp only [vectorField_autonomousTI]
    exact hf.continuousOn.comp (hzT.continuousOn ordConnected_Icc)
      (hTD _ (min_le_right T₁ T₂) z hzT rfl)
  have hz' := hasDerivWithinAt_Ici_of_isIntegralCurveOn hcurve 0 h0
  rw [vectorField_autonomousTI] at hz'
  exact diniDerivRight_of_hasDerivWithinAt (hV.hasFDerivAt.comp_hasDerivWithinAt 0 hz')

/-- **Nonpositive Dini derivative along the flow**: for `f` locally Lipschitz on an open set `D`
and `V` continuous on `S ⊆ D` with `D⁺[autonomousTI f] V ≤ 0` on `S`, `V` does not increase along
trajectory segments of `ẋ = f(x)` in `S`. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-antitoneOn-of-diniDerivAlong-nonpos"
  (title := "Nonpositive Dini derivative along the flow")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, let
    $S \subseteq D$, and let $V$ be continuous on $S$ with $D^{+}_{F} V \le 0$ on $S$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along}).  Then $t \mapsto V(x(t))$ is nonincreasing
    on $[a, b]$ for every trajectory $x$ on $[a, b]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with values in $S$. -/)
  (proof := /-- $t \mapsto V(x(t))$ is continuous on $[a, b]$, and its upper Dini derivative at
    each $t \in [a, b)$ is $D^{+}_{F} V(x(t)) \le 0$
    (\cref{ctds:sec:lyap-stab-criteria:dini-along-trajectory}).  On each
    $[t_1, t_2] \subseteq [a, b]$, Gr\"onwall's inequality in Dini form with $K = 0$
    (\cref{thm:le-mul-exp-of-diniDerivRight-le}) gives $V(x(t_2)) \le V(x(t_1))$. -/)]
theorem IsTrajectoryOn.antitoneOn_of_diniDerivAlong_nonpos
    {D S : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    (hSD : S ⊆ D)
    {V : E → ℝ}
    (hV : ContinuousOn V S)
    (hV_dec : ∀ y ∈ S, D⁺[autonomousTI f] V y ≤ 0)
    {x : ℝ → E}
    {a b : ℝ}
    (hx : (autonomousTI f).IsTrajectoryOn x (Icc a b))
    (hxS : MapsTo x (Icc a b) S) :
    AntitoneOn (fun t => V (x t)) (Icc a b) := by
  -- `t ↦ V (x t)` is continuous on `[a, b]`
  have hVx : ContinuousOn (fun t => V (x t)) (Icc a b) :=
    hV.comp (hx.continuousOn ordConnected_Icc) hxS
  -- its upper Dini derivative on `[a, b)` is `D⁺[autonomousTI f] V (x t) ≤ 0`
  have hdini : ∀ t ∈ Ico a b, D⁺ (fun τ => V (x τ)) t ≤ 0 := fun t ht => by
    rw [hx.diniDerivRight_eq_diniDerivAlong hD hf ht (hSD (hxS (Ico_subset_Icc_self ht)))]
    exact hV_dec _ (hxS (Ico_subset_Icc_self ht))
  -- Grönwall in Dini form with `K = 0` on each `[t₁, t₂] ⊆ [a, b]`
  intro t₁ ht₁ t₂ ht₂ h12
  simpa using le_mul_exp_of_diniDerivRight_le (K := 0)
    (hVx.mono (Icc_subset_Icc ht₁.1 ht₂.2))
    (fun t ht => by simpa using hdini t ⟨ht₁.1.trans ht.1, ht.2.trans_le ht₂.2⟩)
    t₂ ⟨h12, le_rfl⟩

/-- **Negative Dini derivative along the flow gives strict decrease**: for `f` locally Lipschitz
on an open set `D`, if `D⁺[autonomousTI f] V y < 0` at `y ∈ D`, there is `h > 0` such that every
trajectory of `ẋ = f(x)` from `y` on `[0, h]` ends with `V(x(h)) < V(y)`. -/
@[blueprint "lem:continuousSystem-exists-lt-of-diniDerivAlong-neg"
  (title := "Negative Dini derivative along the flow gives strict decrease")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = f(x)$ with $f$ locally Lipschitz on an open set $D$, and let
    $y \in D$ with $D^{+}_{F} V(y) < 0$ (\cref{ctds:sec:lyap-stab-criteria:dini-along}).  There
    is $h > 0$ such that $V(x(h)) < V(y)$ for every trajectory $x$ on $[0, h]$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) = y$. -/)
  (proof := /-- Since the $\limsup$ is negative, $V(\varphi_h(y)) < V(y)$ for all small $h > 0$.
    For small $h$, every trajectory from $y$ on $[0, h]$ stays in $D$
    (\cref{thm:continuousSystem-exists-time-mapsTo-of-isCompact}), where solutions
    are unique
    (\cref{lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI}),
    so $x(h) = \varphi_h(y)$. -/)]
theorem exists_lt_of_diniDerivAlong_neg
    {D : Set E}
    (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f)
    {V : E → ℝ}
    {y : E}
    (hy : y ∈ D)
    (hV : D⁺[autonomousTI f] V y < 0) :
    ∃ h > 0, ∀ x : ℝ → E, (autonomousTI f).IsTrajectoryOn x (Icc 0 h) → x 0 = y →
      V (x h) < V y := by
  -- the limsup is negative, so `V (φ[autonomousTI f]_h y) < V y` for `h ∈ (0, ε)`
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ h ∈ Ioo 0 ε, V (φ[autonomousTI f]_h y) < V y := by
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_lt_of_limsup_lt hV)
    refine ⟨ε, hε, fun h hh => ?_⟩
    have hq : (V (φ[autonomousTI f]_h y) - V y) / h < 0 := by
      simpa [stateTransitionMap_self] using EReal.coe_lt_coe_iff.1 (hsub hh)
    linarith [(div_lt_iff₀ hh.1).1 hq]
  -- trajectories from `y` stay in `D` up to some time `T`, where solutions are unique
  obtain ⟨T, hT, hTD⟩ := exists_time_mapsTo_of_isCompact hD hf.continuousOn
    isCompact_singleton (singleton_subset_iff.2 hy)
  have hu : (autonomousTI f).HasUniqueSolutionsOn D :=
    hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI hf
  have hh : min ε T / 2 ∈ Ioo 0 (min ε T) := ⟨by positivity, half_lt_self (by positivity)⟩
  refine ⟨min ε T / 2, hh.1, fun x hx hx0 => ?_⟩
  -- so a trajectory from `y` on `[0, h]` ends at `φ[autonomousTI f]_h y`
  rw [eq_flow_of_mapsTo hu hh.1.le hx fun w hw hw₀ =>
    hTD _ (hh.2.le.trans (min_le_right _ _)) w hw (by simp [hw₀, hx0]), hx0]
  exact hεV _ ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩

end DiniAlong

/-! ### Nagumo's theorem: invariance of closed sets

A closed set is forward invariant exactly when the vector field is subtangential to it: at every
boundary point it lies in the tangent cone (`posTangentConeAt`).  For orthants and boxes of
`n → ℝ` the tangent cone is a product of half-lines, so subtangentiality is one sign condition per
active face. -/

section Nagumo

open Set

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Nagumo's Theorem.**  For a locally Lipschitz `f` on a finite-dimensional space and a closed
set `S`, `S` is forward invariant for `ẋ = f(x)` if and only if `f` is subtangential to `S`:
`f x` lies in the tangent cone to `S` at every boundary point `x`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.6. -/
@[blueprint "ctds:thm:Nagumo"
  (title := "Nagumo's Theorem")
  (statement := /-- Let $E$ be finite-dimensional, $f : E \to E$ locally Lipschitz (as a
    continuously differentiable map is), and $S \subseteq E$ closed.  Then $S$ is forward
    invariant for $\dot x = f(x)$ (\cref{def:continuousSystem-isForwardInvariant}) if and only if
    $f$ is \emph{subtangential} to $S$:
    \[
      f(x) \in \mathcal{C}_S(x) \qquad \text{for all } x \in \partial S,
    \]
    with $\mathcal{C}_S(x)$ the tangent (contingent) cone: the limits of $c_k d_k$ with
    $c_k \ge 0$, $d_k \to 0$ and $x + d_k \in S$; for $x \in S$, equivalently the $z$ with
    $\liminf_{h \to 0^{+}} \mathrm{dist}(x + h z, S)/h = 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~2.6. -/)
  (proof := /-- ($\Rightarrow$) Let $x \in \partial S$; then $x \in S$, as $S$ is closed.  A
    trajectory $\xi$ from $x$ exists on some $[0, T]$
    (\cref{thm:continuousSystem-exists-pos-mem-existenceInterval-of-isCompact}), stays in $S$,
    and has right derivative $f(x)$ at $0$.  With $d_h = \xi(h) - x \to 0$ and $c_h = 1/h$ we
    have $x + d_h = \xi(h) \in S$ and $c_h d_h \to f(x)$ as $h \to 0^{+}$, so
    $f(x) \in \mathcal{C}_S(x)$.  ($\Leftarrow$) First, $f(p) \in \mathcal{C}_S(p)$ for every
    $p \in S$: at an interior point the cone is all of $E$
    (\cref{lem:forall-mem-frontier-posTangentConeAt-iff}).  Hence, for $p \in S$,
    $\liminf_{h \to 0^{+}} \mathrm{dist}(p + h f(p), S)/h = 0$
    (\cref{lem:posTangentConeAt-eq-liminf-infDist}): for every $\varepsilon > 0$ there are
    arbitrarily small $h > 0$ with $\mathrm{dist}(p + h f(p), S) \le \varepsilon h$.  Now let
    $\xi$ be a trajectory on $[t_0, t_1]$ with $\xi(t_0) \in S$, and
    $d(t) = \mathrm{dist}(\xi(t), S)$, continuous.  Let $R$ bound
    $\|\xi(t) - \xi(t_0)\|$ on $[t_0, t_1]$ and $L$ be a Lipschitz constant of $f$ on the closed
    ball of radius $2R$ about $\xi(t_0)$.  At $t \in [t_0, t_1)$ take a nearest point
    $p \in S$ to $\xi(t)$; as $d(t) \le \|\xi(t) - \xi(t_0)\|$, both $\xi(t)$ and $p$ lie in
    that ball, so $\|f(\xi(t)) - f(p)\| \le L d(t)$.  Since
    $\xi(t + h) = \xi(t) + h f(\xi(t)) + o(h)$,
    \[
      d(t + h) \le \mathrm{dist}(p + h f(p), S) + \|\xi(t + h) - p - h f(p)\|
        \le \mathrm{dist}(p + h f(p), S) + d(t) + h L d(t) + o(h),
    \]
    and along the small $h$ above the first term is at most $\varepsilon h$.  Hence
    $\liminf_{h \to 0^{+}} (d(t + h) - d(t))/h \le L d(t)$ everywhere, and Gr\"onwall's
    inequality, which needs the difference quotient only along a sequence, gives
    $d(t) \le d(t_0) e^{L(t - t_0)} = 0$: $\xi$ stays in the closed set $S$. -/)]
theorem nagumo {f : E → E}
    (hf : LocallyLipschitz f)
    {S : Set E}
    (hS : IsClosed S) :
    (autonomousTI f).IsForwardInvariant S ↔ ∀ x ∈ frontier S, f x ∈ posTangentConeAt S x := by
  open Filter Topology Metric in
  constructor
  · -- (⇒) the trajectory from a boundary point stays in `S`, and its velocity there is `f x`
    intro hinv x hx
    obtain ⟨T, hT, hex⟩ := exists_existenceTime_of_isCompact isOpen_univ
      hf.locallyLipschitzOn isCompact_singleton (subset_univ _)
    obtain ⟨ξ, hξ, hξ₀⟩ := hex x rfl
    have hderiv : HasDerivWithinAt ξ (f x) (Ioi 0) 0 := by
      have hcurve := hξ.isIntegralCurveOn ordConnected_Icc (by
        simp only [vectorField_autonomousTI]
        exact hf.continuous.comp_continuousOn (hξ.continuousOn ordConnected_Icc))
      simpa only [vectorField_autonomousTI, hξ₀] using
        (hcurve 0 (left_mem_Icc.2 hT.le)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem (left_mem_Ico.2 hT))
    refine mem_tangentConeAt_of_seq (𝓝[>] 0) (fun h => h⁻¹.toNNReal) (fun h => ξ h - x) ?_ ?_ ?_
    · simpa [hξ₀] using hderiv.continuousWithinAt.tendsto.sub_const x
    · filter_upwards [Ioc_mem_nhdsGT hT] with h hh
      simpa using hinv 0 T ξ hξ (hξ₀ ▸ hS.frontier_subset hx) h (Ioc_subset_Icc_self hh)
    · refine (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 hderiv |>.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [slope_def_module, NNReal.smul_def, hξ₀, (inv_pos.2 hh).le]
  · -- (⇐) the distance from the trajectory to `S` obeys a Grönwall inequality with `d(t₀) = 0`
    -- the cone condition holds at every point of `S`, not just on its boundary
    rw [hS.forall_mem_frontier_posTangentConeAt_iff]
    intro hcone t₀ t₁ ξ hξ hξ₀
    -- the tangent cone as a distance estimate: `dist(p + h f(p), S) ≤ ε h` for arbitrarily small
    -- `h > 0`, since `liminf_{h → 0⁺} dist(p + h f(p), S) / h = 0`
    have happrox : ∀ p ∈ S, ∀ ε > 0, ∃ᶠ h in 𝓝[>] (0 : ℝ), infDist (p + h • f p) S ≤ ε * h := by
      intro p hp ε hε
      have hlim := hcone p hp
      rw [posTangentConeAt_eq_liminf_infDist (subset_closure hp), mem_ofPred_eq] at hlim
      -- for `h > 0` the quotient is at most `‖f p‖`, so the liminf is a genuine one
      have hcobdd := isCoboundedUnder_ge_of_eventually_le (𝓝[>] (0 : ℝ))
          (f := fun h => infDist (p + h • f p) S / h) (x := ‖f p‖) <| by
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
        rw [div_le_iff₀ hh]
        simpa [norm_smul, abs_of_pos hh, mul_comm] using
          infDist_le_dist_of_mem (x := p + h • f p) hp
      refine (frequently_lt_of_liminf_lt hcobdd (hlim.trans_lt hε)).mp ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) hlt
      exact ((div_lt_iff₀ hh).1 hlt).le
    intro t ht
    have hcont : ContinuousOn ξ (Icc t₀ t₁) := hξ.continuousOn ordConnected_Icc
    -- a ball around `ξ(t₀)` holding the trajectory and its nearest points in `S`, on which `f` is
    -- `L`-Lipschitz
    obtain ⟨R, hR⟩ :=
      (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall (ξ t₀)
    obtain ⟨L, hL⟩ := (hf.locallyLipschitzOn (s := closedBall (ξ t₀) (2 * R))
      ).exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    -- the trajectory leaves `ξ(τ)` with velocity `f(ξ(τ))`
    have hslope : ∀ τ ∈ Ico t₀ t₁, Tendsto (slope ξ τ) (𝓝[>] τ) (𝓝 (f (ξ τ))) := by
      have hcurve := hξ.isIntegralCurveOn ordConnected_Icc (by
        simp only [vectorField_autonomousTI]
        exact hf.continuous.comp_continuousOn hcont)
      intro τ hτ
      simpa only [vectorField_autonomousTI] using (hasDerivWithinAt_iff_tendsto_slope'
        (lt_irrefl τ)).1 ((hcurve τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT_of_mem hτ))
    -- the distance to `S` along the trajectory
    set d := fun τ => infDist (ξ τ) S
    have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := d) (f' := fun τ => L * d τ)
      (δ := 0) (K := L) (ε := 0) ((continuous_infDist_pt S).comp_continuousOn hcont) ?_
      (infDist_zero_of_mem hξ₀).le (fun τ _ => by simp) t ht
    · rw [gronwallBound_ε0_δ0] at hgron
      exact (hS.mem_iff_infDist_zero ⟨_, hξ₀⟩).2 (le_antisymm hgron infDist_nonneg)
    -- the difference quotient of `d` at `τ` is below `L d(τ)` along a sequence `h → 0⁺`
    intro τ hτ r hr
    obtain ⟨p, hpS, hp⟩ := hS.exists_infDist_eq_dist ⟨_, hξ₀⟩ (ξ τ)
    have hdτ : d τ = dist (ξ τ) p := hp
    have hξτ : dist (ξ τ) (ξ t₀) ≤ R := hR (mem_image_of_mem ξ (Ico_subset_Icc_self hτ))
    have hlip : ‖f (ξ τ) - f p‖ ≤ L * d τ := by
      have hpτ : dist (ξ τ) p ≤ dist (ξ τ) (ξ t₀) := hp ▸ infDist_le_dist_of_mem hξ₀
      rw [← dist_eq_norm, hdτ]
      refine hL.dist_le_mul _ ?_ _ ?_ <;> rw [mem_closedBall]
      · linarith [dist_nonneg (x := ξ τ) (y := ξ t₀)]
      · linarith [dist_triangle p (ξ τ) (ξ t₀), dist_comm p (ξ τ)]
    set ε := (r - L * d τ) / 2 with hε_def
    have hε : 0 < ε := by rw [hε_def]; linarith
    have hshift : Tendsto (fun h => τ + h) (𝓝[>] 0) (𝓝[>] τ) := by
      have := (map_add_left_nhdsGT (c := τ) (a := (0 : ℝ))).le
      rwa [add_zero] at this
    have hnear : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ ‖slope ξ τ (τ + h) - f (ξ τ)‖ < ε :=
      eventually_mem_nhdsWithin.and (((hslope τ hτ).comp hshift).eventually (ball_mem_nhds _ hε)
        |>.mono fun h hh => by rwa [← dist_eq_norm])
    refine hshift.frequently (((happrox p hpS ε hε).and_eventually hnear).mono ?_)
    rintro h ⟨happ, hpos, hsl⟩
    rw [add_sub_cancel_left, inv_mul_lt_iff₀ hpos]
    -- `ξ(τ + h) - (p + h f(p))` splits into the distance at `τ`, the slope error and the
    -- Lipschitz error
    have hsplit : ξ (τ + h) - (p + h • f p) =
        (ξ τ - p) + h • (slope ξ τ (τ + h) - f (ξ τ)) + h • (f (ξ τ) - f p) := by
      have hstep : h • slope ξ τ (τ + h) = ξ (τ + h) - ξ τ := by
        simpa using sub_smul_slope ξ τ (τ + h)
      rw [smul_sub, smul_sub, hstep]
      abel
    calc d (τ + h) - d τ
        ≤ infDist (p + h • f p) S + dist (ξ (τ + h)) (p + h • f p) - d τ := by
          gcongr
          exact infDist_le_infDist_add_dist
      _ ≤ ε * h + (d τ + h * ‖slope ξ τ (τ + h) - f (ξ τ)‖ + h * ‖f (ξ τ) - f p‖) - d τ := by
          gcongr
          rw [dist_eq_norm, hsplit, hdτ, dist_eq_norm]
          refine norm_add₃_le.trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hpos.le]
      _ < ε * h + (d τ + h * ε + h * (L * d τ)) - d τ := by
          linarith [mul_lt_mul_of_pos_left hsl hpos, mul_le_mul_of_nonneg_left hlip hpos.le]
      _ = h * r := by rw [hε_def]; ring

end Nagumo

section Orthant

open Set

variable {n : Type*} [Fintype n]

/-- **Invariance of an orthant**: `{x | a ≤ x}` is forward invariant for a locally Lipschitz
`ẋ = f(x)` on `n → ℝ` if and only if `f x i ≥ 0` at every point of the orthant with
`x i = a i`.  The nonnegative orthant is `a = 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (2.3). -/
@[blueprint "ctds:eq:Nagumo-condition-positive"
  (title := "Invariance of an orthant")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz and
    $a \in \mathbb{R}^n$.  The orthant $\{x : a \le x\}$ is forward invariant for
    $\dot x = f(x)$ (\cref{def:continuousSystem-isForwardInvariant}) if and only if
    $f_i(x) \ge 0$ for all $x \ge a$ with $x_i = a_i$.  For $a = 0$ this is the nonnegative
    orthant $\mathbb{R}^n_{\ge 0}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(2.3). -/)
  (proof := /-- By Nagumo's Theorem (\cref{ctds:thm:Nagumo}), invariance is the cone condition on
    the boundary, equivalently at every point of the orthant
    (\cref{lem:forall-mem-frontier-posTangentConeAt-iff}); there the tangent cone
    (\cref{lem:posTangentConeAt-Ici-pi}) makes it the sign condition on the active
    coordinates. -/)]
theorem isForwardInvariant_Ici_iff {f : (n → ℝ) → n → ℝ}
    (hf : LocallyLipschitz f)
    (a : n → ℝ) :
    (autonomousTI f).IsForwardInvariant (Ici a) ↔ ∀ x ∈ Ici a, ∀ i, x i = a i → 0 ≤ f x i := by
  -- Nagumo's Theorem: invariance is the cone condition `f x ∈ posTangentConeAt (Ici a) x` on
  -- the boundary, equivalently on the whole orthant, where that cone is the sign condition on
  -- the active coordinates.
  rw [nagumo hf isClosed_Ici, isClosed_Ici.forall_mem_frontier_posTangentConeAt_iff]
  exact forall₂_congr fun x hx => by rw [posTangentConeAt_Ici_pi hx]; rfl

/-- **Invariance of a box**: `{x | a ≤ x ≤ b}` is forward invariant for a locally Lipschitz
`ẋ = f(x)` on `n → ℝ` if and only if `f x i ≥ 0` where `x i = a i` and `f x i ≤ 0` where
`x i = b i`, at every point of the box.  The unit hypercube is `a = 0`, `b = 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (2.4). -/
@[blueprint "ctds:eq:Nagumo-condition-hypercube"
  (title := "Invariance of a box")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be locally Lipschitz and
    $a, b \in \mathbb{R}^n$.  The box $\prod_{i=1}^n [a_i, b_i]$ is forward invariant for
    $\dot x = f(x)$ (\cref{def:continuousSystem-isForwardInvariant}) if and only if, for all $x$
    in the box and all $i$, $f_i(x) \ge 0$ whenever $x_i = a_i$ and $f_i(x) \le 0$ whenever
    $x_i = b_i$.  For $a = 0$, $b = 1$ this is the unit hypercube $[0, 1]^n$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(2.4). -/)
  (proof := /-- By Nagumo's Theorem (\cref{ctds:thm:Nagumo}), invariance is the cone condition on
    the boundary, equivalently at every point of the box
    (\cref{lem:forall-mem-frontier-posTangentConeAt-iff}); there the tangent cone
    (\cref{lem:posTangentConeAt-Icc-pi}) makes it the sign condition on the active faces. -/)]
theorem isForwardInvariant_Icc_iff {f : (n → ℝ) → n → ℝ}
    (hf : LocallyLipschitz f)
    (a b : n → ℝ) :
    (autonomousTI f).IsForwardInvariant (Icc a b) ↔
      ∀ x ∈ Icc a b, ∀ i, (x i = a i → 0 ≤ f x i) ∧ (x i = b i → f x i ≤ 0) := by
  -- Nagumo's Theorem: invariance is the cone condition `f x ∈ posTangentConeAt (Icc a b) x` on
  -- the boundary, equivalently on the whole box, where that cone is the sign condition on the
  -- active faces.
  rw [nagumo hf isClosed_Icc, isClosed_Icc.forall_mem_frontier_posTangentConeAt_iff]
  exact forall₂_congr fun x hx => by rw [posTangentConeAt_Icc_pi hx]; rfl

end Orthant

/-! ### Monotone systems

A time-invariant system on `n → ℝ` is *monotone* on a set `X` when its flow preserves the
entrywise order: `∀ t ≥ 0, MonotoneOn (fun x => φ[s]_t x) X`.  On a rectangular set
`X = univ.pi I`, a product of intervals with nonempty interiors, this is the Kamke–Müller
condition on the vector field.  For a monotone field the invariance of orthants and boxes reduces
to a sign condition at their corners, and the solution from `0` of a positive monotone system is
nondecreasing and bounds all the others from below. -/

section Monotone

open Set Filter Topology

variable {n : Type*} [Fintype n]
  {s : ContinuousSystem (n → ℝ) Unit} {f : (n → ℝ) → n → ℝ}

/-- A system with no controls on `n → ℝ` is **strongly monotone** on `X` when, for `x, y ∈ X` with
`y < x`, its flow satisfies `StrongLT (φ[s]_t y) (φ[s]_t x)` for every `t > 0`: the strict order
is entrywise (Mathlib's `StrongLT`), stronger than `<` on `n → ℝ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 2.20(ii). -/
@[blueprint "ctds:def:monotone:ii"
  (title := "Strongly monotone system")
  (statement := /-- A system $\dot x = F(x)$ on $\mathbb{R}^n$ with flow $\varphi_t$
    (\cref{def:continuousSystem-stateTransitionMap}, from initial time $0$) is \emph{strongly
    monotone} on $X \subseteq \mathbb{R}^n$ if $y_0 \le x_0$ and $y_0 \ne x_0$ in $X$ imply
    $\varphi_t(y_0)_i < \varphi_t(x_0)_i$ for all $i$ and all $t > 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Definition~2.20(ii). -/)]
def IsStronglyMonotoneOn (s : ContinuousSystem (n → ℝ) Unit) (X : Set (n → ℝ)) : Prop :=
  ∀ t > 0, ∀ x ∈ X, ∀ y ∈ X, y < x → StrongLT (φ[s]_t y) (φ[s]_t x)

/-- **The Kamke–Müller conditions.**  For a field with a Jacobian `J` at every point of an
invariant rectangular set `X = univ.pi I`, continuous on `X`, and forward complete from `X`, the
following are equivalent: the flow is monotone on `X`; the integral condition `f y i ≤ f x i` for
`y ≤ x` in `X` with `y i = x i`; and the differential condition, `J x` is Metzler at every point
of `X`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.21. -/
@[blueprint "ctds:thm:Kamke"
  (title := "Kamke--M\\\"uller conditions")
  (statement := /-- Let $X = I_1 \times \dots \times I_n$ be rectangular (each $I_i$ an
    interval with nonempty interior), and let $f : \mathbb{R}^n \to \mathbb{R}^n$ be
    differentiable at every point of $X$ with Jacobian $J(x)$ (\cref{def:hasJacobianAt}), $J$
    continuous on $X$.  Let $X$ be forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}), with $\dot x = f(x)$ forward complete from
    $X$ at time $0$ (\cref{def:continuousSystem-isForwardCompleteOn}).  The following are
    equivalent:
    \begin{enumerate}
      \item the system is monotone on $X$: its flow $\varphi_t$
        (\cref{def:continuousSystem-stateTransitionMap}) is order preserving on $X$ for all
        $t \ge 0$, that is, $y_0 \le x_0$ in $X$ implies $\varphi_t(y_0) \le \varphi_t(x_0)$;
      \item (integral condition) $f_i(y) \le f_i(x)$ for all $x, y \in X$ and $i$ with
        $y \le x$ and $y_i = x_i$;
      \item (differential condition) the Jacobian $J(x)$ is Metzler (\cref{def:isMetzler})
        for all $x \in X$.
    \end{enumerate}

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~2.21. -/)
  (proof := /-- Near each point of $X$, $\|J\|$ is bounded on a convex piece of $X$, where $f$
    is therefore Lipschitz (mean value theorem); so solutions are unique in $X$
    (\cref{lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI}).
    Hence, for $x_0 \in X$, $t \mapsto \varphi_t(x_0)$ is the solution on $[0, \infty)$ given
    by forward completeness: it stays in $X$ and, $f$ being continuous on $X$, it is
    differentiable with derivative $f(\varphi_t(x_0))$, from the right at $t = 0$.
    (i)$\Rightarrow$(ii): for $y \le x$ with $y_i = x_i$,
    $g(t) = (\varphi_t(x) - \varphi_t(y))_i \ge 0$ vanishes at $0$, so its right derivative
    $f_i(x) - f_i(y)$ at $0$ is nonnegative.  (ii)$\Rightarrow$(iii): let $i \ne j$, $x \in X$,
    and $c \ne x_j$ a point of $I_j$, which has nonempty interior.  The points
    $x + r (c - x_j) e_j$, $r \in [0, 1]$, lie in $X$ and have $i$-th entry $x_i$.  If
    $c > x_j$, (ii) gives $f_i(x) \le f_i(x + r (c - x_j) e_j)$, so the right derivative
    $J_{ij}(x) (c - x_j)$ of the right-hand side at $r = 0$ is nonnegative; if $c < x_j$, the
    inequality and the sign are reversed.  Either way $J_{ij}(x) \ge 0$.
    (iii)$\Rightarrow$(ii): $X$ is convex, so this is
    \cref{lem:integral-kamke-muller-of-isMetzler}.  (ii)$\Rightarrow$(i): let $y_0 \le x_0$ in
    $X$, $t > 0$, $y(\tau) = \varphi_\tau(y_0)$, $x(\tau) = \varphi_\tau(x_0)$, and
    $m(\tau) = \max(0, \max_i (y_i(\tau) - x_i(\tau)))$.  At an index $i$ with
    $y_i - x_i = m$, put $w = \max(x, y)$ entrywise, in $X$ as $X$ is rectangular; then
    $y \le w$, $y_i = w_i$, so (ii) gives $f_i(y) \le f_i(w)$, and
    $f_i(w) - f_i(x) \le L \|w - x\|_\infty \le L\, m$ by the mean value theorem, with $L$ a
    bound of $\|J\|$ on the compact subset of $X$ swept by the segments from $x(\tau)$ to
    $w(\tau)$, $\tau \in [0, t]$.  By Danskin's Lemma (\cref{ctds:lemma:Dini-properties:iii}),
    at every $\tau \in (0, t)$, where both solutions are differentiable, $D^{+} m \le L m$.
    Grönwall's inequality in Dini form (\cref{thm:le-mul-exp-of-diniDerivRight-le}) on
    $[\varepsilon, t]$ gives $m(t) \le m(\varepsilon)\, e^{L (t - \varepsilon)}$, which tends to
    $m(0) = 0$ as $\varepsilon \to 0^{+}$.  So $m(t) = 0$, that is, $y(t) \le x(t)$. -/)]
theorem kamke_muller [DecidableEq n]
    {I : n → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected)
    (hI_int : ∀ i, (interior (I i)).Nonempty)
    {J : (n → ℝ) → Matrix n n ℝ}
    (hJ : ∀ x ∈ univ.pi I, HasJacobianAt f (J x) x)
    (hJc : ContinuousOn J (univ.pi I))
    (hinv : (autonomousTI f).IsForwardInvariant (univ.pi I))
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 (univ.pi I)) :
    List.TFAE
      [∀ t ≥ 0, MonotoneOn (fun x => φ[autonomousTI f]_t x) (univ.pi I),
        ∀ x ∈ univ.pi I, ∀ y ∈ univ.pi I, y ≤ x → ∀ i, y i = x i → f y i ≤ f x i,
        ∀ x ∈ univ.pi I, (J x).IsMetzler] := by
  -- `X = univ.pi I` is convex, as a product of intervals.
  have hXc : Convex ℝ (univ.pi I) := convex_pi fun i _ => (hI i).convex
  -- The derivative `x ↦ J x`, as a continuous linear map, is continuous on `X`.
  have hJc' : ContinuousOn (fun x => (J x).toCLM) (univ.pi I) :=
    ((LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap :
      Matrix n n ℝ →ₗ[ℝ] (n → ℝ) →L[ℝ] n → ℝ).continuous_of_finiteDimensional).comp_continuousOn
      hJc
  -- Solutions are unique in `X`, where `f` is locally Lipschitz: near each point of `X`, `‖J‖`
  -- is bounded on a convex piece of `X`.
  have huniq : (autonomousTI f).HasUniqueSolutionsOn (univ.pi I) := by
    refine hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI fun x hx => ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hJc' x hx) 1 one_pos
    refine ⟨‖(J x).toCLM‖₊ + 1, univ.pi I ∩ Metric.ball x δ,
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hδ), ?_⟩
    refine (hXc.inter (convex_ball x δ)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz => (hJ z hz.1).hasFDerivWithinAt) fun z hz => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, coe_nnNorm, NNReal.coe_one]
    linarith [hball hz.1 hz.2, norm_le_norm_add_norm_sub' ((J z).toCLM) ((J x).toCLM),
      dist_eq_norm ((J z).toCLM) ((J x).toCLM)]
  -- The flow from a point of `X` stays in `X` and is a classical solution on `[0, ∞)`.
  have hflow : ∀ x₀ ∈ univ.pi I, ∀ τ ≥ 0, φ[autonomousTI f]_τ x₀ ∈ univ.pi I ∧
      HasDerivWithinAt (fun τ => φ[autonomousTI f]_τ x₀) (f (φ[autonomousTI f]_τ x₀))
        (Ici 0) τ := by
    intro x₀ hx₀
    -- a solution `γ` from `x₀` on `[0, ∞)`, by forward completeness; it stays in `X`
    obtain ⟨γ, hγ, hγ0⟩ := hfc.exists_isTrajectoryOn hx₀
    have hγX := hγ.mapsTo_of_isForwardInvariant hinv (hγ0 ▸ hx₀)
    -- the flow follows `γ`, by uniqueness in `X`
    have hφγ : EqOn (fun τ => φ[autonomousTI f]_τ x₀) γ (Ici 0) := fun τ (hτ : 0 ≤ τ) => by
      rw [← hγ0]
      exact (eq_flow_of_mapsTo huniq hτ (hγ.mono Icc_subset_Ici_self) fun w hw hw₀ =>
        hinv 0 τ w hw (by rwa [hw₀, hγ0])).symm
    -- `γ` is a classical solution, since `f` is continuous along it
    have hγc : IsIntegralCurveOn γ (autonomousTI f).vectorField (Ici 0) :=
      hγ.isIntegralCurveOn ordConnected_Ici fun τ hτ => by
        simp only [vectorField_autonomousTI]
        exact (hJ _ (hγX hτ)).continuousAt.comp_continuousWithinAt
          (hγ.continuousOn ordConnected_Ici τ hτ)
    intro τ hτ
    have hφτ : φ[autonomousTI f]_τ x₀ = γ τ := hφγ hτ
    refine ⟨hφτ ▸ hγX hτ, ?_⟩
    rw [hφτ]
    have hγτ := hγc τ hτ
    rw [vectorField_autonomousTI] at hγτ
    exact hγτ.congr hφγ (hφγ hτ)
  tfae_have 1 → 2 := by
    -- `g(t) = (φ_t x - φ_t y)_i ≥ 0` vanishes at `0`, so its right derivative
    -- `f_i(x) - f_i(y)` there is nonnegative.
    intro hmono x hx y hy hyx i hi
    have hder (z) (hz : z ∈ univ.pi I) :
        HasDerivWithinAt (fun t => φ[autonomousTI f]_t z i) (f z i) (Ioi 0) 0 := by
      simpa using (hasDerivWithinAt_pi.1 ((hflow z hz 0 le_rfl).2.mono Ioi_subset_Ici_self)) i
    have h := (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (0 : ℝ)).le_of_le_of_eq
      ((hder x hx).sub (hder y hy)) (by simp [hi])
      (eventually_nhdsWithin_of_forall fun t ht =>
        sub_nonneg.2 (hmono t (le_of_lt ht) hy hx hyx i))
    linarith
  tfae_have 2 → 3 := by
    -- For `i ≠ j`, move `x` inside `X` along `e_j`, towards a point `c ≠ x_j` of `I j`: (ii)
    -- compares `f_i` at the two ends, and the right derivative of `f_i` along the move is
    -- `J_ij(x) (c - x_j)`.
    intro h2 x hx i j hij
    -- `I j` has nonempty interior, so it has a point `c ≠ x_j`
    obtain ⟨c, hc, hcx⟩ : ∃ c ∈ I j, c ≠ x j := by
      by_contra! h
      obtain ⟨a, ha⟩ := hI_int j
      simpa [interior_singleton] using interior_mono (show I j ⊆ {x j} from fun c hc => h c hc) ha
    -- `x'` is `x` with its `j`-th entry replaced by `c`
    set x' := Function.update x j c
    have hstep : x' - x = Pi.single j (c - x j) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp [x']
      · simp [x', hk]
    -- `g(r) = f_i(x + r (x' - x))` has right derivative `J_ij(x) (c - x_j)` at `0`
    have hg : HasDerivWithinAt (fun r : ℝ => f (x + r • (x' - x)) i) (J x i j * (c - x j))
        (Ioi 0) 0 := by
      have hline : HasDerivAt (fun r : ℝ => x + r • (x' - x)) (x' - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x' - x)).const_add x
      have := hasDerivAt_pi.1 ((hJ x hx).comp_hasDerivAt_of_eq 0 hline (by simp)) i
      simpa [hstep, Matrix.mulVec_single, mul_comm] using this.hasDerivWithinAt
    -- for `r ∈ [0, 1]` the point `x + r (x' - x)` lies in `X` and agrees with `x` at `i`
    have hseg : ∀ r ∈ Icc (0 : ℝ) 1, x + r • (x' - x) ∈ univ.pi I := fun r hr =>
      hXc.add_smul_sub_mem hx (update_mem_pi_iff.2 ⟨fun k _ => hx k trivial, fun _ => hc⟩) hr
    have hsegi : ∀ r : ℝ, (x + r • (x' - x)) i = x i := fun r => by
      simp [hstep, hij]
    have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Icc (0 : ℝ) 1 :=
      Icc_mem_nhdsGT_of_mem ⟨le_rfl, zero_lt_one⟩
    rcases lt_or_gt_of_ne hcx with hlt | hgt
    · -- `c < x_j`: the moved point is below `x`, so `g ≤ g(0)` and `J_ij(x) (c - x_j) ≤ 0`
      have h := hg.le_of_le_of_eq (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (f x i)) (by simp)
        (hnear.mono fun r hr => h2 x hx _ (hseg r hr) (fun k => ?_) i (hsegi r))
      · nlinarith
      · by_cases hk : k = j
        · subst hk; simp [hstep]; nlinarith [hr.1]
        · simp [hstep, hk]
    · -- `c > x_j`: the moved point is above `x`, so `g ≥ g(0)` and `J_ij(x) (c - x_j) ≥ 0`
      have h := (hasDerivWithinAt_const (0 : ℝ) (Ioi 0) (f x i)).le_of_le_of_eq hg (by simp)
        (hnear.mono fun r hr => h2 _ (hseg r hr) x hx (fun k => ?_) i (hsegi r).symm)
      · nlinarith
      · by_cases hk : k = j
        · subst hk; simp [hstep]; nlinarith [hr.1]
        · simp [hstep, hk]
  -- (iii) ⇒ (ii): the integral condition follows from a Metzler Jacobian on the convex set `X`
  tfae_have 3 → 2 := integral_kamke_muller_of_isMetzler hXc hJ
  tfae_have 2 → 1 := by
    -- Let `y₀ ≤ x₀` in `X`, `x(τ) = φ_τ(x₀)` and `y(τ) = φ_τ(y₀)`; at `t = 0` there is nothing to
    -- prove.
    intro h2 t ht y₀ hy₀ x₀ hx₀ hyx
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hyx
    set x := fun τ => φ[autonomousTI f]_τ x₀
    set y := fun τ => φ[autonomousTI f]_τ y₀
    have hxX : ∀ τ ≥ 0, x τ ∈ univ.pi I := fun τ hτ => (hflow x₀ hx₀ τ hτ).1
    have hyX : ∀ τ ≥ 0, y τ ∈ univ.pi I := fun τ hτ => (hflow y₀ hy₀ τ hτ).1
    have hxc : ContinuousOn x (Ici 0) := fun τ hτ => (hflow x₀ hx₀ τ hτ).2.continuousWithinAt
    have hyc : ContinuousOn y (Ici 0) := fun τ hτ => (hflow y₀ hy₀ τ hτ).2.continuousWithinAt
    -- The comparison point `w(τ) = max(x(τ), y(τ))` is in `X`, since `X` is rectangular.
    have hwX : ∀ τ ≥ 0, x τ ⊔ y τ ∈ univ.pi I := fun τ hτ k _ => by
      change max (x τ k) (y τ k) ∈ I k
      rcases max_choice (x τ k) (y τ k) with h | h <;> rw [h]
      · exact hxX τ hτ k trivial
      · exact hyX τ hτ k trivial
    -- `L`: a bound of `‖J‖` on the compact set `K ⊆ X` swept by the segments from `x(τ)` to
    -- `w(τ)`, `τ ∈ [0, t]`.
    set K := (fun p : ℝ × ℝ => x p.1 + p.2 • (x p.1 ⊔ y p.1 - x p.1)) '' (Icc 0 t ×ˢ Icc 0 1)
    have hKX : K ⊆ univ.pi I := by
      rintro _ ⟨p, hp, rfl⟩
      exact hXc.add_smul_sub_mem (hxX _ hp.1.1) (hwX _ hp.1.1) hp.2
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_
      have hx' : ContinuousOn (fun p : ℝ × ℝ => x p.1) (Icc 0 t ×ˢ Icc 0 1) :=
        hxc.comp continuousOn_fst fun p hp => hp.1.1
      have hy' : ContinuousOn (fun p : ℝ × ℝ => y p.1) (Icc 0 t ×ˢ Icc 0 1) :=
        hyc.comp continuousOn_fst fun p hp => hp.1.1
      exact hx'.add (continuousOn_snd.smul ((hx'.sup hy').sub hx'))
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hJc'.mono hKX)
    set L := max C 0
    -- `m(τ) = max(0, maxᵢ (yᵢ(τ) - xᵢ(τ)))`, a maximum over `Option n`.
    set g : Option n → ℝ → ℝ := fun o τ => o.elim 0 fun i => y τ i - x τ i
    set m := fun τ => ⨆ o, g o τ
    have hle_m : ∀ o τ, g o τ ≤ m τ := fun o τ =>
      le_ciSup (f := fun o => g o τ) (Set.finite_range _).bddAbove o
    have hm0 : ∀ τ, 0 ≤ m τ := fun τ => hle_m none τ
    -- At an index `i` attaining the maximum, (ii) for `y ≤ w`, `yᵢ = wᵢ`, and the mean value
    -- theorem on the segment from `x` to `w` give `fᵢ(y) - fᵢ(x) ≤ fᵢ(w) - fᵢ(x) ≤ L ‖w - x‖`,
    -- and `‖w - x‖ ≤ m`.
    have hcomp : ∀ τ ∈ Icc 0 t, ∀ i, y τ i - x τ i = m τ →
        f (y τ) i - f (x τ) i ≤ L * m τ := by
      intro τ hτ i hi
      set w := x τ ⊔ y τ
      have hseg : segment ℝ (x τ) w ⊆ K := by
        rw [segment_eq_image']
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨(τ, r), ⟨hτ, hr⟩, rfl⟩
      calc f (y τ) i - f (x τ) i
          ≤ f w i - f (x τ) i := sub_le_sub_right (h2 w (hwX τ hτ.1) (y τ) (hyX τ hτ.1)
            le_sup_right i (max_eq_right (show x τ i ≤ y τ i by linarith [hm0 τ])).symm) _
        _ ≤ ‖f w - f (x τ)‖ := (le_abs_self _).trans (norm_le_pi_norm (f w - f (x τ)) i)
        _ ≤ L * ‖w - x τ‖ := (convex_segment (x τ) w).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f' := fun z => (J z).toCLM) (fun z hz => (hJ z (hKX (hseg hz))).hasFDerivWithinAt)
            (fun z hz => (hC z (hseg hz)).trans (le_max_left C 0)) (left_mem_segment ℝ _ _)
            (right_mem_segment ℝ _ _)
        _ ≤ L * m τ := by
          refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (hm0 τ)).2 fun k => ?_)
            (le_max_right C 0)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (le_sup_left : x τ ≤ w) k)]
          rcases le_total (x τ k) (y τ k) with h | h
          · have hk : y τ k - x τ k ≤ m τ := hle_m (some k) τ
            simpa [w, max_eq_right h] using hk
          · simpa [w, max_eq_left h] using hm0 τ
    -- Danskin's Lemma: `D⁺ m(τ) ≤ L m(τ)` for `τ ∈ (0, t)`, where both solutions are
    -- differentiable.
    have hD : ∀ τ ∈ Ioo 0 t, D⁺ m τ ≤ ((L * m τ : ℝ) : EReal) := by
      intro τ hτ
      rw [(diniDeriv_iSup_eq (f := g) (f' := fun o => o.elim 0 fun i => f (y τ) i - f (x τ) i)
        fun o => ?_).1]
      · refine iSup₂_le fun o ho => EReal.coe_le_coe_iff.2 ?_
        cases o with
        | none => exact mul_nonneg (le_max_right C 0) (hm0 τ)
        | some i => exact hcomp τ (Ioo_subset_Icc_self hτ) i ho
      · cases o with
        | none => exact hasDerivAt_const τ 0
        | some i =>
          exact (hasDerivAt_pi.1 ((hflow y₀ hy₀ τ hτ.1.le).2.hasDerivAt (Ici_mem_nhds hτ.1)) i).sub
            (hasDerivAt_pi.1 ((hflow x₀ hx₀ τ hτ.1.le).2.hasDerivAt (Ici_mem_nhds hτ.1)) i)
    -- `m` is continuous and `m(0) = 0`, as `y₀ ≤ x₀`.
    have hmc : ContinuousOn m (Ici 0) := by
      simpa only [m, ← Finset.sup'_univ_eq_ciSup] using
        ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun o _ => by
          cases o with
          | none => exact continuousOn_const
          | some i =>
            exact ((continuous_apply i).comp_continuousOn hyc).sub
              ((continuous_apply i).comp_continuousOn hxc)
    have hm_zero : m 0 = 0 := le_antisymm (ciSup_le fun o => by
        cases o with
        | none => exact le_rfl
        | some i => simpa [g, x, y] using hyx i) (hm0 0)
    -- Grönwall's inequality on `[ε, t]`: `m(t) ≤ m(ε) e^{L (t - ε)}`, which tends to `m(0) = 0`
    -- as `ε → 0⁺`.  So `m(t) ≤ 0`, that is, `y(t) ≤ x(t)`.
    have hgron : ∀ ε ∈ Ioo 0 t, m t ≤ m ε * Real.exp (L * (t - ε)) := fun ε hε =>
      le_mul_exp_of_diniDerivRight_le (hmc.mono fun r hr => hε.1.le.trans hr.1)
        (fun τ hτ => hD τ ⟨hε.1.trans_le hτ.1, hτ.2⟩) t ⟨hε.2.le, le_rfl⟩
    have hlim : Tendsto (fun ε => m ε * Real.exp (L * (t - ε))) (𝓝[>] 0) (𝓝 0) := by
      simpa [hm_zero, Pi.mul_def] using (((hmc 0 (mem_Ici.2 le_rfl)).mono
        Ioi_subset_Ici_self).mul (by fun_prop : Continuous fun ε : ℝ =>
          Real.exp (L * (t - ε))).continuousWithinAt).tendsto
    have hmt : m t ≤ 0 := ge_of_tendsto hlim
      (Filter.mem_of_superset (Ioo_mem_nhdsGT ht) fun ε hε => hgron ε hε)
    exact fun i => sub_nonpos.1 ((hle_m (some i) t).trans hmt)
  tfae_finish

/-- The integral Kamke–Müller condition for a `C¹`, forward complete, monotone field on `ℝⁿ`:
`f y i ≤ f x i` whenever `y ≤ x` and `y i = x i`. -/
private lemma kamke_muller_integral_of_monotone
    (hf : ContDiff ℝ 1 f)
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[autonomousTI f]_t x)) :
    ∀ x y : n → ℝ, y ≤ x → ∀ i, y i = x i → f y i ≤ f x i := by
  classical
  -- the Kamke–Müller theorem on `X = ℝⁿ`, with the Jacobian `J x` of `f` at `x`
  set J : (n → ℝ) → Matrix n n ℝ := fun x => LinearMap.toMatrix' (fderiv ℝ f x)
  have hJ : ∀ x ∈ univ.pi fun _ => univ, HasJacobianAt f (J x) x := fun x _ => by
    convert (hf.differentiable one_ne_zero x).hasFDerivAt
    ext v : 1
    simp [J]
  have hJc : ContinuousOn J (univ.pi fun _ => univ) :=
    (((LinearMap.toMatrix' : ((n → ℝ) →ₗ[ℝ] n → ℝ) ≃ₗ[ℝ] Matrix n n ℝ).toLinearMap ∘ₗ
      ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional.comp
        (hf.continuous_fderiv one_ne_zero)).continuousOn
  have hiff := (kamke_muller (fun _ => ordConnected_univ) (fun _ => by simp) hJ hJc
    (fun _ _ _ _ _ _ _ => by simp) (by simpa using hfc)).out 1 2
  simpa using hiff.1 fun t ht => (hmono t ht).monotoneOn _

/-- **Invariant orthants of a monotone system**: for a `C¹`, forward complete, monotone field on
`n → ℝ`, the orthant `{x | a ≤ x}` is forward invariant if and only if `f a ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.24(i). -/
@[blueprint "ctds:lemma:mon+pos:i"
  (title := "Invariant orthants of a monotone system")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R}^n \to \mathbb{R}^n$ be continuously differentiable,
    $\dot x = f(x)$ forward complete (\cref{def:continuousSystem-isForwardCompleteOn}) and
    monotone: its flow $\varphi_t$ (\cref{def:continuousSystem-stateTransitionMap}) is order
    preserving for all $t \ge 0$.  Let $a \in \mathbb{R}^n$.  The
    orthant $\{x : a \le x\}$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}) if and only if $f(a) \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.24(i). -/)
  (proof := /-- The Kamke--M\"uller theorem (\cref{ctds:thm:Kamke}) on $X = \mathbb{R}^n$, with
    the Jacobian of $f$, gives the integral condition: $f_i(y) \le f_i(x)$ whenever $y \le x$ and
    $y_i = x_i$.  The orthant is invariant if and only if $f_i(x) \ge 0$ for all $x \ge a$ with
    $x_i = a_i$ (\cref{ctds:eq:Nagumo-condition-positive}).  At the corner $x = a$ every coordinate
    is active, which gives $f(a) \ge 0$.  Conversely, if $f(a) \ge 0$, the integral condition for
    $a \le x$ gives $f_i(x) \ge f_i(a) \ge 0$. -/)]
theorem isForwardInvariant_Ici_iff_of_monotone
    (hf : ContDiff ℝ 1 f)
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[autonomousTI f]_t x))
    (a : n → ℝ) :
    (autonomousTI f).IsForwardInvariant (Ici a) ↔ 0 ≤ f a := by
  -- The orthant is invariant iff `f x i ≥ 0` on each face `x i = a i`.  At the corner `a` every
  -- coordinate is active, which gives `f a ≥ 0`; conversely, on the `i`-th face
  -- `f x i ≥ f a i ≥ 0` by the Kamke–Müller condition for `a ≤ x`.
  rw [isForwardInvariant_Ici_iff hf.locallyLipschitz]
  exact ⟨fun h i => h a (mem_Ici.2 le_rfl) i rfl,
    fun h x hx i hi =>
      (h i).trans (kamke_muller_integral_of_monotone hf hfc hmono x a hx i hi.symm)⟩

/-- **Invariant boxes of a monotone system**: for a `C¹`, forward complete, monotone field on
`n → ℝ` and `a < b` entrywise (`StrongLT a b`), the box `{x | a ≤ x ≤ b}` is forward
invariant if and only if `f a ≥ 0` and `f b ≤ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.24(ii). -/
@[blueprint "ctds:lemma:mon+pos:ii"
  (title := "Invariant boxes of a monotone system")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ and $\dot x = f(x)$ be as in \cref{ctds:lemma:mon+pos:i}, and
    $a, b \in \mathbb{R}^n$ with $a_i < b_i$ for all $i$.  The box $\{x : a \le x \le b\}$ is
    forward invariant (\cref{def:continuousSystem-isForwardInvariant}) if and only if
    $f(a) \ge 0$ and $f(b) \le 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.24(ii). -/)
  (proof := /-- As \cref{ctds:lemma:mon+pos:i}, with \cref{ctds:eq:Nagumo-condition-hypercube}:
    the corners $a$ and $b$ lie on all lower, respectively upper, faces, which gives $f(a) \ge 0$
    and $f(b) \le 0$; conversely, the integral Kamke--M\"uller condition (\cref{ctds:thm:Kamke})
    gives $f_i(x) \ge f_i(a)$ on the lower faces and $f_i(x) \le f_i(b)$ on the upper ones. -/)]
theorem isForwardInvariant_Icc_iff_of_monotone
    (hf : ContDiff ℝ 1 f)
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[autonomousTI f]_t x))
    {a b : n → ℝ}
    (hab : StrongLT a b) :
    (autonomousTI f).IsForwardInvariant (Icc a b) ↔ 0 ≤ f a ∧ f b ≤ 0 := by
  have hkm := kamke_muller_integral_of_monotone hf hfc hmono
  -- The box is invariant iff `f x i ≥ 0` on each lower face `x i = a i` and `f x i ≤ 0` on each
  -- upper face `x i = b i`.  The corners `a` and `b` lie on all lower, respectively upper,
  -- faces, which gives `f a ≥ 0` and `f b ≤ 0`; conversely, the Kamke–Müller condition gives
  -- `f x i ≥ f a i` on the lower faces (`a ≤ x`) and `f x i ≤ f b i` on the upper ones (`x ≤ b`).
  rw [isForwardInvariant_Icc_iff hf.locallyLipschitz]
  refine ⟨fun h => ⟨fun i => (h a ⟨le_rfl, hab.le⟩ i).1 rfl,
      fun i => (h b ⟨hab.le, le_rfl⟩ i).2 rfl⟩,
    fun h x hx i => ⟨fun hi => (h.1 i).trans (hkm x a hx.1 i hi.symm),
      fun hi => (hkm b x hx.2 i hi).trans (h.2 i)⟩⟩

/-- **The zero solution of a positive monotone system is nondecreasing**: for a `C¹`, forward
complete, monotone field `f` on `n → ℝ` whose nonnegative orthant is forward invariant,
`t ↦ φ[autonomousTI f]_t 0` is entrywise nondecreasing on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.24(iv). -/
@[blueprint "ctds:lemma:mon+pos:iv"
  (title := "The zero solution of a positive monotone system is nondecreasing")
  (latexEnv := "lemma")
  (statement := /-- Let $f$ and $\dot x = f(x)$ be as in \cref{ctds:lemma:mon+pos:i}, and let
    the system be positive: $\mathbb{R}^n_{\ge 0}$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Then the zero solution
    $z(t) = \varphi_t(0)$ is entrywise nondecreasing on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.24(iv). -/)
  (proof := /-- $f$ is locally Lipschitz, so solutions are unique
    (\cref{lem:continuousSystem-hasUniqueSolutionsOn-of-locallyLipschitzOn-autonomousTI}), and
    by forward completeness $z$ is a trajectory on $[0, \infty)$
    (\cref{lem:continuousSystem-isTrajectoryOn-stateTransitionMap-Ici}).  The shifted
    solution $\tau \mapsto z(\tau + s)$ (\cref{lem:continuousSystem-isTrajectoryOn-comp-add})
    starts at $z(s)$, so it is given by the flow
    (\cref{lem:continuousSystem-eq-stateTransitionMap}): $z(t + s) = \varphi_t(z(s))$.
    Positivity gives $z(s) \ge 0$, so by monotonicity
    $z(t + s) = \varphi_t(z(s)) \ge \varphi_t(0) = z(t)$. -/)]
theorem monotoneOn_stateTransitionMap_zero
    (hf : ContDiff ℝ 1 f)
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[autonomousTI f]_t x))
    (hpos : (autonomousTI f).IsForwardInvariant (Ici 0)) :
    MonotoneOn (fun t => φ[autonomousTI f]_t 0) (Ici 0) := by
  -- Solutions are unique, `f` being `C¹` and hence locally Lipschitz.
  have hu : (autonomousTI f).HasUniqueSolutions :=
    hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI
      hf.locallyLipschitz.locallyLipschitzOn
  -- `z(t) = φ_t(0)` is a trajectory on `[0, ∞)`.
  have hz : (autonomousTI f).IsTrajectoryOn (fun t => φ[autonomousTI f]_t 0) (Ici 0) :=
    isTrajectoryOn_stateTransitionMap_Ici (fun t₀ => hfc.of_zero t₀) hu 0 0
  intro a ha b hb hab
  -- The shifted solution `t ↦ z(t + (b - a))` is the solution from `z(b - a)`, so
  -- `z(b) = φ_a(z(b - a))`.
  have hshift : φ[autonomousTI f]_b 0 = φ[autonomousTI f]_a (φ[autonomousTI f]_(b - a) 0) := by
    have h := eq_stateTransitionMap hu
      (hz.comp_add_of_mapsTo (isTimeInvariant_autonomousTI f) (b - a) fun t ht =>
        mem_Ici.2 (by linarith [ht.1, sub_nonneg.2 hab])) a ⟨ha, le_rfl⟩
    simpa using h
  -- `z(b - a) ≥ 0` by positivity, so `z(a) = φ_a(0) ≤ φ_a(z(b - a)) = z(b)` by monotonicity.
  have hpos' : 0 ≤ φ[autonomousTI f]_(b - a) 0 :=
    hz.mapsTo_of_isForwardInvariant hpos (by simp) (sub_nonneg.2 hab)
  simpa only [hshift] using hmono a ha hpos'

/-- **The zero solution of a positive monotone system converges or is unbounded**: under the
hypotheses of `monotoneOn_stateTransitionMap_zero`, `t ↦ φ[autonomousTI f]_t 0` either converges to
an equilibrium or is unbounded on `[0, ∞)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.24(v). -/
@[blueprint "ctds:lemma:mon+pos:v"
  (title := "The zero solution of a positive monotone system converges or is unbounded")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of \cref{ctds:lemma:mon+pos:iv}, the zero solution
    $z(t) = \varphi_t(0)$ either converges to an equilibrium $x^{\star}$, $f(x^{\star}) = 0$, or
    is unbounded on $[0, \infty)$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.24(v). -/)
  (proof := /-- If $z$ is bounded, each entry is nondecreasing (\cref{ctds:lemma:mon+pos:iv})
    and bounded, so $z(t) \to x^{\star}$.  Fix $s \ge 0$.  The shifted solutions
    $\tau \mapsto z(\tau + k)$, $k \in \mathbb{N}$
    (\cref{lem:continuousSystem-isTrajectoryOn-comp-add}), start at $z(k) \to x^{\star}$, and on
    $[0, s]$ they and the solution from $x^{\star}$ stay in the compact set
    $\overline{z([0, \infty))} \cup \{\varphi_\tau(x^{\star}) : \tau \in [0, s]\}$, where $f$ is
    Lipschitz.  By continuous dependence on the initial state
    (\cref{thm:continuousSystem-tendstoUniformlyOn-of-tendsto-initial}),
    $\varphi_s(x^{\star}) = \lim_k z(s + k) = x^{\star}$.  So the solution from $x^{\star}$ is
    constant, and its derivative $f(x^{\star})$ at $0$ vanishes. -/)]
theorem tendsto_or_not_isBounded_stateTransitionMap_zero
    (hf : ContDiff ℝ 1 f)
    (hfc : (autonomousTI f).IsForwardCompleteOn 0 univ)
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[autonomousTI f]_t x))
    (hpos : (autonomousTI f).IsForwardInvariant (Ici 0)) :
    (∃ xstar, f xstar = 0 ∧ Tendsto (fun t => φ[autonomousTI f]_t 0) atTop (𝓝 xstar)) ∨
      ¬ Bornology.IsBounded ((fun t => φ[autonomousTI f]_t 0) '' Ici 0) := by
  rw [or_iff_not_imp_right, not_not]
  intro hbdd
  set z := fun t => φ[autonomousTI f]_t 0
  -- Solutions are unique, `f` being `C¹` and hence locally Lipschitz.
  have hu : (autonomousTI f).HasUniqueSolutions :=
    hasUniqueSolutionsOn_of_locallyLipschitzOn_autonomousTI
      hf.locallyLipschitz.locallyLipschitzOn
  have hfc' : (autonomousTI f).IsForwardComplete := fun t₀ => hfc.of_zero t₀
  -- `z` is nondecreasing and bounded, so it converges to some `xstar`.
  obtain ⟨xstar, hlim⟩ : ∃ xstar, Tendsto z atTop (𝓝 xstar) := by
    have hmon := monotoneOn_stateTransitionMap_zero hf hfc hmono hpos
    have hg : Monotone fun t => z (max 0 t) := fun a b hab =>
      hmon (le_max_left 0 a) (le_max_left 0 b) (max_le_max le_rfl hab)
    have hgb : BddAbove (range fun t => z (max 0 t)) :=
      hbdd.bddAbove.mono (by rintro _ ⟨t, rfl⟩; exact ⟨max 0 t, le_max_left 0 t, rfl⟩)
    refine ⟨_, (tendsto_atTop_ciSup hg hgb).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [max_eq_right ht]
  refine ⟨xstar, ?_, hlim⟩
  set y := fun τ => φ[autonomousTI f]_τ xstar
  have hy : (autonomousTI f).IsTrajectoryOn y (Ici 0) :=
    isTrajectoryOn_stateTransitionMap_Ici hfc' hu 0 xstar
  -- `xstar` is fixed by the flow: `φ_σ(z(k)) = z(σ + k)` tends both to `xstar` and, by
  -- continuous dependence on the initial state, to `φ_σ(xstar)`.
  have hfix : ∀ σ ≥ 0, y σ = xstar := by
    intro σ hσ
    -- the trajectories `τ ↦ z(τ + k)` and `y` on `[0, σ]` stay in the compact set
    -- `closure (z '' [0, ∞)) ∪ y '' [0, σ]`
    have h := tendstoUniformlyOn_of_tendsto_initial (t₀ := 0) (t₁ := σ)
      (x := fun (k : ℕ) τ => z (τ + k))
      (hbdd.isCompact_closure.union (isCompact_Icc.image_of_continuousOn
        ((hy.continuousOn ordConnected_Ici).mono Icc_subset_Ici_self)))
      hf.locallyLipschitz.locallyLipschitzOn
      (fun k => (isTrajectoryOn_stateTransitionMap_Ici hfc' hu 0 0).comp_add_of_mapsTo
        (isTimeInvariant_autonomousTI f) k fun τ hτ =>
          mem_Ici.2 (by linarith [hτ.1, k.cast_nonneg (α := ℝ)]))
      (fun k τ hτ => Or.inl (subset_closure ⟨τ + k, mem_Ici.2 (by linarith [hτ.1]), rfl⟩))
      (hy.mono Icc_subset_Ici_self) (fun τ hτ => Or.inr ⟨τ, hτ, rfl⟩)
      (by simpa [y, Function.comp_def] using hlim.comp tendsto_natCast_atTop_atTop)
    exact tendsto_nhds_unique (h.tendsto_at ⟨hσ, le_rfl⟩)
      (hlim.comp (tendsto_atTop_add_const_left _ σ tendsto_natCast_atTop_atTop))
  -- So the solution from `xstar` is constant, and its derivative `f(xstar)` at `0` vanishes.
  have hder : HasDerivWithinAt y (f xstar) (Ici 0) 0 := by
    simpa using isIntegralCurveOn_stateTransitionMap_Ici
      (continuous_uncurry_vectorField_of_autonomousTI hf.continuous) hfc' hu 0 xstar 0 self_mem_Ici
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hder
    ((hasDerivWithinAt_const 0 (Ici 0) xstar).congr hfix (hfix 0 le_rfl))

/-- **The zero solution bounds the solutions of a positive monotone system from below**: if the
flow is order preserving and the nonnegative orthant is forward invariant, then
`0 ≤ φ[s]_t 0 ≤ φ[s]_t x₀` for every `x₀ ≥ 0` and `t ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 2.24(vi). -/
@[blueprint "ctds:lemma:mon+pos:vi"
  (title := "The zero solution bounds the solutions of a positive monotone system")
  (latexEnv := "lemma")
  (statement := /-- Let the flow $\varphi_t$ of $\dot x = F(x)$ on $\mathbb{R}^n$
    (\cref{def:continuousSystem-stateTransitionMap}) be order preserving for all $t \ge 0$, and
    let the system be positive: $\mathbb{R}^n_{\ge 0}$ is forward invariant
    (\cref{def:continuousSystem-isForwardInvariant}).  Then
    $0 \le \varphi_t(0) \le \varphi_t(x_0)$ for all $x_0 \ge 0$ and $t \ge 0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Lemma~2.24(vi). -/)
  (proof := /-- $0 \le \varphi_t(0)$ by positivity, and $\varphi_t(0) \le \varphi_t(x_0)$ by
    monotonicity, as $0 \le x_0$. -/)]
theorem stateTransitionMap_zero_mem_Icc
    (hmono : ∀ t ≥ 0, Monotone (fun x => φ[s]_t x))
    (hpos : s.IsForwardInvariant (Ici 0))
    {x₀ : n → ℝ}
    (hx₀ : 0 ≤ x₀)
    {t : ℝ}
    (ht : 0 ≤ t) :
    φ[s]_t 0 ∈ Icc 0 (φ[s]_t x₀) := by
  -- `0 ≤ φ_t(0)`: the trajectory chosen by `φ` stays in the orthant, and outside the existence
  -- interval `φ_t(0) = 0`.
  have hzero : 0 ≤ φ[s]_t 0 := by
    by_cases h : t ∈ s.existenceInterval 0 0
    · obtain ⟨x, hx₀, hx, hφ⟩ := exists_isTrajectoryOn_stateTransitionMap_eq h
      rw [hφ]
      exact hpos 0 t x hx (by rw [hx₀]; exact mem_Ici.2 le_rfl) t ⟨ht, le_rfl⟩
    · exact (stateTransitionMap_of_notMem h).ge
  exact ⟨hzero, hmono t ht hx₀⟩

end Monotone

/-! ### Cascades -/

section Cascade

variable {E₂ W : Type*}

/-- The **cascade** of `s₁`, driven by the state of `s₂`, with `s₂`, driven by the external input:
`ẋ₁ = F₁(t, x₁, x₂)`, `ẋ₂ = F₂(t, x₂, w)`.  With `W = Unit` this is the cascade of `s₁` with a
system with no controls. -/
@[simps, blueprint "def:continuousSystem-cascade"
  (title := "Cascade of continuous-time systems")
  (statement := /-- For a system $s_1$ whose input space is the state space of a system $s_2$
    with input $w$, the \emph{cascade} is the system on pairs $(x_1, x_2)$ with input $w$
    \[
      \dot x_1 = F_1(t, x_1, x_2), \qquad \dot x_2 = F_2(t, x_2, w):
    \]
    the state of $s_2$ drives $s_1$. -/)]
def cascade (s₁ : ContinuousSystem E E₂) (s₂ : ContinuousSystem E₂ W) :
    ContinuousSystem (E × E₂) W where
  F t x w := (s₁.F t x.1 x.2, s₂.F t x.2 w)

/-- A trajectory of the cascade forced by `u` is a pair of trajectories: of `s₁` forced by the
state `x₂` of `s₂`, and of `s₂` forced by `u`. -/
@[blueprint "lem:continuousSystem-cascade-isTrajectoryOn-iff"
  (title := "Trajectories of a cascade")
  (latexEnv := "lemma")
  (statement := /-- A map $(x_1, x_2)$ is a trajectory of the cascade
    (\cref{def:continuousSystem-cascade}) forced by $w$ (\cref{def:continuousSystem-forcedBy}) on
    $I$ exactly when $x_1$ is a trajectory of $s_1$ forced by $x_2$ on $I$ and $x_2$ is a
    trajectory of $s_2$ forced by $w$ on $I$. -/)]
lemma cascade_isTrajectoryOn_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] {s₁ : ContinuousSystem E E₂}
    {s₂ : ContinuousSystem E₂ W} {u : ℝ → W} {x : ℝ → E × E₂} {I : Set ℝ} :
    ((cascade s₁ s₂).forcedBy u).IsTrajectoryOn x I ↔
      (s₁.forcedBy fun τ => (x τ).2).IsTrajectoryOn (fun τ => (x τ).1) I ∧
        (s₂.forcedBy u).IsTrajectoryOn (fun τ => (x τ).2) I := by
  -- along `x`, the field of the cascade is the pair of the fields of `s₁` and `s₂`
  have hfield (τ : ℝ) : ((cascade s₁ s₂).forcedBy u).vectorField τ (x τ) =
      ((s₁.forcedBy fun σ => (x σ).2).vectorField τ (x τ).1,
        (s₂.forcedBy u).vectorField τ (x τ).2) := by
    simp only [forcedBy_vectorField, cascade_F]
  have hfst (τ : ℝ) : (s₁.forcedBy fun σ => (x σ).2).vectorField τ (x τ).1 =
      ContinuousLinearMap.fst ℝ E E₂ (((cascade s₁ s₂).forcedBy u).vectorField τ (x τ)) :=
    (congrArg Prod.fst (hfield τ)).symm
  have hsnd (τ : ℝ) : (s₂.forcedBy u).vectorField τ (x τ).2 =
      ContinuousLinearMap.snd ℝ E E₂ (((cascade s₁ s₂).forcedBy u).vectorField τ (x τ)) :=
    (congrArg Prod.snd (hfield τ)).symm
  constructor
  · intro hx
    -- the integral of a pair is the pair of integrals
    refine ⟨fun a b hab hJ => ?_, fun a b hab hJ => ?_⟩ <;>
      obtain ⟨h_int, h_eq⟩ := hx a b hab hJ
    · have h_int₁ := (ContinuousLinearMap.fst ℝ E E₂).integrable_comp h_int.1
      have h_int₁' := (ContinuousLinearMap.fst ℝ E E₂).integrable_comp h_int.2
      simp only [hfst]
      refine ⟨⟨h_int₁, h_int₁'⟩, ?_⟩
      exact (congrArg Prod.fst h_eq).trans
        ((ContinuousLinearMap.fst ℝ E E₂).intervalIntegral_comp_comm h_int).symm
    · have h_int₂ := (ContinuousLinearMap.snd ℝ E E₂).integrable_comp h_int.1
      have h_int₂' := (ContinuousLinearMap.snd ℝ E E₂).integrable_comp h_int.2
      simp only [hsnd]
      refine ⟨⟨h_int₂, h_int₂'⟩, ?_⟩
      exact (congrArg Prod.snd h_eq).trans
        ((ContinuousLinearMap.snd ℝ E E₂).intervalIntegral_comp_comm h_int).symm
  · rintro ⟨h₁, h₂⟩ a b hab hJ
    obtain ⟨hi₁, he₁⟩ := h₁ a b hab hJ
    obtain ⟨hi₂, he₂⟩ := h₂ a b hab hJ
    have h_int : IntervalIntegrable (fun τ => ((cascade s₁ s₂).forcedBy u).vectorField τ (x τ))
        MeasureTheory.volume a b := by
      simp only [hfield]
      exact ⟨hi₁.1.prodMk hi₂.1, hi₁.2.prodMk hi₂.2⟩
    simp only [hfst] at he₁
    simp only [hsnd] at he₂
    refine ⟨h_int, Prod.ext ?_ ?_⟩
    · exact he₁.trans ((ContinuousLinearMap.fst ℝ E E₂).intervalIntegral_comp_comm h_int)
    · exact he₂.trans ((ContinuousLinearMap.snd ℝ E E₂).intervalIntegral_comp_comm h_int)

end Cascade

end ContinuousSystem

/-! ## Systems with outputs -/

namespace ContinuousSystemWithOutput

variable {E U Y : Type*}

/-- The time-invariant system with outputs `ẋ = f(x, u)`, `y = g(x, u)`. -/
@[blueprint "def:continuousSystemWithOutput-controlledTI"
  (title := "Time-invariant continuous-time system with outputs")
  (statement := /-- The continuous-time system with outputs $\dot x = f(x, u)$, $y = g(x, u)$
    (\cref{def:continuousSystemWithOutput}), whose equations do not depend on time. -/)]
def controlledTI (f : E → U → E) (g : E → U → Y) : ContinuousSystemWithOutput E U Y where
  toContinuousSystem := ContinuousSystem.controlledTI f
  h := fun _ => g

/-- The dynamics of `controlledTI f g` are `ẋ = f(x, u)`. -/
@[simp] lemma controlledTI_toContinuousSystem (f : E → U → E) (g : E → U → Y) :
    (controlledTI f g).toContinuousSystem = ContinuousSystem.controlledTI f := rfl

@[simp] lemma controlledTI_h (f : E → U → E) (g : E → U → Y) (t : ℝ) :
    (controlledTI f g).h t = g := rfl

/-- The system with outputs is *time-invariant*: its state and output equations take the same form
at every time. -/
@[blueprint "def:continuousSystemWithOutput-isTimeInvariant"
  (title := "Time invariance, continuous-time system with outputs")
  (statement := /-- A continuous-time system with outputs is \emph{time-invariant} when
    $F(t, \cdot, \cdot)$ and $h(t, \cdot, \cdot)$ are the same for every $t$. -/)]
def IsTimeInvariant (s : ContinuousSystemWithOutput E U Y) : Prop :=
  ∀ t t' : ℝ, s.F t = s.F t' ∧ s.h t = s.h t'

/-- A system with outputs built by `controlledTI` is time-invariant. -/
@[simp, blueprint "lem:continuousSystemWithOutput-isTimeInvariant-controlledTI"
  (title := "Time-invariant systems with outputs are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:continuousSystemWithOutput-controlledTI} is
    time-invariant (\cref{def:continuousSystemWithOutput-isTimeInvariant}). -/)]
theorem isTimeInvariant_controlledTI (f : E → U → E) (g : E → U → Y) :
    (controlledTI f g).IsTimeInvariant :=
  fun t t' => ⟨ContinuousSystem.isTimeInvariant_controlledTI f t t', rfl⟩

/-- A time-invariant system with outputs is built by `controlledTI`. -/
@[blueprint "lem:continuousSystemWithOutput-isTimeInvariant-exists-eq"
  (title := "Time-invariant systems with outputs come from time-free data")
  (latexEnv := "lemma")
  (statement := /-- A time-invariant continuous-time system with outputs
    (\cref{def:continuousSystemWithOutput-isTimeInvariant}) is $\dot x = f(x, u)$, $y = g(x, u)$
    for some $f$ and $g$.  The converse of
    \cref{lem:continuousSystemWithOutput-isTimeInvariant-controlledTI}. -/)
  (proof := /-- Read $f$ and $g$ off at $t = 0$; time invariance says every other time agrees with
    it. -/)]
theorem IsTimeInvariant.exists_eq {s : ContinuousSystemWithOutput E U Y}
    (hs : s.IsTimeInvariant) :
    ∃ (f : E → U → E) (g : E → U → Y), s = controlledTI f g :=
  ⟨s.F 0, s.h 0,
    ContinuousSystemWithOutput.ext
      (funext fun t => (hs t 0).1.trans (ContinuousSystem.controlledTI_F (s.F 0) t).symm)
      (funext fun t => (hs t 0).2)⟩

/-- The output equation under the input signal `u`, `(t, x) ↦ h(t, x, u(t))`. -/
@[blueprint "def:continuousSystemWithOutput-outputMap"
  (title := "Output equation of a continuous-time system")
  (statement := /-- Under an input signal $u$, the output equation of a system with outputs
    (\cref{def:continuousSystemWithOutput}) is $(t, x) \mapsto h(t, x, u(t))$.  An instantaneous
    relation: no derivative appears. -/)]
def outputMap (s : ContinuousSystemWithOutput E U Y) (u : ℝ → U) : ℝ → E → Y :=
  fun t x => s.h t x (u t)

@[simp] lemma outputMap_apply (s : ContinuousSystemWithOutput E U Y) (u : ℝ → U) (t : ℝ) (x : E) :
    s.outputMap u t x = s.h t x (u t) := rfl

end ContinuousSystemWithOutput

/-! ## Equilibria of vector fields -/

open Set Filter Topology RealInnerProductSpace ConvexAnalysis in
/-- **Halpern–Bergman Equilibrium Theorem.**  Let `f` be continuous on an open set `U` of a
finite-dimensional real normed space, and `C ⊆ U` nonempty, compact, convex and forward
invariant for `ẋ = f(x)`.  Then `f` has an equilibrium in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 2.4. -/
@[blueprint "ctds:thm:Halpern-Bergman"
  (title := "Halpern--Bergman Equilibrium Theorem")
  (statement := /-- Let $E$ be a finite-dimensional real normed space, $U \subseteq E$
    open, $f : E \to E$ continuous on $U$, and $C \subseteq U$ nonempty, compact, convex and
    forward invariant for $\dot x = f(x)$ (\cref{def:continuousSystem-isForwardInvariant}).  Then
    $f(x^\star) = 0$ for some $x^\star \in C$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2), Theorem~2.4. -/)
  (proof := /-- Fix a linear homeomorphism $e : E \to \mathbb{R}^n$; the set $D = e(C)$ is
    nonempty, compact and convex.  The Euclidean projection $\mathrm{proj}_D$ onto $D$ is well
    defined and nonexpansive, so $T(x) = e^{-1}\bigl(\mathrm{proj}_D(e(x) + e(f(x)))\bigr)$ is a
    continuous self-map of $C$; by Brouwer's theorem (\cref{thm:brouwer}) it has a fixed point
    $x^\star \in C$, and the variational characterization of the projection gives
    $\langle e(f(x^\star)), e(y) - e(x^\star) \rangle \le 0$ for all $y \in C$.  By Peano's
    theorem (\cref{thm:peano}) there is a solution $x$ on some $[0, T]$ with $x(0) = x^\star$; it
    is a trajectory (\cref{lem:continuousSystem-isTrajectoryOn-of-isIntegralCurveOn}), so it
    stays in $C$ by invariance.  Taking $y = x(t)$ and dividing by $t > 0$,
    $\langle e(f(x^\star)), e\bigl((x(t) - x^\star)/t\bigr) \rangle \le 0$; letting
    $t \to 0^{+}$, $\|e(f(x^\star))\|_2^2 \le 0$, so $f(x^\star) = 0$ as $e$ is injective.
    Peano is applied to the field $(t, x) \mapsto f(x)$ on $\mathbb{R} \times U$, with $T$
    shrunk so that the solution stays in the open set $U$; along it $f \circ x$ is continuous,
    which gives the integrability that makes it a trajectory. -/)]
theorem halpern_bergman {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E}
    {U C : Set E}
    (hU : IsOpen U)
    (hf : ContinuousOn f U)
    (hCU : C ⊆ U)
    (hne : C.Nonempty)
    (hconv : Convex ℝ C)
    (hcpt : IsCompact C)
    (hinv : (ContinuousSystem.autonomousTI f).IsForwardInvariant C) :
    ∃ xstar ∈ C, f xstar = 0 := by
  -- a linear homeomorphism `e` onto Euclidean space carries `C` to a compact convex set `D`
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set D := e '' C
  have hD : D.Nonempty ∧ Convex ℝ D ∧ IsClosed D :=
    ⟨hne.image e, hconv.linear_image e.toLinearEquiv.toLinearMap,
      (hcpt.image e.continuous).isClosed⟩
  -- `P` is the Euclidean projection onto `D`
  set P := proj[D]
  have hP (x p) := eq_prox_convexIndicator_iff (x := x) (p := p) hD.1 hD.2.1 hD.2.2 one_pos
  -- Brouwer: `x ↦ e⁻¹ (P (e x + e (f x)))` has a fixed point `xstar ∈ C`
  obtain ⟨xstar, hxstar, hfix⟩ := brouwer (T := fun x => e.symm (P (e x + e (f x)))) hne hconv
    hcpt (e.symm.continuous.comp_continuousOn
      ((lipschitzWith_prox (isClosedConvexProper_convexIndicator hD.1 hD.2.1 hD.2.2)
        one_pos).continuous.comp_continuousOn
          (e.continuous.comp_continuousOn continuousOn_id |>.add
            (e.continuous.comp_continuousOn (hf.mono hCU)))))
    (fun x _ => by
      obtain ⟨y, hy, hyx⟩ : P (e x + e (f x)) ∈ D := ((hP _ _).1 rfl).1
      dsimp only
      rwa [← hyx, e.symm_apply_apply])
  -- the variational inequality `⟪e (f xstar), e y - e xstar⟫ ≤ 0` on `C`
  have hvar : ∀ y ∈ C, ⟪e (f xstar), e y - e xstar⟫ ≤ 0 := by
    have hfix' : e xstar = P (e xstar + e (f xstar)) := by
      simpa using congrArg e hfix.symm
    intro y hy
    simpa using ((hP _ _).1 hfix').2 (e y) ⟨y, hy, rfl⟩
  -- Peano: a solution `α` of `ẋ = f(x)` on `[0, T]` with `α 0 = xstar`
  obtain ⟨T, hT, α, hα0, hα⟩ := peano (f := fun _ => f) (isOpen_univ.prod hU)
    (hf.comp continuousOn_snd fun _ hp => hp.2) (t₀ := 0) (x₀ := xstar) ⟨trivial, hCU hxstar⟩
  rw [zero_add] at hα
  -- shrink `T` to `τ` so that `α` stays in the open set `U` on `[0, τ]`
  obtain ⟨τ, hτ, hτU⟩ : ∃ τ > 0, Icc 0 τ ⊆ Icc 0 T ∩ α ⁻¹' U := by
    refine mem_nhdsGE_iff_exists_Icc_subset.1 ?_
    rw [← nhdsWithin_Icc_eq_nhdsGE hT]
    exact inter_mem self_mem_nhdsWithin ((hα.continuousOn 0 ⟨le_rfl, hT.le⟩)
      |>.preimage_mem_nhdsWithin (hU.mem_nhds (hα0 ▸ hCU hxstar)))
  -- `α` is a trajectory on `[0, τ]`, since `f ∘ α` is continuous there
  have htraj : (ContinuousSystem.autonomousTI f).IsTrajectoryOn α (Icc 0 τ) := by
    refine ContinuousSystem.isTrajectoryOn_of_isIntegralCurveOn ?_ fun a b hab habτ => ?_
    · rw [ContinuousSystem.autonomousTI_eq_autonomousTV,
        ContinuousSystem.vectorField_autonomousTV]
      exact hα.mono fun t ht => (hτU ht).1
    · simp only [ContinuousSystem.vectorField_autonomousTI]
      exact (hf.comp (hα.continuousOn.mono fun t ht => (hτU (habτ ht)).1)
        fun t ht => (hτU (habτ ht)).2).intervalIntegrable_of_Icc hab
  -- so it stays in `C` by invariance
  have hC : ∀ t ∈ Icc 0 τ, α t ∈ C := hinv 0 τ α htraj (hα0 ▸ hxstar)
  -- the slopes `⟪e (f xstar), e ((α t - xstar) / t)⟫ ≤ 0` tend to `‖e (f xstar)‖²` as `t → 0⁺`
  have hslope : Tendsto (slope α 0) (𝓝[>] 0) (𝓝 (f xstar)) := by
    refine (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).1 ?_
    exact hα0 ▸ (hα 0 ⟨le_rfl, hT.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self)
  refine ⟨xstar, hxstar, e.map_eq_zero_iff.1 (real_inner_self_nonpos.1 (le_of_tendsto
    (tendsto_const_nhds.inner ((e.continuous.tendsto _).comp hslope)) ?_))⟩
  filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
  rw [Function.comp_apply, slope_def_module, map_smul, inner_smul_right, hα0, map_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (sub_nonneg.2 ht.1.le))
    (hvar _ (hC t ⟨ht.1.le, ht.2.le⟩))
