/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.Basic
public import Architect

/-!
# `Systems.Discrete` — the general discrete-time system

The most general discrete-time system the library considers,

* `DiscreteSystem E U` — `x⁺ = F(k, x, u)`, with `k ∈ ℕ`,

with state space `E` and input space `U`.  `DiscreteSystemWithOutput E U Y` adds a readout
`y = h(k, x, u)` in an output space `Y`.  The linear systems of `LinearSystems.Discrete` are
special cases.

This is the discrete-time counterpart of `ContinuousSystem` in `Systems.Continuous`, which
explains the design: why the two time domains are separate objects, and that "autonomous" means
*without controls*, that is, with input space `Unit`.  The API here carries the same names.

## Special cases

* `controlledTI f` — `x⁺ = f(x, u)`;
* `autonomousTV f` — `x⁺ = f(k, x)`, a system with no controls;
* `autonomousTI f` — `x⁺ = f(x)`, a time-invariant system with no controls;
* `s.forcedBy u` — `x⁺ = F(k, x, u(k))`, the system with no controls obtained from `s` by applying
  the input sequence `u`.

## Trajectories

Trajectories are defined for systems with no controls; those of a system `s` under an input
sequence `u` are the trajectories of `s.forcedBy u`.  `IsTrajectoryOn s x I` is the recursion
`x(k+1) = F(k, x(k))` for every `k ∈ I`.
Membership constrains the step *out of* `k`, so `I = Set.Ici k₀` is the forward recursion from
`k₀`, and the horizon `[k₀, k₁]` corresponds to `I = Set.Ico k₀ k₁`.  Unlike continuous time
there is no derivative, so neither the choice of `I` nor regularity of the input raises any
subtlety, and nothing beyond the bare types is needed.
-/

@[expose] public section

/-- A discrete-time system: the data `F` of

    x(k+1) = F(k, x(k), u(k))

with states in `E` and inputs in `U`.  The structure is only the data. -/
@[ext, blueprint "def:discreteSystem"
  (title := "Discrete-time system")
  (statement := /-- A \emph{discrete-time system} with state space $E$ and input space $U$ is the
    data of a map
    \[
      F : \mathbb{N} \times E \times U \to E,
    \]
    to be read as $x^{+} = F(k, x, u)$.  The same data as \cref{def:continuousSystem} with time in
    $\mathbb{N}$; what differs is the reading, a shift rather than a derivative.  The system has
    \emph{no controls} when $U$ is the one-point type; its map is then written $F(k, x)$. -/)]
structure DiscreteSystem (E U : Type*) where
  /-- State equation: `x⁺ = F(k, x, u)`. -/
  F : ℕ → E → U → E

/-- A discrete-time system with outputs: a system and a readout `y(k) = h(k, x(k), u(k))` with
values in `Y`. -/
@[ext, blueprint "def:discreteSystemWithOutput"
  (title := "Discrete-time system with outputs")
  (statement := /-- A \emph{discrete-time system with outputs} in $Y$ is a discrete-time system
    (\cref{def:discreteSystem}) with state space $E$ and input space $U$, together with a map
    \[
      h : \mathbb{N} \times E \times U \to Y,
    \]
    to be read as $y = h(k, x, u)$. -/)]
structure DiscreteSystemWithOutput (E U Y : Type*) extends DiscreteSystem E U where
  /-- Output equation: `y = h(k, x, u)`. -/
  h : ℕ → E → U → Y

namespace DiscreteSystem

variable {E U : Type*}

/-! ### Constructors -/

/-- The time-invariant system with controls `x⁺ = f(x, u)`. -/
@[blueprint "def:discreteSystem-controlledTI"
  (title := "Time-invariant discrete-time system with controls")
  (statement := /-- The discrete-time system $x^{+} = f(x, u)$, whose equation does not depend on
    time. -/)]
def controlledTI (f : E → U → E) : DiscreteSystem E U where
  F := fun _ => f

/-- The next-state map of `controlledTI f` is `f` at every time. -/
@[simp] lemma controlledTI_F (f : E → U → E) (k : ℕ) : (controlledTI f).F k = f := rfl

/-- The system with no controls `x⁺ = f(k, x)`, with input space `Unit`. -/
@[blueprint "def:discreteSystem-autonomousTV"
  (title := "Time-varying discrete-time system with no controls")
  (statement := /-- The discrete-time system $x^{+} = f(k, x)$, which has no controls: its input
    space is the one-point type. -/)]
def autonomousTV (f : ℕ → E → E) : DiscreteSystem E Unit where
  F := fun k x _ => f k x

/-- The next-state map of `autonomousTV f` is `f`. -/
@[simp] lemma autonomousTV_F (f : ℕ → E → E) (k : ℕ) (x : E) (u : Unit) :
    (autonomousTV f).F k x u = f k x := rfl

/-- The time-invariant system with no controls `x⁺ = f(x)`, with input space `Unit`. -/
@[blueprint "def:discreteSystem-autonomousTI"
  (title := "Time-invariant discrete-time system with no controls")
  (statement := /-- The discrete-time system $x^{+} = f(x)$, which has no controls and whose
    equation does not depend on time. -/)]
def autonomousTI (f : E → E) : DiscreteSystem E Unit where
  F := fun _ x _ => f x

/-- The next-state map of `autonomousTI f` is `f` at every time. -/
@[simp] lemma autonomousTI_F (f : E → E) (k : ℕ) (x : E) (u : Unit) :
    (autonomousTI f).F k x u = f x := rfl

/-- The system with no controls obtained by applying the input sequence `u`:
`x⁺ = F(k, x, u(k))`. -/
@[blueprint "def:discreteSystem-forcedBy"
  (title := "Discrete-time system forced by an input")
  (statement := /-- The system $s$ \emph{forced by} the input sequence $u : \mathbb{N} \to U$ is the
    system with no controls (\cref{def:discreteSystem-autonomousTV}) $x^{+} = F(k, x, u(k))$. -/)]
def forcedBy (s : DiscreteSystem E U) (u : ℕ → U) : DiscreteSystem E Unit :=
  autonomousTV fun k x => s.F k x (u k)

/-- The next-state map of `s.forcedBy u` is `F(k, x, u(k))`. -/
@[simp] lemma forcedBy_F (s : DiscreteSystem E U) (u : ℕ → U) (k : ℕ) (x : E) (v : Unit) :
    (s.forcedBy u).F k x v = s.F k x (u k) := rfl

/-- A system with no controls is `x⁺ = f(x)` exactly when its next-state map is `f` at every
time. -/
@[blueprint "lem:discreteSystem-eq-autonomousTI-iff"
  (title := "Recognizing a time-invariant discrete-time system with no controls")
  (latexEnv := "lemma")
  (statement := /-- A discrete-time system with no controls is the system $x^{+} = f(x)$
    (\cref{def:discreteSystem-autonomousTI}) if and only if $F(k, x) = f(x)$ for all $k$ and
    $x$. -/)
  (proof := /-- Function extensionality. -/)]
theorem eq_autonomousTI_iff {s : DiscreteSystem E Unit} {f : E → E} :
    s = autonomousTI f ↔ ∀ k x, s.F k x () = f x := by
  refine ⟨fun h k x => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [autonomousTI, mk.injEq]
  funext k x u
  exact h k x

/-- A system with no controls is `x⁺ = f(k, x)` exactly when its next-state map is `f`. -/
@[blueprint "lem:discreteSystem-eq-autonomousTV-iff"
  (title := "Recognizing a discrete-time system with no controls")
  (latexEnv := "lemma")
  (statement := /-- A discrete-time system with no controls is the system $x^{+} = f(k, x)$
    (\cref{def:discreteSystem-autonomousTV}) if and only if $F(k, x) = f(k, x)$ for all $k$ and
    $x$. -/)
  (proof := /-- Function extensionality. -/)]
theorem eq_autonomousTV_iff {s : DiscreteSystem E Unit} {f : ℕ → E → E} :
    s = autonomousTV f ↔ ∀ k x, s.F k x () = f k x := by
  refine ⟨fun h k x => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [autonomousTV, mk.injEq]
  funext k x u
  exact h k x

/-- A system is `x⁺ = f(x, u)` exactly when its next-state map is `f` at every time. -/
@[blueprint "lem:discreteSystem-eq-controlledTI-iff"
  (title := "Recognizing a time-invariant discrete-time system with controls")
  (latexEnv := "lemma")
  (statement := /-- A discrete-time system is the system $x^{+} = f(x, u)$
    (\cref{def:discreteSystem-controlledTI}) if and only if $F(k, x, u) = f(x, u)$ for all $k$,
    $x$ and $u$. -/)
  (proof := /-- Function extensionality. -/)]
theorem eq_controlledTI_iff {s : DiscreteSystem E U} {f : E → U → E} :
    s = controlledTI f ↔ ∀ k x u, s.F k x u = f x u := by
  refine ⟨fun h k x u => by rw [h]; rfl, fun h => ?_⟩
  cases s
  simp only [controlledTI, mk.injEq]
  funext k x u
  exact h k x u

/-- A system forced by the input `u` is `x⁺ = f(x)` exactly when `F(k, x, u(k)) = f(x)` for all
`k` and `x`. -/
@[blueprint "lem:discreteSystem-forcedBy-eq-autonomousTI-iff"
  (title := "Forced discrete-time systems that are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system forced by $u$ (\cref{def:discreteSystem-forcedBy}) is the system
    $x^{+} = f(x)$ (\cref{def:discreteSystem-autonomousTI}) if and only if
    $F(k, x, u(k)) = f(x)$ for all $k$ and $x$. -/)
  (proof := /-- \Cref{lem:discreteSystem-eq-autonomousTI-iff} for the system forced by $u$. -/)]
theorem forcedBy_eq_autonomousTI_iff {s : DiscreteSystem E U} {u : ℕ → U} {f : E → E} :
    s.forcedBy u = autonomousTI f ↔ ∀ k x, s.F k x (u k) = f x :=
  eq_autonomousTI_iff

/-- The system `x⁺ = f(x)` is the system `x⁺ = f(k, x)` whose map does not depend on `k`. -/
@[blueprint "lem:discreteSystem-autonomousTI-eq-autonomousTV"
  (title := "A time-invariant discrete-time system with no controls as a time-varying one")
  (latexEnv := "lemma")
  (statement := /-- The system $x^{+} = f(x)$ (\cref{def:discreteSystem-autonomousTI}) is the
    system with no controls (\cref{def:discreteSystem-autonomousTV}) whose map
    $(k, x) \mapsto f(x)$ does not depend on $k$. -/)]
theorem autonomousTI_eq_autonomousTV (f : E → E) : autonomousTI f = autonomousTV fun _ => f :=
  rfl

/-- The system `x⁺ = f(x, u)` forced by the input `u` is `x⁺ = f(x, u(k))`. -/
@[blueprint "lem:discreteSystem-controlledTI-forcedBy"
  (title := "A time-invariant discrete-time system with controls, forced by an input")
  (latexEnv := "lemma")
  (statement := /-- The system $x^{+} = f(x, u)$ (\cref{def:discreteSystem-controlledTI}) forced
    by the input $u$ (\cref{def:discreteSystem-forcedBy}) is the system with no controls
    $x^{+} = f(x, u(k))$ (\cref{def:discreteSystem-autonomousTV}). -/)]
theorem controlledTI_forcedBy (f : E → U → E) (u : ℕ → U) :
    (controlledTI f).forcedBy u = autonomousTV fun k x => f x (u k) :=
  rfl

/-- A system with no controls, forced by the only signal there is, is the system itself. -/
@[simp, blueprint "lem:discreteSystem-forcedBy-unit"
  (title := "Forcing a discrete-time system with no controls")
  (latexEnv := "lemma")
  (statement := /-- A system with no controls, forced by its only input signal
    (\cref{def:discreteSystem-forcedBy}), is the system itself. -/)]
theorem forcedBy_unit (s : DiscreteSystem E Unit) : s.forcedBy (fun _ => ()) = s :=
  rfl

/-! ### Time invariance -/

/-- The system is *time-invariant*: its equation takes the same form at every time. -/
@[blueprint "def:discreteSystem-isTimeInvariant"
  (title := "Time invariance, discrete-time system")
  (statement := /-- A discrete-time system is \emph{time-invariant} when $F(k, \cdot, \cdot)$ is
    the same for every $k$. -/)]
def IsTimeInvariant (s : DiscreteSystem E U) : Prop :=
  ∀ k k' : ℕ, s.F k = s.F k'

/-- A system built by `controlledTI` is time-invariant. -/
@[simp, blueprint "lem:discreteSystem-isTimeInvariant-controlledTI"
  (title := "Time-invariant discrete-time systems are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:discreteSystem-controlledTI} is time-invariant
    (\cref{def:discreteSystem-isTimeInvariant}). -/)]
theorem isTimeInvariant_controlledTI (f : E → U → E) : (controlledTI f).IsTimeInvariant :=
  fun _ _ => rfl

/-- A system built by `autonomousTI` is time-invariant. -/
@[simp, blueprint "lem:discreteSystem-isTimeInvariant-autonomousTI"
  (title := "Time-invariant discrete-time systems with no controls are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:discreteSystem-autonomousTI} is time-invariant
    (\cref{def:discreteSystem-isTimeInvariant}). -/)]
theorem isTimeInvariant_autonomousTI (f : E → E) : (autonomousTI f).IsTimeInvariant :=
  fun _ _ => rfl

/-- A time-invariant system is built by `controlledTI`. -/
@[blueprint "lem:discreteSystem-isTimeInvariant-exists-eq"
  (title := "Time-invariant discrete-time systems come from time-free data")
  (latexEnv := "lemma")
  (statement := /-- A time-invariant discrete-time system
    (\cref{def:discreteSystem-isTimeInvariant}) is the system $x^{+} = f(x, u)$ for some $f$.  The
    converse of \cref{lem:discreteSystem-isTimeInvariant-controlledTI}. -/)
  (proof := /-- Read $f$ off at $k = 0$; time invariance says every other time agrees with it. -/)]
theorem IsTimeInvariant.exists_eq {s : DiscreteSystem E U} (hs : s.IsTimeInvariant) :
    ∃ f : E → U → E, s = controlledTI f :=
  ⟨s.F 0, DiscreteSystem.ext (funext fun k => hs k 0)⟩

/-! ### Semantics -/

/-- The right-hand side of the state equation of a system with no controls, `(k, x) ↦ F(k, x)`:
the next-state map at each time. -/
@[blueprint "def:discreteSystem-vectorField"
  (title := "State equation of a discrete-time system")
  (statement := /-- For a system with no controls, the right-hand side of the state equation is the
    time-dependent next-state map $(k, x) \mapsto F(k, x)$.  The same expression as
    \cref{def:continuousSystem-vectorField}; what differs is what a trajectory does with it, a
    shift rather than a derivative.  For the system forced by an input sequence $u$
    (\cref{def:discreteSystem-forcedBy}) it is $(k, x) \mapsto F(k, x, u(k))$. -/)]
def vectorField (s : DiscreteSystem E Unit) : ℕ → E → E :=
  fun k x => s.F k x ()

@[simp] lemma vectorField_apply (s : DiscreteSystem E Unit) (k : ℕ) (x : E) :
    s.vectorField k x = s.F k x () := rfl

/-- The next-state map of `x⁺ = f(x)` is `f` at every time. -/
@[simp] lemma vectorField_autonomousTI (f : E → E) (k : ℕ) :
    (autonomousTI f).vectorField k = f := rfl

/-- The next-state map of `x⁺ = f(k, x)` is `f`. -/
@[simp] lemma vectorField_autonomousTV (f : ℕ → E → E) : (autonomousTV f).vectorField = f := rfl

/-- The next-state map of a system forced by the input `u` is `(k, x) ↦ F(k, x, u(k))`.  Not a simp
lemma: simp proves it from `vectorField_apply` and `forcedBy_F`. -/
lemma forcedBy_vectorField (s : DiscreteSystem E U) (u : ℕ → U) (k : ℕ) (x : E) :
    (s.forcedBy u).vectorField k x = s.F k x (u k) := rfl

/-- `x` is a trajectory of the system with no controls `s` on the set `I`:
`x(k+1) = F(k, x(k))` for every `k ∈ I`.  The trajectories of a system under an input `u` are
those of `s.forcedBy u`.

Membership constrains the step *out of* `k`, so `I = Set.Ici k₀` is the forward recursion from
`k₀`, and a trajectory over the horizon `[k₀, k₁]` is one on `Set.Ico k₀ k₁`. -/
@[blueprint "def:discreteSystem-isTrajectoryOn"
  (title := "Trajectory of a discrete-time system")
  (statement := /-- A sequence $x : \mathbb{N} \to E$ is a \emph{trajectory} of a system $s$ with
    no controls on a set $I \subseteq \mathbb{N}$ when
    \[
      x(k+1) = F(k, x(k)), \qquad \forall\, k \in I.
    \]
    A trajectory of a system under the input $u$ is a trajectory of the system forced by $u$
    (\cref{def:discreteSystem-forcedBy}).

    Membership constrains the step \emph{out of} $k$, so $I = [k_0, \infty)$ is the forward
    recursion from $k_0$, and the horizon $[k_0, k_1]$ corresponds to $I = [k_0, k_1)$. -/)]
def IsTrajectoryOn (s : DiscreteSystem E Unit) (x : ℕ → E) (I : Set ℕ) : Prop :=
  ∀ k ∈ I, x (k + 1) = s.vectorField k (x k)

/-- `x` is a trajectory of the system with no controls `s` at every time. -/
@[blueprint "def:discreteSystem-isTrajectory"
  (title := "Trajectory for all time of a discrete-time system")
  (statement := /-- A trajectory (\cref{def:discreteSystem-isTrajectoryOn}) satisfying the
    recursion at every $k \in \mathbb{N}$. -/)]
def IsTrajectory (s : DiscreteSystem E Unit) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, x (k + 1) = s.vectorField k (x k)

@[blueprint "lem:discreteSystem-isTrajectoryOn-univ"
  (title := "Trajectories of a discrete-time system on the whole domain")
  (latexEnv := "lemma")
  (statement := /-- \cref{def:discreteSystem-isTrajectoryOn} at $I = \mathbb{N}$ is
    \cref{def:discreteSystem-isTrajectory}. -/)]
lemma isTrajectoryOn_univ {s : DiscreteSystem E Unit} {x : ℕ → E} :
    s.IsTrajectoryOn x Set.univ ↔ s.IsTrajectory x :=
  ⟨fun h k => h k (Set.mem_univ k), fun h k _ => h k⟩

@[blueprint "lem:discreteSystem-isTrajectory-isTrajectoryOn"
  (title := "Restriction of a trajectory of a discrete-time system")
  (latexEnv := "lemma")
  (statement := /-- A trajectory at every time is a trajectory on every set. -/)]
lemma IsTrajectory.isTrajectoryOn {s : DiscreteSystem E Unit} {x : ℕ → E}
    (h : s.IsTrajectory x) (I : Set ℕ) : s.IsTrajectoryOn x I :=
  fun k _ => h k

/-! ### Existence and uniqueness

Unlike continuous time, solutions need no hypothesis to exist or to be unique: the recursion
defines the trajectory from any initial time and state, for all later times.  In particular no
discrete-time solution escapes in finite time, so the forward-completeness conditions of
continuous-time stability have no counterpart here. -/

/-- The trajectory from the state `x₀` at time `k₀`, by recursion: `x₀` up to `k₀`, then
`x(k+1) = F(k, x(k))`.

For `k ≥ k₀`, `x₀ ↦ s.trajectoryFrom k₀ x₀ k` is the *transition map* `ψ_{k₀,k}`, the
composition `F(k - 1, ·) ∘ ⋯ ∘ F(k₀, ·)`, with `ψ_{k₀,k₀}` the identity. -/
@[blueprint "def:discreteSystem-trajectoryFrom"
  (title := "Trajectory from an initial state; transition map")
  (statement := /-- The \emph{trajectory from} the state $x_0$ at time $k_0$ is the
    sequence equal to $x_0$ up to time $k_0$ and then defined by the recursion
    $x(k+1) = F(k, x(k))$ (\cref{def:discreteSystem-vectorField}).  For $k \ge k_0$, its
    value at $k$ as a function of $x_0$ is the \emph{transition map}
    \[ \psi_{k_0,k} = F(k - 1, \cdot) \circ \cdots \circ F(k_0, \cdot),
      \qquad \psi_{k_0,k_0} = \mathrm{id}. \] -/)]
def trajectoryFrom (s : DiscreteSystem E Unit) (k₀ : ℕ) (x₀ : E) : ℕ → E :=
  fun k => Nat.rec (motive := fun _ => E) x₀
    (fun n xn => s.vectorField (k₀ + n) xn) (k - k₀)

/-- The trajectory from `x₀` at time `k₀` takes the value `x₀` at `k₀`: `ψ_{k₀,k₀}` is the
identity. -/
@[simp, blueprint "lem:discreteSystem-trajectoryFrom-self"
  (title := "The transition map over zero steps is the identity")
  (latexEnv := "lemma")
  (statement := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{def:discreteSystem-trajectoryFrom}) takes the value $x_0$ at $k_0$; that is,
    $\psi_{k_0,k_0} = \mathrm{id}$. -/)
  (proof := /-- The recursion runs for $k_0 - k_0 = 0$ steps. -/)]
lemma trajectoryFrom_self (s : DiscreteSystem E Unit) (k₀ : ℕ) (x₀ : E) :
    s.trajectoryFrom k₀ x₀ k₀ = x₀ := by
  simp [trajectoryFrom]

/-- The trajectory from `x₀` at time `k₀` is a trajectory on `[k₀, ∞)`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-trajectoryFrom"
  (title := "The trajectory from an initial state is a trajectory")
  (latexEnv := "lemma")
  (statement := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{def:discreteSystem-trajectoryFrom}) is a trajectory
    (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$. -/)
  (proof := /-- For $k \ge k_0$, the recursion runs for $k + 1 - k_0 = (k - k_0) + 1$ steps, the
    last of which applies $F(k, \cdot)$. -/)]
lemma isTrajectoryOn_trajectoryFrom (s : DiscreteSystem E Unit) (k₀ : ℕ) (x₀ : E) :
    s.IsTrajectoryOn (s.trajectoryFrom k₀ x₀) (Set.Ici k₀) := by
  intro k hk
  rw [Set.mem_Ici] at hk
  simp only [trajectoryFrom, show k + 1 - k₀ = (k - k₀) + 1 by omega, vectorField_apply,
    Nat.add_sub_cancel' hk]

/-- Every initial time and state starts a trajectory on `[k₀, ∞)`. -/
@[blueprint "lem:discreteSystem-exists-isTrajectoryOn"
  (title := "Trajectories of a discrete-time system exist")
  (latexEnv := "lemma")
  (statement := /-- For every initial time $k_0$ and state $x_0$ there is a trajectory
    (\cref{def:discreteSystem-isTrajectoryOn}) on $[k_0, \infty)$ with $x(k_0) = x_0$. -/)
  (proof := /-- The trajectory from $x_0$ at time $k_0$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom},
    \cref{lem:discreteSystem-trajectoryFrom-self}). -/)]
lemma exists_isTrajectoryOn (s : DiscreteSystem E Unit) (k₀ : ℕ) (x₀ : E) :
    ∃ x : ℕ → E, s.IsTrajectoryOn x (Set.Ici k₀) ∧ x k₀ = x₀ :=
  ⟨s.trajectoryFrom k₀ x₀, s.isTrajectoryOn_trajectoryFrom k₀ x₀, s.trajectoryFrom_self k₀ x₀⟩

/-- Two trajectories on `[k₀, ∞)` that agree at `k₀` agree from then on. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq"
  (title := "Trajectories of a discrete-time system are unique")
  (latexEnv := "lemma")
  (statement := /-- Two trajectories (\cref{def:discreteSystem-isTrajectoryOn}) on
    $[k_0, \infty)$ with $x(k_0) = y(k_0)$ satisfy $x(k) = y(k)$ for every $k \ge k_0$. -/)
  (proof := /-- Induction on $k$. -/)]
lemma IsTrajectoryOn.eq {s : DiscreteSystem E Unit} {x y : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn x (Set.Ici k₀)) (hy : s.IsTrajectoryOn y (Set.Ici k₀))
    (h₀ : x k₀ = y k₀) {k : ℕ} (hk : k₀ ≤ k) : x k = y k := by
  induction k, hk using Nat.le_induction with
  | base => exact h₀
  | succ k hk ih => rw [hx k hk, hy k hk, ih]

/-- A trajectory on `[k₀, ∞)` is the trajectory from its value at `k₀`:
`x(k) = ψ_{k₀,k}(x(k₀))` for `k ≥ k₀`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom"
  (title := "Trajectories of a discrete-time system are given by the transition map")
  (latexEnv := "lemma")
  (statement := /-- Every trajectory (\cref{def:discreteSystem-isTrajectoryOn}) on
    $[k_0, \infty)$ satisfies $x(k) = \psi_{k_0,k}(x(k_0))$ for every $k \ge k_0$, where
    $\psi_{k_0,k}$ is the transition map (\cref{def:discreteSystem-trajectoryFrom}). -/)
  (proof := /-- Both sides are trajectories on $[k_0, \infty)$
    (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom}) with the value $x(k_0)$ at $k_0$
    (\cref{lem:discreteSystem-trajectoryFrom-self}); they agree by
    \cref{lem:discreteSystem-isTrajectoryOn-eq}. -/)]
lemma IsTrajectoryOn.eq_trajectoryFrom {s : DiscreteSystem E Unit} {x : ℕ → E}
    {k₀ : ℕ}
    (hx : s.IsTrajectoryOn x (Set.Ici k₀))
    {k : ℕ}
    (hk : k₀ ≤ k) :
    x k = s.trajectoryFrom k₀ (x k₀) k := by
  exact hx.eq (s.isTrajectoryOn_trajectoryFrom k₀ (x k₀))
    (s.trajectoryFrom_self k₀ (x k₀)).symm hk

/-- **The composition property of the transition map**: `ψ_{k₁,k₂} ∘ ψ_{k₀,k₁} = ψ_{k₀,k₂}` for
`k₀ ≤ k₁ ≤ k₂`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 5.3. -/
@[blueprint "ctds:eq:discrete-transition-map:composition"
  (title := "Composition property of the transition map")
  (latexEnv := "lemma")
  (statement := /-- For $k_0 \le k_1 \le k_2$ and every state $x_0$, the transition map
    (\cref{def:discreteSystem-trajectoryFrom}) satisfies
    \[ \psi_{k_1,k_2}\bigl(\psi_{k_0,k_1}(x_0)\bigr) = \psi_{k_0,k_2}(x_0). \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~5.3. -/)
  (proof := /-- The trajectory from $x_0$ at time $k_0$, restricted to $[k_1, \infty)$, is a
    trajectory there (\cref{lem:discreteSystem-isTrajectoryOn-trajectoryFrom}) with the value
    $\psi_{k_0,k_1}(x_0)$ at $k_1$; by \cref{lem:discreteSystem-isTrajectoryOn-eq-trajectoryFrom}
    it equals the trajectory from that value at time $k_1$ at every $k_2 \ge k_1$. -/)]
lemma trajectoryFrom_trajectoryFrom (s : DiscreteSystem E Unit) (x₀ : E)
    {k₀ k₁ k₂ : ℕ}
    (h₀₁ : k₀ ≤ k₁)
    (h₁₂ : k₁ ≤ k₂) :
    s.trajectoryFrom k₁ (s.trajectoryFrom k₀ x₀ k₁) k₂ = s.trajectoryFrom k₀ x₀ k₂ := by
  exact (IsTrajectoryOn.eq_trajectoryFrom (fun k hk => s.isTrajectoryOn_trajectoryFrom k₀ x₀ k
    (le_trans h₀₁ hk)) h₁₂).symm

/-- If every next-state map sends `C` into itself, so does every transition map. -/
@[blueprint "lem:discreteSystem-mapsTo-trajectoryFrom"
  (title := "Transition maps of a forward invariant set")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, C) \subseteq C$ for every $k \in \mathbb{N}$, then the
    trajectory from $x_0$ at time $k_0$ (\cref{def:discreteSystem-trajectoryFrom}) takes its
    values in $C$ whenever $x_0 \in C$: every transition map sends $C$ into $C$. -/)
  (proof := /-- Induction on the number of steps of the recursion. -/)]
lemma mapsTo_trajectoryFrom {s : DiscreteSystem E Unit} {C : Set E}
    (hC : ∀ k, Set.MapsTo (s.vectorField k) C C)
    (k₀ k : ℕ) :
    Set.MapsTo (fun x₀ => s.trajectoryFrom k₀ x₀ k) C C := by
  intro x₀ hx₀
  simp only [trajectoryFrom]
  induction k - k₀ with
  | zero => exact hx₀
  | succ n ih => exact hC _ ih

/-- **Trajectories stay in a set that the next-state maps preserve**: if every next-state map
from time `k₀` on sends `C` into `C`, a trajectory on `[k₀, ∞)` that starts in `C` stays in `C`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-mapsTo-of-mapsTo-vectorField"
  (title := "Trajectories stay in a set that the next-state maps preserve")
  (latexEnv := "lemma")
  (statement := /-- If $F(k, C) \subseteq C$ for every $k \ge k_0$, every trajectory $x$ on
    $[k_0, \infty)$ (\cref{def:discreteSystem-isTrajectoryOn}) with $x(k_0) \in C$ satisfies
    $x(k) \in C$ for every $k \ge k_0$. -/)
  (proof := /-- Induction on $k$: $x(k + 1) = F(k, x(k)) \in C$ when $x(k) \in C$. -/)]
lemma IsTrajectoryOn.mapsTo_of_mapsTo_vectorField {s : DiscreteSystem E Unit}
    {C : Set E} {x : ℕ → E} {k₀ : ℕ}
    (hx : s.IsTrajectoryOn x (Set.Ici k₀))
    (hC : ∀ k ≥ k₀, Set.MapsTo (s.vectorField k) C C)
    (hx₀ : x k₀ ∈ C) :
    Set.MapsTo x (Set.Ici k₀) C := fun k (hk : k₀ ≤ k) => by
  induction k, hk using Nat.le_induction with
  | base => exact hx₀
  | succ k hk ih => exact (hx k hk).symm ▸ hC k hk ih

/-- A trajectory of the system `x⁺ = f(x)` is the sequence of iterates of `f`. -/
@[blueprint "lem:discreteSystem-isTrajectoryOn-eq-iterate"
  (title := "Trajectories of a time-invariant discrete-time system are iterates")
  (latexEnv := "lemma")
  (statement := /-- Every trajectory (\cref{def:discreteSystem-isTrajectoryOn}) of the system
    $x^{+} = f(x)$ (\cref{def:discreteSystem-autonomousTI}) on $[k_0, \infty)$ satisfies
    $x(k_0 + n) = f^{n}(x(k_0))$ for every $n \in \mathbb{N}$. -/)
  (proof := /-- Induction on $n$. -/)]
lemma IsTrajectoryOn.eq_iterate {f : E → E} {x : ℕ → E} {k₀ : ℕ}
    (hx : (autonomousTI f).IsTrajectoryOn x (Set.Ici k₀)) (n : ℕ) :
    x (k₀ + n) = f^[n] (x k₀) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, hx _ (Nat.le_add_right k₀ n), vectorField_autonomousTI, ih,
      Function.iterate_succ_apply']

/-- The iterates of `f`, started at time `k₀`, are a trajectory of the system `x⁺ = f(x)`. -/
lemma isTrajectoryOn_iterate (f : E → E) (k₀ : ℕ) (x₀ : E) :
    (autonomousTI f).IsTrajectoryOn (fun k => f^[k - k₀] x₀) (Set.Ici k₀) := fun k hk => by
  have hk' : k + 1 - k₀ = (k - k₀) + 1 := by rw [Set.mem_Ici] at hk; omega
  simp only [hk', vectorField_autonomousTI, Function.iterate_succ_apply']

end DiscreteSystem

/-! ### Systems with outputs -/

namespace DiscreteSystemWithOutput

variable {E U Y : Type*}

/-- The time-invariant system with outputs `x⁺ = f(x, u)`, `y = g(x, u)`. -/
@[blueprint "def:discreteSystemWithOutput-controlledTI"
  (title := "Time-invariant discrete-time system with outputs")
  (statement := /-- The discrete-time system with outputs $x^{+} = f(x, u)$, $y = g(x, u)$, whose
    equations do not depend on time. -/)]
def controlledTI (f : E → U → E) (g : E → U → Y) : DiscreteSystemWithOutput E U Y where
  toDiscreteSystem := DiscreteSystem.controlledTI f
  h := fun _ => g

/-- The dynamics of `controlledTI f g` are `x⁺ = f(x, u)`. -/
@[simp] lemma controlledTI_toDiscreteSystem (f : E → U → E) (g : E → U → Y) :
    (controlledTI f g).toDiscreteSystem = DiscreteSystem.controlledTI f := rfl

/-- The output equation of `controlledTI f g` is `g` at every time. -/
@[simp] lemma controlledTI_h (f : E → U → E) (g : E → U → Y) (k : ℕ) :
    (controlledTI f g).h k = g := rfl

/-- The system with outputs is *time-invariant*: its equations take the same form at every
time. -/
@[blueprint "def:discreteSystemWithOutput-isTimeInvariant"
  (title := "Time invariance, discrete-time system with outputs")
  (statement := /-- A discrete-time system with outputs is \emph{time-invariant} when
    $F(k, \cdot, \cdot)$ and $h(k, \cdot, \cdot)$ are the same for every $k$. -/)]
def IsTimeInvariant (s : DiscreteSystemWithOutput E U Y) : Prop :=
  ∀ k k' : ℕ, s.F k = s.F k' ∧ s.h k = s.h k'

/-- A system with outputs built by `controlledTI` is time-invariant. -/
@[simp, blueprint "lem:discreteSystemWithOutput-isTimeInvariant-controlledTI"
  (title := "Time-invariant discrete-time systems with outputs are time-invariant")
  (latexEnv := "lemma")
  (statement := /-- The system of \cref{def:discreteSystemWithOutput-controlledTI} is
    time-invariant (\cref{def:discreteSystemWithOutput-isTimeInvariant}). -/)]
theorem isTimeInvariant_controlledTI (f : E → U → E) (g : E → U → Y) :
    (controlledTI f g).IsTimeInvariant :=
  fun _ _ => ⟨by simp only [controlledTI_toDiscreteSystem, DiscreteSystem.controlledTI_F],
    by simp only [controlledTI_h]⟩

/-- A time-invariant system with outputs is built by `controlledTI`. -/
@[blueprint "lem:discreteSystemWithOutput-isTimeInvariant-exists-eq"
  (title := "Time-invariant discrete-time systems with outputs come from time-free data")
  (latexEnv := "lemma")
  (statement := /-- A time-invariant discrete-time system with outputs
    (\cref{def:discreteSystemWithOutput-isTimeInvariant}) is the system $x^{+} = f(x, u)$,
    $y = g(x, u)$ for some $f$ and $g$.  The converse of
    \cref{lem:discreteSystemWithOutput-isTimeInvariant-controlledTI}. -/)
  (proof := /-- Read $f$ and $g$ off at $k = 0$; time invariance says every other time agrees with
    it. -/)]
theorem IsTimeInvariant.exists_eq {s : DiscreteSystemWithOutput E U Y} (hs : s.IsTimeInvariant) :
    ∃ (f : E → U → E) (g : E → U → Y), s = controlledTI f g := by
  refine ⟨s.F 0, s.h 0, DiscreteSystemWithOutput.ext (funext fun k => ?_) (funext fun k => ?_)⟩
  · rw [controlledTI_toDiscreteSystem, DiscreteSystem.controlledTI_F]
    exact (hs k 0).1
  · rw [controlledTI_h]
    exact (hs k 0).2

/-- The output equation under the input sequence `u`, `(k, x) ↦ h(k, x, u(k))`. -/
@[blueprint "def:discreteSystemWithOutput-outputMap"
  (title := "Output equation of a discrete-time system")
  (statement := /-- Under an input sequence $u$, the output equation is
    $(k, x) \mapsto h(k, x, u(k))$. -/)]
def outputMap (s : DiscreteSystemWithOutput E U Y) (u : ℕ → U) : ℕ → E → Y :=
  fun k x => s.h k x (u k)

@[simp] lemma outputMap_apply (s : DiscreteSystemWithOutput E U Y) (u : ℕ → U) (k : ℕ) (x : E) :
    s.outputMap u k x = s.h k x (u k) := rfl

end DiscreteSystemWithOutput
