/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Architect

/-!
# Periodic orbits and the index of a planar vector field

## Main declarations

* `ContinuousSystem.IsPeriodicTrajectory`, `ContinuousSystem.IsPeriodicOrbit` — a trajectory that
  repeats, and its image.
* `divergence` — the trace of the derivative of a vector field.
* `enclosedBy` — the points inside a closed curve: those in a bounded component of its complement.
* `windingNumber` — the number of turns a planar curve makes around a point.
* `fieldIndex` — the number of turns a planar vector field makes along a curve.
* `equilibriumIndex` — the index of a vector field at a point: its index along small circles.
-/

@[expose] public section

open Filter Set Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace ContinuousSystem

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `φ` is a **periodic trajectory** of `s` with minimal period `T`: it repeats after time `T` and
takes no value twice before that. An equilibrium is not a periodic trajectory.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.4. -/
@[blueprint "def:continuousSystem-isPeriodicTrajectory"
  (title := "Periodic trajectory")
  (statement := /-- A trajectory $\varphi : \mathbb{R} \to E$ of $s$
    (\cref{def:continuousSystem-isTrajectoryOn}) is \emph{periodic with minimal period} $T > 0$
    when $\varphi(t + T) = \varphi(t)$ for all $t$ and $\varphi$ is injective on $[0, T)$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.4. -/)]
structure IsPeriodicTrajectory
    (s : ContinuousSystem E Unit Y)
    (φ : ℝ → E)
    (T : ℝ) : Prop where
  /-- `φ` solves the system for all time. -/
  isTrajectory : s.IsTrajectory (fun _ => ()) φ
  /-- The period is positive. -/
  period_pos : 0 < T
  /-- `φ` repeats after time `T`. -/
  periodic : Function.Periodic φ T
  /-- `φ` takes no value twice within a period. -/
  injOn : InjOn φ (Ico 0 T)

/-- `Γ` is a **periodic orbit** of `s`: the image of a periodic trajectory.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.4. -/
@[blueprint "def:continuousSystem-isPeriodicOrbit"
  (title := "Periodic orbit")
  (statement := /-- A set $\Gamma \subseteq E$ is a \emph{periodic orbit} of $s$ when $\Gamma =
    \varphi(\mathbb{R})$ for some periodic trajectory $\varphi$
    (\cref{def:continuousSystem-isPeriodicTrajectory}).
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.4. -/)]
def IsPeriodicOrbit
    (s : ContinuousSystem E Unit Y)
    (Γ : Set E) : Prop :=
  ∃ φ T, s.IsPeriodicTrajectory φ T ∧ range φ = Γ

end ContinuousSystem

/-- The **divergence** of a vector field `f` at `x`: the trace of its derivative. -/
@[blueprint "def:divergence"
  (title := "Divergence")
  (statement := /-- The \emph{divergence} of $f : E \to E$ at $x$ is
    $\operatorname{div} f(x) = \operatorname{tr} Df(x)$. In coordinates,
    $\operatorname{div} f = \sum_i \partial f_i / \partial x_i$. -/)]
noncomputable def divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E)
    (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ f x)

/-- The points **enclosed by** `Γ`: those off `Γ` whose connected component in the complement of
`Γ` is bounded.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.6. -/
@[blueprint "def:enclosedBy"
  (title := "Points enclosed by a set")
  (statement := /-- A point $p$ is \emph{enclosed by} $\Gamma \subseteq E$ when $p \notin \Gamma$
    and the connected component of $p$ in $E \setminus \Gamma$ is bounded. For a simple closed
    curve $\Gamma$ in the plane, these are the points inside it.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.6. -/)]
def enclosedBy
    {E : Type*} [PseudoMetricSpace E]
    (Γ : Set E) : Set E :=
  {p | p ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ p)}

/-- The **winding number** of the planar curve `γ : [a, b] → ℝ²` around `p`: the angle swept by
`γ(t) - p`, in turns, counterclockwise positive. It is an integer when `γ` is closed and misses
`p`. -/
@[blueprint "def:windingNumber"
  (title := "Winding number")
  (statement := /-- For a curve $\gamma : [a, b] \to \mathbb{R}^2$ and a point $p$, let
    $v(t) = \gamma(t) - p$. The \emph{winding number} of $\gamma$ around $p$ is
    \[
      w(\gamma, p) = \frac{1}{2\pi} \int_a^b
        \frac{v_1(t)\, \dot v_2(t) - v_2(t)\, \dot v_1(t)}{\|v(t)\|_2^2}\, dt ,
    \]
    the angle swept by $v$, in turns, counted positive counterclockwise. -/)]
noncomputable def windingNumber
    (γ : ℝ → ℝ²)
    (a b : ℝ)
    (p : ℝ²) : ℝ :=
  let v : ℝ → ℝ² := fun t => γ t - p
  let angularVelocity : ℝ → ℝ := fun t =>
    (v t 0 * deriv v t 1 - v t 1 * deriv v t 0) / ‖v t‖ ^ 2
  (2 * Real.pi)⁻¹ * ∫ t in a..b, angularVelocity t

/-- The **index** of the vector field `f` along the curve `γ : [a, b] → ℝ²`: the number of turns
`f(γ(t))` makes as `γ` is traversed.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.6. -/
@[blueprint "def:fieldIndex"
  (title := "Index of a vector field along a curve")
  (statement := /-- The \emph{index} of a vector field $f : \mathbb{R}^2 \to \mathbb{R}^2$ along a
    curve $\gamma : [a, b] \to \mathbb{R}^2$ is the winding number (\cref{def:windingNumber}) of
    $f \circ \gamma$ around the origin.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.6. -/)]
noncomputable def fieldIndex
    (f : ℝ² → ℝ²)
    (γ : ℝ → ℝ²)
    (a b : ℝ) : ℝ :=
  windingNumber (f ∘ γ) a b 0

/-- The **index** of the vector field `f` at `p`: its index along small circles around `p`,
traversed once counterclockwise.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), Section 2.6. -/
@[blueprint "def:equilibriumIndex"
  (title := "Index of an equilibrium")
  (statement := /-- The \emph{index} of a vector field $f$ at $p \in \mathbb{R}^2$ is
    \[
      \lim_{r \to 0^+} \operatorname{ind}\bigl(f,\; t \mapsto p + r(\cos t, \sin t)\bigr),
      \qquad t \in [0, 2\pi],
    \]
    with the index along a curve of \cref{def:fieldIndex}. When $p$ is an isolated equilibrium, the
    index along the circle is the same for all small $r$.
    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), Section~2.6. -/)]
noncomputable def equilibriumIndex
    (f : ℝ² → ℝ²)
    (p : ℝ²) : ℝ :=
  let circle : ℝ → ℝ → ℝ² := fun r t => p + r • !₂[Real.cos t, Real.sin t]
  limUnder (𝓝[>] (0 : ℝ)) fun r => fieldIndex f (circle r) 0 (2 * Real.pi)
