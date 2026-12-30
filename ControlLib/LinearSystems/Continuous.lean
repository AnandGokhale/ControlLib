/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Systems.Continuous
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Architect

/-!
# `LinearSystems.Continuous` — continuous-time linear systems

Linear systems are a special case of the general continuous-time system with outputs,
`ContinuousSystemWithOutput` of `Systems.Continuous`: the system whose state equation is
`ẋ = A(t) x + B(t) u` and whose output equation is `y = C(t) x + D(t) u`.  Two objects carry the
coefficient data:

* `ContinuousLTV E U Y` — time-varying operator coefficients `A(t)`, `B(t)`, `C(t)`, `D(t)`;
* `ContinuousLTI X U Y 𝕜` — constant matrix coefficients `A`, `B`, `C`, `D`.

Each is the data of a constructor rather than a separate notion of system:
`ContinuousLTV.toContinuousSystem` builds the general system, and `ContinuousLTI.toLTV` builds the
time-varying one with constant coefficients.  An input signal `u` is applied with `s.forcedBy u`,
the system with no controls `ẋ = A(t) x + B(t) u(t)`; it is *defined through*
`toContinuousSystem`, so every result about general systems applies to linear ones unchanged: the
field, the trajectories and the stability of a linear system under `u` are those of
`s.forcedBy u`.  The two routes from an LTI system to the general object agree definitionally with
`ContinuousSystemWithOutput.controlledTI` (`ContinuousLTI.toContinuousSystem_eq_controlledTI`).

Interconnections are operations on these objects, so that a result about a closed loop is the
general result at another system: `stateFeedback K` closes the loop `u = K x + v`, and `observer L`
is the Luenberger observer driven by the input and the measured output.  In the same way
`linearChangeOfCoordinates` is the system in the coordinates `z = P x`.

The discrete-time counterparts are in `LinearSystems.Discrete`.  The design of the general objects
— separate continuous- and discrete-time objects, special cases as constructors with matching
predicates — is explained in `Systems.Continuous`.

## Conventions

* An LTV system has states, inputs and outputs in real normed spaces and continuous linear maps
  as coefficients; an inner product enters only where a theorem needs one (Lyapunov).
* An LTI system keeps matrix coefficients, indexed by abstract `Fintype`s rather than `Fin n`
  (the spectral theory is about matrices); its LTV system reads them as operators between the
  coordinate spaces `X → ℝ`, `U → ℝ` and `Y → ℝ`.
-/

@[expose] public section

namespace LinearSystems

open Matrix

/-! ## Linear time-varying systems -/

/-- A continuous-time linear time-varying system: the coefficient data `(A, B, C, D)` of

    ẋ(t) = A(t) x(t) + B(t) u(t),    y(t) = C(t) x(t) + D(t) u(t)

with states in a normed space `E`, inputs in `U` and outputs in `Y`; the coefficients are
continuous linear maps.

The structure is only the data; the system it describes is `toContinuousSystem`. -/
@[ext, blueprint "def:continuousLTV"
  (title := "Continuous-time linear time-varying system")
  (statement := /-- A \emph{continuous-time linear time-varying (LTV) system} with state space
    $E$, input space $U$ and output space $Y$ (real normed spaces) is the data of four maps on
    $\mathbb{R}$ into continuous linear maps,
    \[
      A : \mathbb{R} \to (E \to_L E), \quad
      B : \mathbb{R} \to (U \to_L E), \quad
      C : \mathbb{R} \to (E \to_L Y), \quad
      D : \mathbb{R} \to (U \to_L Y),
    \]
    describing the continuous-time system with outputs (\cref{def:continuousSystemWithOutput})
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$
    (\cref{def:continuousLTV-toContinuousSystem}). -/)]
structure ContinuousLTV (E U Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- State operator. -/
  A : ℝ → E →L[ℝ] E
  /-- Input operator. -/
  B : ℝ → U →L[ℝ] E
  /-- Output operator. -/
  C : ℝ → E →L[ℝ] Y
  /-- Feedthrough operator. -/
  D : ℝ → U →L[ℝ] Y

namespace ContinuousLTV

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The system is *time-invariant*: every coefficient is constant in time. -/
@[blueprint "def:continuousLTV-isTimeInvariant"
  (title := "Time invariance of an LTV system")
  (statement := /-- A continuous-time LTV system is \emph{time-invariant} when each of its
    four coefficients takes the same value at every pair of times. -/)]
def IsTimeInvariant (s : ContinuousLTV E U Y) : Prop :=
  ∀ t t' : ℝ, s.A t = s.A t' ∧ s.B t = s.B t' ∧ s.C t = s.C t' ∧ s.D t = s.D t'

section Semantics

/-- The general system an LTV system describes: `ẋ = A(t) x + B(t) u`, `y = C(t) x + D(t) u`. -/
@[blueprint "def:continuousLTV-toContinuousSystem"
  (title := "The system of an LTV system")
  (statement := /-- The continuous-time system with outputs
    (\cref{def:continuousSystemWithOutput}) on $E$, $U$, $Y$ with $F(t, x, u) = A(t)x + B(t)u$ and
    $h(t, x, u) = C(t)x + D(t)u$. -/)]
def toContinuousSystem (s : ContinuousLTV E U Y) : ContinuousSystemWithOutput E U Y where
  F t x v := s.A t x + s.B t v
  h t x v := s.C t x + s.D t v

@[simp] lemma toContinuousSystem_F (s : ContinuousLTV E U Y) (t : ℝ) (x : E) (v : U) :
    s.toContinuousSystem.F t x v = s.A t x + s.B t v := rfl

@[simp] lemma toContinuousSystem_h (s : ContinuousLTV E U Y) (t : ℝ) (x : E) (v : U) :
    s.toContinuousSystem.h t x v = s.C t x + s.D t v := rfl

/-- The LTV system under the input signal `u`: the system with no controls
`ẋ = A(t) x + B(t) u(t)` (`ContinuousSystem.forcedBy`).  Its trajectories are those of the LTV
system under `u`.  Stability of an LTV system is stability of `s.forcedBy 0`, the system
`ẋ = A(t) x`. -/
@[blueprint "def:continuousLTV-forcedBy"
  (title := "The LTV system forced by an input signal")
  (statement := /-- For an LTV system and an input signal $u : \mathbb{R} \to U$, the system with
    no controls $\dot x = A(t)x + B(t)u(t)$: the system of
    \cref{def:continuousLTV-toContinuousSystem} forced by $u$
    (\cref{def:continuousSystem-forcedBy}).  A map $x$ is a trajectory of the LTV system under $u$
    on a set $I \subseteq \mathbb{R}$ when it is a trajectory
    (\cref{def:continuousSystem-isTrajectoryOn}) of this system:
    \[
      x(b) - x(a) = \int_a^b \bigl(A(\tau)\,x(\tau) + B(\tau)\,u(\tau)\bigr)\,d\tau,
      \qquad \text{for every segment } [a, b] \subseteq I,
    \]
    the integrand being integrable on $[a, b]$.  Stability of an LTV system means stability of the
    system forced by the zero input, $\dot x = A(t)x$. -/)]
abbrev forcedBy (s : ContinuousLTV E U Y) (u : ℝ → U) : ContinuousSystem E Unit :=
  s.toContinuousSystem.forcedBy u

/-- The output equation, `(t, z) ↦ C(t) z + D(t) u(t)`: the output map of `toContinuousSystem`
under the input `u`. -/
@[blueprint "def:continuousLTV-outputMap"
  (title := "Output equation of an LTV system")
  (statement := /-- The output equation, $(t, z) \mapsto C(t)\,z + D(t)\,u(t)$: the output map
    (\cref{def:continuousSystemWithOutput-outputMap}) of
    \cref{def:continuousLTV-toContinuousSystem}. -/)]
abbrev outputMap (s : ContinuousLTV E U Y) (u : ℝ → U) : ℝ → E → Y :=
  s.toContinuousSystem.outputMap u

/-- The right-hand side of the state equation under the input `u` is `A(t) z + B(t) u(t)`.  Not a
simp lemma: simp proves it from the lemmas about `ContinuousSystem`. -/
@[blueprint "lem:continuousLTV-vectorField-apply"
  (title := "State equation of an LTV system")
  (latexEnv := "lemma")
  (statement := /-- The vector field (\cref{def:continuousSystem-vectorField}) of the LTV system
    forced by $u$ (\cref{def:continuousLTV-forcedBy}) is
    $(t, z) \mapsto A(t)\,z + B(t)\,u(t)$. -/)]
lemma vectorField_apply (s : ContinuousLTV E U Y) (u : ℝ → U) (t : ℝ) (z : E) :
    (s.forcedBy u).vectorField t z = s.A t z + s.B t (u t) := by
  rw [ContinuousSystem.forcedBy_vectorField, toContinuousSystem_F]

@[simp] lemma outputMap_apply (s : ContinuousLTV E U Y) (u : ℝ → U) (t : ℝ) (z : E) :
    s.outputMap u t z = s.C t z + s.D t (u t) := rfl

/-- With the input switched off the state equation is `ẋ = A(t) x`: the input term vanishes. -/
@[simp, blueprint "lem:continuousLTV-vectorField-zero-input"
  (title := "The state equation of an LTV system under zero input")
  (latexEnv := "lemma")
  (statement := /-- At zero input the state equation (\cref{lem:continuousLTV-vectorField-apply})
    reduces to $(t, z) \mapsto A(t)\,z$. -/)]
lemma vectorField_zero_input (s : ContinuousLTV E U Y) :
    (s.forcedBy (0 : ℝ → U)).vectorField = fun t z => s.A t z := by
  funext t z; simp

/-- At the origin the state equation contributes only the input term. In particular the origin
is an equilibrium of the system forced by the zero input: `(s.forcedBy 0).vectorField t 0 = 0`. -/
@[blueprint "lem:continuousLTV-vectorField-apply-zero"
  (title := "The state equation of an LTV system at the origin")
  (latexEnv := "lemma")
  (statement := /-- At $z = 0$ the state equation (\cref{lem:continuousLTV-vectorField-apply})
    contributes only the input term, $A(t)\,0 + B(t)u(t) = B(t)u(t)$.  With the input switched
    off the origin is therefore an equilibrium of the system. -/)]
lemma vectorField_apply_zero (s : ContinuousLTV E U Y) (u : ℝ → U) (t : ℝ) :
    (s.forcedBy u).vectorField t 0 = s.B t (u t) := by
  simp

/-- A time-invariant LTV system describes a time-invariant system. -/
@[blueprint "lem:continuousLTV-isTimeInvariant-toContinuousSystem"
  (title := "Time-invariant LTV systems are time-invariant systems")
  (latexEnv := "lemma")
  (statement := /-- If an LTV system is time-invariant (\cref{def:continuousLTV-isTimeInvariant}),
    so is the system it describes (\cref{def:continuousSystemWithOutput-isTimeInvariant}). -/)]
lemma IsTimeInvariant.toContinuousSystem {s : ContinuousLTV E U Y} (hs : s.IsTimeInvariant) :
    s.toContinuousSystem.IsTimeInvariant := fun t t' => by
  obtain ⟨hA, hB, hC, hD⟩ := hs t t'
  refine ⟨funext fun x => funext fun v => ?_, funext fun x => funext fun v => ?_⟩
  · simp [hA, hB]
  · simp [hC, hD]

end Semantics

/-! ### Trajectories

`x` is a trajectory of `s` under the input `u` on the set `I` when
`(s.forcedBy u).IsTrajectoryOn x I` (`ContinuousSystem.IsTrajectoryOn`, the Carathéodory notion):
`x(b) - x(a) = ∫ τ in a..b, A(τ) x(τ) + B(τ) u(τ)` on every segment `[a, b] ⊆ I`.  With continuous
coefficients and input these are exactly the classical solutions
(`ContinuousLTV.isTrajectoryOn_iff_isIntegralCurveOn`). -/

section Trajectory

variable [CompleteSpace E]

/-- **Superposition**: the sum of a trajectory under `u` and a trajectory under `v` is a trajectory
under `u + v`.  Nothing is asked of the coefficients or the inputs. -/
@[blueprint "lem:continuousLTV-isTrajectoryOn-add"
  (title := "Superposition of trajectories of an LTV system")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory (\cref{def:continuousLTV-forcedBy}) of an LTV
    system on $I$ under the input $u$ and $y$ one under the input $v$, then $x + y$ is a
    trajectory on $I$ under $u + v$. -/)
  (proof := /-- The state equation is linear in $(x, u)$, and so is the integral. -/)]
lemma IsTrajectoryOn.add {s : ContinuousLTV E U Y} {u v : ℝ → U} {x y : ℝ → E} {I : Set ℝ}
    (hx : (s.forcedBy u).IsTrajectoryOn x I) (hy : (s.forcedBy v).IsTrajectoryOn y I) :
    (s.forcedBy (u + v)).IsTrajectoryOn (x + y) I := fun a b hab hI => by
  obtain ⟨hx_int, hx_eq⟩ := hx a b hab hI
  obtain ⟨hy_int, hy_eq⟩ := hy a b hab hI
  have h_field : (fun τ => (s.forcedBy (u + v)).vectorField τ ((x + y) τ)) =
      fun τ => (s.forcedBy u).vectorField τ (x τ) + (s.forcedBy v).vectorField τ (y τ) := by
    funext τ
    simp only [vectorField_apply, Pi.add_apply, map_add]
    abel
  exact ⟨h_field ▸ hx_int.add hy_int, by
    rw [h_field, intervalIntegral.integral_add hx_int hy_int, ← hx_eq, ← hy_eq]
    simp only [Pi.add_apply]
    abel⟩

/-- **Homogeneity**: a scalar multiple `c x` of a trajectory under `u` is a trajectory under
`c u`. -/
@[blueprint "lem:continuousLTV-isTrajectoryOn-const-smul"
  (title := "Scalar multiples of trajectories of an LTV system")
  (latexEnv := "lemma")
  (statement := /-- If $x$ is a trajectory (\cref{def:continuousLTV-forcedBy}) of an LTV
    system on $I$ under the input $u$ and $c \in \mathbb{R}$, then $c\,x$ is a trajectory on $I$
    under $c\,u$. -/)
  (proof := /-- The state equation is linear in $(x, u)$, and so is the integral. -/)]
lemma IsTrajectoryOn.const_smul {s : ContinuousLTV E U Y} {u : ℝ → U} {x : ℝ → E} {I : Set ℝ}
    (hx : (s.forcedBy u).IsTrajectoryOn x I) (c : ℝ) :
    (s.forcedBy (c • u)).IsTrajectoryOn (c • x) I :=
  fun a b hab hI => by
    obtain ⟨hx_int, hx_eq⟩ := hx a b hab hI
    have h_field : (fun τ => (s.forcedBy (c • u)).vectorField τ ((c • x) τ)) =
        fun τ => c • (s.forcedBy u).vectorField τ (x τ) := by
      funext τ
      simp only [vectorField_apply, Pi.smul_apply, map_smul, smul_add]
    exact ⟨h_field ▸ hx_int.smul c, by
      rw [h_field, intervalIntegral.integral_smul, ← hx_eq, Pi.smul_apply, Pi.smul_apply,
        smul_sub]⟩

/-- **With continuous coefficients, LTV trajectories are the classical solutions**: if `A` and
the input term `t ↦ B(t) u(t)` are continuous on an interval `I`, then `x` is a trajectory on `I`
exactly when `ẋ(t) = A(t) x(t) + B(t) u(t)` (within `I`) at every `t ∈ I`.  Both kinds of solution
are continuous on `I`, so the field along them is continuous there and the general equivalence
applies. -/
@[blueprint "thm:continuousLTV-isTrajectoryOn-iff-isIntegralCurveOn"
  (title := "Trajectories of an LTV system with continuous coefficients are classical")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let $A$ and
    $t \mapsto B(t)\,u(t)$ be continuous on $I$.  Then $x$ is a trajectory of $s$ under $u$ on $I$
    (\cref{def:continuousLTV-forcedBy}) if and only if it is differentiable within $I$ with
    $\dot x(t) = A(t)\,x(t) + B(t)\,u(t)$ for every $t \in I$. -/)
  (proof := /-- Either kind of solution is continuous on $I$
    (\cref{lem:continuousSystem-isTrajectoryOn-continuousOn}), so
    $\tau \mapsto A(\tau)\,x(\tau) + B(\tau)\,u(\tau)$ is continuous on $I$; apply
    \cref{thm:continuousSystem-isTrajectoryOn-iff-isIntegralCurveOn}. -/)]
theorem isTrajectoryOn_iff_isIntegralCurveOn {s : ContinuousLTV E U Y} {u : ℝ → U} {x : ℝ → E}
    {I : Set ℝ} (hA : ContinuousOn s.A I) (hBu : ContinuousOn (fun t => s.B t (u t)) I)
    (hI : I.OrdConnected) :
    (s.forcedBy u).IsTrajectoryOn x I ↔ IsIntegralCurveOn x (s.forcedBy u).vectorField I := by
  have hg (hx : ContinuousOn x I) :
      ContinuousOn (fun τ => (s.forcedBy u).vectorField τ (x τ)) I := by
    simp only [vectorField_apply]
    exact (hA.clm_apply hx).add hBu
  exact ⟨fun h => (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn hI
      (hg (h.continuousOn hI))).1 h,
    fun h => (ContinuousSystem.isTrajectoryOn_iff_isIntegralCurveOn hI (hg h.continuousOn)).2 h⟩

/-- `isTrajectoryOn_iff_isIntegralCurveOn` for all time: if `A` and `t ↦ B(t) u(t)` are
continuous, `x` is a trajectory exactly when `ẋ(t) = A(t) x(t) + B(t) u(t)` at every `t`. -/
@[blueprint "thm:continuousLTV-isTrajectory-iff-isIntegralCurve"
  (title := "Trajectories for all time of an LTV system with continuous coefficients are classical")
  (statement := /-- Let $A$ and $t \mapsto B(t)\,u(t)$ be continuous.  Then $x$ is a trajectory
    of $s$ under $u$ for all time (\cref{def:continuousLTV-forcedBy}) if and only if it is
    differentiable with $\dot x(t) = A(t)\,x(t) + B(t)\,u(t)$ for every $t \in \mathbb{R}$. -/)
  (proof := /-- \cref{thm:continuousLTV-isTrajectoryOn-iff-isIntegralCurveOn} on
    $I = \mathbb{R}$. -/)]
theorem isTrajectory_iff_isIntegralCurve {s : ContinuousLTV E U Y} {u : ℝ → U} {x : ℝ → E}
    (hA : Continuous s.A) (hBu : Continuous fun t => s.B t (u t)) :
    (s.forcedBy u).IsTrajectory x ↔ IsIntegralCurve x (s.forcedBy u).vectorField := by
  rw [← isIntegralCurveOn_univ]
  exact isTrajectoryOn_iff_isIntegralCurveOn hA.continuousOn hBu.continuousOn
    Set.ordConnected_univ

/-- **LTV trajectories under zero input are the classical solutions** when `A` is continuous on the
interval `I`: `x` is a trajectory under zero input on `I` exactly when `ẋ(t) = A(t) x(t)` (within
`I`) at every `t ∈ I`.  No hypothesis on `B` appears: the input term is switched off. -/
@[blueprint "thm:continuousLTV-isTrajectoryOn-zero-iff-isIntegralCurveOn"
  (title := "Trajectories of an LTV system under zero input with continuous A are classical")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let $A$ be continuous on $I$.
    Then $x$ is a trajectory of $s$ under zero input on $I$
    (\cref{def:continuousLTV-forcedBy}) if and only if it is differentiable within $I$ with
    $\dot x(t) = A(t)\,x(t)$ for every $t \in I$. -/)
  (proof := /-- \cref{thm:continuousLTV-isTrajectoryOn-iff-isIntegralCurveOn} with $u = 0$: the
    input term $t \mapsto B(t)\,0 = 0$ is continuous. -/)]
theorem isTrajectoryOn_zero_iff_isIntegralCurveOn {s : ContinuousLTV E U Y} {x : ℝ → E}
    {I : Set ℝ} (hA : ContinuousOn s.A I) (hI : I.OrdConnected) :
    (s.forcedBy 0).IsTrajectoryOn x I ↔ IsIntegralCurveOn x (s.forcedBy 0).vectorField I :=
  isTrajectoryOn_iff_isIntegralCurveOn hA (by simpa using continuousOn_const) hI

/-- `isTrajectoryOn_zero_iff_isIntegralCurveOn` for all time: if `A` is continuous, `x` is a
trajectory under zero input exactly when `ẋ(t) = A(t) x(t)` at every `t`. -/
@[blueprint "thm:continuousLTV-isTrajectory-zero-iff-isIntegralCurve"
  (title := "Trajectories for all time under zero input with continuous A are classical")
  (statement := /-- Let $A$ be continuous.  Then $x$ is a trajectory of $s$ under zero input for
    all time (\cref{def:continuousLTV-forcedBy}) if and only if it is differentiable with
    $\dot x(t) = A(t)\,x(t)$ for every $t \in \mathbb{R}$. -/)
  (proof := /-- \cref{thm:continuousLTV-isTrajectory-iff-isIntegralCurve} with $u = 0$: the
    input term $t \mapsto B(t)\,0 = 0$ is continuous. -/)]
theorem isTrajectory_zero_iff_isIntegralCurve {s : ContinuousLTV E U Y} {x : ℝ → E}
    (hA : Continuous s.A) :
    (s.forcedBy 0).IsTrajectory x ↔ IsIntegralCurve x (s.forcedBy 0).vectorField :=
  isTrajectory_iff_isIntegralCurve hA (by simpa using continuous_const)

/-- **The state equation holds wherever the data are continuous**: a trajectory on an interval is
differentiable within it, with `ẋ(t) = A(t) x(t) + B(t) u(t)`, at every time `t` at which `A` and
`t ↦ B(t) u(t)` are continuous. -/
@[blueprint "lem:continuousLTV-isTrajectoryOn-hasDerivWithinAt"
  (title := "The state equation holds wherever the data are continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory (\cref{def:continuousLTV-forcedBy}) of an LTV
    system under $u$ on an interval $I$, and let $A$ and $\tau \mapsto B(\tau)u(\tau)$ be
    continuous within $I$ at $t \in I$.  Then $x$ is differentiable within $I$ at $t$ with
    $\dot x(t) = A(t)x(t) + B(t)u(t)$. -/)
  (proof := /-- The trajectory is continuous, so the field along it is continuous at $t$; apply
    \cref{lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt}. -/)]
lemma IsTrajectoryOn.hasDerivWithinAt {s : ContinuousLTV E U Y} {u : ℝ → U}
    {x : ℝ → E} {I : Set ℝ} (hx : (s.forcedBy u).IsTrajectoryOn x I) (hI : I.OrdConnected) {t : ℝ}
    (ht : t ∈ I) (hA : ContinuousWithinAt s.A I t)
    (hBu : ContinuousWithinAt (fun τ => s.B τ (u τ)) I t) :
    HasDerivWithinAt x (s.A t (x t) + s.B t (u t)) I t := by
  have hg : ContinuousWithinAt (fun τ => (s.forcedBy u).vectorField τ (x τ)) I t := by
    simp only [vectorField_apply]
    exact (hA.clm_apply (ContinuousSystem.IsTrajectoryOn.continuousOn hx hI t ht)).add hBu
  rw [← vectorField_apply s u]
  exact ContinuousSystem.IsTrajectoryOn.hasDerivWithinAt hx hI ht hg

end Trajectory

/-! ### Coefficient matrices

When the spaces are `ℝ^X`, `ℝ^I` and `ℝ^O` the coefficients are matrices.  They are functions of
the system, so a theorem about matrices is stated on the system itself. -/

section Matrices

variable {X I O : Type*} [Fintype X] [Fintype I] [Fintype O]

/-- The state matrix of an LTV system on `ℝ^X`: `A(t)` as a matrix. -/
@[blueprint "def:continuousLTV-stateMatrix"
  (title := "State matrix of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) with state space $\mathbb{R}^X$,
    the matrix of the state operator $A(t)$ in the standard basis. -/)]
noncomputable def stateMatrix [DecidableEq X] (s : ContinuousLTV (X → ℝ) U Y) (t : ℝ) :
    Matrix X X ℝ :=
  LinearMap.toMatrix' (s.A t : (X → ℝ) →ₗ[ℝ] X → ℝ)

/-- The input matrix of an LTV system on `ℝ^X` with inputs in `ℝ^I`: `B(t)` as a matrix. -/
@[blueprint "def:continuousLTV-inputMatrix"
  (title := "Input matrix of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) with state space $\mathbb{R}^X$
    and input space $\mathbb{R}^I$, the matrix of the input operator $B(t)$ in the standard
    bases. -/)]
noncomputable def inputMatrix [DecidableEq I] (s : ContinuousLTV (X → ℝ) (I → ℝ) Y) (t : ℝ) :
    Matrix X I ℝ :=
  LinearMap.toMatrix' (s.B t : (I → ℝ) →ₗ[ℝ] X → ℝ)

/-- The output matrix of an LTV system on `ℝ^X` with outputs in `ℝ^O`: `C(t)` as a matrix. -/
@[blueprint "def:continuousLTV-outputMatrix"
  (title := "Output matrix of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) with state space $\mathbb{R}^X$
    and output space $\mathbb{R}^O$, the matrix of the output operator $C(t)$ in the standard
    bases. -/)]
noncomputable def outputMatrix [DecidableEq X] (s : ContinuousLTV (X → ℝ) U (O → ℝ)) (t : ℝ) :
    Matrix O X ℝ :=
  LinearMap.toMatrix' (s.C t : (X → ℝ) →ₗ[ℝ] O → ℝ)

/-- The feedthrough matrix of an LTV system with inputs in `ℝ^I` and outputs in `ℝ^O`: `D(t)` as a
matrix. -/
@[blueprint "def:continuousLTV-feedthroughMatrix"
  (title := "Feedthrough matrix of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) with input space $\mathbb{R}^I$
    and output space $\mathbb{R}^O$, the matrix of the feedthrough operator $D(t)$ in the standard
    bases. -/)]
noncomputable def feedthroughMatrix [DecidableEq I] (s : ContinuousLTV E (I → ℝ) (O → ℝ))
    (t : ℝ) : Matrix O I ℝ :=
  LinearMap.toMatrix' (s.D t : (I → ℝ) →ₗ[ℝ] O → ℝ)

/-- The state operator is the state matrix acting on `ℝ^X`. -/
lemma A_eq_toCLM [DecidableEq X] (s : ContinuousLTV (X → ℝ) U Y) (t : ℝ) :
    s.A t = (s.stateMatrix t).toCLM := by
  ext1 x; simp [stateMatrix, LinearMap.toMatrix'_mulVec]

/-- The input operator is the input matrix acting on `ℝ^I`. -/
lemma B_eq_toCLM [DecidableEq I] (s : ContinuousLTV (X → ℝ) (I → ℝ) Y) (t : ℝ) :
    s.B t = (s.inputMatrix t).toCLM := by
  ext1 x; simp [inputMatrix, LinearMap.toMatrix'_mulVec]

/-- The output operator is the output matrix acting on `ℝ^X`. -/
lemma C_eq_toCLM [DecidableEq X] (s : ContinuousLTV (X → ℝ) U (O → ℝ)) (t : ℝ) :
    s.C t = (s.outputMatrix t).toCLM := by
  ext1 x; simp [outputMatrix, LinearMap.toMatrix'_mulVec]

/-- The feedthrough operator is the feedthrough matrix acting on `ℝ^I`. -/
lemma D_eq_toCLM [DecidableEq I] (s : ContinuousLTV E (I → ℝ) (O → ℝ)) (t : ℝ) :
    s.D t = (s.feedthroughMatrix t).toCLM := by
  ext1 x; simp [feedthroughMatrix, LinearMap.toMatrix'_mulVec]

/-- If the state operator is a matrix `A(t)` acting on `ℝ^X`, the state matrix is `A`. -/
lemma stateMatrix_eq [DecidableEq X] {s : ContinuousLTV (X → ℝ) U Y} {A : ℝ → Matrix X X ℝ}
    (h : ∀ t, s.A t = (A t).toCLM) : s.stateMatrix = A := by
  funext t
  rw [stateMatrix, h]
  exact LinearMap.toMatrix'_toLin' _

/-- If the input operator is a matrix `B(t)` acting on `ℝ^I`, the input matrix is `B`. -/
lemma inputMatrix_eq [DecidableEq I] {s : ContinuousLTV (X → ℝ) (I → ℝ) Y}
    {B : ℝ → Matrix X I ℝ} (h : ∀ t, s.B t = (B t).toCLM) : s.inputMatrix = B := by
  funext t
  rw [inputMatrix, h]
  exact LinearMap.toMatrix'_toLin' _

end Matrices

/-! ### State feedback and observers -/

/-- The closed loop of `s` under the state feedback `u = K(t) x + v`, with `v` the new input:
`ẋ = (A + B K) x + B v`, `y = (C + D K) x + D v`. -/
@[blueprint "def:continuousLTV-stateFeedback"
  (title := "State feedback for an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) and a gain
    $K : \mathbb{R} \to (E \to_L U)$, the LTV system obtained by the state feedback
    $u = K(t)x + v$, with new input $v$:
    \[
      \dot x = (A + BK)x + Bv, \qquad y = (C + DK)x + Dv.
    \] -/)]
noncomputable def stateFeedback (s : ContinuousLTV E U Y) (K : ℝ → E →L[ℝ] U) :
    ContinuousLTV E U Y where
  A t := s.A t + s.B t ∘L K t
  B := s.B
  C t := s.C t + s.D t ∘L K t
  D := s.D

@[simp] lemma stateFeedback_A (s : ContinuousLTV E U Y) (K : ℝ → E →L[ℝ] U) (t : ℝ) :
    (s.stateFeedback K).A t = s.A t + s.B t ∘L K t := rfl

@[simp] lemma stateFeedback_B (s : ContinuousLTV E U Y) (K : ℝ → E →L[ℝ] U) :
    (s.stateFeedback K).B = s.B := rfl

@[simp] lemma stateFeedback_C (s : ContinuousLTV E U Y) (K : ℝ → E →L[ℝ] U) (t : ℝ) :
    (s.stateFeedback K).C t = s.C t + s.D t ∘L K t := rfl

@[simp] lemma stateFeedback_D (s : ContinuousLTV E U Y) (K : ℝ → E →L[ℝ] U) :
    (s.stateFeedback K).D = s.D := rfl

/-- Under the matrix feedback `u = K(t) x + v` the state operator is the matrix `A + B K`. -/
lemma stateFeedback_A_eq_toCLM {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X]
    [DecidableEq I] (s : ContinuousLTV (X → ℝ) (I → ℝ) Y) (K : ℝ → Matrix I X ℝ) (t : ℝ) :
    (s.stateFeedback fun t => (K t).toCLM).A t =
      (s.stateMatrix t + s.inputMatrix t * K t).toCLM := by
  ext1 x; simp [s.A_eq_toCLM, s.B_eq_toCLM, add_mulVec, mulVec_mulVec]

/-- **The closed loop is the system under the feedback law**: `x` is a trajectory of
`s.stateFeedback K` under `v` exactly when it is a trajectory of `s` under `u = K(t) x + v`. -/
@[blueprint "thm:continuousLTV-isTrajectoryOn-stateFeedback-iff"
  (title := "Trajectories of an LTV system under state feedback")
  (statement := /-- A map $x$ is a trajectory (\cref{def:continuousLTV-forcedBy}) of the
    closed loop (\cref{def:continuousLTV-stateFeedback}) under $v$ on a set $I$ if and only if it
    is a trajectory of the original system on $I$ under the input $u(t) = K(t)x(t) + v(t)$. -/)
  (proof := /-- $A x + B(Kx + v) = (A + BK)x + Bv$: the two right-hand sides agree along $x$
    (\cref{lem:continuousSystem-isTrajectoryOn-congr-vectorField}). -/)]
theorem isTrajectoryOn_stateFeedback_iff [CompleteSpace E] {s : ContinuousLTV E U Y}
    {K : ℝ → E →L[ℝ] U} {v : ℝ → U} {x : ℝ → E} {I : Set ℝ} :
    ((s.stateFeedback K).forcedBy v).IsTrajectoryOn x I ↔
      (s.forcedBy fun t => K t (x t) + v t).IsTrajectoryOn x I := by
  have h : ∀ t, (s.forcedBy fun t => K t (x t) + v t).vectorField t (x t) =
      ((s.stateFeedback K).forcedBy v).vectorField t (x t) := fun t => by simp [add_assoc]
  exact ⟨fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => (h t).symm,
    fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => h t⟩

/-- The Luenberger observer of `s` with gain `L(t)`: the system with input `(u, y)` and state
equation `x̂' = A x̂ + B u + L (y - (C x̂ + D u))`, whose output is the estimate `x̂`. -/
@[blueprint "def:continuousLTV-observer"
  (title := "Luenberger observer of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) and a gain
    $L : \mathbb{R} \to (Y \to_L E)$, the \emph{observer} with gain $L$ is the LTV system with
    state $\hat x \in E$, input $(u, y) \in U \times Y$ and output $\hat x$,
    \[
      \dot{\hat x} = (A - LC)\hat x + (B - LD)u + Ly
        = A\hat x + Bu + L\bigl(y - (C\hat x + Du)\bigr).
    \] -/)]
noncomputable def observer (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) :
    ContinuousLTV E (U × Y) E where
  A t := s.A t - L t ∘L s.C t
  B t := (s.B t - L t ∘L s.D t).coprod (L t)
  C _ := .id ℝ E
  D _ := 0

@[simp] lemma observer_A (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) (t : ℝ) :
    (s.observer L).A t = s.A t - L t ∘L s.C t := rfl

@[simp] lemma observer_B (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) (t : ℝ) :
    (s.observer L).B t = (s.B t - L t ∘L s.D t).coprod (L t) := rfl

@[simp] lemma observer_C (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) (t : ℝ) :
    (s.observer L).C t = .id ℝ E := rfl

@[simp] lemma observer_D (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) (t : ℝ) :
    (s.observer L).D t = 0 := rfl

/-- With a matrix gain `L(t)` the state operator of the observer is the matrix `A - L C`. -/
lemma observer_A_eq_toCLM {X O : Type*} [Fintype X] [Fintype O] [DecidableEq X] [DecidableEq O]
    (s : ContinuousLTV (X → ℝ) U (O → ℝ)) (L : ℝ → Matrix X O ℝ) (t : ℝ) :
    (s.observer fun t => (L t).toCLM).A t =
      (s.stateMatrix t - L t * s.outputMatrix t).toCLM := by
  ext1 x; simp [s.A_eq_toCLM, s.C_eq_toCLM, sub_mulVec, mulVec_mulVec]

/-- **The observer is a copy of the system corrected by the output error**: its right-hand side at
the estimate `z` is that of `s`, plus `L(t)` times the difference between the measured output
`y(t)` and the output `s` would have at `z`. -/
@[blueprint "lem:continuousLTV-vectorField-observer"
  (title := "The observer of an LTV system corrects a copy of the system")
  (latexEnv := "lemma")
  (statement := /-- The state equation of the observer (\cref{def:continuousLTV-observer}) under
    the input $(u, y)$ is
    \[
      (t, z) \mapsto A(t)z + B(t)u(t) + L(t)\bigl(y(t) - (C(t)z + D(t)u(t))\bigr).
    \] -/)
  (proof := /-- Expand the product with $L(t)$. -/)]
lemma vectorField_observer (s : ContinuousLTV E U Y) (L : ℝ → Y →L[ℝ] E) (u : ℝ → U) (y : ℝ → Y)
    (t : ℝ) (z : E) :
    ((s.observer L).forcedBy fun τ => (u τ, y τ)).vectorField t z =
      (s.forcedBy u).vectorField t z + L t (y t - s.outputMap u t z) := by
  simp
  abel

/-! ### Change of coordinates -/

section LinearChangeOfCoordinates

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The system `s` in the time-varying coordinates `z = P(t) x`, for invertible matrices `P(t)` with
derivative `P'(t)`: `ż = (P' P⁻¹ + P A P⁻¹) z + P B u`, `y = C P⁻¹ z + D u`.  The derivative is an
argument because `P` may fail to have one at isolated times. -/
@[blueprint "def:continuousLTV-linearChangeOfCoordinates"
  (title := "Time-varying change of coordinates of an LTV system")
  (statement := /-- For an LTV system (\cref{def:continuousLTV}) with state space $\mathbb{R}^X$
    and matrix functions $P, P' : \mathbb{R} \to \mathbb{R}^{X \times X}$, with $P(t)$ invertible
    and $P'$ the derivative of $P$, the LTV system in the coordinates $z = P(t)x$:
    \[
      \dot z = \bigl(P'P^{-1} + PAP^{-1}\bigr)z + PBu, \qquad y = CP^{-1}z + Du.
    \] -/)]
noncomputable def linearChangeOfCoordinates (s : ContinuousLTV (X → ℝ) U Y)
    (P P' : ℝ → Matrix X X ℝ) : ContinuousLTV (X → ℝ) U Y where
  A t := (P' t * (P t)⁻¹ + P t * s.stateMatrix t * (P t)⁻¹).toCLM
  B t := (P t).toCLM ∘L s.B t
  C t := s.C t ∘L (P t)⁻¹.toCLM
  D := s.D

@[simp] lemma linearChangeOfCoordinates_A (s : ContinuousLTV (X → ℝ) U Y)
    (P P' : ℝ → Matrix X X ℝ) (t : ℝ) : (s.linearChangeOfCoordinates P P').A t =
      (P' t * (P t)⁻¹ + P t * s.stateMatrix t * (P t)⁻¹).toCLM := rfl

@[simp] lemma linearChangeOfCoordinates_B (s : ContinuousLTV (X → ℝ) U Y)
    (P P' : ℝ → Matrix X X ℝ) (t : ℝ) :
    (s.linearChangeOfCoordinates P P').B t = (P t).toCLM ∘L s.B t := rfl

@[simp] lemma linearChangeOfCoordinates_C (s : ContinuousLTV (X → ℝ) U Y)
    (P P' : ℝ → Matrix X X ℝ) (t : ℝ) :
    (s.linearChangeOfCoordinates P P').C t = s.C t ∘L (P t)⁻¹.toCLM := rfl

@[simp] lemma linearChangeOfCoordinates_D (s : ContinuousLTV (X → ℝ) U Y)
    (P P' : ℝ → Matrix X X ℝ) : (s.linearChangeOfCoordinates P P').D = s.D := rfl

end LinearChangeOfCoordinates

end ContinuousLTV

/-! ## Linear time-invariant systems -/

/-- A continuous-time linear time-invariant system: the constant coefficient data `(A, B, C, D)`
of

    ẋ(t) = A x(t) + B u(t),    y(t) = C x(t) + D u(t).

The structure is only the data; the time-varying system it describes is `toLTV`, and the general
system `toContinuousSystem`. -/
@[ext, blueprint "def:continuousLTI"
  (title := "Continuous-time linear time-invariant system")
  (statement := /-- A \emph{continuous-time linear time-invariant (LTI) system} is the data of
    four matrices $A \in \mathbb{K}^{X \times X}$, $B \in \mathbb{K}^{X \times U}$,
    $C \in \mathbb{K}^{Y \times X}$, $D \in \mathbb{K}^{Y \times U}$, describing the LTV system
    (\cref{def:continuousLTV}) with these constant coefficients, $\dot x = Ax + Bu$,
    $y = Cx + Du$. -/)]
structure ContinuousLTI (X U Y 𝕜 : Type*) where
  /-- State matrix. -/
  A : Matrix X X 𝕜
  /-- Input matrix. -/
  B : Matrix X U 𝕜
  /-- Output matrix. -/
  C : Matrix Y X 𝕜
  /-- Feedthrough matrix. -/
  D : Matrix Y U 𝕜

namespace ContinuousLTI

variable {X U Y 𝕜 : Type*}

section Semantics

variable [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X] [DecidableEq U]

/-- The LTV system with the constant coefficients of a real LTI system, the matrices read as
operators on coordinate vectors. -/
@[blueprint "def:continuousLTI-toLTV"
  (title := "The LTV system of an LTI system")
  (statement := /-- The LTV system (\cref{def:continuousLTV}) on $\mathbb{R}^X$, $\mathbb{R}^U$,
    $\mathbb{R}^Y$ whose coefficients are the constant maps $t \mapsto A$, $t \mapsto B$,
    $t \mapsto C$, $t \mapsto D$, the matrices acting on coordinate vectors. -/)]
noncomputable def toLTV (sys : ContinuousLTI X U Y ℝ) :
    ContinuousLTV (X → ℝ) (U → ℝ) (Y → ℝ) where
  A := fun _ => sys.A.toCLM
  B := fun _ => sys.B.toCLM
  C := fun _ => sys.C.toCLM
  D := fun _ => sys.D.toCLM

@[simp] lemma toLTV_A (sys : ContinuousLTI X U Y ℝ) (t : ℝ) :
    sys.toLTV.A t = sys.A.toCLM := rfl

@[simp] lemma toLTV_B (sys : ContinuousLTI X U Y ℝ) (t : ℝ) :
    sys.toLTV.B t = sys.B.toCLM := rfl

@[simp] lemma toLTV_C (sys : ContinuousLTI X U Y ℝ) (t : ℝ) :
    sys.toLTV.C t = sys.C.toCLM := rfl

@[simp] lemma toLTV_D (sys : ContinuousLTI X U Y ℝ) (t : ℝ) :
    sys.toLTV.D t = sys.D.toCLM := rfl

@[simp] lemma stateMatrix_toLTV (sys : ContinuousLTI X U Y ℝ) :
    sys.toLTV.stateMatrix = fun _ => sys.A :=
  ContinuousLTV.stateMatrix_eq fun _ => rfl

@[simp] lemma inputMatrix_toLTV (sys : ContinuousLTI X U Y ℝ) :
    sys.toLTV.inputMatrix = fun _ => sys.B :=
  ContinuousLTV.inputMatrix_eq fun _ => rfl

/-- The LTV system of an LTI system is time-invariant. -/
@[blueprint "lem:continuousLTI-isTimeInvariant-toLTV"
  (title := "LTI systems are time-invariant LTV systems")
  (latexEnv := "lemma")
  (statement := /-- The LTV system of an LTI system (\cref{def:continuousLTI-toLTV}) is
    time-invariant (\cref{def:continuousLTV-isTimeInvariant}). -/)]
theorem isTimeInvariant_toLTV (sys : ContinuousLTI X U Y ℝ) : sys.toLTV.IsTimeInvariant :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The general system a real LTI system describes: `ẋ = A x + B u`, `y = C x + D u`. -/
@[blueprint "def:continuousLTI-toContinuousSystem"
  (title := "The system of an LTI system")
  (statement := /-- The continuous-time system with outputs
    (\cref{def:continuousSystemWithOutput}) of the LTV system of $s$
    (\cref{def:continuousLTV-toContinuousSystem}, \cref{def:continuousLTI-toLTV}). -/)]
noncomputable abbrev toContinuousSystem (sys : ContinuousLTI X U Y ℝ) :
    ContinuousSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ) :=
  sys.toLTV.toContinuousSystem

/-- **LTI is linear and time-invariant.**  The system of an LTI system, reached through its LTV
system, is the time-invariant system with state equation `A x + B u` and output equation
`C x + D u`. -/
@[blueprint "lem:continuousLTI-toContinuousSystem-eq-controlledTI"
  (title := "An LTI system is a linear time-invariant system")
  (latexEnv := "lemma")
  (statement := /-- The system of an LTI system (\cref{def:continuousLTI-toContinuousSystem}) is
    the time-invariant system (\cref{def:continuousSystemWithOutput-controlledTI}) with
    $f(x, u) = Ax + Bu$ and $g(x, u) = Cx + Du$: the two routes from the LTI data to a general
    system agree. -/)]
theorem toContinuousSystem_eq_controlledTI (sys : ContinuousLTI X U Y ℝ) :
    sys.toContinuousSystem = ContinuousSystemWithOutput.controlledTI
      (fun x v => sys.A *ᵥ x + sys.B *ᵥ v)
      (fun x v => sys.C *ᵥ x + sys.D *ᵥ v) :=
  ContinuousSystemWithOutput.ext (by funext t x v; simp) (by funext t x v; simp)

/-- The LTI system under the input signal `u`: the system with no controls `ẋ = A x + B u(t)`.
Its trajectories are those of the LTI system under `u`.  Stability of an LTI system is stability of
`sys.forcedBy 0`, the system `ẋ = A x`. -/
@[blueprint "def:continuousLTI-forcedBy"
  (title := "The LTI system forced by an input signal")
  (statement := /-- For an LTI system and an input signal $u$, the system with no controls
    $\dot x = Ax + Bu(t)$: the LTV system of \cref{def:continuousLTI-toLTV} forced by $u$
    (\cref{def:continuousLTV-forcedBy}).  Stability of an LTI system means stability of the system
    forced by the zero input, $\dot x = Ax$. -/)]
noncomputable abbrev forcedBy (sys : ContinuousLTI X U Y ℝ) (u : ℝ → U → ℝ) :
    ContinuousSystem (X → ℝ) Unit :=
  sys.toLTV.forcedBy u

/-- The output equation, `(t, z) ↦ C z + D u(t)`. -/
noncomputable abbrev outputMap (sys : ContinuousLTI X U Y ℝ) (u : ℝ → U → ℝ) :
    ℝ → (X → ℝ) → (Y → ℝ) :=
  sys.toLTV.outputMap u

end Semantics

section Trajectory

variable [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X] [DecidableEq U]

/-- **The state equation holds wherever the input is continuous**: a trajectory on an interval is
differentiable within it, with `ẋ(t) = A x(t) + B u(t)`, at every time `t` at which `u` is
continuous. -/
@[blueprint "lem:continuousLTI-isTrajectoryOn-hasDerivWithinAt"
  (title := "The LTI state equation holds wherever the input is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory (\cref{def:continuousLTV-forcedBy}) of an LTI
    system (\cref{def:continuousLTI}) under $u$ on an interval $I$, and let $u$ be continuous
    within $I$ at $t \in I$.  Then $x$ is differentiable within $I$ at $t$ with
    $\dot x(t) = Ax(t) + Bu(t)$. -/)
  (proof := /-- \cref{lem:continuousLTV-isTrajectoryOn-hasDerivWithinAt} with
    constant $A$ and $B$. -/)]
lemma IsTrajectoryOn.hasDerivWithinAt {sys : ContinuousLTI X U Y ℝ}
    {u : ℝ → U → ℝ} {x : ℝ → X → ℝ} {I : Set ℝ} (hx : (sys.forcedBy u).IsTrajectoryOn x I)
    (hI : I.OrdConnected) {t : ℝ} (ht : t ∈ I) (hu : ContinuousWithinAt u I t) :
    HasDerivWithinAt x (sys.A *ᵥ x t + sys.B *ᵥ u t) I t :=
  ContinuousLTV.IsTrajectoryOn.hasDerivWithinAt hx hI ht continuousWithinAt_const
    (sys.B.toCLM.continuous.continuousAt.comp_continuousWithinAt hu)

end Trajectory

/-! ### State feedback and observers -/

section Feedback

variable [Fintype U] [NonUnitalNonAssocSemiring 𝕜]

/-- The closed loop of `sys` under the state feedback `u = K x + v`, with `v` the new input:
`ẋ = (A + B K) x + B v`, `y = (C + D K) x + D v`. -/
@[blueprint "def:continuousLTI-stateFeedback"
  (title := "State feedback for an LTI system")
  (statement := /-- For an LTI system (\cref{def:continuousLTI}) and a gain
    $K \in \mathbb{K}^{U \times X}$, the LTI system obtained by the state feedback $u = Kx + v$,
    with new input $v$:
    \[
      \dot x = (A + BK)x + Bv, \qquad y = (C + DK)x + Dv.
    \] -/)]
def stateFeedback (sys : ContinuousLTI X U Y 𝕜) (K : Matrix U X 𝕜) : ContinuousLTI X U Y 𝕜 where
  A := sys.A + sys.B * K
  B := sys.B
  C := sys.C + sys.D * K
  D := sys.D

@[simp] lemma stateFeedback_A (sys : ContinuousLTI X U Y 𝕜) (K : Matrix U X 𝕜) :
    (sys.stateFeedback K).A = sys.A + sys.B * K := rfl

@[simp] lemma stateFeedback_B (sys : ContinuousLTI X U Y 𝕜) (K : Matrix U X 𝕜) :
    (sys.stateFeedback K).B = sys.B := rfl

@[simp] lemma stateFeedback_C (sys : ContinuousLTI X U Y 𝕜) (K : Matrix U X 𝕜) :
    (sys.stateFeedback K).C = sys.C + sys.D * K := rfl

@[simp] lemma stateFeedback_D (sys : ContinuousLTI X U Y 𝕜) (K : Matrix U X 𝕜) :
    (sys.stateFeedback K).D = sys.D := rfl

end Feedback

/-- **The closed loop is the system under the feedback law**: `x` is a trajectory of
`sys.stateFeedback K` under `v` exactly when it is a trajectory of `sys` under `u = K x + v`. -/
@[blueprint "thm:continuousLTI-isTrajectoryOn-stateFeedback-iff"
  (title := "Trajectories of an LTI system under state feedback")
  (statement := /-- A map $x$ is a trajectory (\cref{def:continuousLTV-forcedBy}) of the
    closed loop (\cref{def:continuousLTI-stateFeedback}) under $v$ on a set $I$ if and only if it
    is a trajectory of the original system on $I$ under the input $u(t) = Kx(t) + v(t)$. -/)
  (proof := /-- $A x + B(Kx + v) = (A + BK)x + Bv$: the two right-hand sides agree along $x$
    (\cref{lem:continuousSystem-isTrajectoryOn-congr-vectorField}). -/)]
theorem isTrajectoryOn_stateFeedback_iff [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X]
    [DecidableEq U] {sys : ContinuousLTI X U Y ℝ} {K : Matrix U X ℝ} {v : ℝ → U → ℝ}
    {x : ℝ → X → ℝ} {I : Set ℝ} :
    ((sys.stateFeedback K).forcedBy v).IsTrajectoryOn x I ↔
      (sys.forcedBy fun t => K *ᵥ x t + v t).IsTrajectoryOn x I := by
  have h : ∀ t, (sys.forcedBy fun t => K *ᵥ x t + v t).vectorField t (x t) =
      ((sys.stateFeedback K).forcedBy v).vectorField t (x t) := fun t => by
    simp [mulVec_add, add_mulVec, add_assoc]
  exact ⟨fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => (h t).symm,
    fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => h t⟩

section Observer

variable [Fintype Y] [DecidableEq X] [NonAssocRing 𝕜]

/-- The Luenberger observer of `sys` with gain `L`: the system with input `(u, y)` and state
equation `x̂' = A x̂ + B u + L (y - (C x̂ + D u))`, whose output is the estimate `x̂`. -/
@[blueprint "def:continuousLTI-observer"
  (title := "Luenberger observer of an LTI system")
  (statement := /-- For an LTI system (\cref{def:continuousLTI}) and a gain
    $L \in \mathbb{K}^{X \times Y}$, the \emph{observer} with gain $L$ is the LTI system with state
    $\hat x$, input $(u, y)$ and output $\hat x$,
    \[
      \dot{\hat x} = (A - LC)\hat x + (B - LD)u + Ly
        = A\hat x + Bu + L\bigl(y - (C\hat x + Du)\bigr).
    \] -/)]
def observer (sys : ContinuousLTI X U Y 𝕜) (L : Matrix X Y 𝕜) : ContinuousLTI X (U ⊕ Y) X 𝕜 where
  A := sys.A - L * sys.C
  B := fromCols (sys.B - L * sys.D) L
  C := 1
  D := 0

@[simp] lemma observer_A (sys : ContinuousLTI X U Y 𝕜) (L : Matrix X Y 𝕜) :
    (sys.observer L).A = sys.A - L * sys.C := rfl

@[simp] lemma observer_B (sys : ContinuousLTI X U Y 𝕜) (L : Matrix X Y 𝕜) :
    (sys.observer L).B = fromCols (sys.B - L * sys.D) L := rfl

@[simp] lemma observer_C (sys : ContinuousLTI X U Y 𝕜) (L : Matrix X Y 𝕜) :
    (sys.observer L).C = 1 := rfl

@[simp] lemma observer_D (sys : ContinuousLTI X U Y 𝕜) (L : Matrix X Y 𝕜) :
    (sys.observer L).D = 0 := rfl

end Observer

section Disturbance

variable {Q : Type*} [Zero 𝕜]

/-- The system `sys` with a disturbance `d` entering the state equation through `E`: the system with
input `(u, d)`, `ẋ = A x + B u + E d`, `y = C x + D u`. -/
@[blueprint "def:continuousLTI-withDisturbance"
  (title := "LTI system with a disturbance input")
  (statement := /-- For an LTI system (\cref{def:continuousLTI}) and
    $E \in \mathbb{K}^{X \times Q}$, the LTI system with input $(u, d)$,
    \[
      \dot x = Ax + Bu + Ed, \qquad y = Cx + Du.
    \] -/)]
def withDisturbance (sys : ContinuousLTI X U Y 𝕜) (E : Matrix X Q 𝕜) :
    ContinuousLTI X (U ⊕ Q) Y 𝕜 where
  A := sys.A
  B := fromCols sys.B E
  C := sys.C
  D := fromCols sys.D 0

@[simp] lemma withDisturbance_A (sys : ContinuousLTI X U Y 𝕜) (E : Matrix X Q 𝕜) :
    (sys.withDisturbance E).A = sys.A := rfl

@[simp] lemma withDisturbance_B (sys : ContinuousLTI X U Y 𝕜) (E : Matrix X Q 𝕜) :
    (sys.withDisturbance E).B = fromCols sys.B E := rfl

@[simp] lemma withDisturbance_C (sys : ContinuousLTI X U Y 𝕜) (E : Matrix X Q 𝕜) :
    (sys.withDisturbance E).C = sys.C := rfl

@[simp] lemma withDisturbance_D (sys : ContinuousLTI X U Y 𝕜) (E : Matrix X Q 𝕜) :
    (sys.withDisturbance E).D = fromCols sys.D 0 := rfl

end Disturbance

section Integrator

variable (U 𝕜) [DecidableEq U] [Zero 𝕜] [One 𝕜]

/-- The integrator: `σ̇ = u`, `y = σ`, one integrator for each input. -/
@[blueprint "def:continuousLTI-integrator"
  (title := "Integrator")
  (statement := /-- The \emph{integrator} on a finite index set $U$ is the LTI system
    (\cref{def:continuousLTI}) with input $u$, state $\sigma$ and output $\sigma$,
    \[
      \dot\sigma = u, \qquad y = \sigma.
    \] -/)]
def integrator : ContinuousLTI U U U 𝕜 where
  A := 0
  B := 1
  C := 1
  D := 0

@[simp] lemma integrator_A : (integrator U 𝕜).A = 0 := rfl

@[simp] lemma integrator_B : (integrator U 𝕜).B = 1 := rfl

@[simp] lemma integrator_C : (integrator U 𝕜).C = 1 := rfl

@[simp] lemma integrator_D : (integrator U 𝕜).D = 0 := rfl

end Integrator

/-- **The observer is a copy of the system corrected by the output error**: its right-hand side at
the estimate `z` is that of `sys`, plus `L` times the difference between the measured output `y(t)`
and the output `sys` would have at `z`. -/
@[blueprint "lem:continuousLTI-vectorField-observer"
  (title := "The observer of an LTI system corrects a copy of the system")
  (latexEnv := "lemma")
  (statement := /-- The state equation of the observer (\cref{def:continuousLTI-observer}) under
    the input $(u, y)$ is
    \[
      (t, z) \mapsto Az + Bu(t) + L\bigl(y(t) - (Cz + Du(t))\bigr).
    \] -/)
  (proof := /-- Expand the product with $L$. -/)]
lemma vectorField_observer [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X] [DecidableEq U]
    [DecidableEq Y] (sys : ContinuousLTI X U Y ℝ) (L : Matrix X Y ℝ) (u : ℝ → U → ℝ)
    (y : ℝ → Y → ℝ) (t : ℝ) (z : X → ℝ) :
    ((sys.observer L).forcedBy fun τ => Sum.elim (u τ) (y τ)).vectorField t z =
      (sys.forcedBy u).vectorField t z + L *ᵥ (y t - sys.outputMap u t z) := by
  simp [sub_mulVec, mulVec_sub, mulVec_add]
  abel

/-! ### Linear change of coordinates -/

/-- **A linear map that intertwines two LTI systems maps trajectories to trajectories**: if
`M A = A' M` and `M B = B'`, then `M x` is a trajectory of the second system whenever `x` is one of
the first, under the same input. -/
@[blueprint "lem:continuousLTI-isTrajectoryOn-mulVec"
  (title := "Linear maps between LTI systems preserve trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $x$ be a trajectory (\cref{def:continuousLTV-forcedBy}) of an LTI
    system with matrices $A$, $B$ (\cref{def:continuousLTI}) on $I$ under $u$, and let a second LTI
    system have matrices $A'$, $B'$.  If $MA = A'M$ and $MB = B'$, then $t \mapsto Mx(t)$ is a
    trajectory of the second system on $I$ under $u$. -/)
  (proof := /-- $M(Ax + Bu) = A'(Mx) + B'u$: apply
    \cref{lem:continuousSystem-isTrajectoryOn-semiconj} with $e = M$ and $c = 0$. -/)]
lemma IsTrajectoryOn.mulVec {Z Y' : Type*} [Fintype X] [Fintype Z] [Fintype U] [Fintype Y]
    [Fintype Y'] [DecidableEq X] [DecidableEq Z] [DecidableEq U] {sys : ContinuousLTI X U Y ℝ}
    {sys' : ContinuousLTI Z U Y' ℝ} {u : ℝ → U → ℝ} {x : ℝ → X → ℝ} {I : Set ℝ}
    (hx : (sys.forcedBy u).IsTrajectoryOn x I) {M : Matrix Z X ℝ} (hA : M * sys.A = sys'.A * M)
    (hB : M * sys.B = sys'.B) :
    (sys'.forcedBy u).IsTrajectoryOn (fun t => M *ᵥ x t) I := by
  simpa using ContinuousSystem.IsTrajectoryOn.semiconj (s' := sys'.forcedBy u)
    M.toCLM 0 (fun t v => by simp [mulVec_add, mulVec_mulVec, hA, hB]) hx

section LinearChangeOfCoordinates

variable [Fintype X] [DecidableEq X] [CommRing 𝕜]

/-- The system `sys` in the coordinates `z = P x`, for an invertible matrix `P`:
`ż = P A P⁻¹ z + P B u`, `y = C P⁻¹ z + D u`. -/
@[blueprint "def:continuousLTI-linearChangeOfCoordinates"
  (title := "Linear change of coordinates of an LTI system")
  (statement := /-- For an LTI system (\cref{def:continuousLTI}) and an invertible matrix
    $P \in \mathbb{K}^{X \times X}$, the LTI system in the coordinates $z = Px$:
    \[
      \dot z = PAP^{-1}z + PBu, \qquad y = CP^{-1}z + Du.
    \] -/)]
noncomputable def linearChangeOfCoordinates (sys : ContinuousLTI X U Y 𝕜) (P : Matrix X X 𝕜) :
    ContinuousLTI X U Y 𝕜 where
  A := P * sys.A * P⁻¹
  B := P * sys.B
  C := sys.C * P⁻¹
  D := sys.D

@[simp] lemma linearChangeOfCoordinates_A (sys : ContinuousLTI X U Y 𝕜) (P : Matrix X X 𝕜) :
    (sys.linearChangeOfCoordinates P).A = P * sys.A * P⁻¹ := rfl

@[simp] lemma linearChangeOfCoordinates_B (sys : ContinuousLTI X U Y 𝕜) (P : Matrix X X 𝕜) :
    (sys.linearChangeOfCoordinates P).B = P * sys.B := rfl

@[simp] lemma linearChangeOfCoordinates_C (sys : ContinuousLTI X U Y 𝕜) (P : Matrix X X 𝕜) :
    (sys.linearChangeOfCoordinates P).C = sys.C * P⁻¹ := rfl

@[simp] lemma linearChangeOfCoordinates_D (sys : ContinuousLTI X U Y 𝕜) (P : Matrix X X 𝕜) :
    (sys.linearChangeOfCoordinates P).D = sys.D := rfl

end LinearChangeOfCoordinates

/-- **Trajectories in the new coordinates**: for `P` invertible, `P x` is a trajectory of the system
in the coordinates `z = P x` exactly when `x` is a trajectory of the original one, under the same
input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:continuousLTI-isTrajectoryOn-linearChangeOfCoordinates-iff"
  (title := "Trajectories under a linear change of coordinates")
  (statement := /-- Let $P$ be invertible.  Then $t \mapsto Px(t)$ is a trajectory
    (\cref{def:continuousLTV-forcedBy}) of the LTI system in the coordinates $z = Px$
    (\cref{def:continuousLTI-linearChangeOfCoordinates}) on a set $I$ under $u$ if and only if $x$
    is a trajectory of the original system on $I$ under $u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5. -/)
  (proof := /-- $P$ intertwines the two systems, since $PA = (PAP^{-1})P$, and $P^{-1}$ intertwines
    them in the other direction; apply \cref{lem:continuousLTI-isTrajectoryOn-mulVec} to each. -/)]
theorem isTrajectoryOn_linearChangeOfCoordinates_iff [Fintype X] [Fintype U] [Fintype Y]
    [DecidableEq X] [DecidableEq U] {sys : ContinuousLTI X U Y ℝ} {P : Matrix X X ℝ}
    (hP : IsUnit P.det) {u : ℝ → U → ℝ} {x : ℝ → X → ℝ} {I : Set ℝ} :
    ((sys.linearChangeOfCoordinates P).forcedBy u).IsTrajectoryOn (fun t => P *ᵥ x t) I ↔
      (sys.forcedBy u).IsTrajectoryOn x I := by
  refine ⟨fun hz => ?_, fun hx => IsTrajectoryOn.mulVec hx ?_ rfl⟩
  · have h := IsTrajectoryOn.mulVec (sys' := sys) hz (M := P⁻¹)
      (by simp [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hP])
      (by simp [nonsing_inv_mul_cancel_left _ _ hP])
    simpa [mulVec_mulVec, nonsing_inv_mul _ hP] using h
  · simp [Matrix.mul_assoc, nonsing_inv_mul _ hP]

/-- **The output does not depend on the coordinates**: for `P` invertible, the system in the
coordinates `z = P x` has at `P z` the output of the original system at `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:continuousLTI-outputMap-linearChangeOfCoordinates"
  (title := "The output under a linear change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $P$ be invertible.  The output of the LTI system in the coordinates $z = Px$
    (\cref{def:continuousLTI-linearChangeOfCoordinates}) at the state $Px$ is the output
    $Cx + Du(t)$ of the original system at $x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5. -/)
  (proof := /-- $CP^{-1}(Px) = Cx$. -/)]
theorem outputMap_linearChangeOfCoordinates [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X]
    [DecidableEq U] (sys : ContinuousLTI X U Y ℝ) {P : Matrix X X ℝ} (hP : IsUnit P.det)
    (u : ℝ → U → ℝ) (t : ℝ) (x : X → ℝ) :
    (sys.linearChangeOfCoordinates P).outputMap u t (P *ᵥ x) = sys.outputMap u t x := by
  simp [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hP]

end ContinuousLTI

end LinearSystems
