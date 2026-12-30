/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Solutions.CtsLTV
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Architect

/-!
# Continuous-time LTI solutions: the matrix exponential

The LTV solution theory (`CtsLTV.lean`) specialized to a *constant* state matrix `A`: the state
transition operator is the matrix exponential `Φ(t,t₀) = e^{A(t-t₀)}` (6.2), so every LTV
property (existence, uniqueness, semigroup, variation of constants) holds for LTI by
specialization. The collapse of the Peano-Baker series itself, `stateTransitionMatrix_const`, is
proved in any Banach algebra in `PeanoBaker.lean`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 6.
-/

@[expose] public section

namespace LinearSystems

open Matrix NormedSpace MeasureTheory

variable {X U Y : Type*} [Fintype X] [Fintype U] [Fintype Y] [DecidableEq X] [DecidableEq U]

/-!
## P6.3 and P6.5 are proved elsewhere

`MatrixAlgebra/Exponential.lean` carries the semigroup property `e^{At} e^{Aτ} = e^{A(t+τ)}`
(P6.3) and the finite-polynomial form `e^{At} = Σ αᵢ(t) Aⁱ` (P6.5, via Cayley-Hamilton (6.6)).
Both are statements about `exp` and `A` alone, so neither needs the solution theory.
-/

namespace ContinuousLTI

-- `map_exp` needs some norm on matrices; `exp` itself does not depend on which.
open scoped Matrix.Norms.Operator in
/-- For an LTI system the state transition operator is the matrix exponential:
`Φ(t, t₀) = e^{A (t - t₀)}`, acting on states (Hespanha, (6.2)). -/
@[blueprint "thm:continuousLTI-stateTransition-toLTV"
  (title := "The LTI state transition operator is $e^{A(t-t_{0})}$")
  (statement := /-- For an LTI system, $\Phi(t, t_0) = e^{A(t-t_0)}$, acting on states.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6, equation (6.2). -/)
  (proof := /-- \cref{thm:stateTransitionMatrix-const} in the algebra of operators, and
    $\exp$ commutes with the continuous algebra map from matrices to operators. -/)]
theorem stateTransition_toLTV (sys : ContinuousLTI X U Y ℝ) (t t₀ : ℝ) :
    sys.toLTV.stateTransition t t₀ =
      (exp ((t - t₀) • sys.A)).toCLM := by
  -- `Matrix.toCLM` as an isomorphism of algebras, which commutes with the exponential
  let e : Matrix X X ℝ ≃ₐ[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ)) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (X → ℝ))
  have h : e (exp ((t - t₀) • sys.A)) = exp (e ((t - t₀) • sys.A)) :=
    NormedSpace.map_exp e (LinearMap.continuous_of_finiteDimensional e.toLinearMap) _
  rw [map_smul] at h
  exact (sys.toLTV.stateTransition_eq_exp_of_const sys.toLTV_A t t₀).trans h.symm

/-- **LTI uniqueness** (Hespanha, P6.1): every trajectory of the LTI system under zero
input is `e^{A(t-t₀)} x(t₀)`. -/
@[blueprint "thm:continuousLTI-eq-exp-of-isTrajectoryOn"
  (title := "Uniqueness of the LTI state response")
  (statement := /-- Let $x$ be a trajectory of the LTI system under zero input
    (\cref{def:continuousLTI-forcedBy}) on an interval $I$.  Then
    $x(t) = e^{A(t-t_0)}x(t_0)$ for all $t_0, t \in I$.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6, Property P6.1. -/)
  (proof := /-- \cref{thm:eq-homogeneousResponse-of-isTrajectoryOn} at the constant state
    matrix, rewritten by \cref{thm:continuousLTI-stateTransition-toLTV}. -/)]
theorem eq_exp_of_isTrajectoryOn (sys : ContinuousLTI X U Y ℝ) {x : ℝ → X → ℝ}
    {I : Set ℝ} (hI : I.OrdConnected) (hx : (sys.forcedBy 0).IsTrajectoryOn x I) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    x t = exp ((t - t₀) • sys.A) *ᵥ x t₀ := by
  rw [← toCLM_apply, ← stateTransition_toLTV]
  exact sys.toLTV.eq_homogeneousResponse_of_isTrajectoryOn hI (locallyIntegrableOn_const _) hx
    ht₀ ht

/-- **Variation of constants, time-invariant case.** For an LTI system the forced response is the
closed form `x(t) = e^{A(t-t₀)} x₀ + ∫ τ in t₀..t, e^{A(t-τ)} B u(τ) dτ`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 6; Pappas, *Linear Systems Theory:
From Linear Algebra to the Kalman Filter* (1st ed.), Corollary 7.1. -/
@[blueprint "lem:forcedResponse-timeInvariant"
  (title := "Forced response of a time-invariant system")
  (latexEnv := "lemma")
  (statement := /-- For an LTI system the forced response (\cref{def:forcedResponse}) is
    \[
      x(t) = e^{A(t-t_0)}x_0 + \int_{t_0}^{t} e^{A(t-\tau)}\,B\,u(\tau)\,\mathrm{d}\tau .
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6; Pappas, \emph{Linear
    Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.), Corollary~7.1.
  -/)
  (proof := /-- \cref{thm:continuousLTI-stateTransition-toLTV}, applied once to the homogeneous
    term and once under the integral sign. -/)]
theorem forcedResponse_toLTV (sys : ContinuousLTI X U Y ℝ) (u : ℝ → U → ℝ)
    (t₀ : ℝ) (x₀ : X → ℝ) (t : ℝ) :
    sys.toLTV.forcedResponse u t₀ x₀ t =
      exp ((t - t₀) • sys.A) *ᵥ x₀ +
        ∫ τ in t₀..t, exp ((t - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ) := by
  simp only [ContinuousLTV.forcedResponse, stateTransition_toLTV]
  rfl

/-- The closed-form response of an LTI system is a trajectory of that system, on every interval on
which the input is locally integrable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 7.1. -/
@[blueprint "thm:isTrajectoryOn-timeInvariant"
  (title := "The LTI response is a trajectory")
  (statement := /-- For an LTI system (\cref{def:continuousLTI}), an input $u$ locally integrable
    on an interval $I$, and $t_0 \in I$, the closed form
    \[
      t \mapsto e^{A(t-t_0)}x_0 + \int_{t_0}^{t} e^{A(t-\tau)}\,B\,u(\tau)\,\mathrm{d}\tau
    \]
    is a trajectory of that system on $I$ (\cref{def:continuousLTI-forcedBy}).

    Reference: Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter}
    (1st ed.), Corollary~7.1. -/)
  (proof := /-- \cref{thm:isTrajectoryOn-forcedResponse} at the LTV system of the LTI system
    (\cref{def:continuousLTI-toLTV}), whose coefficient maps are constant, rewritten by
    \cref{lem:forcedResponse-timeInvariant}. -/)]
theorem isTrajectoryOn (sys : ContinuousLTI X U Y ℝ) {u : ℝ → U → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hu : LocallyIntegrableOn u I) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (x₀ : X → ℝ) :
    (sys.forcedBy u).IsTrajectoryOn (fun t =>
      exp ((t - t₀) • sys.A) *ᵥ x₀ +
        ∫ τ in t₀..t, exp ((t - τ) • sys.A) *ᵥ (sys.B *ᵥ u τ)) I := by
  convert sys.toLTV.isTrajectoryOn_forcedResponse hI (locallyIntegrableOn_const _)
    ((sys.toLTV.B 0).locallyIntegrableOn_comp hu) ht₀ x₀ using 1
  exact funext fun t => (forcedResponse_toLTV sys u t₀ x₀ t).symm

end ContinuousLTI

end LinearSystems
