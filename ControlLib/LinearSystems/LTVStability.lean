/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LTIStability
public import ControlLib.LinearSystems.Stability.Continuous.DifferentialLyapunovEquation
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Architect
import ControlLib.MatrixAlgebra.BlockForms

/-!
# Stability of linear time-varying systems

Chapter 11 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: stability,
uniform stability, asymptotic, uniform asymptotic and (uniform) exponential stability of
`ẋ = A(t)x` with `A` piecewise continuous on `[0, ∞)`, and their state-transition-matrix
characterizations; the integral criterion; time-varying quadratic Lyapunov functions, the converse
Lyapunov theorem and robustness to perturbations; periodic systems and the monodromy matrix;
discrete-time LTV systems.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib's own LTV stability
results (`LinearSystems/Stability/Continuous/LyapunovLTV.lean`,
`DifferentialLyapunovEquation.lean`) assume `A` continuous on all of `ℝ` and state the Lyapunov
equation as an equality; George's need only piecewise continuity on `[0, ∞)` and a Lyapunov
inequality, so his are ported. Solutions are George's classical solutions `IsLTVSolutionOn` and
his state transition matrix `stateTransitionMatrix` (chapter 8). See the book-port technical-debt
    notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Integrals.lean` -/

section S1

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous real function of a piecewise
continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_comp {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  (hf.comp hg).intervalIntegrable (by rw [uIcc_of_le hab])

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous `ℝ^k`-valued function of a
piecewise continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_vec {E : Type*} [TopologicalSpace E] {k : ℕ}
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → Fin k → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  have h := fun i => hf.intervalIntegrable_comp hab ((continuous_apply i).comp hg)
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

end S1

/-! ## From `Stability/LTV.lean` -/

section S8

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The origin of `ẋ = A(t)x` is stable (in the sense of Lyapunov): for every `t₀ ≥ 0` and every
`ε > 0` there is `δ > 0` such that every solution `x` on `[t₀, ∞)` (`IsLTVSolutionOn`) with
`‖x(t₀)‖₂ ≤ δ` has `‖x(t)‖₂ ≤ ε` for all `t ≥ t₀`. "Unstable" is `¬ IsLyapunovStableLTV A`. There is
no existence clause: under piecewise continuity of `A` every initial state has exactly one
solution, `Φ(t, t₀)x₀`. ControlLib's analogue is `ContinuousSystem.Stable` for a `ContinuousLTV`,
which needs `A` continuous on `ℝ` and uses Carathéodory trajectories.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.1. -/
@[blueprint "def:isLyapunovStableLTV"
  (title := "Stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{stable} (in the sense of Lyapunov) if for every $t_0 \ge 0$ and
    every $\varepsilon > 0$ there is $\delta = \delta(\varepsilon, t_0) > 0$ such that every
    solution $x$ of $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t_0)\rVert_2 \le \delta \implies \lVert x(t)\rVert_2 \le \varepsilon
    \quad\text{for all } t \ge t_0 ,
    \]
    where $\lVert v\rVert_2 = (v^{\mathsf T}v)^{1/2}$. ControlLib's
    \cref{def:continuousSystem-stable}, applied to linear time-varying systems, requires $A$
    continuous on $\mathbb{R}$ and uses Carath\'eodory trajectories.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.1.
  -/)]
def IsLyapunovStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → lpNorm ℝ 2 (x t₀) ≤ δ →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤ ε

/-- The origin of `ẋ = A(t)x` is uniformly stable: for every `ε > 0` there is `δ > 0`, the same
for every `t₀ ≥ 0`, such that every solution `x` on `[t₀, ∞)` with `‖x(t₀)‖₂ ≤ δ` has
`‖x(t)‖₂ ≤ ε` for all `t ≥ t₀`. ControlLib's analogue is `ContinuousSystem.UniformlyStable` for a
`ContinuousLTV`, which needs `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.1. -/
@[blueprint "def:isUniformlyStableLTV"
  (title := "Uniform stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{uniformly stable} if for every $\varepsilon > 0$ there is
    $\delta = \delta(\varepsilon) > 0$ such that for every $t_0 \ge 0$, every solution $x$ of
    $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t_0)\rVert_2 \le \delta \implies \lVert x(t)\rVert_2 \le \varepsilon
    \quad\text{for all } t \ge t_0 .
    \]
    That is, $\delta$ in \cref{def:isLyapunovStableLTV} can be chosen independently of $t_0$.
    ControlLib's \cref{def:continuousSystem-uniformlyStable}, applied to linear time-varying
    systems, requires $A$ continuous on $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.1.
  -/)]
def IsUniformlyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → lpNorm ℝ 2 (x t₀) ≤ δ →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤ ε

/-- The origin of `ẋ = A(t)x` is asymptotically stable: it is stable (`IsLyapunovStableLTV`) and,
for every `t₀ ≥ 0`, every solution on `[t₀, ∞)` has `‖x(t)‖₂ → 0` as `t → ∞` (global: a linear
system has no smaller region of attraction). ControlLib's analogue is
`ContinuousSystem.GloballyAsymptoticallyStable` for a `ContinuousLTV`, which needs `A` continuous
on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.2. -/
@[blueprint "def:isAsymptoticallyStableLTV"
  (title := "Asymptotic stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{asymptotically stable} if it is stable
    (\cref{def:isLyapunovStableLTV}) and, for every $t_0 \ge 0$, every solution $x$ of
    $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lim_{t\to\infty} \lVert x(t)\rVert_2 = 0 .
    \]
    ControlLib's \cref{def:continuousSystem-globallyAsymptoticallyStable}, applied to linear
    time-varying systems, requires $A$ continuous on $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.2.
  -/)]
def IsAsymptoticallyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLyapunovStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
    IsLTVSolutionOn (Set.Ici t₀) A x → Tendsto (fun t => lpNorm ℝ 2 (x t)) atTop (𝓝 0)

/-- The origin of `ẋ = A(t)x` is uniformly asymptotically stable: it is uniformly stable
(`IsUniformlyStableLTV`) and there is `δ₀ > 0` such that for every `ε > 0` there is `T ≥ 0`,
independent of `t₀`, with `‖x(t₀)‖₂ ≤ δ₀ → ‖x(t)‖₂ ≤ ε` for all `t ≥ t₀ + T`, for every `t₀ ≥ 0`
and every solution `x` on `[t₀, ∞)`. ControlLib's analogue is
`ContinuousSystem.UniformlyAsymptoticallyStable` for a `ContinuousLTV`, which needs `A`
continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.2. -/
@[blueprint "def:isUniformlyAsymptoticallyStableLTV"
  (title := "Uniform asymptotic stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{uniformly asymptotically stable} if it is uniformly stable
    (\cref{def:isUniformlyStableLTV}) and there is $\delta_0 > 0$ such that for every
    $\varepsilon > 0$ there is $T = T(\varepsilon) \ge 0$, independent of $t_0$, such that for
    every $t_0 \ge 0$, every solution $x$ of $\dot x = A(t)x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t_0)\rVert_2 \le \delta_0 \implies \lVert x(t)\rVert_2 \le \varepsilon
    \quad\text{for all } t \ge t_0 + T .
    \]
    ControlLib's \cref{def:continuousSystem-uniformlyAsymptoticallyStable}, applied to linear
    time-varying systems, requires $A$ continuous on $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.2.
  -/)]
def IsUniformlyAsymptoticallyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUniformlyStableLTV A ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      lpNorm ℝ 2 (x t₀) ≤ δ₀ → ∀ t, t₀ + T ≤ t → lpNorm ℝ 2 (x t) ≤ ε

/-- The origin of `ẋ = A(t)x` is uniformly exponentially stable: there are `M ≥ 1` and `μ > 0`
such that every solution `x` on `[t₀, ∞)`, `t₀ ≥ 0`, satisfies
`‖x(t)‖₂ ≤ Me^{-μ(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀`. The transition-matrix form
`‖Φ(t, t₀)‖₂ ≤
    Me^{-μ(t - t₀)}` is `isUniformlyExponentiallyStableLTV_iff_opNorm_two_stateTransitionMatrix_le`.
ControlLib's analogue is `ContinuousSystem.GloballyExponentiallyStable` for a `ContinuousLTV`,
which needs `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.3. -/
@[blueprint "def:isUniformlyExponentiallyStableLTV"
  (title := "Uniform exponential stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{uniformly exponentially stable} if there are constants $M \ge 1$
    and $\mu > 0$ such that for every $t_0 \ge 0$, every solution $x$ of $\dot x = A(t)x$ on
    $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le Me^{-\mu(t - t_0)}\lVert x(t_0)\rVert_2
    \qquad\text{for all } t \ge t_0 .
    \]
    ControlLib's \cref{def:continuousSystem-globallyExponentiallyStable}, applied to linear
    time-varying systems, requires $A$ continuous on $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.3.
  -/)]
def IsUniformlyExponentiallyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
    IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
      lpNorm ℝ 2 (x t) ≤ M * Real.exp (-μ * (t - t₀)) * lpNorm ℝ 2 (x t₀)

/-- The origin of `ẋ = A(t)x` is exponentially stable: for every `t₀ ≥ 0` there are `M(t₀)` and
`μ(t₀) > 0` such that every solution `x` on `[t₀, ∞)` satisfies
`‖x(t)‖₂ ≤ M e^{-μ(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀`. As in the book, `M(t₀) ≥ 1` is not
required. ControlLib's exponential stability notions are all uniform in `t₀`; this one has no
ControlLib counterpart.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.3. -/
@[blueprint "def:isExponentiallyStableLTV"
  (title := "Exponential stability of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The origin of
    $\dot x = A(t)x$ is \emph{exponentially stable} if for every $t_0 \ge 0$ there are
    $M = M(t_0)$ and $\mu = \mu(t_0) > 0$ such that every solution $x$ of $\dot x = A(t)x$ on
    $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le Me^{-\mu(t - t_0)}\lVert x(t_0)\rVert_2
    \qquad\text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.3.
  -/)]
def IsExponentiallyStableLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ M μ : ℝ, 0 < μ ∧ ∀ x : ℝ → Fin n → ℝ,
    IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
      lpNorm ℝ 2 (x t) ≤ M * Real.exp (-μ * (t - t₀)) * lpNorm ℝ 2 (x t₀)

/-- The matrix function `P(t)`, `t ≥ 0`, is uniformly bounded and positive definite: `P(t)` is
symmetric for every `t ≥ 0`, and there are `η, ρ > 0` with `η‖x‖₂² ≤ xᵀP(t)x ≤ ρ‖x‖₂²` for all
`x` and all `t ≥ 0`, that is, `ηI ≤ P(t) ≤ ρI`. The Loewner-order reading (`P(t) - ηI` and
`ρI - P(t)` positive semidefinite) is `isUniformlyBoundedPosDef_iff_posSemidef`. The time set `𝕋`
is any type with `0` and `≤`, so one notion serves continuous time (`ℝ`) and discrete time (`ℤ`).
ControlLib has no such notion; its Lyapunov results write the bounds inline (`IsSelfAdjoint`,
`‖P t‖ ≤ p`, `c₁‖x‖² ≤ ⟪x, P t x⟫`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.4. -/
@[blueprint "def:isUniformlyBoundedPosDef"
  (title := "Uniformly bounded and positive definite")
  (statement := /-- Let $\mathbb{T}$ be the time set ($\mathbb{R}$ or $\mathbb{Z}$; any set with
    $0$ and $\le$). A matrix function $P : \mathbb{T} \to \mathbb{R}^{n\times n}$ is
    \emph{uniformly bounded and positive definite} if $P(t)^{\mathsf{T}} = P(t)$ for every
    $t \ge 0$ and there are constants $\eta, \rho > 0$ with
    \[
    \eta\lVert x\rVert_2^2 \le x^{\mathsf{T}} P(t)x \le \rho\lVert x\rVert_2^2
    \qquad \text{for all } t \ge 0 \text{ and } x \in \mathbb{R}^n ,
    \]
    that is, $\eta I \le P(t) \le \rho I$ for all $t \ge 0$. In the Loewner order this says that
    $P(t) - \eta I$ and $\rho I - P(t)$ are positive semidefinite
    (\cref{thm:isUniformlyBoundedPosDef-iff-posSemidef}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.4.
  -/)]
def IsUniformlyBoundedPosDef {𝕋 : Type*} [LE 𝕋] [Zero 𝕋] (P : 𝕋 → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  (∀ t, 0 ≤ t → (P t)ᵀ = P t) ∧ ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
    η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2

/-- The origin of the discrete-time system `x(t + 1) = A(t)x(t)` is uniformly stable: there is
`γ` with `‖Φ(t, t₀)‖₂ ≤ γ` for all integers `t ≥ t₀ ≥ 0`, where `Φ` is the discrete-time state
transition matrix `dtSTM` and `‖·‖₂` is the induced 2-norm. ControlLib's analogue is
`DiscreteSystem.UniformlyStable` (an `ε`-`δ` definition over `ℕ`), which
`DiscreteLTV.uniformlyStable_iff_uniformlyBoundedStateTransition` turns into the same kind of
bound on the transition matrix, in the sup norm.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.5. -/
@[blueprint "def:isUniformlyStableDTLTV"
  (title := "Discrete-time uniform stability")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let $\Phi$
    be the state transition matrix of $x(t + 1) = A(t)x(t)$ (\cref{def:dtSTM}). The origin of
    $x(t + 1) = A(t)x(t)$ is \emph{uniformly stable} if there is $\gamma \in \mathbb{R}$ with
    (\cref{def:vectorNorm-opNorm})
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \gamma \qquad \text{for all integers } t \ge t_0 \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.5.
  -/)]
def IsUniformlyStableDTLTV (A : ℤ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ γ : ℝ, ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (dtSTM A t t₀) ≤ γ

/-- The origin of the discrete-time system `x(t + 1) = A(t)x(t)` is uniformly exponentially
stable: there are `M ≥ 1` and `θ ∈ (0, 1)` with `‖Φ(t, t₀)‖₂ ≤ Mθ^{t - t₀}` for all integers
`t ≥ t₀ ≥ 0` (an integer power), where `Φ` is the discrete-time state transition matrix `dtSTM`
and `‖·‖₂` is the induced 2-norm. ControlLib's analogue is
`DiscreteSystem.GloballyExponentiallyStable`
(over `ℕ`, already uniform in the initial time), which
`DiscreteLTV.globallyExponentiallyStable_iff_decayingStateTransition` turns into the same kind of
bound on the transition matrix, in the sup norm.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.5. -/
@[blueprint "def:isUniformlyExponentiallyStableDTLTV"
  (title := "Discrete-time uniform exponential stability")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let $\Phi$
    be the state transition matrix of $x(t + 1) = A(t)x(t)$ (\cref{def:dtSTM}). The origin of
    $x(t + 1) = A(t)x(t)$ is \emph{uniformly exponentially stable} if there are $M \ge 1$ and
    $\theta \in (0, 1)$ with (\cref{def:vectorNorm-opNorm})
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le M\theta^{t - t_0} \qquad
    \text{for all integers } t \ge t_0 \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.5.
  -/)]
def IsUniformlyExponentiallyStableDTLTV (A : ℤ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ M θ : ℝ, 1 ≤ M ∧ 0 < θ ∧ θ < 1 ∧
    ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (dtSTM A t t₀) ≤ M * θ ^ (t - t₀)

/-- Helper (l11:thm:uniform): `t ↦ Φ(t, t₀)v` solves `ẋ = A(t)x` on `[t₀, ∞)`. -/
theorem isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (v : Fin n → ℝ) :
    IsLTVSolutionOn (Set.Ici t₀) A (fun t => stateTransitionMatrix A t t₀ *ᵥ v) :=
  (stateTransitionMatrix_isLTVMatSolutionOn Set.ordConnected_Ici
      (hA.mono (Set.Ici_subset_Ici.2 ht₀))
    Set.self_mem_Ici).mulVec v

/-- Helper (l11:thm:uniform): every solution on `[t₀, ∞)` is `x(t) = Φ(t, t₀)x(t₀)`. -/
theorem ltvSolution_eq_stateTransitionMatrix_mulVec_Ici {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → Fin n → ℝ}
    (hx : IsLTVSolutionOn (Set.Ici t₀) A x) {t : ℝ} (ht : t₀ ≤ t) :
    x t = stateTransitionMatrix A t t₀ *ᵥ x t₀ :=
  ltvSolution_eq_stateTransitionMatrix_mulVec Set.ordConnected_Ici
      (hA.mono (Set.Ici_subset_Ici.2 ht₀))
    Set.self_mem_Ici hx ht

/-- Helper (l11:thm:uniform): `‖x(t)‖₂ ≤ ‖Φ(t, t₀)‖₂‖x(t₀)‖₂` for every solution on `[t₀, ∞)`. -/
theorem lpNorm_two_ltvSolution_le {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x : ℝ → Fin n → ℝ}
    (hx : IsLTVSolutionOn (Set.Ici t₀) A x) {t : ℝ} (ht : t₀ ≤ t) :
    lpNorm ℝ 2 (x t) ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) * lpNorm ℝ 2 (x t₀) := by
  rw [ltvSolution_eq_stateTransitionMatrix_mulVec_Ici hA ht₀ hx ht]
  exact le_opNorm _ _ _

/-- Helper (l11:thm:uniform): if `‖v‖₂ ≤ δ` implies `‖Mv‖₂ ≤ ε`, then `‖M‖₂ ≤ ε/δ`. -/
theorem opNorm_two_le_of_ball {M : Matrix (Fin n) (Fin n) ℝ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε)
    (h : ∀ v : Fin n → ℝ, lpNorm ℝ 2 v ≤ δ → lpNorm ℝ 2 (M *ᵥ v) ≤ ε) :
    (lpNorm ℝ 2).opNorm M ≤ ε / δ := by
  refine opNorm_le_bound _ M (div_nonneg hε hδ.le) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hs : 0 < lpNorm ℝ 2 v := map_pos_of_ne_zero _ hv
  have hc : 0 < δ / lpNorm ℝ 2 v := div_pos hδ hs
  have h1 := h ((δ / lpNorm ℝ 2 v) • v) (by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ hs.ne'])
  rw [Matrix.mulVec_smul, map_smul_eq_mul, Real.norm_of_nonneg hc.le] at h1
  calc lpNorm ℝ 2 (M *ᵥ v)
        = (δ / lpNorm ℝ 2 v * lpNorm ℝ 2 (M *ᵥ v)) *
          (lpNorm ℝ 2 v / δ) := by field_simp
    _ ≤ ε * (lpNorm ℝ 2 v / δ) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ε / δ * lpNorm ℝ 2 v := by ring

/-- Helper (l11:thm:ues): `‖M‖₂ ≤ √n ‖M‖∞` (the local `linftyOp` norm). -/
theorem opNorm_two_le_sqrt_card_mul_norm (M : Matrix (Fin n) (Fin n) ℝ) :
    (lpNorm ℝ 2).opNorm M ≤ Real.sqrt n * ‖M‖ :=
  opNorm_le_bound _ M (by positivity) fun v =>
    calc _ ≤ Real.sqrt n * ‖M *ᵥ v‖ := by
          simpa only [Fintype.card_fin] using lpNorm_two_le_sqrt_card_mul_norm (M *ᵥ v)
      _ ≤ Real.sqrt n * (‖M‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec M v) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt n * (‖M‖ * lpNorm ℝ 2 v) := by
          gcongr; exact norm_le_lpNorm 2 v
      _ = _ := by ring

/-- Helper (l11:thm:ues): `‖M‖∞ ≤ n ‖M‖₂` (the local `linftyOp` norm). -/
theorem norm_le_card_mul_opNorm_two (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖M‖ ≤ n * (lpNorm ℝ 2).opNorm M :=
  norm_le_of_abs_entry_le M (opNorm_nonneg _ M) (norm_apply_le_opNormFromTo_lpNorm 2 2 M)

/-- Helper (l11:thm:robustltv): `‖∫_a^b g‖₂ ≤ ∫_a^b h` when `‖g(τ)‖₂ ≤ h(τ)` on `[a, b]`. -/
theorem lpNorm_two_intervalIntegral_le {g : ℝ → Fin n → ℝ} {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hgh : ∀ τ ∈ Set.Icc a b, lpNorm ℝ 2 (g τ) ≤ h τ)
    (hh : IntervalIntegrable h volume a b) :
    lpNorm ℝ 2 (∫ τ in a..b, g τ) ≤ ∫ τ in a..b, h τ := by
  have hn : ∀ w : Fin n → ℝ, ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ = lpNorm ℝ 2 w :=
    fun _ => rfl
  by_cases hg : IntervalIntegrable g volume a b
  · rw [← hn, ← ContinuousLinearEquiv.coe_coe,
      ← ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).intervalIntegral_comp_comm hg]
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun τ hτ => ?_) hh
    exact (hn (g τ)).le.trans (hgh τ ⟨hτ.1.le, hτ.2⟩)
  · rw [intervalIntegral.integral_undef hg]
    rw [map_zero]
    exact intervalIntegral.integral_nonneg hab fun u hu => (apply_nonneg _ _).trans (hgh u hu)

/-- Helper (l11:thm:uasues): a uniform bound `‖Φ(t, t₀)‖₂ ≤ γ` and a uniform time `T > 0` after
which `‖Φ(t, t₀)‖₂ ≤ 1/2` give `‖Φ(t, t₀)‖₂ ≤ 2γe^{-(log 2/T)(t - t₀)}`. -/
theorem stateTransitionMatrix_exp_bound_of_half {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) {γ T : ℝ} (hT : 0 < T)
    (hγ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ γ)
    (hh : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + T ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        1 / 2) :
    ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ 2 * γ *
          Real.exp (-(Real.log 2 / T) * (t - t₀)) := by
  have hγ0 : 0 ≤ γ := (opNorm_nonneg _ _).trans (hγ 0 0 le_rfl le_rfl)
  have hk : ∀ k : ℕ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + k * T ≤ t →
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ γ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => intro t₀ t h0 ht; simpa using hγ t₀ t h0 (by simpa using ht)
    | succ k ih =>
      intro t₀ t h0 ht
      push_cast at ht
      have hs : t₀ + T ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
      have ht' : t ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.2 (by nlinarith [hT.le, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      rw [← stateTransitionMatrix_mul
        (hA.intervalIntegrable (Set.ordConnected_Ici.uIcc_subset h0 hs))
        (hA.intervalIntegrable (Set.ordConnected_Ici.uIcc_subset hs ht'))]
      calc (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t (t₀ + T) *
          stateTransitionMatrix A (t₀ + T) t₀)
          ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t (t₀ + T)) *
              (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t₀ + T) t₀) :=
              opNorm_mul_le _ _ _
        _ ≤ (γ * (1 / 2) ^ k) * (1 / 2) :=
            mul_le_mul (ih _ _ (by linarith) (by linarith)) (hh _ _ h0 le_rfl)
              (opNorm_nonneg _ _) (by positivity)
        _ = γ * (1 / 2) ^ (k + 1) := by ring
  intro t₀ t h0 ht
  set k := ⌊(t - t₀) / T⌋₊
  have hk1 : (k : ℝ) * T ≤ t - t₀ := by
    have := Nat.floor_le (div_nonneg (sub_nonneg.2 ht) hT.le)
    rwa [le_div_iff₀ hT] at this
  have hk2 : t - t₀ < (k + 1) * T := by
    have := Nat.lt_floor_add_one ((t - t₀) / T)
    rwa [div_lt_iff₀ hT] at this
  refine (hk k t₀ t h0 (by linarith)).trans ?_
  have h2 : ((1 : ℝ) / 2) ^ (k + 1) = Real.exp (-(Real.log 2) * (k + 1)) := by
    rw [neg_mul, Real.exp_neg, mul_comm, ← Nat.cast_succ, Real.exp_nat_mul,
      Real.exp_log two_pos, one_div, inv_pow]
  have h3 : Real.exp (-(Real.log 2) * (k + 1)) ≤ Real.exp (-(Real.log 2 / T) * (t - t₀)) := by
    apply Real.exp_le_exp.2
    have hl := Real.log_pos one_lt_two
    have : Real.log 2 / T * (t - t₀) ≤ Real.log 2 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hT]; nlinarith
    linarith
  calc γ * (1 / 2) ^ k = 2 * γ * (1 / 2) ^ (k + 1) := by ring
    _ ≤ 2 * γ * Real.exp (-(Real.log 2 / T) * (t - t₀)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Helper (l11:lem:diffineq): a function continuous on `[a, b]` with nonpositive derivative at
every interior point outside a finite set satisfies `g(b) ≤ g(a)`. -/
theorem le_of_hasDerivAt_nonpos_off_finset {g g' : ℝ → ℝ} (S : Finset ℝ) :
    ∀ {a b : ℝ}, a ≤ b → ContinuousOn g (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, x ∉ S → HasDerivAt g (g' x) x ∧ g' x ≤ 0) → g b ≤ g a := by
  induction S using Finset.induction_on with
  | empty =>
    intro a b hab hc hd
    have h := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc (f := g)
      (f' := g') (fun x hx => ?_) (fun x hx => ?_)
    · exact h (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
    · rw [interior_Icc] at hx ⊢
      exact (hd x hx (Finset.notMem_empty x)).1.hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact (hd x hx (Finset.notMem_empty x)).2
  | insert s S hsS ih =>
    intro a b hab hc hd
    by_cases hs : s ∈ Set.Ioo a b
    · have h1 := ih hs.1.le (hc.mono (Set.Icc_subset_Icc le_rfl hs.2.le)) fun x hx hxS =>
        hd x ⟨hx.1, hx.2.trans hs.2⟩ (by simp [hxS, hx.2.ne])
      have h2 := ih hs.2.le (hc.mono (Set.Icc_subset_Icc hs.1.le le_rfl)) fun x hx hxS =>
        hd x ⟨hs.1.trans hx.1, hx.2⟩ (by simp [hxS, hx.1.ne'])
      linarith
    · exact ih hab hc fun x hx hxS => hd x hx (by
        simp only [Finset.mem_insert, not_or]; exact ⟨fun h => hs (h ▸ hx), hxS⟩)

/-- Helper (l11:thm:lyapunov): if `ẇ ≤ -kw` on `[t₀, ∞)` off a locally finite set (`w`
continuous), then `w(t) ≤ e^{-k(t - t₀)}w(t₀)`. -/
theorem le_exp_mul_of_deriv_le_off {w w' : ℝ → ℝ} {t₀ k : ℝ} {S : Set ℝ}
    (hS : ∀ a b, (S ∩ Set.Icc a b).Finite) (hc : ContinuousOn w (Set.Ici t₀))
    (hd : ∀ t, t₀ ≤ t → t ∉ S → HasDerivWithinAt w (w' t) (Set.Ici t₀) t)
    (hk : ∀ t, t₀ ≤ t → t ∉ S → w' t ≤ -k * w t) :
    ∀ t, t₀ ≤ t → w t ≤ Real.exp (-k * (t - t₀)) * w t₀ := by
  intro t ht
  have hg := le_of_hasDerivAt_nonpos_off_finset (g := fun u => w u * Real.exp (k * (u - t₀)))
    (g' := fun u => w' u * Real.exp (k * (u - t₀)) + w u * (Real.exp (k * (u - t₀)) * k))
    (hS t₀ t).toFinset ht
    ((hc.mono Set.Icc_subset_Ici_self).mul (by fun_prop)) fun x hx hxS => ?_
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hg
    calc w t = w t * Real.exp (k * (t - t₀)) * Real.exp (-k * (t - t₀)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ w t₀ * Real.exp (-k * (t - t₀)) :=
          mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  · have hxS' : x ∉ S := fun h => hxS (by simp [h, hx.1.le, hx.2.le])
    have hN : Set.Ici t₀ ∈ 𝓝 x := Ici_mem_nhds hx.1
    have hw := (hd x hx.1.le hxS').hasDerivAt hN
    have he : HasDerivAt (fun u => Real.exp (k * (u - t₀))) (Real.exp (k * (x - t₀)) * k) x := by
      have := ((hasDerivAt_id x).sub_const t₀).const_mul k
      simpa using this.exp
    refine ⟨hw.mul he, ?_⟩
    have h1 := hk x hx.1.le hxS'
    have h2 := Real.exp_pos (k * (x - t₀))
    nlinarith

/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is stable iff for every
`t₀ ≥ 0` there is `γ(t₀)` with `‖Φ(t, t₀)‖₂ ≤ γ(t₀)` for all `t ≥ t₀`. ControlLib's
`stable_iff_boundedStateTransition` assumes `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.1. -/
@[blueprint "thm:isLyapunovStableLTV-iff-stateTransitionMatrix-bounded"
  (title := "Stability through the transition matrix")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x =
        A(t)x$ is stable
    (\cref{def:isLyapunovStableLTV}) if and only if for every $t_0 \ge 0$ there is a constant
    $\gamma(t_0)$ with
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \gamma(t_0) \qquad\text{for all } t \ge t_0
    \]
    (\cref{def:vectorNorm-opNorm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.1(i).
  -/)
  (proof := /-- The argument of
      \cref{thm:isUniformlyStableLTV-iff-opNorm-two-stateTransitionMatrix-le} with
    $\gamma$ and $\delta$ allowed to depend on $t_0$.

    ($\Leftarrow$) Every solution on $[t_0, \infty)$ is $x(t) = \Phi(t, t_0)x(t_0)$, so
    $\lVert x(t)\rVert_2 \le \max(\gamma(t_0), 1)\lVert x(t_0)\rVert_2$, and
    $\delta = \varepsilon/\max(\gamma(t_0), 1)$ works.

    ($\Rightarrow$) Let $\delta$ be the number that stability attaches to $t_0$ and
    $\varepsilon = 1$. The solutions $t \mapsto \Phi(t, t_0)v$ with $\lVert v\rVert_2 \le \delta$
    stay in the closed unit ball for $t \ge t_0$, so by scaling
    $\lVert \Phi(t, t_0)\rVert_2 \le 1/\delta$ for all $t \ge t_0$. -/)]
theorem isLyapunovStableLTV_iff_stateTransitionMatrix_bounded (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsLyapunovStableLTV A ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ γ : ℝ, ∀ t, t₀ ≤ t →
          (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ γ := by
  constructor
  · intro h t₀ ht₀
    obtain ⟨δ, hδ, hx⟩ := h t₀ ht₀ 1 one_pos
    refine ⟨1 / δ, fun t ht => opNorm_two_le_of_ball hδ zero_le_one fun v hv => ?_⟩
    exact hx _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA ht₀ v)
        (by simpa [stateTransitionMatrix_self] using hv) t ht
  · intro h t₀ ht₀ ε hε
    obtain ⟨γ, hγ⟩ := h t₀ ht₀
    have hγ1 : 0 < max γ 1 := lt_max_of_lt_right one_pos
    refine ⟨ε / max γ 1, div_pos hε hγ1, fun x hx hx0 t ht => ?_⟩
    calc _ ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) * lpNorm ℝ 2 (x t₀) :=
        lpNorm_two_ltvSolution_le hA ht₀ hx ht
      _ ≤ max γ 1 * (ε / max γ 1) :=
          mul_le_mul ((hγ t ht).trans (le_max_left _ _)) hx0 (apply_nonneg _ _) hγ1.le
      _ = ε := by field_simp

/-- `l11:thm:uniform` (part: (ii)) The origin is uniformly stable iff there is one `γ` with
`‖Φ(t, t₀)‖₂ ≤ γ` for all `t ≥ t₀ ≥ 0`; in that case `‖x(t)‖₂ ≤ γ‖x(t₀)‖₂` for every solution and
every pair `t ≥ t₀ ≥ 0`.
DECISION: as part (i); "in that case" is: for every such `γ`. -/
private theorem isUniformlyStableLTV_iff_stateTransitionMatrix_bounded
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    (IsUniformlyStableLTV A ↔
      ∃ γ : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
          γ) ∧
    ∀ γ : ℝ, (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        γ) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
        ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤ γ * lpNorm ℝ 2 (x t₀) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun γ hγ t₀ ht₀ x hx t ht => ?_⟩
  · obtain ⟨δ, hδ, hx⟩ := h 1 one_pos
    refine ⟨1 / δ, fun t₀ t ht₀ ht => opNorm_two_le_of_ball hδ zero_le_one fun v hv => ?_⟩
    exact hx t₀ ht₀ _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA ht₀ v)
        (by simpa [stateTransitionMatrix_self] using hv) t ht
  · intro ε hε
    obtain ⟨γ, hγ⟩ := h
    have hγ1 : 0 < max γ 1 := lt_max_of_lt_right one_pos
    refine ⟨ε / max γ 1, div_pos hε hγ1, fun t₀ ht₀ x hx hx0 t ht => ?_⟩
    calc _ ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) * lpNorm ℝ 2 (x t₀) :=
        lpNorm_two_ltvSolution_le hA ht₀ hx ht
      _ ≤ max γ 1 * (ε / max γ 1) :=
          mul_le_mul ((hγ t₀ t ht₀ ht).trans (le_max_left _ _)) hx0 (apply_nonneg _ _) hγ1.le
      _ = ε := by field_simp
  · exact (lpNorm_two_ltvSolution_le hA ht₀ hx ht).trans
      (mul_le_mul_of_nonneg_right (hγ t₀ t ht₀ ht) (apply_nonneg _ _))

/-- `l11:thm:ues` (part: uniform exponential) The origin is uniformly exponentially stable iff
there are `M ≥ 1`, `μ > 0` with `‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` for all `t ≥ t₀ ≥ 0`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption). -/
private theorem isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
          M * Real.exp (-μ * (t - t₀)) := by
  constructor
  · rintro ⟨M, μ, hM, hμ, h⟩
    refine ⟨M, μ, hM, hμ, fun t₀ t ht₀ ht => opNorm_le_bound _ _
      (mul_nonneg (by linarith) (Real.exp_pos _).le) fun v => ?_⟩
    simpa [stateTransitionMatrix_self] using h t₀ ht₀ _
        (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA ht₀ v) t ht
  · rintro ⟨M, μ, hM, hμ, h⟩
    exact ⟨M, μ, hM, hμ, fun t₀ ht₀ x hx t ht => (lpNorm_two_ltvSolution_le hA ht₀ hx ht).trans
      (mul_le_mul_of_nonneg_right (h t₀ t ht₀ ht) (apply_nonneg _ _))⟩

/-- `l11:thm:ues` (part: general) Bridge to the form of Ch. 12 (l12:pro:uesbibo): uniform
exponential stability is equivalent to a transition-matrix bound `‖Φ(t, τ)‖ ≤ Me^{-μ(t - τ)}`,
`t ≥ τ ≥ 0`, with some `M` and `μ > 0` (no `M ≥ 1` required), in the `2`-norm and, equally, in the
induced `∞`-norm (the local `linftyOp` norm `‖·‖`, which Ch. 12 uses); the two differ by the factor
`√n` in `M` and have the same rate `μ`.
DECISION: a library-style restatement of the `Φ` half of l11:thm:ues
 so that Ch. 12 statements can cite either form. -/
private theorem isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix_bound
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ) ≤ M *
          Real.exp (-μ * (t - τ))) ∧
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖stateTransitionMatrix A t τ‖ ≤ M * Real.exp (-μ * (t - τ))) := by
  have h1 : IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ) ≤ M *
          Real.exp (-μ * (t - τ)) := by
    rw [isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA]
    constructor
    · rintro ⟨M, μ, -, hμ, h⟩
      exact ⟨M, μ, hμ, fun t τ hτ ht => h τ t hτ ht⟩
    · rintro ⟨M, μ, hμ, h⟩
      exact ⟨max M 1, μ, le_max_right _ _, hμ, fun t₀ t ht₀ ht => (h t t₀ ht₀ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  refine ⟨h1, h1.trans ⟨fun ⟨M, μ, hμ, h⟩ => ⟨n * M, μ, hμ, fun t τ hτ ht => ?_⟩,
    fun ⟨M, μ, hμ, h⟩ => ⟨Real.sqrt n * M, μ, hμ, fun t τ hτ ht => ?_⟩⟩⟩
  · refine (norm_le_card_mul_opNorm_two _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t τ hτ ht) (Nat.cast_nonneg n)
  · refine (opNorm_two_le_sqrt_card_mul_norm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t τ hτ ht) (Real.sqrt_nonneg _)

/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is asymptotically stable
iff it is stable and `Φ(t, t₀) → 0` (entrywise) as `t → ∞` for every `t₀ ≥ 0`. ControlLib's
`locallyAsymptoticallyStable_iff_decayingHomogeneousResponse` assumes `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.2. -/
@[blueprint "thm:isAsymptoticallyStableLTV-iff-stateTransitionMatrix-tendsto"
  (title := "Asymptotic stability via Φ")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x = A(t)x$ is
    asymptotically stable (\cref{def:isAsymptoticallyStableLTV}) if and only if it is stable
    (\cref{def:isLyapunovStableLTV}) and
    \[
    \lim_{t\to\infty} \Phi(t, t_0) = 0 \qquad\text{for every } t_0 \ge 0 ,
    \]
    the limit taken entrywise.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.2.
  -/)
  (proof := /-- Stability is common to both sides. Every solution on $[t_0, \infty)$ is
    $x(t) = \Phi(t, t_0)x(t_0)$, and conversely $t \mapsto \Phi(t, t_0)v$ is a solution for
    every $v$. So every solution from $t_0$ tends to $0$ if and only if $\Phi(t, t_0)v \to 0$
    for every $v$; taking $v$ the standard basis vectors, this is the same as every column, and
    hence every entry, of $\Phi(t, t_0)$ tending to $0$. -/)]
theorem isAsymptoticallyStableLTV_iff_stateTransitionMatrix_tendsto
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsAsymptoticallyStableLTV A ↔ IsLyapunovStableLTV A ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t => stateTransitionMatrix A t t₀) atTop (𝓝 0) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨hs, fun t₀ ht₀ => ?_⟩
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h := ht t₀ ht₀ _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA ht₀ (Pi.single j 1))
    refine squeeze_zero_norm (fun t => ?_) h
    have e : (stateTransitionMatrix A t t₀ *ᵥ Pi.single j 1) i =
        stateTransitionMatrix A t t₀ i j := by simp
    rw [← e]
    exact (norm_le_pi_norm _ i).trans (norm_le_lpNorm 2 _)
  · rintro ⟨hs, ht⟩
    refine ⟨hs, fun t₀ ht₀ x hx => ?_⟩
    have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
        lpNorm ℝ 2 (M *ᵥ x t₀) :=
      (lpNorm ℝ 2 (n := Fin n)).continuous.comp
        (continuous_id.matrix_mulVec continuous_const)
    have h := (hc.tendsto 0).comp (ht t₀ ht₀)
    rw [Matrix.zero_mulVec, map_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t htt
    simp only [Function.comp_apply]
    rw [ltvSolution_eq_stateTransitionMatrix_mulVec_Ici hA ht₀ hx htt]

/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly
asymptotically stable iff it is uniformly stable and `sup_{t₀ ≥ 0} ‖Φ(t₀ + s, t₀)‖₂ → 0` as
`s → ∞`. The supremum is a real `⨆`; under uniform stability the set is bounded, so it is a
genuine supremum. ControlLib has only the exponential form
`uniformlyAsymptoticallyStable_iff_decayingStateTransition`, which assumes `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.2. -/
@[blueprint "thm:isUniformlyAsymptoticallyStableLTV-iff-stateTransitionMatrix"
  (title := "Uniform asymptotic stability via Φ")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x =
        A(t)x$ is uniformly
    asymptotically stable (\cref{def:isUniformlyAsymptoticallyStableLTV}) if and only if it is
    uniformly stable (\cref{def:isUniformlyStableLTV}) and
    \[
    \lim_{s\to\infty}\ \sup_{t_0 \ge 0} \lVert \Phi(t_0 + s, t_0)\rVert_2 = 0
    \]
    (\cref{def:vectorNorm-opNorm}). Here $\sup$ is the supremum in $\mathbb{R}$, taken to be $0$
    for an
    unbounded set; under uniform stability the set is bounded
    (\cref{thm:isUniformlyStableLTV-iff-opNorm-two-stateTransitionMatrix-le}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.2.
  -/)
  (proof := /-- Uniform stability is common to both sides, and gives $\gamma$ with
    $\lVert \Phi(t, t_0)\rVert_2 \le \gamma$ for $t \ge t_0 \ge 0$
    (\cref{thm:isUniformlyStableLTV-iff-opNorm-two-stateTransitionMatrix-le}).

    ($\Rightarrow$) Given $\varepsilon > 0$, take $T$ from the definition for
    $\varepsilon\delta_0/2$. For $s \ge T$, every $t_0 \ge 0$ and every $v$ with
    $\lVert v\rVert_2 \le \delta_0$, the solution $t \mapsto \Phi(t, t_0)v$ gives
    $\lVert \Phi(t_0 + s, t_0)v\rVert_2 \le \varepsilon\delta_0/2$, so by scaling
    $\lVert \Phi(t_0 + s, t_0)\rVert_2 \le \varepsilon/2$ for all $t_0$, and the supremum is at
    most $\varepsilon/2 < \varepsilon$.

    ($\Leftarrow$) Take $\delta_0 = 1$. Given $\varepsilon > 0$, choose $T \ge 0$ with
    $\sup_{t_0}\lVert \Phi(t_0 + s, t_0)\rVert_2 \le \varepsilon$ for $s \ge T$. Every solution
    from $t_0$ is $x(t) = \Phi(t, t_0)x(t_0)$, so for $t \ge t_0 + T$ and
    $\lVert x(t_0)\rVert_2 \le 1$,
    $\lVert x(t)\rVert_2 \le \lVert \Phi(t_0 + (t - t_0), t_0)\rVert_2 \le \varepsilon$. -/)]
theorem isUniformlyAsymptoticallyStableLTV_iff_stateTransitionMatrix
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyAsymptoticallyStableLTV A ↔ IsUniformlyStableLTV A ∧
      Tendsto (fun s => ⨆ t₀ : Set.Ici (0 : ℝ),
          (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t₀.1 + s) t₀.1)) atTop
        (𝓝 0) := by
  have : Nonempty (Set.Ici (0 : ℝ)) := ⟨⟨0, Set.self_mem_Ici⟩⟩
  constructor
  · rintro ⟨hus, δ₀, hδ₀, h⟩
    refine ⟨hus, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT, hT'⟩ := h (ε * δ₀ / 2) (by positivity)
    refine ⟨T, fun s hs => ?_⟩
    have hb : ∀ t₀ : Set.Ici (0 : ℝ),
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t₀.1 + s) t₀.1) ≤ ε / 2 :=
        fun t₀ => by
      have := opNorm_two_le_of_ball hδ₀ (by positivity) fun v hv =>
        hT' t₀.1 t₀.2 _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA t₀.2 v)
          (by rw [stateTransitionMatrix_self, Matrix.one_mulVec]; exact hv) (t₀.1 + s) (by linarith)
      calc _ ≤ ε * δ₀ / 2 / δ₀ := this
        _ = ε / 2 := by field_simp
    have h0 : 0 ≤ ⨆ t₀ : Set.Ici (0 : ℝ),
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t₀.1 + s) t₀.1) :=
      Real.iSup_nonneg fun _ => opNorm_nonneg _ _
    have h1 : (⨆ t₀ : Set.Ici (0 : ℝ),
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t₀.1 + s) t₀.1)) ≤ ε / 2 :=
        ciSup_le hb
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    linarith
  · rintro ⟨hus, ht⟩
    obtain ⟨γ, hγ⟩ := (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA).1.1 hus
    refine ⟨hus, 1, one_pos, fun ε hε => ?_⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨max T 0, le_max_right _ _, fun t₀ ht₀ x hx hx0 t ht => ?_⟩
    have hts : 0 ≤ t - t₀ := by linarith [le_max_right T 0]
    have hbdd : BddAbove (Set.range fun u : Set.Ici (0 : ℝ) =>
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (u.1 + (t - t₀)) u.1)) := by
      refine ⟨γ, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact hγ u.1 _ u.2 (by linarith)
    have hle := le_ciSup hbdd ⟨t₀, ht₀⟩
    rw [show t₀ + (t - t₀) = t by ring] at hle
    have hlt := hT (t - t₀) (by linarith [le_max_left T 0])
    calc _ ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) * lpNorm ℝ 2 (x t₀) :=
          lpNorm_two_ltvSolution_le hA ht₀ hx (by linarith)
      _ ≤ ε * 1 := mul_le_mul (hle.trans hlt.le) hx0 (apply_nonneg _ _) hε.le
      _ = ε := mul_one _

/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly
asymptotically stable iff it is uniformly exponentially stable. ControlLib proves the same
equivalence only through `uniformlyAsymptoticallyStable_iff_decayingStateTransition` and
`globallyExponentiallyStable_iff_decayingStateTransition`, which assume `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.3. -/
@[blueprint "thm:isUniformlyAsymptoticallyStableLTV-iff-exponential"
  (title := "Uniform asymptotic is exponential")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}). The origin of $\dot x = A(t)x$ is
    uniformly asymptotically stable (\cref{def:isUniformlyAsymptoticallyStableLTV}) if and only
    if it is uniformly exponentially stable (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.3.
  -/)
  (proof := /-- ($\Leftarrow$) Exponential stability with $M \ge 1$ gives uniform stability
    with $\delta = \varepsilon/M$, and, with $\delta_0 = 1$, the bound
    $\lVert x(t)\rVert_2 \le \varepsilon$ for $t \ge t_0 + T$ once $Me^{-\mu T} \le \varepsilon$.

    ($\Rightarrow$) By \cref{thm:isUniformlyStableLTV-iff-opNorm-two-stateTransitionMatrix-le}
        there is $\gamma$ with
    $\lVert \Phi(t, t_0)\rVert_2 \le \gamma$ for all $t \ge t_0 \ge 0$, and uniform asymptotic
    stability gives $T > 0$ with $\lVert \Phi(t_0 + s, t_0)\rVert_2 \le \tfrac12$ for all
    $s \ge T$ and all $t_0 \ge 0$. Fix $t \ge t_0$ and let $k \ge 0$ be the integer with
    $kT \le t - t_0 < (k + 1)T$. By the composition rule,
    \[
    \Phi(t, t_0) = \Phi(t, t_0 + kT)\,\Phi(t_0 + kT, t_0 + (k-1)T)\cdots\Phi(t_0 + T, t_0) ,
    \]
    one factor of norm at most $\gamma$ and $k$ factors of norm at most $\tfrac12$. Hence
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \gamma\,2^{-k} \le 2\gamma\,e^{-\frac{\ln 2}{T}(t - t_0)} ,
    \]
    and \cref{thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le}
        applies with
    $M = \max(2\gamma, 1)$ and $\mu = (\ln 2)/T$. -/)]
theorem isUniformlyAsymptoticallyStableLTV_iff_exponential (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyAsymptoticallyStableLTV A ↔ IsUniformlyExponentiallyStableLTV A := by
  constructor
  · rintro ⟨hus, δ₀, hδ₀, h⟩
    obtain ⟨γ, hγ⟩ := (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA).1.1 hus
    obtain ⟨T, hT, hT'⟩ := h (δ₀ / 2) (by positivity)
    have hh : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + (T + 1) ≤ t →
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ 1 / 2 := by
      intro t₀ t ht₀ ht
      have := opNorm_two_le_of_ball hδ₀ (by positivity) fun v hv =>
        hT' t₀ ht₀ _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA ht₀ v)
          (by rw [stateTransitionMatrix_self, Matrix.one_mulVec]; exact hv) t (by linarith)
      calc _ ≤ δ₀ / 2 / δ₀ := this
        _ = 1 / 2 := by field_simp
    have hb := stateTransitionMatrix_exp_bound_of_half hA (by linarith) hγ hh
    rw [isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA]
    refine ⟨max (2 * γ) 1, Real.log 2 / (T + 1), le_max_right _ _,
      div_pos (Real.log_pos one_lt_two) (by linarith), fun t₀ t ht₀ ht => (hb t₀ t ht₀ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  · rintro ⟨M, μ, hM, hμ, h⟩
    have hM0 : 0 < M := by linarith
    have hexp : ∀ t₀ t : ℝ, t₀ ≤ t → Real.exp (-μ * (t - t₀)) ≤ 1 := fun t₀ t ht =>
      Real.exp_le_one_iff.2 (by nlinarith)
    refine ⟨fun ε hε => ⟨ε / M, div_pos hε hM0, fun t₀ ht₀ x hx hx0 t ht => ?_⟩,
      1, one_pos, fun ε hε => ⟨max 0 (Real.log (M / ε) / μ), le_max_left _ _,
        fun t₀ ht₀ x hx hx0 t ht => ?_⟩⟩
    · calc _ ≤ M * Real.exp (-μ * (t - t₀)) * lpNorm ℝ 2 (x t₀) := h t₀ ht₀ x hx t ht
        _ ≤ M * 1 * (ε / M) := by gcongr; exact hexp t₀ t ht
        _ = ε := by field_simp
    · have hT := le_max_right 0 (Real.log (M / ε) / μ)
      have hle : Real.log (M / ε) ≤ μ * (t - t₀) := by
        rw [div_le_iff₀ hμ] at hT; nlinarith
      have he : M * Real.exp (-μ * (t - t₀)) ≤ ε := by
        calc M * Real.exp (-μ * (t - t₀)) ≤ M * Real.exp (-Real.log (M / ε)) := by
              gcongr; linarith
          _ = ε := by
              rw [Real.exp_neg, Real.exp_log (div_pos hM0 hε)]; field_simp
      calc _ ≤ M * Real.exp (-μ * (t - t₀)) * lpNorm ℝ 2 (x t₀) :=
            h t₀ ht₀ x hx t (by linarith [le_max_left 0 (Real.log (M / ε) / μ)])
        _ ≤ ε * 1 := mul_le_mul he hx0 (apply_nonneg _ _) hε.le
        _ = ε := mul_one _

/-- `l11:thm:integral` Suppose `‖A(t)‖₂ ≤ α` for all `t ≥ 0`. The origin is uniformly
exponentially stable iff there is `β` with `∫_{t₀}^t ‖Φ(t, τ)‖₂ dτ ≤ β` for all `t ≥ t₀ ≥ 0`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption); the integrand is
continuous in `τ`, and its interval integrability is stated as a claim (junk-value guard). -/
private theorem isUniformlyExponentiallyStableLTV_iff_integral_bound (A : ℝ → Matrix (Fin n) (Fin
    n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (α : ℝ)
    (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) :
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IntervalIntegrable (fun τ => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) volume t₀ t) ∧
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ β : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) ≤ β) := by
  have hcont : ∀ t, 0 ≤ t →
      ContinuousOn (fun τ => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) (Set.Ici 0) :=
    fun t ht => (lpNorm ℝ 2).continuous_opNorm.comp_continuousOn
        (continuousOn_stateTransitionMatrix_snd Set.ordConnected_Ici
            (hA.locallyIntegrableOn Set.ordConnected_Ici) ht)
  have hII : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IntervalIntegrable (fun τ => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) volume t₀ t :=
          fun t₀ t ht₀ ht =>
    ((hcont t (ht₀.trans ht)).mono (by
      rw [Set.uIcc_of_le ht]; exact fun s hs => ht₀.trans hs.1)).intervalIntegrable
  refine ⟨hII, ⟨fun h => ?_, fun ⟨β, hβ⟩ => ?_⟩⟩
  · obtain ⟨M, μ, hM, hμ, hΦ⟩ :=
      (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA).1 h
    refine ⟨M / μ, fun t₀ t ht₀ ht => ?_⟩
    have hd : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt (fun s => M / μ * Real.exp (-μ * (t - s)))
        (M * Real.exp (-μ * (t - τ))) τ := fun τ _ => by
      have h1 := (((hasDerivAt_id τ).const_sub t).const_mul (-μ)).exp.const_mul (M / μ)
      refine h1.congr_deriv ?_
      simp only [id]
      field_simp
    have hcI : IntervalIntegrable (fun τ => M * Real.exp (-μ * (t - τ))) volume t₀ t :=
      (by fun_prop : Continuous fun τ => M * Real.exp (-μ * (t - τ))).intervalIntegrable _ _
    have hle := intervalIntegral.integral_mono_on ht (hII t₀ t ht₀ ht) hcI
      fun τ hτ => hΦ τ t (ht₀.trans hτ.1) hτ.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcI] at hle
    refine hle.trans ?_
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have : 0 ≤ M / μ * Real.exp (-μ * (t - t₀)) :=
      mul_nonneg (div_nonneg (by linarith) hμ.le) (Real.exp_pos _).le
    linarith
  · -- `‖A‖₂ ≤ α'` and `∫ ≤ β'` with nonnegative constants
    set α' := max α 0
    set β' := max β 0
    have hα' : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α' :=
        fun t ht => (hα t ht).trans (le_max_left _ _)
    have hβ' : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) ≤ β' :=
      fun t₀ t ht₀ ht => (hβ t₀ t ht₀ ht).trans (le_max_left _ _)
    have hα0 : 0 ≤ α' := le_max_right _ _
    have hβ0 : 0 ≤ β' := le_max_right _ _
    set γ := 1 + α' * β'
    have hγ0 : 0 ≤ γ := by positivity
    -- (a) `‖Φ(t, t₀)‖₂ ≤ 1 + αβ`
    have hS := countable_of_locallyFinite
      (IsPiecewiseContinuousOn.discont_finite (I := Set.Ici (0 : ℝ)) hA)
    have ha : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        γ := by
      intro t₀ t ht₀ ht
      refine opNorm_le_bound _ _ hγ0 fun v => ?_
      have hsub : Set.Icc t₀ t ⊆ Set.Ici 0 := fun s hs => ht₀.trans hs.1
      have hA' := hA.locallyIntegrableOn Set.ordConnected_Ici
      have hsnd := continuousOn_stateTransitionMatrix_snd Set.ordConnected_Ici hA' (ht₀.trans ht)
      have hfc : ContinuousOn (fun s => stateTransitionMatrix A t s *ᵥ v) (Set.Icc t₀ t) := by
        have := (hsnd.mono hsub)
        exact continuousOn_pi.2 fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuousOn_finsetSum _ fun k _ =>
            ((continuous_apply k).comp_continuousOn ((continuous_apply i).comp_continuousOn
              this)).mul continuousOn_const
      have hpi : IsPiecewiseContinuousOn (Set.Icc t₀ t)
          (fun s => -(stateTransitionMatrix A t s *ᵥ (A s *ᵥ v))) :=
        pwc_comp_triple (hsnd.mono hsub) (hA.mono hsub)
          (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
          (φ := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
            -(p.1 *ᵥ (p.2.1 *ᵥ p.2.2))) (by fun_prop)
      have hfi : IntervalIntegrable (fun s => -(stateTransitionMatrix A t s *ᵥ (A s *ᵥ v))) volume
          t₀ t :=
        hpi.intervalIntegrable_vec ht (g := id) continuous_id
      have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
          (fun s => stateTransitionMatrix A t s *ᵥ v)
        (fun s => -(stateTransitionMatrix A t s *ᵥ (A s *ᵥ v))) ht hS hfc (fun s hs => ?_) hfi
      · rw [stateTransitionMatrix_self, Matrix.one_mulVec, intervalIntegral.integral_neg] at hftc
        have e : stateTransitionMatrix A t t₀ *ᵥ v = v + ∫ s in t₀..t,
            stateTransitionMatrix A t s *ᵥ (A s *ᵥ v) := by
          have h2 := congrArg Neg.neg hftc
          rw [neg_neg, neg_sub] at h2
          rw [h2]; abel
        have hI := lpNorm_two_intervalIntegral_le ht (g := fun s => stateTransitionMatrix A t s *ᵥ
            (A s *ᵥ v))
          (h := fun s => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t s) * (α' * lpNorm ℝ 2 v))
          (fun s hs => (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_left
            ((le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_right
              (hα' s (ht₀.trans hs.1)) (apply_nonneg _ _))) (opNorm_nonneg _ _)))
          ((hII t₀ t ht₀ ht).mul_const _)
        rw [intervalIntegral.integral_mul_const] at hI
        rw [e]
        refine (map_add_le_add _ _ _).trans ?_
        have := mul_le_mul_of_nonneg_right (hβ' t₀ t ht₀ ht)
          (mul_nonneg hα0 (apply_nonneg (lpNorm ℝ 2 (n := Fin n)) v))
        nlinarith
      · have hs' : s ∈ Set.Ioo t₀ t := hs.1
        have hAc : ContinuousWithinAt A (Set.Ici 0) s := by
          by_contra hc; exact hs.2 ⟨ht₀.trans hs'.1.le, hc⟩
        have hN : Set.Ici (0 : ℝ) ∈ 𝓝 s := Ici_mem_nhds (ht₀.trans_lt hs'.1)
        have hd := hasDerivWithinAt_mulVec (hasDerivWithinAt_stateTransitionMatrix_snd
          Set.ordConnected_Ici hA' (ht₀.trans ht) (ht₀.trans hs'.1.le) hAc)
          (hasDerivWithinAt_const s (Set.Ici 0) v)
        rw [Matrix.mulVec_zero, add_zero, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec] at hd
        exact hd.hasDerivAt hN
    -- (b) `(t - t₀)‖Φ(t, t₀)‖₂ ≤ βγ`
    have hb : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ < t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        β' * γ / (t - t₀) := by
      intro t₀ t ht₀ ht
      have hd : 0 < t - t₀ := sub_pos.2 ht
      refine opNorm_le_bound _ _ (by positivity) fun v => ?_
      have hle := intervalIntegral.integral_mono_on ht.le
        (intervalIntegrable_const (μ := volume)
          (c := lpNorm ℝ 2 (stateTransitionMatrix A t t₀ *ᵥ v)))
        ((hII t₀ t ht₀ ht.le).mul_const (γ * lpNorm ℝ 2 v))
        (fun τ hτ => by
          rw [← stateTransitionMatrix_mul
              (hA.intervalIntegrable (Set.ordConnected_Ici.uIcc_subset ht₀ (ht₀.trans hτ.1)))
                  (hA.intervalIntegrable
                      (Set.ordConnected_Ici.uIcc_subset (ht₀.trans hτ.1) (ht₀.trans ht.le))),
            ← Matrix.mulVec_mulVec]
          refine (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_left ?_
            (opNorm_nonneg _ _))
          exact (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_right
            (ha t₀ τ ht₀ hτ.1) (apply_nonneg _ _)))
      rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const, smul_eq_mul] at hle
      have h2 := mul_le_mul_of_nonneg_right (hβ' t₀ t ht₀ ht.le)
        (mul_nonneg hγ0 (apply_nonneg (lpNorm ℝ 2 (n := Fin n)) v))
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      nlinarith
    -- halving time and the exponential bound
    have hT : 0 < 2 * (β' * γ) + 1 := by positivity
    have hh : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + (2 * (β' * γ) + 1) ≤ t →
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ 1 / 2 := by
      intro t₀ t ht₀ ht
      have hd : 0 < t - t₀ := by linarith
      refine (hb t₀ t ht₀ (by linarith)).trans ?_
      rw [div_le_div_iff₀ hd (by norm_num)]
      nlinarith
    have hexp := stateTransitionMatrix_exp_bound_of_half hA hT ha hh
    rw [isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA]
    exact ⟨max (2 * γ) 1, Real.log 2 / (2 * (β' * γ) + 1), le_max_right _ _,
      div_pos (Real.log_pos one_lt_two) hT, fun t₀ t ht₀ ht => (hexp t₀ t ht₀ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

/-- `l11:cor:lti` The origin of `ẋ = Ax` is (uniformly) exponentially stable iff
`∫_0^∞ ‖e^{At}‖₂ dt < ∞`.
DECISION: `ẋ = Ax` is the time-varying system with `A(t) = A`; "(uniformly)" is both notions;
"`∫ < ∞`" for the nonnegative continuous integrand is integrability on `(0, ∞)`. -/
private theorem isUniformlyExponentiallyStableLTV_const_iff_integrableOn (A : Matrix (Fin n) (Fin
    n) ℝ) :
    (IsUniformlyExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) (Set.Ioi 0)) ∧
    (IsExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) (Set.Ioi 0)) := by
  have hA0 : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hfc : Continuous fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) :=
    (lpNorm ℝ 2).continuous_opNorm.comp (expm_deriv A).1.continuous
  have h1 : IsUniformlyExponentiallyStableLTV (fun _ => A) →
      IsExponentiallyStableLTV (fun _ => A) :=
    fun ⟨M, μ, _, hμ, h⟩ t₀ ht₀ => ⟨M, μ, hμ, h t₀ ht₀⟩
  have h2 : IsExponentiallyStableLTV (fun _ => A) →
      IntegrableOn (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) (Set.Ioi 0) := by
    intro h
    obtain ⟨M, μ, hμ, hM⟩ := h 0 le_rfl
    have hb : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤
        max M 0 * Real.exp (-μ * t)
        := by
      intro t ht
      refine opNorm_le_bound _ _ (by positivity) fun v => ?_
      have := hM _ (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hA0 le_rfl v) t ht
      simp only [stateTransitionMatrix_self, Matrix.one_mulVec, stateTransitionMatrix_const,
          sub_zero] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hμ).const_mul (max M 0))
      hfc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (opNorm_nonneg _ _)]
    exact hb t (le_of_lt ht)
  have h3 : IntegrableOn (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) (Set.Ioi 0)
      →
      IsUniformlyExponentiallyStableLTV (fun _ => A) := by
    intro hint
    obtain ⟨B, hB1, hB⟩ := opNorm_two_expm_bddOn A 1
    have hlim : Tendsto (fun t => ∫ s in (t - 1)..t,
        (lpNorm ℝ 2).opNorm (NormedSpace.exp ((s : ℝ) • A)))
        atTop (𝓝 0) := by
      have ha := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
      have hb := intervalIntegral_tendsto_integral_Ioi 0 hint (tendsto_atTop_add_const_right _
        (-1) tendsto_id)
      have := ha.sub hb
      rw [sub_self] at this
      refine this.congr' (Filter.Eventually.of_forall fun t => ?_)
      simp only [id]
      rw [intervalIntegral.integral_interval_sub_left
        (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _), sub_eq_add_neg]
    have hle : ∀ t, 1 ≤ t → (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤
        B * ∫ s in (t - 1)..t,
        (lpNorm ℝ 2).opNorm (NormedSpace.exp ((s : ℝ) • A)) := by
      intro t ht
      have hpt : ∀ s ∈ Set.Icc (t - 1) t, (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤
          B * (lpNorm ℝ 2).opNorm (NormedSpace.exp ((s : ℝ) • A)) := by
        intro s hs
        rw [show t = (t - s) + s by ring, expm_add]
        refine (opNorm_mul_le _ _ _).trans (mul_le_mul_of_nonneg_right
          (hB _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (opNorm_nonneg _ _))
      have hmono := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t)
        (intervalIntegrable_const (μ := volume) (c :=
            (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))))
        ((hfc.intervalIntegrable _ _).const_mul B) hpt
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        smul_eq_mul, show t - (t - 1) = 1 by ring, one_mul] at hmono
      exact hmono
    have hto : Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0) :=
        by
      have hlim' := hlim.const_mul B
      rw [mul_zero] at hlim'
      refine squeeze_zero' (Filter.Eventually.of_forall fun t => opNorm_nonneg _ _) ?_ hlim'
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact hle t ht
    obtain ⟨M, μ, hM, hμ, hb⟩ := opNorm_two_expm_exp_bound_of_tendsto A hto
    rw [isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix _ hA0]
    refine ⟨M, μ, hM, hμ, fun t₀ t ht₀ ht => ?_⟩
    rw [stateTransitionMatrix_const]
    exact hb _ (sub_nonneg.2 ht)
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

/-- `l11:def:ubpd` A symmetric matrix function `P(t)`, `t ≥ 0`, is uniformly bounded and positive
definite if there are `η, ρ > 0` with `ηI ≤ P(t) ≤ ρI` for all `t ≥ 0`, that is,
`η‖x‖₂² ≤ xᵀP(t)x ≤ ρ‖x‖₂²` for all `x` and `t`.
DECISION: the Loewner order `ηI ≤ P(t)` is `(P(t) - ηI)` positive semidefinite; both readings are
stated. -/
private theorem isUniformlyBoundedPosDef_spec (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsUniformlyBoundedPosDef P ↔ (∀ t, 0 ≤ t → (P t)ᵀ = P t) ∧
      ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t →
        (P t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - P t).PosSemidef) ∧
    (IsUniformlyBoundedPosDef P ↔ (∀ t, 0 ≤ t → (P t)ᵀ = P t) ∧
      ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
        η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2) := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M → ∀ c : ℝ,
      ((M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔
        ∀ x : Fin n → ℝ, c * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (M *ᵥ x)) ∧
      ((c • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef ↔
        ∀ x : Fin n → ℝ, x ⬝ᵥ (M *ᵥ x) ≤ c * lpNorm ℝ 2 x ^ 2) := by
    intro M hM c
    have h1 : (M - c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hM]
    have h2 : (c • (1 : Matrix (Fin n) (Fin n) ℝ) - M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hM]
    simp only [Matrix.posSemidef_iff_dotProduct_mulVec, h1, h2, true_and, star_trivial,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg, lpNorm_two_sq_eq_dotProduct_self]
  refine ⟨⟨?_, ?_⟩, Iff.rfl⟩
  · rintro ⟨hs, η, ρ, hη, hρ, h⟩
    exact ⟨hs, η, ρ, hη, hρ, fun t ht => ⟨(key _ (hs t ht) η).1.2 fun x => (h t ht x).1,
      (key _ (hs t ht) ρ).2.2 fun x => (h t ht x).2⟩⟩
  · rintro ⟨hs, η, ρ, hη, hρ, h⟩
    exact ⟨hs, η, ρ, hη, hρ, fun t ht x => ⟨(key _ (hs t ht) η).1.1 (h t ht).1 x,
      (key _ (hs t ht) ρ).2.1 (h t ht).2 x⟩⟩

/-- `l11:pro:derivative` Let `P(t)` be symmetric and differentiable and let `x(t)` solve
`ẋ = A(t)x`. Then `d/dt (x(t)ᵀP(t)x(t)) = x(t)ᵀ(A(t)ᵀP(t) + P(t)A(t) + Ṗ(t))x(t)`.
DECISION: on an interval `I` (`I.OrdConnected`) with `A` piecewise continuous on `I` (§8.2); `P`
symmetric with derivative `P'` within `I` at every point of `I`; the identity holds (within `I`) at
every point where `x` has its derivative `A(t)x(t)`, which by `IsLTVSolutionOn` is every point of
`I` off a set with finitely many points in each bounded interval. -/
private theorem hasDerivWithinAt_quadForm_ltv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPs : ∀ t ∈ I, (P t)ᵀ = P t) (hP : ∀ t ∈ I, HasDerivWithinAt P (P' t) I t)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn I A x) :
    (∀ t ∈ I, HasDerivWithinAt x (A t *ᵥ x t) I t →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t) ∧
    ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧ ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t := by
  have _ := hI
  have _ := hA
  have _ := hPs
  have key : ∀ t ∈ I, HasDerivWithinAt x (A t *ᵥ x t) I t →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t := by
    intro t ht hxt
    have hPx := hasDerivWithinAt_mulVec (hP t ht) hxt
    have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivWithinAt_pi.1 hxt i).mul (hasDerivWithinAt_pi.1 hPx i)
    convert h using 1
    · funext s; simp [dotProduct]
    · rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_add, dotProduct_add, Matrix.dotProduct_mulVec (x t) (A t)ᵀ,
        Matrix.vecMul_transpose]
      simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
  obtain ⟨-, S, hS, hd⟩ := hx
  exact ⟨key, S, hS, fun t ht htS => key t ht (hd t ht htS)⟩

/-- `l11:lem:diffineq` Let `w : [t₀, ∞) → ℝ` be differentiable and `r` piecewise continuous. If
`ẇ(t) ≤ r(t)w(t)` for all `t ≥ t₀`, then `w(t) ≤ exp(∫_{t₀}^t r)w(t₀)` for all `t ≥ t₀`; if
`ẇ ≥ rw`, the inequality is reversed.
DECISION: "differentiable on `[t₀, ∞)`" is a derivative `w'` within `[t₀, ∞)` (one-sided at
`t₀`); `r` piecewise continuous on `[t₀, ∞)`, so the integral is genuine. -/
private theorem le_exp_integral_of_deriv_le (t₀ : ℝ) (w w' r : ℝ → ℝ)
    (hw : ∀ t, t₀ ≤ t → HasDerivWithinAt w (w' t) (Set.Ici t₀) t)
    (hr : IsPiecewiseContinuousOn (Set.Ici t₀) r) :
    ((∀ t, t₀ ≤ t → w' t ≤ r t * w t) →
      ∀ t, t₀ ≤ t → w t ≤ Real.exp (∫ τ in t₀..t, r τ) * w t₀) ∧
    ((∀ t, t₀ ≤ t → r t * w t ≤ w' t) →
      ∀ t, t₀ ≤ t → Real.exp (∫ τ in t₀..t, r τ) * w t₀ ≤ w t) := by
  have main : ∀ w w' : ℝ → ℝ, (∀ t, t₀ ≤ t → HasDerivWithinAt w (w' t) (Set.Ici t₀) t) →
      (∀ t, t₀ ≤ t → w' t ≤ r t * w t) →
      ∀ t, t₀ ≤ t → w t ≤ Real.exp (∫ τ in t₀..t, r τ) * w t₀ := by
    intro w w' hw hle t ht
    obtain ⟨hFc, hFd⟩ := integral_pwc_local Set.ordConnected_Ici hr (Set.self_mem_Ici (a := t₀))
    obtain ⟨S, hSc, -⟩ := hr t₀ t
    have hg := le_of_hasDerivAt_nonpos_off_finset
      (g := fun u => w u * Real.exp (-∫ τ in t₀..u, r τ))
      (g' := fun u => w' u * Real.exp (-∫ τ in t₀..u, r τ) +
        w u * (Real.exp (-∫ τ in t₀..u, r τ) * -r u)) S ht
      ((show ContinuousOn w (Set.Icc t₀ t) from
        fun u hu => (hw u hu.1).continuousWithinAt.mono Set.Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp_continuousOn (hFc.mono Set.Icc_subset_Ici_self).neg))
      fun x hx hxS => ?_
    · simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at hg
      calc w t = w t * Real.exp (-∫ τ in t₀..t, r τ) * Real.exp (∫ τ in t₀..t, r τ) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ w t₀ * Real.exp (∫ τ in t₀..t, r τ) :=
            mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
        _ = _ := mul_comm _ _
    · have hN : Set.Ici t₀ ∈ 𝓝 x := Ici_mem_nhds hx.1
      have hrc : ContinuousWithinAt r (Set.Ici t₀) x :=
        hSc x ⟨hx.1.le, hx.1.le, hx.2.le⟩ hxS
      have hF := (hFd x hx.1.le hrc).hasDerivAt hN
      have hwx := (hw x hx.1.le).hasDerivAt hN
      refine ⟨hwx.mul hF.neg.exp, ?_⟩
      have h1 := hle x hx.1.le
      have h2 := Real.exp_pos (-∫ τ in t₀..x, r τ)
      nlinarith
  refine ⟨main w w' hw, fun hge t ht => ?_⟩
  have := main (fun u => -w u) (fun u => -w' u) (fun u hu => (hw u hu).neg)
    (fun u hu => by rw [mul_neg]; linarith [hge u hu]) t ht
  rw [mul_neg] at this
  linarith

/-- Helper (l11:thm:lyapunov): if `xᵀ(AᵀP + PA + Ṗ)x ≤ -k xᵀPx` with `ηI ≤ P ≤ ρI`, every
solution satisfies `‖x(t)‖₂² ≤ (ρ/η)e^{-k(t - t₀)}‖x(t₀)‖₂²`. -/
theorem lyapunovLTV_sq_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2) (k : ℝ)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -k * (x ⬝ᵥ (P t *ᵥ x)))
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn (Set.Ici t₀) A x)
    (t : ℝ) (ht : t₀ ≤ t) :
    lpNorm ℝ 2 (x t) ^ 2 ≤ ρ / η * Real.exp (-k * (t - t₀)) * lpNorm ℝ 2 (x t₀) ^ 2 := by
  have hsub : Set.Ici t₀ ⊆ Set.Ici 0 := Set.Ici_subset_Ici.2 ht₀
  obtain ⟨-, S, hS, hd⟩ := hasDerivWithinAt_quadForm_ltv (Set.Ici t₀) Set.ordConnected_Ici A
    (hA.mono hsub) P P' (fun s hs => hPs s (hsub hs))
    (fun s hs => (hP s (hsub hs)).mono hsub) x hx
  have hPc : ContinuousOn P (Set.Ici t₀) := fun s hs =>
    ((hP s (hsub hs)).continuousWithinAt).mono hsub
  have hV : ContinuousOn (fun s => x s ⬝ᵥ (P s *ᵥ x s)) (Set.Ici t₀) := by
    have h1 := continuousOn_sq_mulVec hPc hx.1
    simp only [dotProduct]
    exact continuousOn_finsetSum _ fun i _ => (continuousOn_pi.1 hx.1 i).mul
      (continuousOn_pi.1 h1 i)
  have hle := le_exp_mul_of_deriv_le_off hS hV (fun s hs hsS => hd s hs hsS)
    (fun s hs _ => hdec s (ht₀.trans hs) (x s)) t ht
  have h1 := (hPb t (ht₀.trans ht) (x t)).1
  have h2 := (hPb t₀ ht₀ (x t₀)).2
  have he := Real.exp_pos (-k * (t - t₀))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hη]
  nlinarith

/-- `l11:thm:lyapunov` (part: (i)) Let `P(t)` be a differentiable symmetric matrix function with
`ηI ≤ P(t) ≤ ρI`, `η, ρ > 0`. If `A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ 0` for all `t ≥ 0`, the origin is
uniformly stable, with `‖x(t)‖₂ ≤ √(ρ/η)‖x(t₀)‖₂`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2); `P` differentiable within `[0, ∞)`; matrix
inequalities as quadratic forms; the bound for every solution and all `t ≥ t₀ ≥ 0`. -/
private theorem isUniformlyStableLTV_of_lyapunov (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ 0) :
    IsUniformlyStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (x t₀) := by
  have hb : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (x t₀) := by
    intro t₀ ht₀ x hx t ht
    have h := lyapunovLTV_sq_bound A hA P P' hP hPs η ρ hη hPb 0
      (fun t ht x => by simpa using hdec t ht x) t₀ ht₀ x hx t ht
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one] at h
    rwa [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (div_nonneg hρ.le hη.le)]
  refine ⟨fun ε hε => ?_, hb⟩
  have hc : 0 < Real.sqrt (ρ / η) := Real.sqrt_pos.2 (div_pos hρ hη)
  refine ⟨ε / Real.sqrt (ρ / η), div_pos hε hc, fun t₀ ht₀ x hx hx0 t ht => ?_⟩
  calc _ ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (x t₀) := hb t₀ ht₀ x hx t ht
    _ ≤ Real.sqrt (ρ / η) * (ε / Real.sqrt (ρ / η)) := mul_le_mul_of_nonneg_left hx0 hc.le
    _ = ε := by field_simp

/-- `l11:thm:lyapunov` (part: (ii)) With `P` as in part (i), if there is `ν > 0` with
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ -νI` for all `t ≥ 0`, the origin is uniformly exponentially stable,
with `‖x(t)‖₂ ≤ √(ρ/η)e^{-(ν/(2ρ))(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀ ≥ 0`.
DECISION: as part (i). -/
private theorem isUniformlyExponentiallyStableLTV_of_lyapunov (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    IsUniformlyExponentiallyStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤
          Real.sqrt (ρ / η) * Real.exp (-(ν / (2 * ρ)) * (t - t₀)) * lpNorm ℝ 2 (x t₀) := by
  have hb : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤
          Real.sqrt (ρ / η) * Real.exp (-(ν / (2 * ρ)) * (t - t₀)) * lpNorm ℝ 2 (x t₀) := by
    intro t₀ ht₀ x hx t ht
    have h := lyapunovLTV_sq_bound A hA P P' hP hPs η ρ hη hPb (ν / ρ)
      (fun t ht x => by
        have h1 := hdec t ht x
        have h2 := (hPb t ht x).2
        have h3 : ν / ρ * (x ⬝ᵥ (P t *ᵥ x)) ≤ ν * lpNorm ℝ 2 x ^ 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hρ]; nlinarith
        linarith) t₀ ht₀ x hx t ht
    have he : Real.exp (-(ν / ρ) * (t - t₀)) =
        Real.exp (-(ν / (2 * ρ)) * (t - t₀)) * Real.exp (-(ν / (2 * ρ)) * (t - t₀)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hr : 0 ≤ ρ / η := div_nonneg hρ.le hη.le
    have hE := (Real.exp_pos (-(ν / (2 * ρ)) * (t - t₀))).le
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt hr]
    refine h.trans (le_of_eq ?_)
    rw [he]
    ring
  refine ⟨⟨max (Real.sqrt (ρ / η)) 1, ν / (2 * ρ), le_max_right _ _, by positivity,
    fun t₀ ht₀ x hx t ht => (hb t₀ ht₀ x hx t ht).trans ?_⟩, hb⟩
  gcongr
  exact le_max_left _ _

/-- Helper (l11:thm:converse): polarization bound `|uᵀQv| ≤ (q/2)(‖u‖₂² + ‖v‖₂²)` for a
symmetric `Q` with `0 ≤ Q ≤ qI`. -/
theorem abs_dotProduct_mulVec_le_of_form {Q : Matrix (Fin n) (Fin n) ℝ} (hQs : Qᵀ = Q) {q : ℝ}
    (hq : 0 ≤ q) (hQ : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x) ∧ x ⬝ᵥ (Q *ᵥ x) ≤ q * lpNorm ℝ 2 x ^ 2)
    (u v : Fin n → ℝ) : |u ⬝ᵥ (Q *ᵥ v)| ≤ q / 2 * (lpNorm ℝ 2 u ^ 2 + lpNorm ℝ 2 v ^ 2) := by
  simp only [lpNorm_two_sq_eq_dotProduct_self] at hQ ⊢
  have hsym : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQs, dotProduct_comm]
  have e1 : (u + v) ⬝ᵥ (Q *ᵥ (u + v)) =
      u ⬝ᵥ (Q *ᵥ u) + 2 * (u ⬝ᵥ (Q *ᵥ v)) + v ⬝ᵥ (Q *ᵥ v) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
  have e2 : (u - v) ⬝ᵥ (Q *ᵥ (u - v)) =
      u ⬝ᵥ (Q *ᵥ u) - 2 * (u ⬝ᵥ (Q *ᵥ v)) + v ⬝ᵥ (Q *ᵥ v) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]; ring
  have e3 : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
  have e4 : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v u]; ring
  have h1 := hQ (u + v)
  have h2 := hQ (u - v)
  have hp := mul_nonneg hq (dotProduct_self_nonneg_real (u - v))
  have hm := mul_nonneg hq (dotProduct_self_nonneg_real (u + v))
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  rw [e4] at hp
  rw [e3] at hm
  rw [abs_le]
  constructor <;> nlinarith

/-- Helper (l11:thm:converse): entries of `BᵀQB` as bilinear forms in the columns of `B`. -/
theorem transpose_mul_mul_apply (B Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Bᵀ * Q * B) i j = (B *ᵥ Pi.single i 1) ⬝ᵥ (Q *ᵥ (B *ᵥ Pi.single j 1)) := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Helper (l11:thm:converse): the quadratic form of `BᵀQB` is that of `Q` at `Bx`. -/
theorem dotProduct_transpose_mul_mul (B Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Bᵀ * Q * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (Q *ᵥ (B *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- Helper (l11:thm:converse): `‖Be_i‖₂² ≤ ‖B‖₂²`. -/
theorem lpNorm_two_col_sq_le (B : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    lpNorm ℝ 2 (B *ᵥ Pi.single i 1) ^ 2 ≤ (lpNorm ℝ 2).opNorm B ^ 2 := by
  have h : lpNorm ℝ 2 (Pi.single i (1 : ℝ) : Fin n → ℝ) ^ 2 = 1 := by
    simp
  calc _ ≤ ((lpNorm ℝ 2).opNorm B * lpNorm ℝ 2 (Pi.single i (1 : ℝ) : Fin n → ℝ)) ^ 2 :=
        pow_le_pow_left₀ (apply_nonneg _ _) (le_opNorm _ _ _) 2
    _ = _ := by rw [mul_pow, h, mul_one]

/-- Helper (l11:thm:converse): the quadratic form of an entrywise integral is the integral of the
quadratic forms. -/
theorem dotProduct_mulVec_integral {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hf : ∀ i j, IntegrableOn (fun τ => f τ i j) s) (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.of (fun i j => ∫ τ in s, f τ i j) *ᵥ x) = ∫ τ in s, x ⬝ᵥ (f τ *ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  rw [MeasureTheory.integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hf i j).mul_const (x j)).const_mul (x i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun j _ => (hf i j).mul_const (x j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const]

/-- Helper (l11:thm:converse): constant matrices factor out of an entrywise integral. -/
theorem integral_mul_mul_entries {H : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hH : ∀ i j, IntegrableOn (fun τ => H τ i j) s) (L R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.of (fun i j => ∫ τ in s, (L * H τ * R) i j) =
      L * Matrix.of (fun i j => ∫ τ in s, H τ i j) * R := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [MeasureTheory.integral_finsetSum _ fun l _ =>
    (integrable_finsetSum _ fun k _ => (hH k l).const_mul (L i k)).mul_const (R l j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [MeasureTheory.integral_mul_const,
    MeasureTheory.integral_finsetSum _ fun k _ => (hH k l).const_mul (L i k)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MeasureTheory.integral_const_mul]

/-- Helper (l11:thm:converse): `|zᵀAz| ≤ ‖A‖₂‖z‖₂²`. -/
theorem abs_dotProduct_mulVec_le_opNorm_two (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    |z ⬝ᵥ (A *ᵥ z)| ≤ (lpNorm ℝ 2).opNorm A * lpNorm ℝ 2 z ^ 2 := by
  calc |z ⬝ᵥ (A *ᵥ z)| ≤ lpNorm ℝ 2 z * lpNorm ℝ 2 (A *ᵥ z) := abs_dotProduct_le_lpNorm_two _ _
    _ ≤ lpNorm ℝ 2 z * ((lpNorm ℝ 2).opNorm A * lpNorm ℝ 2 z) := by
        gcongr
        exact le_opNorm _ _ _
    _ = (lpNorm ℝ 2).opNorm A * lpNorm ℝ 2 z ^ 2 := by ring

/-- Helper (l11:thm:converse): the derivative of the transpose. -/
theorem hasDerivWithinAt_transpose {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u => (f u)ᵀ) f'ᵀ s t :=
  hasDerivWithinAt_matrix_of_entries fun i j => by
    simpa using hasDerivWithinAt_entries_of_matrix h j i

/-- Helper (l11:thm:converse): a solution of `ẋ = A(t)x` with `‖A(t)‖₂ ≤ a` decays no faster than
`e^{-a(τ - t)}`: `e^{-2a(τ - t)}‖x‖₂² ≤ ‖Φ(τ, t)x‖₂²`. -/
theorem stateTransitionMatrix_lower_bound
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : ContinuousOn A (Set.Ici 0))
    {a : ℝ} (ha : ∀ s, 0 ≤ s → (lpNorm ℝ 2).opNorm (A s) ≤ a) {t : ℝ} (ht : 0 ≤ t) (x : Fin n → ℝ)
    {τ : ℝ} (hτ : t ≤ τ) :
    Real.exp (-(2 * a) * (τ - t)) * lpNorm ℝ 2 x ^ 2 ≤
      lpNorm ℝ 2 (stateTransitionMatrix A τ t *ᵥ x) ^ 2 := by
  have hpc : IsPiecewiseContinuousOn (Set.Ici 0) A := isPiecewiseContinuousOn_of_continuousOn hA
  have hsub : Set.Ici t ⊆ Set.Ici 0 := Set.Ici_subset_Ici.2 ht
  set z : ℝ → Fin n → ℝ := fun s => stateTransitionMatrix A s t *ᵥ x with hzdef
  have hz : ∀ s, t ≤ s → HasDerivWithinAt z (A s *ᵥ z s) (Set.Ici t) s := by
    intro s hs
    have h1 := hasDerivWithinAt_stateTransitionMatrix Set.ordConnected_Ici
      (hpc.locallyIntegrableOn Set.ordConnected_Ici) (t₀ := t) ht (t := s)
      (ht.trans hs) (hA s (ht.trans hs))
    have h2 := hasDerivWithinAt_mulVec h1 (hasDerivWithinAt_const s (Set.Ici 0) x)
    rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec] at h2
    exact h2.mono hsub
  have hq := (hasDerivWithinAt_quadForm_ltv (Set.Ici t) Set.ordConnected_Ici A (hpc.mono hsub)
    (fun _ => 1) (fun _ => 0) (fun _ _ => Matrix.transpose_one)
    (fun s _ => hasDerivWithinAt_const _ _ _) z
        (isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hpc ht x)).1
  have hw : ∀ s, t ≤ s → HasDerivWithinAt (fun u => z u ⬝ᵥ z u)
      (z s ⬝ᵥ (((A s)ᵀ + A s) *ᵥ z s)) (Set.Ici t) s := by
    intro s hs
    have := hq s hs (hz s hs)
    simp only [Matrix.one_mulVec, Matrix.mul_one, Matrix.one_mul, add_zero] at this
    exact this
  have hr : IsPiecewiseContinuousOn (Set.Ici t) (fun _ : ℝ => -(2 * a)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  simp only [← lpNorm_two_sq_eq_dotProduct_self] at hw
  have key := (le_exp_integral_of_deriv_le t (fun u => lpNorm ℝ 2 (z u) ^ 2)
    (fun s => z s ⬝ᵥ (((A s)ᵀ + A s) *ᵥ z s)) (fun _ => -(2 * a)) hw hr).2 (fun s hs => by
      have e : z s ⬝ᵥ (((A s)ᵀ + A s) *ᵥ z s) = 2 * (z s ⬝ᵥ (A s *ᵥ z s)) := by
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec (z s) (A s)ᵀ,
          Matrix.vecMul_transpose, dotProduct_comm (A s *ᵥ z s)]
        ring
      rw [e]
      have h1 := abs_le.1 (abs_dotProduct_mulVec_le_opNorm_two (A s) (z s))
      have h2 := mul_le_mul_of_nonneg_right (ha s (ht.trans hs)) (sq_nonneg (lpNorm ℝ 2 (z s)))
      linarith) τ hτ
  simp only [intervalIntegral.integral_const, smul_eq_mul, hzdef, stateTransitionMatrix_self,
    Matrix.one_mulVec] at key
  rw [mul_comm (τ - t)] at key
  exact key

/-- Helper (l11:thm:converse): a quadratic form of a matrix function with integrable entries is
integrable. -/
theorem integrableOn_dotProduct_mulVec {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ}
    (hf : ∀ i j, IntegrableOn (fun τ => f τ i j) s) (x : Fin n → ℝ) :
    IntegrableOn (fun τ => x ⬝ᵥ (f τ *ᵥ x)) s := by
  simp only [dotProduct, Matrix.mulVec]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hf i j).mul_const (x j)).const_mul (x i)

/-- Helper (l11:thm:converse): `N ≤ Me^{-μs}`, `N ≥ 0`, gives `N² ≤ M²e^{-2μs}`. -/
theorem sq_le_of_le_mul_exp {N M μ s : ℝ} (h0 : 0 ≤ N) (h : N ≤ M * Real.exp (-μ * s)) :
    N ^ 2 ≤ M ^ 2 * Real.exp (-(2 * μ) * s) := by
  calc N ^ 2 ≤ (M * Real.exp (-μ * s)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring

/-- Helper (l11:thm:converse): `Φ(τ, t)ᵀQΦ(τ, t) = Φ(0, t)ᵀ(Φ(τ, 0)ᵀQΦ(τ, 0))Φ(0, t)` for
`τ, t ≥ 0`. -/
theorem stateTransitionMatrix_transpose_mul_mul_split {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hpc : IsPiecewiseContinuousOn (Set.Ici 0) A) (Q : Matrix (Fin n) (Fin n) ℝ) {τ t : ℝ}
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    (stateTransitionMatrix A τ t)ᵀ * Q * stateTransitionMatrix A τ t =
      (stateTransitionMatrix A 0 t)ᵀ *
          ((stateTransitionMatrix A τ 0)ᵀ * Q * stateTransitionMatrix A τ 0) *
              stateTransitionMatrix A 0 t := by
  rw [← stateTransitionMatrix_mul (s := 0)
      (hpc.intervalIntegrable (Set.ordConnected_Ici.uIcc_subset ht Set.self_mem_Ici))
      (hpc.intervalIntegrable (Set.ordConnected_Ici.uIcc_subset Set.self_mem_Ici hτ)),
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Helper (l11:thm:converse): `|(Φ(τ, t)ᵀQ(τ)Φ(τ, t))ᵢⱼ| ≤ q₂M²e^{-2μ(τ - t)}`. -/
theorem abs_converse_integrand_le {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {M μ q₂ : ℝ}
    (hq₂ : 0 ≤ q₂)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      0 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : t ≤ τ) (i j : Fin n) :
    |((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j| ≤ q₂ * M ^ 2 *
        Real.exp (-(2 * μ) * (τ - t)) := by
  rw [transpose_mul_mul_apply]
  refine (abs_dotProduct_mulVec_le_of_form (hQs τ (ht.trans hτ)) hq₂ (hQb τ (ht.trans hτ))
    _ _).trans ?_
  have hsq := sq_le_of_le_mul_exp (opNorm_nonneg _ _) (hΦ t τ ht hτ)
  have h1 := (lpNorm_two_col_sq_le (stateTransitionMatrix A τ t) i).trans hsq
  have h2 := (lpNorm_two_col_sq_le (stateTransitionMatrix A τ t) j).trans hsq
  calc _ ≤ q₂ / 2 * (M ^ 2 * Real.exp (-(2 * μ) * (τ - t)) +
        M ^ 2 * Real.exp (-(2 * μ) * (τ - t))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring

/-- Helper (l11:thm:converse): the entries of `τ ↦ Φ(τ, t)ᵀQ(τ)Φ(τ, t)` are continuous on
`[0, ∞)`. -/
theorem continuousOn_converse_integrand {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Set.Ici 0)) (hQ : ContinuousOn Q (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin n) :
    ContinuousOn (fun τ => ((stateTransitionMatrix A τ t)ᵀ * Q τ *
        stateTransitionMatrix A τ t) i j) (Set.Ici 0) := by
  have hS := continuousOn_stateTransitionMatrix Set.ordConnected_Ici
      ((isPiecewiseContinuousOn_of_continuousOn hA).locallyIntegrableOn Set.ordConnected_Ici) ht
  have hs : ∀ a b, ContinuousOn (fun τ => stateTransitionMatrix A τ t a b) (Set.Ici 0) := fun a b =>
    continuousOn_pi.1 (continuousOn_pi.1 hS a) b
  have hq : ∀ a b, ContinuousOn (fun τ => Q τ a b) (Set.Ici 0) := fun a b =>
    continuousOn_pi.1 (continuousOn_pi.1 hQ a) b
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact continuousOn_finsetSum _ fun l _ =>
    (continuousOn_finsetSum _ fun k _ => (hs k i).mul (hq k l)).mul (hs l j)

/-- Helper (l11:thm:converse): `t ↦ -A(t)ᵀP(t) - P(t)A(t) - Q(t)` is continuous on `[0, ∞)`. -/
theorem continuousOn_neg_lyapunov {A P Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Set.Ici 0)) (hP : ContinuousOn P (Set.Ici 0))
    (hQ : ContinuousOn Q (Set.Ici 0)) :
    ContinuousOn (fun t => -((A t)ᵀ * P t) - P t * A t - Q t) (Set.Ici 0) := by
  have ent : ∀ {F : ℝ → Matrix (Fin n) (Fin n) ℝ}, ContinuousOn F (Set.Ici 0) →
      ∀ a b, ContinuousOn (fun τ => F τ a b) (Set.Ici 0) := fun hF a b =>
    continuousOn_pi.1 (continuousOn_pi.1 hF a) b
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact (((continuousOn_finsetSum _ fun k _ => (ent hA k i).mul (ent hP k j)).neg).sub
    (continuousOn_finsetSum _ fun k _ => (ent hP i k).mul (ent hA k j))).sub (ent hQ i j)

/-- Helper (l11:thm:converse): the entries of `Φ(τ, t)ᵀQ(τ)Φ(τ, t)` are integrable on `(t, ∞)`. -/
theorem integrableOn_converse_integrand {A Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : ContinuousOn A (Set.Ici 0)) (hQ : ContinuousOn Q (Set.Ici 0)) {M μ q₂ : ℝ}
    (hμ : 0 < μ) (hq₂ : 0 ≤ q₂)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      0 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    IntegrableOn (fun τ => ((stateTransitionMatrix A τ t)ᵀ * Q τ *
        stateTransitionMatrix A τ t) i j) (Set.Ioi t) := by
  have hcij := continuousOn_converse_integrand hA hQ ht i j
  refine Integrable.mono' (((integral_exp_neg_mul_sub_Ioi (c := 2 * μ) (by positivity)
    t).1).const_mul (q₂ * M ^ 2)) ?_ ?_
  · exact (hcij.mono fun s hs => ht.trans (le_of_lt hs)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
    rw [Real.norm_eq_abs]
    exact abs_converse_integrand_le hq₂ hΦ hQs hQb ht (le_of_lt hτ) i j

/-- `l11:thm:converse` Suppose `A(t)` is continuous with `‖A(t)‖₂ ≤ α` for `t ≥ 0`, and the origin
is uniformly exponentially stable, `‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` for `t ≥ t₀ ≥ 0`. Let `Q(t)` be
continuous and symmetric with `q₁I ≤ Q(t) ≤ q₂I`, `q₁, q₂ > 0`. Then
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` converges for every `t ≥ 0`, is continuously
differentiable, and satisfies `(q₁/(2α))I ≤ P(t) ≤ (q₂M²/(2μ))I` and
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) = -Q(t)` for all `t ≥ 0`; in particular `P` satisfies the hypotheses
of l11:thm:lyapunov (ii) with `ν = q₁`.
DECISION: continuity on `[0, ∞)`; uniform exponential stability enters through its `Φ`-bound with
`M ≥ 1`, `μ > 0` (equivalent, l11:thm:ues); `P(t)` is the entrywise integral over `(t, ∞)` with
convergence (integrability) stated; "continuously differentiable" is a derivative `P'` within
`[0, ∞)`, continuous on `[0, ∞)`; "in particular" is: `P` is symmetric and some `η, ρ > 0` bound it
(the stated constants need `α > 0`, forced by uniform exponential stability when `n ≥ 1`). -/
private theorem lyapunovLTV_converse (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A
    (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    (∀ t, 0 ≤ t → ∀ i j,
      IntegrableOn (fun τ => ((stateTransitionMatrix A τ t)ᵀ * Q τ *
          stateTransitionMatrix A τ t) i j) (Set.Ioi t)) ∧
    (∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn P' (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧
        (A t)ᵀ * P t + P t * A t + P' t = -Q t ∧
        ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -q₁ * lpNorm ℝ 2 x ^ 2) ∧
    (∀ t, 0 ≤ t → (P t)ᵀ = P t ∧ ∀ x : Fin n → ℝ,
      q₁ / (2 * α) * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧
        x ⬝ᵥ (P t *ᵥ x) ≤ q₂ * M ^ 2 / (2 * μ) * lpNorm ℝ 2 x ^ 2) ∧
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2 := by
  intro P
  have hpc : IsPiecewiseContinuousOn (Set.Ici 0) A := isPiecewiseContinuousOn_of_continuousOn hA
  have hPdef : ∀ t, P t =
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j := fun t => rfl
  have hQb' : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      0 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2 := fun t ht x =>
    ⟨(mul_nonneg hq₁.le (sq_nonneg (lpNorm ℝ 2 x))).trans (hQb t ht x).1, (hQb t ht x).2⟩
  have hint : ∀ t, 0 ≤ t → ∀ i j,
      IntegrableOn (fun τ => ((stateTransitionMatrix A τ t)ᵀ * Q τ *
          stateTransitionMatrix A τ t) i j) (Set.Ioi t) :=
    fun t ht i j => integrableOn_converse_integrand hA hQ hμ hq₂.le hΦ hQs hQb' ht i j
  -- the quadratic form of `P(t)`
  have hPx : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (P t *ᵥ x) =
      ∫ τ in Set.Ioi t,
          (stateTransitionMatrix A τ t *ᵥ x) ⬝ᵥ (Q τ *ᵥ (stateTransitionMatrix A τ t *ᵥ x)) := by
    intro t ht x
    rw [hPdef, dotProduct_mulVec_integral (hint t ht) x]
    simp only [dotProduct_transpose_mul_mul]
  have hfi : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      IntegrableOn (fun τ => (stateTransitionMatrix A τ t *ᵥ x) ⬝ᵥ (Q τ *ᵥ
          (stateTransitionMatrix A τ t *ᵥ x))) (Set.Ioi t) := by
    intro t ht x
    have h := integrableOn_dotProduct_mulVec (hint t ht) x
    simp only [dotProduct_transpose_mul_mul] at h
    exact h
  have hnn : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (P t *ᵥ x) := by
    intro t ht x
    rw [hPx t ht x]
    exact setIntegral_nonneg measurableSet_Ioi fun τ hτ =>
      (hQb' τ (ht.trans (le_of_lt hτ)) _).1
  -- upper bound
  have hup : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (P t *ᵥ x) ≤ q₂ * M ^ 2 / (2 * μ) * lpNorm ℝ 2 x ^ 2 := by
    intro t ht x
    obtain ⟨hEi, hE⟩ := integral_exp_neg_mul_sub_Ioi (c := 2 * μ) (by positivity) t
    have hpt : ∀ τ ∈ Set.Ioi t,
        (stateTransitionMatrix A τ t *ᵥ x) ⬝ᵥ (Q τ *ᵥ (stateTransitionMatrix A τ t *ᵥ x)) ≤
        q₂ * M ^ 2 * lpNorm ℝ 2 x ^ 2 * Real.exp (-(2 * μ) * (τ - t)) := by
      intro τ hτ
      have hτ' : t ≤ τ := le_of_lt hτ
      have h1 := (hQb' τ (ht.trans hτ') (stateTransitionMatrix A τ t *ᵥ x)).2
      have h2 : lpNorm ℝ 2 (stateTransitionMatrix A τ t *ᵥ x) ^ 2 ≤
          (lpNorm ℝ 2).opNorm (stateTransitionMatrix A τ t) ^ 2 * lpNorm ℝ 2 x ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (apply_nonneg _ _) (le_opNorm _ _ _) 2
      have h3 := sq_le_of_le_mul_exp (opNorm_nonneg _ _) (hΦ t τ ht hτ')
      have hx := sq_nonneg (lpNorm ℝ 2 x)
      calc _ ≤ q₂ * lpNorm ℝ 2 (stateTransitionMatrix A τ t *ᵥ x) ^ 2 := h1
        _ ≤ q₂ * ((lpNorm ℝ 2).opNorm (stateTransitionMatrix A τ t) ^ 2 * lpNorm ℝ 2 x ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hq₂.le
        _ ≤ q₂ * (M ^ 2 * Real.exp (-(2 * μ) * (τ - t)) * lpNorm ℝ 2 x ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hx) hq₂.le
        _ = _ := by ring
    rw [hPx t ht x]
    calc _ ≤ ∫ τ in Set.Ioi t, q₂ * M ^ 2 * lpNorm ℝ 2 x ^ 2 * Real.exp (-(2 * μ) * (τ - t)) :=
          setIntegral_mono_on (hfi t ht x) (hEi.const_mul _) measurableSet_Ioi hpt
      _ = _ := by
          rw [MeasureTheory.integral_const_mul, hE]
          field_simp
  -- lower bound, for any bound `a > 0` on `‖A(t)‖₂`
  have hlow : ∀ a, 0 < a → (∀ s, 0 ≤ s → (lpNorm ℝ 2).opNorm (A s) ≤ a) → ∀ t, 0 ≤ t →
      ∀ x : Fin n → ℝ, q₁ / (2 * a) * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) := by
    intro a ha haA t ht x
    obtain ⟨hEi, hE⟩ := integral_exp_neg_mul_sub_Ioi (c := 2 * a) (by positivity) t
    have hpt : ∀ τ ∈ Set.Ioi t, q₁ * lpNorm ℝ 2 x ^ 2 * Real.exp (-(2 * a) * (τ - t)) ≤
        (stateTransitionMatrix A τ t *ᵥ x) ⬝ᵥ (Q τ *ᵥ (stateTransitionMatrix A τ t *ᵥ x)) := by
      intro τ hτ
      have hτ' : t ≤ τ := le_of_lt hτ
      have h1 := (hQb τ (ht.trans hτ') (stateTransitionMatrix A τ t *ᵥ x)).1
      have h2 := stateTransitionMatrix_lower_bound hA haA ht x hτ'
      calc _ = q₁ * (Real.exp (-(2 * a) * (τ - t)) * lpNorm ℝ 2 x ^ 2) := by ring
        _ ≤ q₁ * lpNorm ℝ 2 (stateTransitionMatrix A τ t *ᵥ x) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 hq₁.le
        _ ≤ _ := h1
    rw [hPx t ht x]
    calc _ = ∫ τ in Set.Ioi t, q₁ * lpNorm ℝ 2 x ^ 2 * Real.exp (-(2 * a) * (τ - t)) := by
          rw [MeasureTheory.integral_const_mul, hE]
          field_simp
      _ ≤ _ := setIntegral_mono_on (hEi.const_mul _) (hfi t ht x) measurableSet_Ioi hpt
  -- symmetry
  have hsym : ∀ t, 0 ≤ t → (P t)ᵀ = P t := by
    intro t ht
    ext i j
    rw [hPdef]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    have hT : ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t)ᵀ =
        (stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hQs τ (ht.trans (le_of_lt hτ)), Matrix.mul_assoc]
    have e := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) hT
    simpa [Matrix.transpose_apply] using e
  -- the derivative: `P(t) = Φ(0, t)ᵀ(K - J(t))Φ(0, t)`
  set B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u => stateTransitionMatrix A 0 u with hBdef
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => (stateTransitionMatrix A τ 0)ᵀ * Q τ *
      stateTransitionMatrix A τ 0 with hGdef
  set K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l => ∫ τ in Set.Ioi 0, G τ k l with hKdef
  set J : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun u => Matrix.of fun k l => ∫ τ in (0 : ℝ)..u, G τ k l with hJdef
  have hGint : ∀ k l, IntegrableOn (fun τ => G τ k l) (Set.Ioi 0) := hint 0 le_rfl
  have hGc : ∀ k l, ContinuousOn (fun τ => G τ k l) (Set.Ici 0) := fun k l =>
    continuousOn_converse_integrand hA hQ le_rfl k l
  have hPeq : ∀ t, 0 ≤ t → P t = (B t)ᵀ * (K - J t) * B t := by
    intro t ht
    have e1 : P t = Matrix.of fun i j => ∫ τ in Set.Ioi t, ((B t)ᵀ * G τ * B t) i j := by
      rw [hPdef]
      ext i j
      simp only [Matrix.of_apply]
      exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ => by
        simp only [hBdef, hGdef]
        rw [stateTransitionMatrix_transpose_mul_mul_split hpc (Q τ) (ht.trans (le_of_lt hτ)) ht]
    have e2 : (Matrix.of fun k l => ∫ τ in Set.Ioi t, G τ k l) = K - J t := by
      ext k l
      simp only [hKdef, hJdef, Matrix.of_apply, Matrix.sub_apply]
      rw [← intervalIntegral.integral_Ioi_sub_Ioi (hGint k l) ht]
      ring
    rw [e1, integral_mul_mul_entries (fun k l => (hGint k l).mono_set (Set.Ioi_subset_Ioi ht)),
      e2]
  have hBd : ∀ t, 0 ≤ t → HasDerivWithinAt B (-(B t * A t)) (Set.Ici 0) t := fun t ht =>
    hasDerivWithinAt_stateTransitionMatrix_snd Set.ordConnected_Ici
      (hpc.locallyIntegrableOn Set.ordConnected_Ici) Set.self_mem_Ici ht (hA t ht)
  have hJd : ∀ t, 0 ≤ t → HasDerivWithinAt J (G t) (Set.Ici 0) t := fun t ht =>
    hasDerivWithinAt_matrix_of_entries fun k l =>
      (integral_pwc_local Set.ordConnected_Ici (isPiecewiseContinuousOn_of_continuousOn (hGc k l))
        Set.self_mem_Ici).2 t ht (hGc k l t ht)
  set P' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => -((A t)ᵀ * P t) - P t * A t - Q t with hP'def
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t := by
    intro t ht
    have h1 := ((hasDerivWithinAt_transpose (hBd t ht)).fun_mul
      ((hasDerivWithinAt_const t (Set.Ici 0) K).sub (hJd t ht))).fun_mul (hBd t ht)
    refine (h1.congr_of_mem (fun u hu => hPeq u hu) ht).congr_deriv ?_
    have hQt : (B t)ᵀ * G t * B t = Q t := by
      simp only [hBdef, hGdef]
      rw [← stateTransitionMatrix_transpose_mul_mul_split hpc (Q t) ht ht,
          stateTransitionMatrix_self]
      simp
    rw [hP'def]
    simp only []
    rw [hPeq t ht, ← hQt]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Pi.sub_apply]
    noncomm_ring
  have hPc : ContinuousOn P (Set.Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  have hP'c : ContinuousOn P' (Set.Ici 0) := by
    rw [hP'def]
    exact continuousOn_neg_lyapunov hA hPc hQ
  have hlyap : ∀ t, (A t)ᵀ * P t + P t * A t + P' t = -Q t := fun t => by
    simp only [hP'def]
    abel
  refine ⟨hint, ⟨P', hP'c, fun t ht => ⟨hder t ht, hlyap t, fun x => ?_⟩⟩,
    fun t ht => ⟨hsym t ht, fun x => ⟨?_, hup t ht x⟩⟩,
    q₁ / (2 * max α 1), q₂ * M ^ 2 / (2 * μ),
    div_pos hq₁ (mul_pos two_pos (lt_max_of_lt_right one_pos)), by positivity,
    fun t ht x => ⟨hlow (max α 1) (lt_max_of_lt_right one_pos)
      (fun s hs => (hα s hs).trans (le_max_left _ _)) t ht x, hup t ht x⟩⟩
  · rw [hlyap t, Matrix.neg_mulVec, dotProduct_neg]
    linarith [(hQb t ht x).1]
  · by_cases h : 0 < α
    · exact hlow α h hα t ht x
    · have h1 : q₁ / (2 * α) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hq₁.le (by linarith)
      exact (mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg (lpNorm ℝ 2 x))).trans
        (hnn t ht x)

/-- `l11:thm:iff` Let `A(t)` be continuous and bounded. The origin is uniformly exponentially
stable iff there are a differentiable symmetric `P(t)` and `η, ρ, ν > 0` with `ηI ≤ P(t) ≤ ρI` and
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ -νI` for all `t ≥ 0`.
DECISION: continuity on `[0, ∞)`, "bounded" is `‖A(t)‖₂ ≤ α` for some `α` and all `t ≥ 0`;
`P` differentiable within `[0, ∞)` with derivative `P'`; inequalities as quadratic forms. -/
private theorem isUniformlyExponentiallyStableLTV_iff_lyapunov (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A (Set.Ici 0))
    (hAb : ∃ α : ℝ, ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) :
    IsUniformlyExponentiallyStableLTV A ↔
      ∃ (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (η ρ ν : ℝ), 0 < η ∧ 0 < ρ ∧ 0 < ν ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧ (P t)ᵀ = P t ∧
          ∀ x : Fin n → ℝ, η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧
            x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2 ∧
            x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2 := by
  have hpc : IsPiecewiseContinuousOn (Set.Ici 0) A := isPiecewiseContinuousOn_of_continuousOn hA
  constructor
  · intro h
    obtain ⟨α, hα⟩ := hAb
    obtain ⟨M, μ, hM, hμ, hΦ⟩ :=
        (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hpc).1 h
    have hc := lyapunovLTV_converse A hA α hα M μ hM hμ hΦ (fun _ => 1) continuousOn_const
      (fun _ _ => Matrix.transpose_one) 1 1 one_pos one_pos
      (fun _ _ x => by simp only [lpNorm_two_sq_eq_dotProduct_self, one_mulVec, one_mul, le_refl,
        and_self])
    obtain ⟨-, ⟨P', -, hP'⟩, hsym, η, ρ, hη, hρ, hb⟩ := hc
    exact ⟨_, P', η, ρ, 1, hη, hρ, one_pos, fun t ht => ⟨(hP' t ht).1, (hsym t ht).1,
      fun x => ⟨(hb t ht x).1, (hb t ht x).2, by simpa using (hP' t ht).2.2 x⟩⟩⟩
  · rintro ⟨P, P', η, ρ, ν, hη, hρ, hν, h⟩
    exact (isUniformlyExponentiallyStableLTV_of_lyapunov A hpc P P' (fun t ht => (h t ht).1)
      (fun t ht => (h t ht).2.1) η ρ hη hρ
      (fun t ht x => ⟨((h t ht).2.2 x).1, ((h t ht).2.2 x).2.1⟩)
      ν hν (fun t ht x => ((h t ht).2.2 x).2.2)).1

open Polynomial (X C) in
/-- `l11:thm:robust` Let `A` be Hurwitz, `Q = Qᵀ > 0`, and `P > 0` solve `AᵀP + PA = -Q`. If
`β < β* = λ_min(Q)/(2λ_max(P))`, then for every piecewise continuous `F` with `‖F(t)‖₂ ≤ β` the
origin of `ẋ = (A + F(t))x` is uniformly exponentially stable, with
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-(ν/(2λ_max(P)))(t - t₀)}‖x(t₀)‖₂`,
`ν = λ_min(Q) - 2βλ_max(P) > 0`.
DECISION: `F` piecewise continuous on `[0, ∞)`, `‖F(t)‖₂ ≤ β` for `t ≥ 0`; `λ_min`, `λ_max` through
eigenvalue lists; `n ≥ 1` (for `n = 0` there are no eigenvalues and `ν > 0` fails); the bound for
every solution and all `t ≥ t₀ ≥ 0`. -/
private theorem isUniformlyExponentiallyStableLTV_const_add_of_lyapunov (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i)))
    (β : ℝ) (hβ : β < (⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) :
    0 < (⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i) ∧
    ∀ F : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn (Set.Ici 0) F →
      (∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) →
      IsUniformlyExponentiallyStableLTV (fun t => A + F t) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A + F t) x → ∀ t, t₀ ≤ t →
          lpNorm ℝ 2 (x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(((⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i)) / (2 * ⨆ i, lamP i)) * (t - t₀)) *
              lpNorm ℝ 2 (x t₀) := by
  have _ := hA
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ
  have hlpos := (definite_eigenvalue_test P hPs lamP hlamP).1.1 hP
  have hmin : 0 < ⨅ i, lamP i := ciInf_pos_of_forall_pos hn lamP hlpos
  have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
  have hν : 0 < (⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i) := by
    rw [lt_div_iff₀ (by positivity)] at hβ; linarith
  refine ⟨hν, fun F hF hFb => ?_⟩
  have hβ0 : 0 ≤ β := (opNorm_nonneg _ _).trans (hFb 0 le_rfl)
  have hpc : IsPiecewiseContinuousOn (Set.Ici 0) (fun t => A + F t) :=
    hF.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => A + X) (by fun_prop)
  have hPx : ∀ y z : Fin n → ℝ, y ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ y) := fun y z => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPs, dotProduct_comm]
  have hcross : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((F t)ᵀ * P + P * F t) *ᵥ x) ≤ 2 * β * (⨆ i, lamP i) * lpNorm ℝ 2 x ^ 2 := by
    intro t ht x
    set u := F t *ᵥ x with hu_def
    have hu : lpNorm ℝ 2 u ≤ β * lpNorm ℝ 2 x :=
      (le_opNorm _ _ _).trans
        (mul_le_mul_of_nonneg_right (hFb t ht) (apply_nonneg _ _))
    have hu2 : lpNorm ℝ 2 u ^ 2 ≤ β ^ 2 * lpNorm ℝ 2 x ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (apply_nonneg _ _) hu 2
    have e : x ⬝ᵥ (((F t)ᵀ * P + P * F t) *ᵥ x) = 2 * (u ⬝ᵥ (P *ᵥ x)) := by
      have e1 : x ⬝ᵥ ((F t)ᵀ *ᵥ (P *ᵥ x)) = u ⬝ᵥ (P *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_add, e1,
        hPx x u]
      ring
    rw [e]
    rcases hβ0.lt_or_eq with hβp | hβz
    · set w := u - β • x
      have hw : 0 ≤ w ⬝ᵥ (P *ᵥ w) :=
        (mul_nonneg hmin.le (sq_nonneg (lpNorm ℝ 2 w))).trans (hb w).1
      have hexp : w ⬝ᵥ (P *ᵥ w) =
          u ⬝ᵥ (P *ᵥ u) - 2 * β * (u ⬝ᵥ (P *ᵥ x)) + β ^ 2 * (x ⬝ᵥ (P *ᵥ x)) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [hPx x u]
        ring
      have h1 := (hb u).2
      have h2 := (hb x).2
      have hx0 := sq_nonneg (lpNorm ℝ 2 x)
      have h3 : 2 * β * (u ⬝ᵥ (P *ᵥ x)) ≤ 2 * β * (β * (⨆ i, lamP i) * lpNorm ℝ 2 x ^ 2) := by
        nlinarith
      nlinarith
    · subst hβz
      have : u = 0 := by
        rw [zero_mul] at hu
        exact (map_eq_zero_iff_eq_zero _).1 (le_antisymm hu (apply_nonneg _ _))
      rw [this]; simp
  have hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A + F t)ᵀ * P + P * (A + F t) + 0) *ᵥ x) ≤
        -((⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i)) * lpNorm ℝ 2 x ^ 2 := by
    intro t ht x
    have e : (A + F t)ᵀ * P + P * (A + F t) + 0 = -Q + ((F t)ᵀ * P + P * F t) := by
      rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_zero, ← hPQ]; abel
    rw [e, Matrix.add_mulVec, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg]
    have := (hbQ x).1
    have := hcross t ht x
    linarith
  exact isUniformlyExponentiallyStableLTV_of_lyapunov (fun t => A + F t) hpc (fun _ => P)
    (fun _ => 0) (fun t _ => hasDerivWithinAt_const _ _ _) (fun _ _ => hPs) _ _ hmin hmax
    (fun _ _ x => hb x) _ hν hdec

/-- `l11:thm:robustltv` Suppose the origin of `ẋ = A(t)x` is uniformly exponentially stable,
`‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}`, and `‖F(t)‖₂ ≤ β` for all `t`. Then the transition matrix
`Φ_F` of `ẋ = (A(t) + F(t))x` satisfies `‖Φ_F(t, t₀)‖₂ ≤ Me^{-(μ - Mβ)(t - t₀)}` for all
`t ≥ t₀ ≥ 0`, so the perturbed origin is uniformly exponentially stable whenever `β < μ/M`.
DECISION: `A`, `F` piecewise continuous on `[0, ∞)`; uniform exponential stability enters through
its `Φ`-bound with `M ≥ 1`, `μ > 0` (equivalent, l11:thm:ues); "for all `t`" is `t ≥ 0`. -/
private theorem isUniformlyExponentiallyStableLTV_add_of_stateTransitionMatrix_bound (A F : ℝ →
    Matrix (Fin n) (Fin
    n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (β : ℝ) (hβ : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) :
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix (fun s => A s + F s) t t₀) ≤
          M * Real.exp (-(μ - M * β) * (t - t₀))) ∧
    (β < μ / M → IsUniformlyExponentiallyStableLTV (fun s => A s + F s)) := by
  have _ := hμ
  have hβ0 : 0 ≤ β := (opNorm_nonneg _ _).trans (hβ 0 le_rfl)
  have hM0 : 0 < M := by linarith
  have hAF : IsPiecewiseContinuousOn (Set.Ici 0) (fun s => A s + F s) :=
    (hA.prodMk hF).comp (g := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      p.1 + p.2) (by fun_prop)
  have key : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∀ v : Fin n → ℝ,
      lpNorm ℝ 2 (stateTransitionMatrix (fun s => A s + F s) t t₀ *ᵥ v) ≤
        M * Real.exp (-(μ - M * β) * (t - t₀)) * lpNorm ℝ 2 v := by
    intro t₀ t ht₀ ht v
    set y : ℝ → Fin n → ℝ := fun s => stateTransitionMatrix (fun s => A s + F s) s t₀ *ᵥ
        v with hy_def
    have hy : IsLTVSolutionOn (Set.Ici t₀) (fun s => A s + F s) y :=
      isLTVSolutionOn_stateTransitionMatrix_mulVec_Ici hAF ht₀ v
    have hy0 : y t₀ = v := by simp [y, stateTransitionMatrix_self]
    have hsub : Set.Ici t₀ ⊆ Set.Ici 0 := Set.Ici_subset_Ici.2 ht₀
    have hyf : IsLTVForcedSolutionOn (Set.Ici t₀ ∩ Set.Ici t₀) A F y y := by
      rw [Set.inter_self]
      obtain ⟨hc, S, hS, hd⟩ := hy
      exact ⟨hc, S, hS, fun s hs hsS => by simpa [Matrix.add_mulVec] using hd s hs hsS⟩
    have hvoc := eq_stateTransitionMatrix_mulVec_add_integral_of_isLTVForcedSolutionOn (Set.Ici t₀)
        Set.ordConnected_Ici A F
      y (hA.mono hsub) (hF.mono hsub) (isPiecewiseContinuousOn_of_continuousOn hy.1) t₀
      Set.self_mem_Ici v y hyf hy0
    -- `‖y‖₂` is continuous on `[t₀, ∞)`
    have hny : ContinuousOn (fun s => lpNorm ℝ 2 (y s)) (Set.Ici t₀) :=
      (lpNorm ℝ 2 (n := Fin n)).continuous.comp_continuousOn hy.1
    set φ : ℝ → ℝ := fun s => Real.exp (μ * (s - t₀)) * lpNorm ℝ 2 (y s) with hφ_def
    have hφc : ContinuousOn φ (Set.Ici t₀) := (by fun_prop : Continuous fun s =>
      Real.exp (μ * (s - t₀))).continuousOn.mul hny
    -- the integral inequality `φ(s) ≤ M‖v‖₂ + Mβ ∫_{t₀}^s φ`
    have hint : ∀ s, t₀ ≤ s → φ s ≤ M * lpNorm ℝ 2 v + M * β * ∫ τ in t₀..s, φ τ := by
      intro s hs
      have hys := hvoc s hs hs
      have hsub' : Set.uIcc t₀ s ⊆ Set.Ici t₀ := by
        rw [Set.uIcc_of_le hs]; exact Set.Icc_subset_Ici_self
      have hgi : IntervalIntegrable (fun τ => M * Real.exp (-μ * (s - τ)) * β *
          lpNorm ℝ 2 (y τ)) volume t₀ s :=
        ContinuousOn.intervalIntegrable (((by fun_prop : Continuous fun τ =>
          M * Real.exp (-μ * (s - τ)) * β).continuousOn).mul (hny.mono hsub'))
      have hI := lpNorm_two_intervalIntegral_le hs (g := fun τ => stateTransitionMatrix A s τ *ᵥ
          (F τ *ᵥ y τ))
        (fun τ hτ => by
          rw [Matrix.mulVec_mulVec]
          refine (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_right ?_
            (apply_nonneg _ _))
          refine (opNorm_mul_le _ _ _).trans (mul_le_mul (hΦ τ s (ht₀.trans hτ.1) hτ.2)
            (hβ τ (ht₀.trans hτ.1)) (opNorm_nonneg _ _)
            (mul_nonneg hM0.le (Real.exp_pos _).le))) hgi
      have h1 : lpNorm ℝ 2 (y s) ≤ M * Real.exp (-μ * (s - t₀)) * lpNorm ℝ 2 v +
          ∫ τ in t₀..s, M * Real.exp (-μ * (s - τ)) * β * lpNorm ℝ 2 (y τ) := by
        rw [hys]
        refine (map_add_le_add _ _ _).trans (add_le_add ?_ hI)
        exact (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_right
          (hΦ t₀ s ht₀ hs) (apply_nonneg _ _))
      have he : 0 < Real.exp (μ * (s - t₀)) := Real.exp_pos _
      have h2 : Real.exp (μ * (s - t₀)) *
          (∫ τ in t₀..s, M * Real.exp (-μ * (s - τ)) * β * lpNorm ℝ 2 (y τ)) =
          M * β * ∫ τ in t₀..s, φ τ := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        simp only [hφ_def]
        have : Real.exp (μ * (s - t₀)) * Real.exp (-μ * (s - τ)) = Real.exp (μ * (τ - t₀)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (μ * (s - t₀)) * (M * Real.exp (-μ * (s - τ)) * β *
              lpNorm ℝ 2 (y τ))
            = M * β * ((Real.exp (μ * (s - t₀)) * Real.exp (-μ * (s - τ))) *
              lpNorm ℝ 2 (y τ)) := by ring
          _ = _ := by rw [this]
      have h3 : Real.exp (μ * (s - t₀)) * (M * Real.exp (-μ * (s - t₀)) * lpNorm ℝ 2 v) =
          M * lpNorm ℝ 2 v := by
        have : Real.exp (μ * (s - t₀)) * Real.exp (-μ * (s - t₀)) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = M * (Real.exp (μ * (s - t₀)) * Real.exp (-μ * (s - t₀))) *
              lpNorm ℝ 2 v := by ring
          _ = _ := by rw [this, mul_one]
      calc φ s = Real.exp (μ * (s - t₀)) * lpNorm ℝ 2 (y s) := rfl
        _ ≤ Real.exp (μ * (s - t₀)) * (M * Real.exp (-μ * (s - t₀)) * lpNorm ℝ 2 v +
            ∫ τ in t₀..s, M * Real.exp (-μ * (s - τ)) * β * lpNorm ℝ 2 (y τ)) :=
          mul_le_mul_of_nonneg_left h1 he.le
        _ = _ := by rw [mul_add, h2, h3]
    -- Grönwall: `H(s) = M‖v‖₂ + Mβ ∫_{t₀}^s φ ≤ M‖v‖₂ e^{Mβ(s - t₀)}`
    have hφp : IsPiecewiseContinuousOn (Set.Ici t₀) φ := isPiecewiseContinuousOn_of_continuousOn hφc
    obtain ⟨hGc, hGd⟩ := integral_pwc_local Set.ordConnected_Ici hφp (Set.self_mem_Ici (a := t₀))
    have hH := le_exp_mul_of_deriv_le_off (S := ∅) (k := -(M * β))
      (w := fun s => M * lpNorm ℝ 2 v + M * β * ∫ τ in t₀..s, φ τ)
      (w' := fun s => M * β * φ s) (by simp)
      (continuousOn_const.add (continuousOn_const.mul hGc))
      (fun s hs _ => ((hGd s hs (hφc s hs)).const_mul (M * β)).const_add _)
      (fun s hs _ => by
        have := hint s hs
        have hMβ : 0 ≤ M * β := mul_nonneg hM0.le hβ0
        rw [neg_neg]
        exact mul_le_mul_of_nonneg_left this hMβ) t ht
    simp only [intervalIntegral.integral_same, mul_zero, add_zero, neg_neg] at hH
    have hφt := (hint t ht).trans hH
    have hyt : lpNorm ℝ 2 (y t) = Real.exp (-μ * (t - t₀)) * φ t := by
      simp only [hφ_def, ← mul_assoc, ← Real.exp_add]
      rw [show -μ * (t - t₀) + μ * (t - t₀) = 0 by ring, Real.exp_zero, one_mul]
    calc lpNorm ℝ 2 (y t) = Real.exp (-μ * (t - t₀)) * φ t := hyt
      _ ≤ Real.exp (-μ * (t - t₀)) * (Real.exp (M * β * (t - t₀)) * (M * lpNorm ℝ 2 v)) :=
          mul_le_mul_of_nonneg_left hφt (Real.exp_pos _).le
      _ = M * (Real.exp (-μ * (t - t₀)) * Real.exp (M * β * (t - t₀))) * lpNorm ℝ 2 v := by
          ring
      _ = _ := by rw [← Real.exp_add]; congr 3; ring
  have hb : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix (fun s => A s + F s) t t₀) ≤
          M * Real.exp (-(μ - M * β) * (t - t₀)) :=
    fun t₀ t ht₀ ht => opNorm_le_bound _ _ (mul_nonneg hM0.le (Real.exp_pos _).le)
      (key t₀ t ht₀ ht)
  refine ⟨hb, fun hlt => ?_⟩
  have hpos : 0 < μ - M * β := by
    rw [lt_div_iff₀ hM0] at hlt; linarith
  exact (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix _ hAF).2 ⟨M, μ - M * β, hM,
      hpos, hb⟩

/-- `l11:pro:periodicuniform` Let `ẋ = A(t)x` be `T`-periodic. If the origin is stable, it is
uniformly stable; if it is asymptotically stable, it is uniformly asymptotically stable, hence
uniformly exponentially stable.
DECISION: `T`-periodic is the approved `IsPeriodicLTV A T` (Ch. 8). -/
private theorem isUniformlyStableLTV_of_isPeriodicLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    (IsLyapunovStableLTV A → IsUniformlyStableLTV A) ∧
    (IsAsymptoticallyStableLTV A →
      IsUniformlyAsymptoticallyStableLTV A ∧ IsUniformlyExponentiallyStableLTV A) := by
  have hsh := stateTransitionMatrix_add_add_of_isPeriodicLTV A T hA
  obtain ⟨hT, hApc, -⟩ := hA
  have hA0 : IsPiecewiseContinuousOn (Set.Ici 0) A := hApc.mono (Set.subset_univ _)
  have hshk : ∀ k : ℕ, ∀ t τ : ℝ, stateTransitionMatrix A (t + k * T) (τ + k * T) =
      stateTransitionMatrix A t τ := by
    intro k
    induction k with
    | zero => intro t τ; simp
    | succ k ih =>
      intro t τ
      rw [show t + ((k + 1 : ℕ) : ℝ) * T = (t + k * T) + T by push_cast; ring,
        show τ + ((k + 1 : ℕ) : ℝ) * T = (τ + k * T) + T by push_cast; ring, hsh, ih]
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Set.Icc 0 T, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 s) ≤ C :=
      by
    have hc : ContinuousOn (fun s => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 s))
        (Set.Icc 0 T) :=
      (lpNorm ℝ 2).continuous_opNorm.comp_continuousOn
          (((continuousOn_stateTransitionMatrix_snd Set.ordConnected_univ
              (hApc.locallyIntegrableOn Set.ordConnected_univ) (Set.mem_univ 0))).mono
        (Set.subset_univ _))
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨C, fun s hs => hC ⟨s, hs, rfl⟩⟩
  have hC0 : 0 ≤ C := (opNorm_nonneg _ _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  have hred : ∀ t₀ t : ℝ, 0 ≤ t₀ → ∃ s ∈ Set.Icc 0 T, ∃ k : ℕ, s = t₀ - k * T ∧
      stateTransitionMatrix A t t₀ = stateTransitionMatrix A (t - k * T) 0 *
          stateTransitionMatrix A 0 s := by
    intro t₀ t ht₀
    have hk1 : (⌊t₀ / T⌋₊ : ℝ) * T ≤ t₀ := by
      have := Nat.floor_le (div_nonneg ht₀ hT.le)
      rwa [le_div_iff₀ hT] at this
    have hk2 : t₀ < (⌊t₀ / T⌋₊ + 1) * T := by
      have := Nat.lt_floor_add_one (t₀ / T)
      rwa [div_lt_iff₀ hT] at this
    refine ⟨t₀ - ⌊t₀ / T⌋₊ * T, ⟨by linarith, by linarith⟩, ⌊t₀ / T⌋₊, rfl, ?_⟩
    rw [stateTransitionMatrix_mul
        (hApc.intervalIntegrable
            (Set.ordConnected_univ.uIcc_subset (Set.mem_univ _) (Set.mem_univ _)))
                (hApc.intervalIntegrable
                    (Set.ordConnected_univ.uIcc_subset (Set.mem_univ _) (Set.mem_univ _))),
                        ← hshk ⌊t₀ / T⌋₊ (t - ⌊t₀ / T⌋₊ * T) (t₀ - ⌊t₀ / T⌋₊ * T),
      sub_add_cancel, sub_add_cancel]
  have hUS : IsLyapunovStableLTV A → IsUniformlyStableLTV A := by
    intro hs
    obtain ⟨γ₀, hγ₀⟩ := (isLyapunovStableLTV_iff_stateTransitionMatrix_bounded A hA0).1 hs 0 le_rfl
    refine (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA0).1.2 ⟨γ₀ * C,
        fun t₀ t ht₀ ht => ?_⟩
    obtain ⟨s, hs, k, hsk, he⟩ := hred t₀ t ht₀
    rw [he]
    exact (opNorm_mul_le _ _ _).trans (mul_le_mul (hγ₀ _ (by linarith [hs.1]))
      (hC s hs) (opNorm_nonneg _ _) ((opNorm_nonneg _ _).trans (hγ₀ 0 le_rfl)))
  refine ⟨hUS, fun has => ?_⟩
  have hus := hUS has.1
  have hues : IsUniformlyExponentiallyStableLTV A := by
    obtain ⟨γ, hγ⟩ := (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA0).1.1 hus
    have ht0 := ((isAsymptoticallyStableLTV_iff_stateTransitionMatrix_tendsto A hA0).1 has).2 0
        le_rfl
    have hlim : Tendsto (fun t => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t 0)) atTop (𝓝 0) :=
        by
      simpa only [Function.comp_def, opNorm_zero] using
        ((lpNorm ℝ 2).continuous_opNorm.tendsto 0).comp ht0
    have hε : (0 : ℝ) < 1 / (2 * (C + 1)) := div_pos one_pos (by linarith)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
    have hR1 : 0 < max R 0 + 1 := by linarith [le_max_right R 0]
    have hh : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + (max R 0 + 1) ≤ t →
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        1 / 2 := by
      intro t₀ t ht₀ ht
      obtain ⟨s, hs, k, hsk, he⟩ := hred t₀ t ht₀
      rw [he]
      have h1 : (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t - k * T) 0) ≤ 1 / (2 * (C + 1)) :=
        (hR _ (by linarith [le_max_left R 0, hs.1])).le
      calc _ ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t - k * T) 0) *
          (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 s) :=
          opNorm_mul_le _ _ _
        _ ≤ 1 / (2 * (C + 1)) * C := mul_le_mul h1 (hC s hs) (opNorm_nonneg _ _) hε.le
        _ ≤ 1 / 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
    have hb := stateTransitionMatrix_exp_bound_of_half hA0 hR1 hγ hh
    rw [isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA0]
    exact ⟨max (2 * γ) 1, Real.log 2 / (max R 0 + 1), le_max_right _ _,
      div_pos (Real.log_pos one_lt_two) hR1, fun t₀ t ht₀ ht => (hb t₀ t ht₀ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩
  exact ⟨(isUniformlyAsymptoticallyStableLTV_iff_exponential A hA0).2 hues, hues⟩

/-- Helper (l11:thm:periodic): `Φ(r + kT, 0) = Φ(r, 0)Mᵏ`. -/
lemma stateTransitionMatrix_add_mul
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (r : ℝ) (k : ℕ) : stateTransitionMatrix A (r + k * T) 0 = stateTransitionMatrix A r 0 *
        monodromy A T ^ k := by
  have h := stateTransitionMatrix_add_nat_mul_of_isPeriodicLTV A T hA r 0 k
  rw [zero_add] at h
  exact h

/-- Helper (l11:thm:periodic): for `x ≥ 0` there is `k` with `kT ≤ x < (k + 1)T`. -/
lemma exists_nat_mul_le {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x) :
    ∃ k : ℕ, (k : ℝ) * T ≤ x ∧ x < (k + 1) * T := by
  refine ⟨⌊x / T⌋₊, ?_, ?_⟩
  · have := Nat.floor_le (div_nonneg hx hT.le)
    rwa [le_div_iff₀ hT] at this
  · have := Nat.lt_floor_add_one (x / T)
    rwa [div_lt_iff₀ hT] at this

/-- Helper (l11:thm:periodic): `‖Φ(t, t₀)‖₂ ≤ K‖Mʲ‖₂` with `t - t₀ < (j + 1)T`, uniformly in
`t ≥ t₀ ≥ 0`. -/
lemma periodic_decomp (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → ∃ j : ℕ, t - t₀ < (j + 1) * T ∧
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ K *
          (lpNorm ℝ 2).opNorm (monodromy A T ^ j) := by
  have hsh := stateTransitionMatrix_add_add_of_isPeriodicLTV A T hA
  have hadd := stateTransitionMatrix_add_mul A T hA
  obtain ⟨hT, hApc, -⟩ := hA
  have hshk : ∀ k : ℕ, ∀ t τ : ℝ, stateTransitionMatrix A (t + k * T) (τ + k * T) =
      stateTransitionMatrix A t τ := by
    intro k
    induction k with
    | zero => intro t τ; simp
    | succ k ih =>
      intro t τ
      rw [show t + ((k + 1 : ℕ) : ℝ) * T = (t + k * T) + T by push_cast; ring,
        show τ + ((k + 1 : ℕ) : ℝ) * T = (τ + k * T) + T by push_cast; ring, hsh, ih]
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ∈ Set.Icc 0 T, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 s) ≤ C :=
      by
    have hc : ContinuousOn (fun s => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 s))
        (Set.Icc 0 T) :=
      (lpNorm ℝ 2).continuous_opNorm.comp_continuousOn
          (((continuousOn_stateTransitionMatrix_snd Set.ordConnected_univ
              (hApc.locallyIntegrableOn Set.ordConnected_univ) (Set.mem_univ 0))).mono
        (Set.subset_univ _))
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨C, fun s hs => hC ⟨s, hs, rfl⟩⟩
  obtain ⟨C1, hC1⟩ : ∃ C, ∀ s ∈ Set.Icc 0 T, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A s 0) ≤
      C := by
    have hY := stateTransitionMatrix_isLTVMatSolutionOn Set.ordConnected_univ hApc
        (Set.mem_univ (0 : ℝ))
    have hc : ContinuousOn (fun s => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A s 0))
        (Set.Icc 0 T) :=
      (lpNorm ℝ 2).continuous_opNorm.comp_continuousOn ((continuousOn_pi.2 fun i =>
          continuousOn_pi.2 fun j =>
        (continuous_apply i).comp_continuousOn (hY j).1).mono (Set.subset_univ _))
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
    exact ⟨C, fun s hs => hC ⟨s, hs, rfl⟩⟩
  have hC0 : 0 ≤ C := (opNorm_nonneg _ _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  have hC10 : 0 ≤ C1 := (opNorm_nonneg _ _).trans (hC1 0 ⟨le_rfl, hT.le⟩)
  refine ⟨C1 * C, mul_nonneg hC10 hC0, fun t₀ t ht₀ ht => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_mul_le hT ht₀
  obtain ⟨j, hj1, hj2⟩ := exists_nat_mul_le hT (by linarith : 0 ≤ t - k * T)
  have e1 : stateTransitionMatrix A t t₀ = stateTransitionMatrix A (t - k * T) 0 *
      stateTransitionMatrix A 0 (t₀ - k * T) := by
    have h := hshk k (t - k * T) (t₀ - k * T)
    rw [sub_add_cancel, sub_add_cancel] at h
    rw [h, stateTransitionMatrix_mul
        (hApc.intervalIntegrable
            (Set.ordConnected_univ.uIcc_subset (Set.mem_univ _) (Set.mem_univ _)))
                (hApc.intervalIntegrable
                    (Set.ordConnected_univ.uIcc_subset (Set.mem_univ _) (Set.mem_univ _)))]
  have e2 : stateTransitionMatrix A (t - k * T) 0 = stateTransitionMatrix A (t - k * T - j * T) 0 *
      monodromy A T ^ j := by
    have h := hadd (t - k * T - j * T) j
    rw [sub_add_cancel] at h
    exact h
  refine ⟨j, by linarith, ?_⟩
  rw [e1, e2]
  calc (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t - k * T - j * T) 0 * monodromy A T ^ j *
      stateTransitionMatrix A 0 (t₀ - k * T))
      ≤ (lpNorm ℝ 2).opNorm (stateTransitionMatrix A (t - k * T - j * T) 0 * monodromy A T ^ j) *
          (lpNorm ℝ 2).opNorm (stateTransitionMatrix A 0 (t₀ - k * T)) := opNorm_mul_le _ _ _
    _ ≤ C1 * (lpNorm ℝ 2).opNorm (monodromy A T ^ j) * C :=
        mul_le_mul ((opNorm_mul_le _ _ _).trans (mul_le_mul_of_nonneg_right
          (hC1 _ ⟨by linarith, by linarith⟩) (opNorm_nonneg _ _)))
          (hC _ ⟨by linarith, by linarith⟩) (opNorm_nonneg _ _)
          (mul_nonneg hC10 (opNorm_nonneg _ _))
    _ = C1 * C * (lpNorm ℝ 2).opNorm (monodromy A T ^ j) := by ring

/-- Helper (l11:thm:periodic): `x(t + 1) = Mx(t)` is stable iff the powers `Mᵏ` are bounded. -/
lemma lyapunovStableDT_iff_bounded (M : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => M *ᵥ y) Set.univ ↔ ∃ B, ∀ k : ℕ, (lpNorm ℝ 2).opNorm (M ^ k) ≤ B :=
  (isLyapunovStableDT_linear_iff_pow_bounded M).trans
    ⟨fun ⟨B, hB⟩ => ⟨n * |B|, fun k => by
      simpa only [Fintype.card_fin] using opNorm_lpNorm_two_le_card_mul (𝕜 := ℝ)
        fun i j => (hB k i j).trans (le_abs_self B)⟩,
    fun ⟨B, hB⟩ => ⟨B, fun k i j => (norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j).trans (hB k)⟩⟩

/-- `l11:thm:periodic` Let `ẋ = A(t)x` be `T`-periodic with monodromy `M = Φ(T, 0)` and Floquet
multipliers `μ₁, …, μₙ`. (i) The origin is uniformly exponentially stable iff `|μᵢ| < 1` for every
`i`. (ii) It is uniformly stable iff `|μᵢ| ≤ 1` for every `i` and every multiplier with
`|μᵢ| = 1` is a semisimple eigenvalue of `M`. (iii) Otherwise the origin is unstable.
DECISION: the multipliers are `spectrum ℂ (complexify M)` (`conv-floquet`); (i) is the approved
`IsSchur M`; "otherwise" is the negation of the condition in (ii), and "unstable" is
`¬ IsLyapunovStableLTV`.
The proof applies the eigenvalue criteria of `l10:thm:dtmain` to the powers `Mᵏ`. -/
private theorem isPeriodicLTV_stability_iff_monodromy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    (IsUniformlyExponentiallyStableLTV A ↔ IsSchur (monodromy A T)) ∧
    (IsUniformlyStableLTV A ↔
      (∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (complexify (monodromy A T)) μ) ∧
    (¬ ((∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (complexify (monodromy A T)) μ) → ¬ IsLyapunovStableLTV A) := by
  have hA0 : IsPiecewiseContinuousOn (Set.Ici 0) A := hA.2.1.mono (Set.subset_univ _)
  have hT := hA.1
  obtain ⟨K, hK0, hK⟩ := periodic_decomp A T hA
  have hpow : ∀ k : ℕ, stateTransitionMatrix A (k * T) 0 = monodromy A T ^ k := fun k => by
    have h := stateTransitionMatrix_add_mul A T hA 0 k
    rwa [zero_add, stateTransitionMatrix_self, Matrix.one_mul] at h
  have hkT : ∀ k : ℕ, 0 ≤ (k : ℝ) * T := fun k => by positivity
  have hbdd : ∀ B : ℝ, (∀ k : ℕ, (lpNorm ℝ 2).opNorm (monodromy A T ^ k) ≤ B) →
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ K * B := by
    intro B hB t₀ t ht₀ ht
    obtain ⟨j, -, hj⟩ := hK t₀ t ht₀ ht
    exact hj.trans (mul_le_mul_of_nonneg_left (hB j) hK0)
  have hUS : IsUniformlyStableLTV A ↔ ∃ B, ∀ k : ℕ, (lpNorm ℝ 2).opNorm (monodromy A T ^ k) ≤
      B := by
    rw [(isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA0).1]
    constructor
    · rintro ⟨γ, hγ⟩
      exact ⟨γ, fun k => by rw [← hpow k]; exact hγ 0 _ le_rfl (hkT k)⟩
    · rintro ⟨B, hB⟩
      exact ⟨K * B, hbdd B hB⟩
  have hii := (hUS.trans (lyapunovStableDT_iff_bounded _).symm).trans
    (isLyapunovStableDT_linear_iff _)
  refine ⟨?_, hii, fun hn hL => hn (hii.1 ((isUniformlyStableLTV_of_isPeriodicLTV A T hA).1 hL))⟩
  have hout : Tendsto (fun k : ℕ => (lpNorm ℝ 2).opNorm (monodromy A T ^ k)) atTop (𝓝 0) ↔
      ∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ < 1 :=
    ⟨spectrum_lt_one_of_tendsto_opNorm_two_pow _, fun h => by
      obtain ⟨M, ρ, -, hρ0, hρ1, hM⟩ := opNorm_two_pow_le_of_spectrum_lt_one _ h
      exact squeeze_zero (fun _ => opNorm_nonneg _ _) hM
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul M)⟩
  rw [isSchur_iff_forall_mem_spectrum]
  refine Iff.trans ?_ hout
  constructor
  · intro h
    obtain ⟨M', μ, -, hμ, hb⟩ :=
        (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA0).1 h
    have h1 : Tendsto (fun k : ℕ => -μ * ((k : ℝ) * T - 0)) atTop atBot := by
      simp only [sub_zero]
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const hT).const_mul_atTop_of_neg (by linarith)
    have hlim := (Real.tendsto_exp_atBot.comp h1).const_mul M'
    rw [mul_zero] at hlim
    exact squeeze_zero (fun k => opNorm_nonneg _ _)
      (fun k => by rw [← hpow k]; exact hb 0 _ le_rfl (hkT k)) hlim
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove_range
    have hB' : ∀ k : ℕ, (lpNorm ℝ 2).opNorm (monodromy A T ^ k) ≤ B := fun k => hB ⟨k, rfl⟩
    have hε : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
    have hNT : (0 : ℝ) < (N + 1) * T := by positivity
    have hh : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ + (N + 1) * T ≤ t →
        (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        1 / 2 := by
      intro t₀ t ht₀ ht
      obtain ⟨j, hj1, hj⟩ := hK t₀ t ht₀ (by linarith)
      have hjN : N ≤ j := by
        have h2 : ((N : ℝ) + 1) * T < (j + 1) * T := by linarith
        have h3 := lt_of_mul_lt_mul_right h2 hT.le
        have h4 : (N : ℝ) < j := by linarith
        exact (Nat.cast_lt.1 h4).le
      calc _ ≤ K * (lpNorm ℝ 2).opNorm (monodromy A T ^ j) := hj
        _ ≤ K * (1 / (2 * (K + 1))) := mul_le_mul_of_nonneg_left (hN j hjN).le hK0
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have hb := stateTransitionMatrix_exp_bound_of_half hA0 hNT (hbdd B hB') hh
    exact (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA0).2
        ⟨max (2 * (K * B)) 1,
      Real.log 2 / ((N + 1) * T), le_max_right _ _, div_pos (Real.log_pos one_lt_two) hNT,
      fun t₀ t ht₀ ht => (hb t₀ t ht₀ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)⟩

/-- Helper (l11:thm:dtlyapunov): `xᵀ(AᵀP₁A - P)x = (Ax)ᵀP₁(Ax) - xᵀPx`. -/
theorem dotProduct_dtLyapunov (A P₁ P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * P₁ * A - P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P₁ *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]

/-- Helper (l11:thm:dtlyapunov): if `xᵀ(A(t)ᵀP(t+1)A(t) - P(t))x ≤ -k xᵀP(t)x` with
`ηI ≤ P ≤ ρI` and `k ≤ 1`, every solution satisfies `‖x(t)‖₂² ≤ (ρ/η)(1 - k)^{t - t₀}‖x(t₀)‖₂²`. -/
theorem dtLyapunov_sq_bound (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ) (hη : 0 < η)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤
          ρ * lpNorm ℝ 2 x ^ 2) (k : ℝ) (hk : k ≤ 1)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -k * (x ⬝ᵥ (P t *ᵥ x)))
    (t₀ : ℤ) (x : ℤ → Fin n → ℝ) (ht₀ : 0 ≤ t₀) (hx : ∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) :
    ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ^ 2 ≤
        ρ / η * (1 - k) ^ (t - t₀).toNat * lpNorm ℝ 2 (x t₀) ^ 2 := by
  have hV : ∀ t, t₀ ≤ t → x t ⬝ᵥ (P t *ᵥ x t) ≤
      (1 - k) ^ (t - t₀).toNat * (x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀)) := by
    refine int_induction_from (by simp) fun t ht ih => ?_
    have e : x (t + 1) ⬝ᵥ (P (t + 1) *ᵥ x (t + 1)) =
        x t ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x t) + x t ⬝ᵥ (P t *ᵥ x t) := by
      rw [hx t ht, dotProduct_dtLyapunov]; ring
    have hn : (t + 1 - t₀).toNat = (t - t₀).toNat + 1 := by omega
    rw [e, hn, pow_succ]
    have := hdec t (ht₀.trans ht) (x t)
    calc _ ≤ (1 - k) * (x t ⬝ᵥ (P t *ᵥ x t)) := by linarith
      _ ≤ (1 - k) * ((1 - k) ^ (t - t₀).toNat * (x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀))) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring
  intro t ht
  have h1 := (hPb t (ht₀.trans ht) (x t)).1
  have h2 := (hPb t₀ ht₀ (x t₀)).2
  have hp : 0 ≤ (1 - k) ^ (t - t₀).toNat := pow_nonneg (by linarith) _
  have := hV t ht
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hη]
  nlinarith

/-- `l11:thm:dtlyapunov` (part: (i)) Let `P(t)`, `t ≥ 0`, be symmetric with `ηI ≤ P(t) ≤ ρI`. If
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ 0` for all `t`, the origin of `x(t + 1) = A(t)x(t)` is uniformly stable
with `γ = √(ρ/η)`.
DECISION: `η, ρ > 0` (as in l11:def:ubpd; the theorem does not say so, and `√(ρ/η)` needs it);
"for all `t`" is every integer `t ≥ 0`; matrix inequalities as quadratic forms. -/
private theorem isUniformlyStableDTLTV_of_lyapunov (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η)
    (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ 0) :
    IsUniformlyStableDTLTV A ∧
    ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (dtSTM A t t₀) ≤ Real.sqrt (ρ / η) := by
  have _ := hPs
  have hb : ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (dtSTM A t t₀) ≤
      Real.sqrt (ρ / η) := by
    intro t₀ t ht₀ ht
    refine opNorm_le_bound _ _ (Real.sqrt_nonneg _) fun v => ?_
    have h := dtLyapunov_sq_bound A P η ρ hη hPb 0 zero_le_one
      (fun t ht x => by simpa using hdec t ht x) t₀ (fun s => dtSTM A s t₀ *ᵥ v) ht₀
      (fun s hs => by rw [dtSTM_succ A hs, ← Matrix.mulVec_mulVec]) t ht
    simp only [sub_zero, one_pow, mul_one, dtSTM_self, Matrix.one_mulVec] at h
    rwa [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (div_nonneg hρ.le hη.le)]
  exact ⟨⟨_, hb⟩, hb⟩

/-- `l11:thm:dtlyapunov` (part: (ii)) With `P` as in part (i), if there is `ν > 0` with
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ -νI` for all `t`, then `ν ≤ ρ` and the origin is uniformly
exponentially stable, with `‖x(t)‖₂ ≤ √(ρ/η)(1 - ν/ρ)^{(t - t₀)/2}‖x(t₀)‖₂`.
DECISION: as part (i); `n ≥ 1` (for `n = 0` the hypothesis holds for every `ν` and `ν ≤ ρ` fails);
the bound for every solution from `t₀ ≥ 0` and all `t ≥ t₀`, with a real power. -/
private theorem isUniformlyExponentiallyStableDTLTV_of_lyapunov (hn : 0 < n)
    (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    ν ≤ ρ ∧ IsUniformlyExponentiallyStableDTLTV A ∧
    ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤
        Real.sqrt (ρ / η) * (1 - ν / ρ) ^ (((t - t₀ : ℤ) : ℝ) / 2) * lpNorm ℝ 2 (x t₀) := by
  have _ := hPs
  -- `ν ≤ ρ`, from the decrease condition at `t = 0` and a unit vector
  have hνρ : ν ≤ ρ := by
    set e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he : lpNorm ℝ 2 e ^ 2 = 1 := by simp [e]
    have h1 := hdec 0 le_rfl e
    rw [dotProduct_dtLyapunov] at h1
    have h2 := (hPb (0 + 1) (by norm_num) (A 0 *ᵥ e)).1
    have h3 := (hPb 0 le_rfl e).2
    have h4 := sq_nonneg (lpNorm ℝ 2 (A 0 *ᵥ e))
    rw [he] at h1 h3
    nlinarith
  have hk : ν / ρ ≤ 1 := (div_le_one hρ).2 hνρ
  have hθ0 : 0 ≤ 1 - ν / ρ := by linarith
  -- the trajectory bound with a natural exponent
  have hnat : ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤
        Real.sqrt (ρ / η) * Real.sqrt (1 - ν / ρ) ^ (t - t₀).toNat * lpNorm ℝ 2 (x t₀) := by
    intro t₀ x ht₀ hx t ht
    have h := dtLyapunov_sq_bound A P η ρ hη hPb (ν / ρ) hk (fun t ht x => by
      have h1 := hdec t ht x
      have h2 := (hPb t ht x).2
      have h3 : ν / ρ * (x ⬝ᵥ (P t *ᵥ x)) ≤ ν * lpNorm ℝ 2 x ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ]; nlinarith
      linarith) t₀ x ht₀ hx t ht
    rwa [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hρ.le hη.le), ← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hθ0]
  have hθ1 : Real.sqrt (1 - ν / ρ) < 1 :=
    (Real.sqrt_lt_sqrt hθ0 (by linarith [div_pos hν hρ])).trans_eq Real.sqrt_one
  refine ⟨hνρ, ⟨max (Real.sqrt (ρ / η)) 1, max (Real.sqrt (1 - ν / ρ)) (1 / 2), le_max_right _ _,
    lt_max_of_lt_right (by norm_num), max_lt hθ1 (by norm_num), fun t₀ t ht₀ ht => ?_⟩,
    fun t₀ x ht₀ hx t ht => ?_⟩
  · refine opNorm_le_bound _ _ (by positivity) fun v => ?_
    have h := hnat t₀ (fun s => dtSTM A s t₀ *ᵥ v) ht₀
      (fun s hs => by rw [dtSTM_succ A hs, ← Matrix.mulVec_mulVec]) t ht
    simp only [dtSTM_self, Matrix.one_mulVec] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
    have hz : max (Real.sqrt (1 - ν / ρ)) (1 / 2) ^ (t - t₀) =
        max (Real.sqrt (1 - ν / ρ)) (1 / 2) ^ (t - t₀).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hz]
    gcongr
    · exact le_max_left _ _
    · exact le_max_left _ _
  · refine (hnat t₀ x ht₀ hx t ht).trans (le_of_eq ?_)
    have hm : ((t - t₀ : ℤ) : ℝ) = (((t - t₀).toNat : ℕ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    congr 2
    rw [hm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ0]
    congr 1
    ring

end S8

section PartsA

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm

variable {n : ℕ}

/-! ## The chapter 11 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- Uniform stability through the transition matrix
/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly stable iff
there is one constant `γ` with `‖Φ(t, t₀)‖₂ ≤ γ` for all `t ≥ t₀ ≥ 0`. ControlLib's
`uniformlyStable_iff_uniformlyBoundedStateTransition` assumes `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.1. -/
@[blueprint "thm:isUniformlyStableLTV-iff-opNorm-two-stateTransitionMatrix-le"
  (title := "Uniform stability through the transition matrix")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x =
        A(t)x$ is uniformly
    stable (\cref{def:isUniformlyStableLTV}) if and only if there is a constant $\gamma$ with
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \gamma \qquad\text{for all } t \ge t_0 \ge 0
    \]
    (\cref{def:vectorNorm-opNorm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.1(ii).
  -/)
  (proof := /-- ($\Leftarrow$) Every solution on $[t_0, \infty)$ is
    $x(t) = \Phi(t, t_0)x(t_0)$, so
    $\lVert x(t)\rVert_2 \le \lVert \Phi(t, t_0)\rVert_2\lVert x(t_0)\rVert_2
    \le \max(\gamma, 1)\lVert x(t_0)\rVert_2$, and given $\varepsilon > 0$ the choice
    $\delta = \varepsilon/\max(\gamma, 1)$ works for every $t_0 \ge 0$.

    ($\Rightarrow$) Let $\delta$ be the number that uniform stability attaches to
    $\varepsilon = 1$. For $t_0 \ge 0$ and $v$ with $\lVert v\rVert_2 \le \delta$, the function
    $t \mapsto \Phi(t, t_0)v$ is a solution on $[t_0, \infty)$ with initial value $v$, so
    $\lVert \Phi(t, t_0)v\rVert_2 \le 1$ for $t \ge t_0$. Scaling gives
    $\lVert \Phi(t, t_0)\rVert_2 \le 1/\delta$ for all $t \ge t_0 \ge 0$, and
    $\gamma = 1/\delta$ does not depend on $t_0$. -/)]
theorem isUniformlyStableLTV_iff_opNorm_two_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyStableLTV A ↔
      ∃ γ : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
          γ :=
  (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA).1

-- A uniform bound on the transition matrix bounds every solution
/-- For `A` piecewise continuous on `[0, ∞)`, if `‖Φ(t, t₀)‖₂ ≤ γ` for all `t ≥ t₀ ≥ 0`, then
every solution of `ẋ = A(t)x` on `[t₀, ∞)`, `t₀ ≥ 0`, satisfies `‖x(t)‖₂ ≤ γ‖x(t₀)‖₂` for all
`t ≥ t₀`. ControlLib has no such statement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.1. -/
@[blueprint "thm:lpNorm-two-ltvSolution-le-mul-of-opNorm-two-stateTransitionMatrix-le"
  (title := "A uniform bound on Φ bounds every solution")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}),
        and let $\gamma \in \mathbb{R}$ with
    $\lVert \Phi(t, t_0)\rVert_2 \le \gamma$ for all $t \ge t_0 \ge 0$
    (\cref{def:vectorNorm-opNorm}).
    Then for every $t_0 \ge 0$, every solution $x$ of $\dot x = A(t)x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le \gamma\,\lVert x(t_0)\rVert_2 \qquad\text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.1(ii).
  -/)
  (proof := /-- Every solution on $[t_0, \infty)$ is $x(t) = \Phi(t, t_0)x(t_0)$, so
    \[
    \lVert x(t)\rVert_2 = \lVert \Phi(t, t_0)x(t_0)\rVert_2
    \le \lVert \Phi(t, t_0)\rVert_2\,\lVert x(t_0)\rVert_2 \le \gamma\,\lVert x(t_0)\rVert_2 .
    \] -/)]
theorem lpNorm_two_ltvSolution_le_mul_of_opNorm_two_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (γ : ℝ)
    (hγ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤ γ) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤ γ * lpNorm ℝ 2 (x t₀) :=
  (isUniformlyStableLTV_iff_stateTransitionMatrix_bounded A hA).2 γ hγ

-- Uniform exponential stability through the transition matrix
/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly
exponentially stable iff there are `M ≥ 1` and `μ > 0` with `‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` for
all `t ≥ t₀ ≥ 0`. ControlLib's `globallyExponentiallyStable_iff_decayingStateTransition` assumes
`A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.2. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le"
  (title := "Exponential stability via Φ")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x =
        A(t)x$ is uniformly
    exponentially stable (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if there
    are $M \ge 1$ and $\mu > 0$ with
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le Me^{-\mu(t - t_0)} \qquad\text{for all } t \ge t_0 \ge 0
    \]
    (\cref{def:vectorNorm-opNorm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.2.
  -/)
  (proof := /-- ($\Leftarrow$) Every solution on $[t_0, \infty)$ is
    $x(t) = \Phi(t, t_0)x(t_0)$, so
    $\lVert x(t)\rVert_2 \le \lVert \Phi(t, t_0)\rVert_2\lVert x(t_0)\rVert_2
    \le Me^{-\mu(t - t_0)}\lVert x(t_0)\rVert_2$.

    ($\Rightarrow$) For every $v$, $t \mapsto \Phi(t, t_0)v$ is a solution on $[t_0, \infty)$
    with initial value $v$, so the definition gives
    $\lVert \Phi(t, t_0)v\rVert_2 \le Me^{-\mu(t - t_0)}\lVert v\rVert_2$; taking the supremum
    over $v \ne 0$ gives the bound on $\lVert \Phi(t, t_0)\rVert_2$ with the same $M$ and
    $\mu$. -/)]
theorem isUniformlyExponentiallyStableLTV_iff_opNorm_two_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ M ≥ (1 : ℝ), ∃ μ > (0 : ℝ),
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
          M * Real.exp (-μ * (t - t₀)) :=
  (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix A hA).trans
    ⟨fun ⟨M, μ, hM, hμ, h⟩ => ⟨M, hM, μ, hμ, h⟩, fun ⟨M, hM, μ, hμ, h⟩ => ⟨M, μ, hM, hμ, h⟩⟩

-- Uniform exponential stability: any constant M will do
/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly
exponentially stable iff there are `M` and `μ > 0` with `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` for all
`t ≥ τ ≥ 0`: the condition `M ≥ 1` of Theorem 11.2 may be dropped. This is the form chapter 12
uses. ControlLib's `globallyExponentiallyStable_iff_decayingStateTransition` (with `k > 0`)
assumes `A` continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.2. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-exists-opNorm-two-stateTransitionMatrix-le"
  (title := "Exponential stability via Φ, any constant")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of $\dot x =
        A(t)x$ is uniformly
    exponentially stable (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if there
    are $M \in \mathbb{R}$ and $\mu > 0$ with
    \[
    \lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)} \qquad\text{for all } t \ge \tau \ge 0
    \]
    (\cref{def:vectorNorm-opNorm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.2 (without the condition $M \ge 1$).
  -/)
  (proof := /-- By
      \cref{thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le} it
          suffices
    to compare with the bound with $M \ge 1$. One direction forgets $M \ge 1$. Conversely, if
    $\lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)}$, then also
    $\lVert \Phi(t, \tau)\rVert_2 \le \max(M, 1)e^{-\mu(t - \tau)}$, and $\max(M, 1) \ge 1$. -/)]
theorem isUniformlyExponentiallyStableLTV_iff_exists_opNorm_two_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ) ≤ M *
          Real.exp (-μ * (t - τ)) :=
  (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix_bound A hA).1

-- Uniform exponential stability in the induced ∞-norm
/-- For `A` piecewise continuous on `[0, ∞)`, the origin of `ẋ = A(t)x` is uniformly
exponentially stable iff there are `M` and `μ > 0` with `‖Φ(t, τ)‖_∞ ≤ Me^{-μ(t - τ)}` for all
`t ≥ τ ≥ 0`, where `‖·‖_∞` is the induced `∞`-norm (maximum absolute row sum). The constants `M`
of the `2`-norm and `∞`-norm forms differ by a factor depending on `n` only; the rate `μ` is the
same. ControlLib's `globallyExponentiallyStable_iff_decayingStateTransition` assumes `A`
continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.2. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-exists-norm-stateTransitionMatrix-le"
  (title := "Exponential stability via Φ in the induced ∞-norm")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and let $\Phi$ be the state transition
    matrix of $\dot x =
        A(t)x$ (\cref{def:stateTransitionMatrix}). For $N \in \mathbb{R}^{n\times n}$ write
    $\lVert N\rVert_\infty = \max_i \sum_j \lvert N_{ij}\rvert$ for the norm induced by the
    maximum norm on $\mathbb{R}^n$. The origin of $\dot x = A(t)x$ is uniformly exponentially
    stable (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if there are
    $M \in \mathbb{R}$ and $\mu > 0$ with
    \[
    \lVert \Phi(t, \tau)\rVert_\infty \le Me^{-\mu(t - \tau)}
    \qquad\text{for all } t \ge \tau \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.2 (in the induced $\infty$-norm, the form used in Chapter~12).
  -/)
  (proof := /-- By
      \cref{thm:isUniformlyExponentiallyStableLTV-iff-exists-opNorm-two-stateTransitionMatrix-le} it
    suffices to compare the two norms. For every $N \in \mathbb{R}^{n\times n}$,
    $\lVert N\rVert_\infty \le n\lVert N\rVert_2$ and
    $\lVert N\rVert_2 \le \sqrt{n}\,\lVert N\rVert_\infty$ (\cref{def:vectorNorm-opNorm}). So a
    bound
    $Me^{-\mu(t - \tau)}$ in one norm gives the bound $nMe^{-\mu(t - \tau)}$, respectively
    $\sqrt{n}\,Me^{-\mu(t - \tau)}$, in the other, with the same $\mu$. -/)]
theorem isUniformlyExponentiallyStableLTV_iff_exists_norm_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖stateTransitionMatrix A t τ‖ ≤ M * Real.exp (-μ * (t - τ)) :=
  (isUniformlyExponentiallyStableLTV_iff_stateTransitionMatrix_bound A hA).2

-- The integral of ‖Φ(t, ·)‖₂ exists
/-- For `A` piecewise continuous on `[0, ∞)` with `‖A(t)‖₂ ≤ α` for `t ≥ 0`, the function
`τ ↦ ‖Φ(t, τ)‖₂` is interval integrable on `[t₀, t]` for all `t ≥ t₀ ≥ 0`, so the integrals of
the integral criterion are genuine. The bound `α` is the setting of the whole theorem; this part
does not use it.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.4. -/
@[blueprint "thm:intervalIntegrable-opNorm-two-stateTransitionMatrix"
  (title := "The integral of ‖Φ(t, ·)‖₂ exists")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) with
    $\lVert A(t)\rVert_2 \le \alpha$ for all $t \ge 0$ (\cref{def:vectorNorm-opNorm}), and let
    $\Phi$ be
    the state transition matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}). For all
    $t \ge t_0 \ge 0$, the function $\tau \mapsto \lVert \Phi(t, \tau)\rVert_2$ is integrable on
    $[t_0, t]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.4.
  -/)
  (proof := /-- For fixed $t \ge 0$, $\tau \mapsto \Phi(t, \tau)$ is continuous on
    $[0, \infty)$ (Chapter~8), and $N \mapsto \lVert N\rVert_2$ is continuous, so
    $\tau \mapsto \lVert \Phi(t, \tau)\rVert_2$ is continuous on $[t_0, t]$ and hence
    integrable there. -/)]
theorem intervalIntegrable_opNorm_two_stateTransitionMatrix (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (α : ℝ)
    (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) :
    ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IntervalIntegrable (fun τ => (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) volume t₀ t :=
  (isUniformlyExponentiallyStableLTV_iff_integral_bound A hA α hα).1

-- An integral criterion for uniform exponential stability
/-- For `A` piecewise continuous on `[0, ∞)` with `‖A(t)‖₂ ≤ α` for `t ≥ 0`, the origin of
`ẋ = A(t)x` is uniformly exponentially stable iff there is `β` with
`∫_{t₀}^t ‖Φ(t, τ)‖₂ dτ ≤ β` for all `t ≥ t₀ ≥ 0`. ControlLib has no integral criterion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.4. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-integral-opNorm-two-stateTransitionMatrix-le"
  (title := "An integral criterion")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) with
    $\lVert A(t)\rVert_2 \le \alpha$ for all $t \ge 0$ (\cref{def:vectorNorm-opNorm}), and let
    $\Phi$ be
    the state transition matrix of $\dot x =
        A(t)x$ (\cref{def:stateTransitionMatrix}). The origin of
    $\dot x = A(t)x$ is uniformly exponentially stable
    (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if there is a constant $\beta$
    with
    \[
    \int_{t_0}^t \lVert \Phi(t, \tau)\rVert_2\,d\tau \le \beta
    \qquad\text{for all } t \ge t_0 \ge 0
    \]
    (the integrals exist by \cref{thm:intervalIntegrable-opNorm-two-stateTransitionMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.4.
  -/)
  (proof := /-- ($\Rightarrow$) By
    \cref{thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le},
    $\lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)}$, so
    $\int_{t_0}^t\lVert \Phi(t, \tau)\rVert_2\,d\tau \le M\int_{t_0}^t e^{-\mu(t - \tau)}\,d\tau
    \le M/\mu$, and $\beta = M/\mu$ works.

    ($\Leftarrow$) First, uniform stability. At every $\sigma$ at which $A$ is continuous,
    $\partial_\sigma\Phi(t, \sigma) = -\Phi(t, \sigma)A(\sigma)$; integrating from $\tau$ to $t$
    and using $\Phi(t, t) = I$,
    \[
    \Phi(t, \tau) = I + \int_\tau^t\Phi(t, \sigma)A(\sigma)\,d\sigma ,
    \qquad\text{so}\qquad
    \lVert \Phi(t, \tau)\rVert_2 \le 1 + \alpha\beta .
    \]
    Next, for $t \ge \tau$, the composition rule $\Phi(t, \tau) = \Phi(t, \sigma)\Phi(\sigma,
    \tau)$ integrated over $\sigma \in [\tau, t]$ gives
    \[
    (t - \tau)\lVert \Phi(t, \tau)\rVert_2
    \le \int_\tau^t\lVert \Phi(t, \sigma)\rVert_2\,\lVert \Phi(\sigma, \tau)\rVert_2\,d\sigma
    \le (1 + \alpha\beta)\beta .
    \]
    With $T = 2\beta(1 + \alpha\beta)$, $\lVert \Phi(t, \tau)\rVert_2 \le \tfrac12$ whenever
    $t - \tau \ge T$. The halving argument of
    \cref{thm:isUniformlyAsymptoticallyStableLTV-iff-exponential} then gives
    $\lVert \Phi(t, \tau)\rVert_2 \le 2(1 + \alpha\beta)e^{-\frac{\ln 2}{T}(t - \tau)}$, and
    \cref{thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le} applies.
        -/)]
theorem isUniformlyExponentiallyStableLTV_iff_integral_opNorm_two_stateTransitionMatrix_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (α : ℝ)
    (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ β : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t τ)) ≤ β :=
  (isUniformlyExponentiallyStableLTV_iff_integral_bound A hA α hα).2

-- LTI uniform exponential stability by an integral
/-- The origin of `ẋ = Ax` (the time-varying system with `A(t) = A`) is uniformly exponentially
stable iff `∫_0^∞ ‖e^{At}‖₂ dt < ∞`, that is, `t ↦ ‖e^{At}‖₂` is integrable on `(0, ∞)`.
ControlLib's `ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz` characterizes the same
stability by `A` Hurwitz instead.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 11.1. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-const-iff-integrableOn-opNorm-two-exp"
  (title := "LTI uniform exponential stability by an integral")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and view $\dot x = Ax$ as the
    time-varying system with $A(t) = A$ for all $t$. Its origin is uniformly exponentially
    stable (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if
    $t \mapsto \lVert e^{At}\rVert_2$ is integrable on $(0, \infty)$ (\cref{def:vectorNorm-opNorm}),
    that is,
    \[
    \int_0^\infty \lVert e^{At}\rVert_2\,dt < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~11.1.
  -/)
  (proof := /-- For constant $A$, $\Phi(t, \tau) = e^{A(t - \tau)}$.

    ($\Rightarrow$) Applying the bound of the definition to the solutions $t \mapsto e^{At}v$
    from $t_0 = 0$ gives $\lVert e^{At}\rVert_2 \le Me^{-\mu t}$ for $t \ge 0$, whose integral
    over $(0, \infty)$ is $M/\mu$.

    ($\Leftarrow$) There is $B$ with $\lVert e^{As}\rVert_2 \le B$ for $s \in [0, 1]$. For
    $t \ge 1$ and $s \in [t - 1, t]$, $e^{At} = e^{A(t - s)}e^{As}$, so
    $\lVert e^{At}\rVert_2 \le B\int_{t-1}^t\lVert e^{As}\rVert_2\,ds$, and the right side tends to
    $0$ because the integral over $(0, \infty)$ is finite. So $\lVert e^{At}\rVert_2 \to 0$, which
    gives $M \ge 1$, $\mu > 0$ with $\lVert e^{At}\rVert_2 \le Me^{-\mu t}$ for $t \ge 0$, that is,
    $\lVert \Phi(t, t_0)\rVert_2 \le Me^{-\mu(t - t_0)}$; conclude with
    \cref{thm:isUniformlyExponentiallyStableLTV-iff-opNorm-two-stateTransitionMatrix-le}. -/)]
theorem isUniformlyExponentiallyStableLTV_const_iff_integrableOn_opNorm_two_exp
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t : ℝ => (lpNorm ℝ 2).opNorm (NormedSpace.exp (t • A))) (Set.Ioi 0) :=
  (isUniformlyExponentiallyStableLTV_const_iff_integrableOn A).1

-- LTI exponential stability by an integral
/-- The origin of `ẋ = Ax` (the time-varying system with `A(t) = A`) is exponentially stable
iff `∫_0^∞ ‖e^{At}‖₂ dt < ∞`, that is, `t ↦ ‖e^{At}‖₂` is integrable on `(0, ∞)`. ControlLib has
no non-uniform exponential stability.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 11.1. -/
@[blueprint "thm:isExponentiallyStableLTV-const-iff-integrableOn-opNorm-two-exp"
  (title := "LTI exponential stability by an integral")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and view $\dot x = Ax$ as the
    time-varying system with $A(t) = A$ for all $t$. Its origin is exponentially stable
    (\cref{def:isExponentiallyStableLTV}) if and only if $t \mapsto \lVert e^{At}\rVert_2$ is
    integrable on $(0, \infty)$ (\cref{def:vectorNorm-opNorm}), that is,
    \[
    \int_0^\infty \lVert e^{At}\rVert_2\,dt < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~11.1.
  -/)
  (proof := /-- ($\Rightarrow$) Exponential stability at $t_0 = 0$, applied to the solutions
    $t \mapsto e^{At}v$, gives $\lVert e^{At}\rVert_2 \le \max(M, 0)e^{-\mu t}$ for $t \ge 0$,
    which is integrable on $(0, \infty)$.

    ($\Leftarrow$) By
    \cref{thm:isUniformlyExponentiallyStableLTV-const-iff-integrableOn-opNorm-two-exp} the origin
    is uniformly exponentially stable, and uniform exponential stability gives exponential
    stability with $M(t_0) = M$ and $\mu(t_0) = \mu$. -/)]
theorem isExponentiallyStableLTV_const_iff_integrableOn_opNorm_two_exp
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t : ℝ => (lpNorm ℝ 2).opNorm (NormedSpace.exp (t • A))) (Set.Ioi 0) :=
  (isUniformlyExponentiallyStableLTV_const_iff_integrableOn A).2

end PartsA

/-! ## The chapter 11 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. Three restatements keep every statement to at most one `∧`: the Loewner reading
of `IsUniformlyBoundedPosDef` takes the symmetry of `P` as a hypothesis (equivalent to George's
form); the converse theorem's derivative parts are stated for every derivative `P'` of `P`
(derivatives within `[0, ∞)` are unique); and the Lyapunov characterization writes symmetry with
`ηI ≤ P(t) ≤ ρI` as `IsUniformlyBoundedPosDef P`. -/

section PartsB

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- Uniformly bounded and positive definite: the Loewner order
/-- For a matrix function `P(t)` that is symmetric for `t ≥ 0`, `IsUniformlyBoundedPosDef P` holds
iff there are `η, ρ > 0` with `ηI ≤ P(t) ≤ ρI` in the Loewner order for all `t ≥ 0`: `P(t) - ηI`
and `ρI - P(t)` are positive semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 11.4. -/
@[blueprint "thm:isUniformlyBoundedPosDef-iff-posSemidef"
  (title := "Uniformly bounded and positive definite, in the Loewner order")
  (latexEnv := "lemma")
  (statement := /-- Let $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ with
    $P(t)^{\mathsf{T}} = P(t)$ for all $t \ge 0$. Then $P$ is uniformly bounded and positive
    definite (\cref{def:isUniformlyBoundedPosDef}) if and only if there are $\eta, \rho > 0$ with
    \[
    \eta I \le P(t) \le \rho I \qquad \text{for all } t \ge 0
    \]
    in the Loewner order, that is, $P(t) - \eta I$ and $\rho I - P(t)$ are positive semidefinite
    for every $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~11.4.
  -/)
  (proof := /-- For a symmetric matrix $N$ and $c \in \mathbb{R}$, the matrices $N - cI$ and
    $cI - N$ are symmetric, and
    $x^{\mathsf{T}}(N - cI)x = x^{\mathsf{T}} Nx - c\lVert x\rVert_2^2$. So $N - cI$ is positive
    semidefinite exactly when $c\lVert x\rVert_2^2 \le x^{\mathsf{T}} Nx$ for all $x$, and
    $cI - N$ is positive semidefinite exactly when $x^{\mathsf{T}} Nx \le c\lVert x\rVert_2^2$
    for all $x$. Apply this to $N = P(t)$ with $c = \eta$ and $c = \rho$. -/)]
theorem isUniformlyBoundedPosDef_iff_posSemidef (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) :
    IsUniformlyBoundedPosDef P ↔ ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t, 0 ≤ t →
      (P t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - P t).PosSemidef := by
  refine (isUniformlyBoundedPosDef_spec P).1.trans ⟨?_, ?_⟩
  · rintro ⟨-, η, ρ, hη, hρ, h⟩
    exact ⟨η, hη, ρ, hρ, h⟩
  · rintro ⟨η, hη, ρ, hρ, h⟩
    exact ⟨hPs, η, ρ, hη, hρ, h⟩

-- Derivative of xᵀPx along a solution, at a point where ẋ = A(t)x
/-- Let `A` be piecewise continuous on an interval `I`, let `P(t)` be symmetric with derivative
`P'(t)` within `I` at every `t ∈ I`, and let `x` solve `ẋ = A(t)x` on `I` (`IsLTVSolutionOn`). At
every `t ∈ I` where `x` has derivative `A(t)x(t)` within `I`, the function `xᵀPx` has derivative
`x(t)ᵀ(A(t)ᵀP(t) + P(t)A(t) + P'(t))x(t)` within `I`. ControlLib computes this derivative only
inside the proof of `isExponentialLyapunovFunction_of_differentialLyapunovEquation`, for `P`
differentiable at every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 11.1. -/
@[blueprint "thm:hasDerivWithinAt-quadForm-ltv-of-hasDerivWithinAt"
  (title := "Derivative along trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ with
    $P(t)^{\mathsf{T}} = P(t)$ and $P$ having derivative $P'(t)$ within $I$ at every $t \in I$, and
    let $x$ solve $\dot x = A(t)x$ on $I$ (\cref{def:isLTVSolutionOn}). If $t \in I$ and $x$ has
    derivative $A(t)x(t)$ within $I$ at $t$, then $s \mapsto x(s)^{\mathsf{T}} P(s)x(s)$ has
    derivative
    \[
    \frac{d}{dt}\bigl(x(t)^{\mathsf{T}} P(t)x(t)\bigr)
    = x(t)^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x(t)
    \]
    within $I$ at $t$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~11.1.
  -/)
  (proof := /-- By the product rule, $\tfrac{d}{dt}(x^{\mathsf{T}} Px) = \dot x^{\mathsf{T}} Px
    + x^{\mathsf{T}} P'x + x^{\mathsf{T}} P\dot x$. Substituting $\dot x = A(t)x$ gives
    $x^{\mathsf{T}} A^{\mathsf{T}} Px + x^{\mathsf{T}} P'x + x^{\mathsf{T}} PAx$, which is the
    display. -/)]
theorem hasDerivWithinAt_quadForm_ltv_of_hasDerivWithinAt (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPs : ∀ t ∈ I, (P t)ᵀ = P t) (hP : ∀ t ∈ I, HasDerivWithinAt P (P' t) I t)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn I A x) :
    ∀ t ∈ I, HasDerivWithinAt x (A t *ᵥ x t) I t →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t :=
  (hasDerivWithinAt_quadForm_ltv I hI A hA P P' hPs hP x hx).1

-- Derivative of xᵀPx along a solution, off a locally finite set
/-- Under the hypotheses of `hasDerivWithinAt_quadForm_ltv_of_hasDerivWithinAt`, there is a set
`S` with finitely many points in every bounded interval such that at every `t ∈ I` outside `S`
the function `xᵀPx` has derivative `x(t)ᵀ(A(t)ᵀP(t) + P(t)A(t) + P'(t))x(t)` within `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 11.1. -/
@[blueprint "thm:exists-locallyFinite-hasDerivWithinAt-quadForm-ltv"
  (title := "Derivative along trajectories, off a locally finite set")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:hasDerivWithinAt-quadForm-ltv-of-hasDerivWithinAt}, there is a set
    $S \subseteq \mathbb{R}$ with finitely many points in every bounded interval such that for
    every $t \in I \setminus S$ the function $s \mapsto x(s)^{\mathsf{T}} P(s)x(s)$ has derivative
    \[
    \frac{d}{dt}\bigl(x(t)^{\mathsf{T}} P(t)x(t)\bigr)
    = x(t)^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x(t)
    \]
    within $I$ at $t$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~11.1.
  -/)
  (proof := /-- A solution on $I$ (\cref{def:isLTVSolutionOn}) has derivative $A(t)x(t)$ within
    $I$ at every $t \in I$ outside a set $S$ with finitely many points in every bounded interval.
    At those $t$ apply \cref{thm:hasDerivWithinAt-quadForm-ltv-of-hasDerivWithinAt}. -/)]
theorem exists_locallyFinite_hasDerivWithinAt_quadForm_ltv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPs : ∀ t ∈ I, (P t)ᵀ = P t) (hP : ∀ t ∈ I, HasDerivWithinAt P (P' t) I t)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn I A x) :
    ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧ ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t :=
  (hasDerivWithinAt_quadForm_ltv I hI A hA P P' hPs hP x hx).2

-- A differential inequality: the upper bound
/-- Let `w` have derivative `w'(t)` within `[t₀, ∞)` at every `t ≥ t₀`, and let `r` be piecewise
continuous on `[t₀, ∞)`. If `w'(t) ≤ r(t)w(t)` for all `t ≥ t₀`, then
`w(t) ≤ exp(∫_{t₀}^t r) w(t₀)` for all `t ≥ t₀`. ControlLib's `le_mul_exp_integral_of_deriv_le`
allows an integrable `r` and an almost-everywhere derivative but needs `w` absolutely continuous;
`gronwall_bellman_comparison_Ici` needs `r` continuous. The constant-rate case is
`le_exp_mul_of_deriv_le_neg_mul`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 11.1. -/
@[blueprint "thm:le-exp-integral-mul-of-deriv-le-mul"
  (title := "A differential inequality")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and $w, w', r : \mathbb{R} \to \mathbb{R}$, where $w$
    has derivative $w'(t)$ within $[t_0, \infty)$ at every $t \ge t_0$ and $r$ is piecewise
    continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}). If
    $w'(t) \le r(t)w(t)$ for all $t \ge t_0$, then
    \[
    w(t) \le \exp\Bigl(\int_{t_0}^t r(\tau)\,d\tau\Bigr)\,w(t_0)
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~11.1.
  -/)
  (proof := /-- Let $\theta(t) = \exp\bigl(-\int_{t_0}^t r\bigr) > 0$. Fix $t \ge t_0$. On
    $[t_0, t]$ the function $r$ has finitely many discontinuities; away from them
    $\dot\theta = -r\theta$, so
    \[
    \frac{d}{ds}\bigl(\theta(s)w(s)\bigr) = \theta(s)\bigl(w'(s) - r(s)w(s)\bigr) \le 0 .
    \]
    The function $\theta w$ is continuous on $[t_0, t]$ with a nonpositive derivative off a
    finite set, hence nonincreasing: $\theta(t)w(t) \le \theta(t_0)w(t_0) = w(t_0)$. Divide by
    $\theta(t)$. -/)]
theorem le_exp_integral_mul_of_deriv_le_mul (t₀ : ℝ) (w w' r : ℝ → ℝ)
    (hw : ∀ t, t₀ ≤ t → HasDerivWithinAt w (w' t) (Set.Ici t₀) t)
    (hr : IsPiecewiseContinuousOn (Set.Ici t₀) r) :
    (∀ t, t₀ ≤ t → w' t ≤ r t * w t) →
      ∀ t, t₀ ≤ t → w t ≤ Real.exp (∫ τ in t₀..t, r τ) * w t₀ :=
  (le_exp_integral_of_deriv_le t₀ w w' r hw hr).1

-- A differential inequality: the lower bound
/-- Let `w` have derivative `w'(t)` within `[t₀, ∞)` at every `t ≥ t₀`, and let `r` be piecewise
continuous on `[t₀, ∞)`. If `r(t)w(t) ≤ w'(t)` for all `t ≥ t₀`, then
`exp(∫_{t₀}^t r) w(t₀) ≤ w(t)` for all `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 11.1. -/
@[blueprint "thm:exp-integral-mul-le-of-mul-le-deriv"
  (title := "A differential inequality, reversed")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and $w, w', r : \mathbb{R} \to \mathbb{R}$, where $w$
    has derivative $w'(t)$ within $[t_0, \infty)$ at every $t \ge t_0$ and $r$ is piecewise
    continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}). If
    $r(t)w(t) \le w'(t)$ for all $t \ge t_0$, then
    \[
    \exp\Bigl(\int_{t_0}^t r(\tau)\,d\tau\Bigr)\,w(t_0) \le w(t)
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~11.1.
  -/)
  (proof := /-- The function $-w$ has derivative $-w'$ and satisfies
    $-w'(t) \le r(t)\,(-w(t))$, so \cref{thm:le-exp-integral-mul-of-deriv-le-mul} gives
    $-w(t) \le \exp\bigl(\int_{t_0}^t r\bigr)(-w(t_0))$; negate. -/)]
theorem exp_integral_mul_le_of_mul_le_deriv (t₀ : ℝ) (w w' r : ℝ → ℝ)
    (hw : ∀ t, t₀ ≤ t → HasDerivWithinAt w (w' t) (Set.Ici t₀) t)
    (hr : IsPiecewiseContinuousOn (Set.Ici t₀) r) :
    (∀ t, t₀ ≤ t → r t * w t ≤ w' t) →
      ∀ t, t₀ ≤ t → Real.exp (∫ τ in t₀..t, r τ) * w t₀ ≤ w t :=
  (le_exp_integral_of_deriv_le t₀ w w' r hw hr).2

-- Lyapunov's theorem for LTV systems: uniform stability
/-- Let `A` be piecewise continuous on `[0, ∞)` and let `P(t)` be symmetric, with derivative
`P'(t)` within `[0, ∞)` and `η‖x‖₂² ≤ xᵀP(t)x ≤ ρ‖x‖₂²` (`η, ρ > 0`) for all `t ≥ 0`. If
`A(t)ᵀP(t) + P(t)A(t) + P'(t) ≤ 0` for all `t ≥ 0`, the origin of `ẋ = A(t)x` is uniformly stable.
ControlLib's `IsUniformLyapunovFunction.uniformlyStable` needs `V(t, x) = xᵀP(t)x` locally
Lipschitz and differentiable at every `t ≥ 0` (two-sided at `0`), and `A` continuous on ℝ.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.5. -/
@[blueprint "thm:isUniformlyStableLTV-of-lyapunov-nonpos"
  (title := "Lyapunov's theorem for LTV systems: uniform stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), and let
    $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ with $P$ having derivative $P'(t)$ within
    $[0, \infty)$ and $P(t)^{\mathsf{T}} = P(t)$ for every $t \ge 0$. Let $\eta, \rho > 0$ with
    \[
    \eta\lVert x\rVert_2^2 \le x^{\mathsf{T}} P(t)x \le \rho\lVert x\rVert_2^2
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) .
    \]
    If $x^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x \le 0$ for all
    $t \ge 0$ and $x \in \mathbb{R}^n$, then the origin of $\dot x = A(t)x$ is uniformly stable
    (\cref{def:isUniformlyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.5(i).
  -/)
  (proof := /-- By \cref{thm:lpNorm-two-le-of-lyapunov-nonpos}, every solution from
    $t_0 \ge 0$ satisfies $\lVert x(t)\rVert_2 \le \sqrt{\rho/\eta}\,\lVert x(t_0)\rVert_2$ for
    $t \ge t_0$. Given $\varepsilon > 0$, take $\delta = \varepsilon/\sqrt{\rho/\eta}$,
    independent of $t_0$. -/)]
theorem isUniformlyStableLTV_of_lyapunov_nonpos (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ 0) :
    IsUniformlyStableLTV A :=
  (isUniformlyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb hdec).1

-- Lyapunov's theorem for LTV systems: the bound √(ρ/η)
/-- Under the hypotheses of `isUniformlyStableLTV_of_lyapunov_nonpos`, every solution of
`ẋ = A(t)x` on `[t₀, ∞)`, `t₀ ≥ 0`, satisfies `‖x(t)‖₂ ≤ √(ρ/η)‖x(t₀)‖₂` for all `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.5. -/
@[blueprint "thm:lpNorm-two-le-of-lyapunov-nonpos"
  (title := "Lyapunov's theorem for LTV systems: the bound")
  (statement := /-- Under the hypotheses of \cref{thm:isUniformlyStableLTV-of-lyapunov-nonpos},
    let $t_0 \ge 0$ and let $x$ solve $\dot x = A(t)x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}). Then
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\rho}{\eta}}\,\lVert x(t_0)\rVert_2
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.5(i).
  -/)
  (proof := /-- Let $V(t) = x(t)^{\mathsf{T}} P(t)x(t)$. By
    \cref{thm:exists-locallyFinite-hasDerivWithinAt-quadForm-ltv}, off a locally finite set
    $\dot V(t) = x^{\mathsf{T}}(A^{\mathsf{T}} P + PA + P')x \le 0$, and $V$ is continuous, so
    $V$ is nonincreasing on $[t_0, \infty)$. Hence
    $\eta\lVert x(t)\rVert_2^2 \le V(t) \le V(t_0) \le \rho\lVert x(t_0)\rVert_2^2$; divide by
    $\eta$ and take square roots. -/)]
theorem lpNorm_two_le_of_lyapunov_nonpos (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ 0) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (x t₀) :=
  (isUniformlyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb hdec).2

-- Lyapunov's theorem for LTV systems: uniform exponential stability
/-- Let `A` be piecewise continuous on `[0, ∞)` and let `P(t)` be symmetric, with derivative
`P'(t)` within `[0, ∞)` and `η‖x‖₂² ≤ xᵀP(t)x ≤ ρ‖x‖₂²` (`η, ρ > 0`) for all `t ≥ 0`. If
`A(t)ᵀP(t) + P(t)A(t) + P'(t) ≤ -νI` for all `t ≥ 0`, with `ν > 0`, the origin of `ẋ = A(t)x` is
uniformly exponentially stable. ControlLib's
`isExponentialLyapunovFunction_of_differentialLyapunovEquation` needs the equality
`-P' = PA + AᵀP + Q` with `Q` continuous, `P` differentiable at every `t ≥ 0`, and `A`
continuous.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.5. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg"
  (title := "Lyapunov's theorem for LTV systems: uniform exponential stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), and let
    $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ with $P$ having derivative $P'(t)$ within
    $[0, \infty)$ and $P(t)^{\mathsf{T}} = P(t)$ for every $t \ge 0$. Let $\eta, \rho > 0$ with
    \[
    \eta\lVert x\rVert_2^2 \le x^{\mathsf{T}} P(t)x \le \rho\lVert x\rVert_2^2
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) .
    \]
    If there is $\nu > 0$ with
    \[
    x^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x
    \le -\nu\lVert x\rVert_2^2
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) ,
    \]
    then the origin of $\dot x = A(t)x$ is uniformly exponentially stable
    (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.5(ii).
  -/)
  (proof := /-- By \cref{thm:lpNorm-two-le-exp-of-lyapunov-le-neg}, every solution from
    $t_0 \ge 0$ satisfies
    $\lVert x(t)\rVert_2 \le \sqrt{\rho/\eta}\,e^{-\frac{\nu}{2\rho}(t - t_0)}
    \lVert x(t_0)\rVert_2$;
    take $M = \max(\sqrt{\rho/\eta}, 1)$ and $\mu = \nu/(2\rho)$. -/)]
theorem isUniformlyExponentiallyStableLTV_of_lyapunov_le_neg (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    IsUniformlyExponentiallyStableLTV A :=
  (isUniformlyExponentiallyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb ν hν hdec).1

-- Lyapunov's theorem for LTV systems: the exponential bound
/-- Under the hypotheses of `isUniformlyExponentiallyStableLTV_of_lyapunov_le_neg`, every solution
of `ẋ = A(t)x` on `[t₀, ∞)`, `t₀ ≥ 0`, satisfies
`‖x(t)‖₂ ≤ √(ρ/η) e^{-(ν/(2ρ))(t - t₀)} ‖x(t₀)‖₂` for all `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.5. -/
@[blueprint "thm:lpNorm-two-le-exp-of-lyapunov-le-neg"
  (title := "Lyapunov's theorem for LTV systems: the exponential bound")
  (statement := /-- Under the hypotheses of
    \cref{thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg}, let $t_0 \ge 0$ and let $x$
    solve $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}). Then
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\rho}{\eta}}\;e^{-\frac{\nu}{2\rho}(t - t_0)}
    \lVert x(t_0)\rVert_2
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.5(ii).
  -/)
  (proof := /-- Let $V(t) = x(t)^{\mathsf{T}} P(t)x(t)$. Since
    $\lVert x\rVert_2^2 \ge V/\rho$, off a locally finite set
    (\cref{thm:exists-locallyFinite-hasDerivWithinAt-quadForm-ltv})
    $\dot V \le -\nu\lVert x\rVert_2^2 \le -\frac{\nu}{\rho}V$, so
    $V(t) \le e^{-\frac{\nu}{\rho}(t - t_0)}V(t_0)$ (a differential inequality with constant rate,
    as in \cref{thm:le-exp-integral-mul-of-deriv-le-mul}). Then
    $\eta\lVert x(t)\rVert_2^2 \le V(t) \le \rho\,e^{-\frac{\nu}{\rho}(t - t_0)}
    \lVert x(t_0)\rVert_2^2$; divide by $\eta$ and take square roots. -/)]
theorem lpNorm_two_le_exp_of_lyapunov_le_neg (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        lpNorm ℝ 2 (x t) ≤
          Real.sqrt (ρ / η) * Real.exp (-(ν / (2 * ρ)) * (t - t₀)) * lpNorm ℝ 2 (x t₀) :=
  (isUniformlyExponentiallyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb ν hν hdec).2

-- Converse Lyapunov theorem: the integral converges
/-- Let `A` be continuous on `[0, ∞)` with `‖A(t)‖₂ ≤ α`, let the state transition matrix satisfy
`‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` (`M ≥ 1`, `μ > 0`) for `t ≥ t₀ ≥ 0`, and let `Q(t)` be continuous
and symmetric on `[0, ∞)` with `q₁‖x‖₂² ≤ xᵀQ(t)x ≤ q₂‖x‖₂²` (`q₁, q₂ > 0`). Then for every
`t ≥ 0` each entry of `τ ↦ Φ(τ, t)ᵀQ(τ)Φ(τ, t)` is integrable on `(t, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:integrableOn-lyapunovIntegrand-apply"
  (title := "Converse Lyapunov theorem: the integral converges")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be continuous on
    $[0, \infty)$ with $\lVert A(t)\rVert_2 \le \alpha$ for all $t \ge 0$
    (\cref{def:vectorNorm-opNorm}), and let $M \ge 1$, $\mu > 0$ be such that the state transition
    matrix
    $\Phi$ of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix}) satisfies
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le Me^{-\mu(t - t_0)} \qquad \text{for all } t \ge t_0 \ge 0 .
    \]
    Let $Q : \mathbb{R} \to \mathbb{R}^{n\times n}$ be continuous on $[0, \infty)$ with
    $Q(t)^{\mathsf{T}} = Q(t)$ and
    $q_1\lVert x\rVert_2^2 \le x^{\mathsf{T}} Q(t)x \le q_2\lVert x\rVert_2^2$ for all $t \ge 0$
    and $x \in \mathbb{R}^n$, where $q_1, q_2 > 0$. Then for every $t \ge 0$ and all $i, j$ the
    entry $\tau \mapsto \bigl(\Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\bigr)_{ij}$ is
    integrable on $(t, \infty)$, so the integral
    \[
    P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau
    \]
    converges entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- For $\tau \ge t$, polarization of the bound $0 \le x^{\mathsf{T}} Q(\tau)x \le
    q_2\lVert x\rVert_2^2$ gives
    $\bigl|\bigl(\Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\bigr)_{ij}\bigr|
    \le q_2\lVert\Phi(\tau, t)\rVert_2^2 \le q_2M^2e^{-2\mu(\tau - t)}$. The entry is continuous
    in $\tau$ on $[t, \infty)$ and dominated by this integrable exponential. -/)]
theorem integrableOn_lyapunovIntegrand_apply (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    ∀ t, 0 ≤ t → ∀ i j,
      IntegrableOn (fun τ => ((stateTransitionMatrix A τ t)ᵀ * Q τ *
          stateTransitionMatrix A τ t) i j) (Set.Ioi t) := by
  obtain ⟨h, -⟩ := lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact h

-- Converse Lyapunov theorem: P is differentiable
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` (entrywise over `(t, ∞)`) has a derivative `P'(t)` within
`[0, ∞)` at every `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:exists-hasDerivWithinAt-lyapunovIntegral"
  (title := "Converse Lyapunov theorem: P is differentiable")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    \[
    P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau ,
    \]
    the integral taken entry by entry over $(t, \infty)$. Then there is
    $P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ such that $P$ has derivative $P'(t)$ within
    $[0, \infty)$ at every $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- By the composition property of $\Phi$, for $t \ge 0$,
    \[
    P(t) = \Phi(0, t)^{\mathsf{T}}\bigl(K - J(t)\bigr)\Phi(0, t), \qquad
    K = \int_0^\infty G, \quad J(t) = \int_0^t G, \quad
    G(\tau) = \Phi(\tau, 0)^{\mathsf{T}} Q(\tau)\Phi(\tau, 0) .
    \]
    Here $t \mapsto \Phi(0, t)$ has derivative $-\Phi(0, t)A(t)$ within $[0, \infty)$
    (Theorem~8.6), and $J$ has derivative $G(t)$ by the fundamental theorem of calculus, $G$
    being continuous. The product rule gives the derivative of $P$, namely
    $P'(t) = -A(t)^{\mathsf{T}} P(t) - P(t)A(t) - Q(t)$. -/)]
theorem exists_hasDerivWithinAt_lyapunovIntegral
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t := by
  intro P
  obtain ⟨-, ⟨P', -, hd⟩, -⟩ :=
    lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact ⟨P', fun t ht => (hd t ht).1⟩

-- Converse Lyapunov theorem: the derivative of P is continuous
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, every derivative `P'`
of `P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` within `[0, ∞)` (at every `t ≥ 0`) is continuous on
`[0, ∞)`: `P` is continuously differentiable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:continuousOn-of-hasDerivWithinAt-lyapunovIntegral"
  (title := "Converse Lyapunov theorem: P is continuously differentiable")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau$, entry by entry
    over $(t, \infty)$. If $P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ is such that $P$ has
    derivative $P'(t)$ within $[0, \infty)$ at every $t \ge 0$, then $P'$ is continuous on
    $[0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- A derivative within $[0, \infty)$ at a point of $[0, \infty)$ is unique, so
    $P'(t) = -A(t)^{\mathsf{T}} P(t) - P(t)A(t) - Q(t)$ for $t \ge 0$
    (\cref{thm:exists-hasDerivWithinAt-lyapunovIntegral}). The right-hand side
    is continuous on $[0, \infty)$, because $A$ and $Q$ are, and so is $P$, being differentiable
    there. -/)]
theorem continuousOn_of_hasDerivWithinAt_lyapunovIntegral
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t) → ContinuousOn P' (Set.Ici 0) := by
  intro P P' hP'
  obtain ⟨-, ⟨P'', hc, hd⟩, -⟩ :=
    lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact hc.congr fun t ht =>
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 t ht) (hP' t ht) (hd t ht).1

-- Converse Lyapunov theorem: P solves the differential Lyapunov equation
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` solves `A(t)ᵀP(t) + P(t)A(t) + P'(t) = -Q(t)` for all
`t ≥ 0`, for every derivative `P'` of `P` within `[0, ∞)`. ControlLib's
`exists_differentialLyapunovEquation` needs `A` and `Q` continuous and bounded on all of ℝ, and
gives `P` only as an existential, without this formula or the constants.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:lyapunovIntegral-solves-lyapunov"
  (title := "Converse Lyapunov theorem: the differential Lyapunov equation")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau$, entry by entry
    over $(t, \infty)$. If $P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ is such that $P$ has
    derivative $P'(t)$ within $[0, \infty)$ at every $t \ge 0$, then
    \[
    A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t) = -Q(t) \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- By \cref{thm:exists-hasDerivWithinAt-lyapunovIntegral} (and its
    proof), $P$ has derivative $-A(t)^{\mathsf{T}} P(t) - P(t)A(t) - Q(t)$ within $[0, \infty)$ at
    every $t \ge 0$. A derivative within $[0, \infty)$ at a point of $[0, \infty)$ is unique, so
    $P'(t)$ equals it. -/)]
theorem lyapunovIntegral_solves_lyapunov
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t) →
        ∀ t, 0 ≤ t → (A t)ᵀ * P t + P t * A t + P' t = -Q t := by
  intro P P' hP' t ht
  obtain ⟨-, ⟨P'', -, hd⟩, -⟩ :=
    lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  rw [UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 t ht) (hP' t ht) (hd t ht).1]
  exact (hd t ht).2.1

-- Converse Lyapunov theorem: the decrease condition with ν = q₁
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` satisfies `A(t)ᵀP(t) + P(t)A(t) + P'(t) ≤ -q₁I` for all
`t ≥ 0`, for every derivative `P'` of `P` within `[0, ∞)`: the decrease condition of
Lyapunov's theorem with `ν = q₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:lyapunovIntegral-lyapunov-le-neg"
  (title := "Converse Lyapunov theorem: the decrease condition")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau$, entry by entry
    over $(t, \infty)$. If $P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ is such that $P$ has
    derivative $P'(t)$ within $[0, \infty)$ at every $t \ge 0$, then
    \[
    x^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x
    \le -q_1\lVert x\rVert_2^2
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) ,
    \]
    the decrease condition of \cref{thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg}
    with $\nu = q_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- By \cref{thm:lyapunovIntegral-solves-lyapunov} the matrix is
    $-Q(t)$, and $x^{\mathsf{T}}(-Q(t))x \le -q_1\lVert x\rVert_2^2$ by the lower bound on
    $Q$. -/)]
theorem lyapunovIntegral_lyapunov_le_neg
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t) →
        ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
          x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -q₁ * lpNorm ℝ 2 x ^ 2 := by
  intro P P' hP' t ht x
  obtain ⟨-, ⟨P'', -, hd⟩, -⟩ :=
    lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  rw [UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Ici 0 t ht) (hP' t ht) (hd t ht).1]
  exact (hd t ht).2.2 x

-- Converse Lyapunov theorem: the lower bound q₁/(2α)
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` satisfies `(q₁/(2α))‖x‖₂² ≤ xᵀP(t)x` for all `t ≥ 0` and
`x`. (For `α ≤ 0` the bound is nonpositive and holds because `P(t) ≥ 0`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:quadForm-lyapunovIntegral-ge"
  (title := "Converse Lyapunov theorem: the lower bound")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau$, entry by entry
    over $(t, \infty)$. Then
    \[
    \frac{q_1}{2\alpha}\lVert x\rVert_2^2 \le x^{\mathsf{T}} P(t)x
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- The quadratic form of the entrywise integral is
    $x^{\mathsf{T}} P(t)x = \int_t^\infty (\Phi(\tau, t)x)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)x\,
    d\tau \ge 0$, which settles $\alpha \le 0$. For $\alpha > 0$, $w(\tau) =
    \lVert\Phi(\tau, t)x\rVert_2^2$ satisfies $\dot w \ge -2\alpha w$, so by
    \cref{thm:exp-integral-mul-le-of-mul-le-deriv},
    $w(\tau) \ge e^{-2\alpha(\tau - t)}\lVert x\rVert_2^2$. Hence
    $x^{\mathsf{T}} P(t)x \ge q_1\lVert x\rVert_2^2\int_t^\infty e^{-2\alpha(\tau - t)}\,d\tau
    = \frac{q_1}{2\alpha}\lVert x\rVert_2^2$. -/)]
theorem quadForm_lyapunovIntegral_ge
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, q₁ / (2 * α) * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) := by
  intro P
  obtain ⟨-, -, hb, -⟩ := lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact fun t ht x => ((hb t ht).2 x).1

-- Converse Lyapunov theorem: the upper bound q₂M²/(2μ)
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` satisfies `xᵀP(t)x ≤ (q₂M²/(2μ))‖x‖₂²` for all `t ≥ 0` and
`x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:quadForm-lyapunovIntegral-le"
  (title := "Converse Lyapunov theorem: the upper bound")
  (latexEnv := "lemma")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, let
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau$, entry by entry
    over $(t, \infty)$. Then
    \[
    x^{\mathsf{T}} P(t)x \le \frac{q_2M^2}{2\mu}\lVert x\rVert_2^2
    \qquad (t \ge 0,\ x \in \mathbb{R}^n) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- The quadratic form of the entrywise integral is
    $x^{\mathsf{T}} P(t)x = \int_t^\infty (\Phi(\tau, t)x)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)x\,
    d\tau \le q_2\int_t^\infty \lVert\Phi(\tau, t)x\rVert_2^2\,d\tau
    \le q_2M^2\lVert x\rVert_2^2\int_t^\infty e^{-2\mu(\tau - t)}\,d\tau$, and the last integral
    is $1/(2\mu)$. -/)]
theorem quadForm_lyapunovIntegral_le
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (P t *ᵥ x) ≤ q₂ * M ^ 2 / (2 * μ) * lpNorm ℝ 2 x ^ 2 := by
  intro P
  obtain ⟨-, -, hb, -⟩ := lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact fun t ht x => ((hb t ht).2 x).2

-- Converse Lyapunov theorem: P is uniformly bounded and positive definite
/-- Under the hypotheses of `integrableOn_lyapunovIntegrand_apply`, the matrix function
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` is uniformly bounded and positive definite
(`IsUniformlyBoundedPosDef`): symmetric, with `ηI ≤ P(t) ≤ ρI` for some `η, ρ > 0`. So `P`
satisfies the hypotheses of Lyapunov's theorem. ControlLib's `exists_differentialLyapunovEquation`
gives such bounds only for `A` and `Q` continuous and bounded on all of ℝ.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.6. -/
@[blueprint "thm:isUniformlyBoundedPosDef-lyapunovIntegral"
  (title := "Converse Lyapunov theorem: P is uniformly bounded and positive definite")
  (statement := /-- Under the hypotheses of
    \cref{thm:integrableOn-lyapunovIntegrand-apply}, the matrix function
    \[
    P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)\,d\tau ,
    \]
    the integral taken entry by entry over $(t, \infty)$, is uniformly bounded and positive
    definite (\cref{def:isUniformlyBoundedPosDef}). Together with
    \cref{thm:exists-hasDerivWithinAt-lyapunovIntegral} and
    \cref{thm:lyapunovIntegral-lyapunov-le-neg}, $P$ satisfies the hypotheses
    of \cref{thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg} with $\nu = q_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.6.
  -/)
  (proof := /-- Each integrand $\Phi(\tau, t)^{\mathsf{T}} Q(\tau)\Phi(\tau, t)$ is symmetric
    because $Q(\tau)$ is, so $P(t)$ is symmetric. For the bounds take
    $\rho = q_2M^2/(2\mu)$ (\cref{thm:quadForm-lyapunovIntegral-le}) and
    $\eta = q_1/(2\max(\alpha, 1))$: since $\lVert A(t)\rVert_2 \le \max(\alpha, 1)$, the lower
    bound of \cref{thm:quadForm-lyapunovIntegral-ge} holds with
    $\max(\alpha, 1) > 0$ in place of $\alpha$. -/)]
theorem isUniformlyBoundedPosDef_lyapunovIntegral
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * lpNorm ℝ 2 x ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t,
          ((stateTransitionMatrix A τ t)ᵀ * Q τ * stateTransitionMatrix A τ t) i j
    IsUniformlyBoundedPosDef P := by
  intro P
  obtain ⟨-, -, hb, hηρ⟩ :=
    lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb
  exact ⟨fun t ht => (hb t ht).1, hηρ⟩

-- Lyapunov characterization of uniform exponential stability
/-- Let `A` be continuous on `[0, ∞)` with `‖A(t)‖₂ ≤ α` for some `α` and all `t ≥ 0`. The origin
of `ẋ = A(t)x` is uniformly exponentially stable iff there are a uniformly bounded positive
definite `P` (`IsUniformlyBoundedPosDef`) with derivative `P'(t)` within `[0, ∞)` at every `t ≥ 0`
and `ν > 0` with `A(t)ᵀP(t) + P(t)A(t) + P'(t) ≤ -νI` for all `t ≥ 0`. ControlLib has no such
equivalence; there, each direction (`exists_differentialLyapunovEquation`,
`isExponentialLyapunovFunction_of_differentialLyapunovEquation`) needs `A` continuous on ℝ and
the equality form of the Lyapunov equation.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.7. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-exists-lyapunov"
  (title := "Lyapunov characterization of uniform exponential stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be continuous on
    $[0, \infty)$, with $\lVert A(t)\rVert_2 \le \alpha$ for some $\alpha$ and all $t \ge 0$
    (\cref{def:vectorNorm-opNorm}). The origin of $\dot x = A(t)x$ is uniformly exponentially stable
    (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if there are a uniformly bounded
    and positive definite $P : \mathbb{R} \to \mathbb{R}^{n\times n}$
    (\cref{def:isUniformlyBoundedPosDef}), a function $P' : \mathbb{R} \to \mathbb{R}^{n\times n}$
    and $\nu > 0$ such that for every $t \ge 0$, $P$ has derivative $P'(t)$ within $[0, \infty)$
    at $t$ and
    \[
    x^{\mathsf{T}}\bigl(A(t)^{\mathsf{T}} P(t) + P(t)A(t) + P'(t)\bigr)x
    \le -\nu\lVert x\rVert_2^2 \qquad (x \in \mathbb{R}^n) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.7.
  -/)
  (proof := /-- ($\Leftarrow$) is \cref{thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg},
    with $\eta, \rho$ the bounds of $P$. ($\Rightarrow$) Uniform exponential stability gives
    $\lVert\Phi(t, t_0)\rVert_2 \le Me^{-\mu(t - t_0)}$ (Theorem~11.2). Apply the converse
    Lyapunov theorem with $Q = I$:
    $P(t) = \int_t^\infty \Phi(\tau, t)^{\mathsf{T}}\Phi(\tau, t)\,d\tau$ is uniformly bounded and
    positive definite (\cref{thm:isUniformlyBoundedPosDef-lyapunovIntegral}),
    differentiable within $[0, \infty)$
    (\cref{thm:exists-hasDerivWithinAt-lyapunovIntegral}), and satisfies the
    decrease condition with $\nu = 1$
    (\cref{thm:lyapunovIntegral-lyapunov-le-neg}). -/)]
theorem isUniformlyExponentiallyStableLTV_iff_exists_lyapunov (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ContinuousOn A (Set.Ici 0))
    (hAb : ∃ α : ℝ, ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (A t) ≤ α) :
    IsUniformlyExponentiallyStableLTV A ↔
      ∃ P ∈ {P : ℝ → Matrix (Fin n) (Fin n) ℝ | IsUniformlyBoundedPosDef P},
        ∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, ∃ ν > (0 : ℝ), ∀ t, 0 ≤ t →
          HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧
            ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤
                -ν * lpNorm ℝ 2 x ^ 2 := by
  refine (isUniformlyExponentiallyStableLTV_iff_lyapunov A hA hAb).trans ⟨?_, ?_⟩
  · rintro ⟨P, P', η, ρ, ν, hη, hρ, hν, h⟩
    exact ⟨P, ⟨fun t ht => (h t ht).2.1, η, ρ, hη, hρ,
      fun t ht x => ⟨((h t ht).2.2 x).1, ((h t ht).2.2 x).2.1⟩⟩,
      P', ν, hν, fun t ht => ⟨(h t ht).1, fun x => ((h t ht).2.2 x).2.2⟩⟩
  · rintro ⟨P, ⟨hs, η, ρ, hη, hρ, hb⟩, P', ν, hν, h⟩
    exact ⟨P, P', η, ρ, ν, hη, hρ, hν, fun t ht =>
      ⟨(h t ht).1, hs t ht, fun x => ⟨(hb t ht x).1, (hb t ht x).2, (h t ht).2 x⟩⟩⟩

-- Robustness of exponential stability: the margin ν is positive
open Polynomial (X C) in
/-- Let `A` be Hurwitz, `Q > 0`, and `P > 0` solve `AᵀP + PA = -Q`, with eigenvalue lists `lamP`,
`lamQ` (`χ_P(s) = ∏ᵢ (s - lamP i)`, `χ_Q(s) = ∏ᵢ (s - lamQ i)`), and `n ≥ 1`. If
`β < λ_min(Q)/(2λ_max(P))`, then `ν = λ_min(Q) - 2βλ_max(P) > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.8. -/
@[blueprint "thm:iInf-sub-two-mul-mul-iSup-pos-of-lt-div"
  (title := "Robustness of exponential stability: the margin")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 1$ and $A, P, Q \in \mathbb{R}^{n\times n}$ with $A$ Hurwitz
    (\cref{def:stability-isHurwitz}), $Q > 0$, $P > 0$ and $A^{\mathsf{T}} P + PA = -Q$. Let the
    characteristic polynomials be $\chi_P(s) = \prod_{i=1}^n (s - \lambda_i(P))$ and
    $\chi_Q(s) = \prod_{i=1}^n (s - \lambda_i(Q))$, and put
    $\lambda_{\max}(P) = \max_i \lambda_i(P)$, $\lambda_{\min}(Q) = \min_i \lambda_i(Q)$. If
    \[
    \beta < \frac{\lambda_{\min}(Q)}{2\lambda_{\max}(P)} ,
    \]
    then $\nu = \lambda_{\min}(Q) - 2\beta\lambda_{\max}(P) > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.8.
  -/)
  (proof := /-- The eigenvalues of $P > 0$ are positive, so $\lambda_{\max}(P) > 0$; multiply the
    hypothesis by $2\lambda_{\max}(P)$. -/)]
theorem iInf_sub_two_mul_mul_iSup_pos_of_lt_div (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i)))
    (β : ℝ) (hβ : β < (⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) :
    0 < (⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i) :=
  (isUniformlyExponentiallyStableLTV_const_add_of_lyapunov hn A P Q hA hQ hP hPQ lamP lamQ
    hlamP hlamQ β hβ).1

-- Robustness of exponential stability: uniform exponential stability of A + F(t)
open Polynomial (X C) in
/-- Let `A` be Hurwitz, `Q > 0`, and `P > 0` solve `AᵀP + PA = -Q` (`n ≥ 1`). If
`β < λ_min(Q)/(2λ_max(P))`, then for every `F` piecewise continuous on `[0, ∞)` with
`‖F(t)‖₂ ≤ β` for `t ≥ 0`, the origin of `ẋ = (A + F(t))x` is uniformly exponentially stable.
ControlLib reaches only a qualitative version, in a weighted norm, through
`isHurwitz_iff_exists_logNorm_weightedEuclidean_neg` and
`IsInfinitesimallyContractingOn.of_perturbation`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.8. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-const-add-of-opNorm-two-le"
  (title := "Robustness of exponential stability")
  (statement := /-- Let $n \ge 1$ and $A, P, Q \in \mathbb{R}^{n\times n}$ with $A$ Hurwitz
    (\cref{def:stability-isHurwitz}), $Q > 0$, $P > 0$ and $A^{\mathsf{T}} P + PA = -Q$, with
    $\lambda_{\max}(P)$ and $\lambda_{\min}(Q)$ read off the characteristic polynomials as in
    \cref{thm:iInf-sub-two-mul-mul-iSup-pos-of-lt-div}. If
    \[
    \beta < \frac{\lambda_{\min}(Q)}{2\lambda_{\max}(P)} ,
    \]
    then for every $F : \mathbb{R} \to \mathbb{R}^{n\times n}$ piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) with $\lVert F(t)\rVert_2 \le \beta$ for
    all $t \ge 0$ (\cref{def:vectorNorm-opNorm}), the origin of $\dot x = (A + F(t))x$ is uniformly
    exponentially stable (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.8.
  -/)
  (proof := /-- Apply \cref{thm:isUniformlyExponentiallyStableLTV-of-lyapunov-le-neg} to
    $A + F(t)$ with the constant matrix $P$, $P' = 0$, $\eta = \lambda_{\min}(P)$ and
    $\rho = \lambda_{\max}(P)$. Along any $x$,
    $x^{\mathsf{T}}\bigl((A + F)^{\mathsf{T}} P + P(A + F)\bigr)x
    = -x^{\mathsf{T}} Qx + 2x^{\mathsf{T}} PFx
    \le -\lambda_{\min}(Q)\lVert x\rVert_2^2 + 2\beta\lambda_{\max}(P)\lVert x\rVert_2^2
    = -\nu\lVert x\rVert_2^2$, by Cauchy--Schwarz and $\lVert P\rVert_2 = \lambda_{\max}(P)$,
    and $\nu > 0$ by \cref{thm:iInf-sub-two-mul-mul-iSup-pos-of-lt-div}. -/)]
theorem isUniformlyExponentiallyStableLTV_const_add_of_opNorm_two_le (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i)))
    (β : ℝ) (hβ : β < (⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) :
    ∀ F : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn (Set.Ici 0) F →
      (∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) →
      IsUniformlyExponentiallyStableLTV (fun t => A + F t) :=
  fun F hF hFβ => ((isUniformlyExponentiallyStableLTV_const_add_of_lyapunov hn A P Q hA hQ hP
    hPQ lamP lamQ hlamP hlamQ β hβ).2 F hF hFβ).1

-- Robustness of exponential stability: the explicit bound
open Polynomial (X C) in
/-- Under the hypotheses of `isUniformlyExponentiallyStableLTV_const_add_of_opNorm_two_le`, for
every such `F` every solution of `ẋ = (A + F(t))x` on `[t₀, ∞)`, `t₀ ≥ 0`, satisfies
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-(ν/(2λ_max(P)))(t - t₀)} ‖x(t₀)‖₂` for all `t ≥ t₀`, where
`ν = λ_min(Q) - 2βλ_max(P)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.8. -/
@[blueprint "thm:lpNorm-two-le-exp-of-const-add-of-opNorm-two-le"
  (title := "Robustness of exponential stability: the explicit bound")
  (statement := /-- Under the hypotheses of
    \cref{thm:isUniformlyExponentiallyStableLTV-const-add-of-opNorm-two-le}, let
    $\nu = \lambda_{\min}(Q) - 2\beta\lambda_{\max}(P)$ and $\lambda_{\min}(P) = \min_i
    \lambda_i(P)$. For every $F$ piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}) with $\lVert F(t)\rVert_2 \le \beta$ for $t \ge 0$,
    every $t_0 \ge 0$ and every solution $x$ of $\dot x = (A + F(t))x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}),
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\;
    e^{-\frac{\nu}{2\lambda_{\max}(P)}(t - t_0)}\lVert x(t_0)\rVert_2
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.8.
  -/)
  (proof := /-- As in \cref{thm:isUniformlyExponentiallyStableLTV-const-add-of-opNorm-two-le}, the
    constant $P$ satisfies the hypotheses of
    \cref{thm:lpNorm-two-le-exp-of-lyapunov-le-neg} for $A + F(t)$ with
    $\eta = \lambda_{\min}(P)$, $\rho = \lambda_{\max}(P)$ and decrease rate $\nu$, which gives
    the bound. -/)]
theorem lpNorm_two_le_exp_of_const_add_of_opNorm_two_le (hn : 0 < n)
    (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i)))
    (β : ℝ) (hβ : β < (⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) :
    ∀ F : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn (Set.Ici 0) F →
      (∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A + F t) x → ∀ t, t₀ ≤ t →
          lpNorm ℝ 2 (x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(((⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i)) / (2 * ⨆ i, lamP i)) * (t - t₀)) *
              lpNorm ℝ 2 (x t₀) :=
  fun F hF hFβ => ((isUniformlyExponentiallyStableLTV_const_add_of_lyapunov hn A P Q hA hQ hP
    hPQ lamP lamQ hlamP hlamQ β hβ).2 F hF hFβ).2

-- Robustness via the transition matrix: the bound on Φ_{A+F}
/-- Let `A` and `F` be piecewise continuous on `[0, ∞)`, let `‖Φ_A(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}`
(`M ≥ 1`, `μ > 0`) for `t ≥ t₀ ≥ 0`, and let `‖F(t)‖₂ ≤ β` for `t ≥ 0`. Then the state transition
matrix of `ẋ = (A(t) + F(t))x` satisfies `‖Φ_{A+F}(t, t₀)‖₂ ≤ Me^{-(μ - Mβ)(t - t₀)}` for
`t ≥ t₀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.9. -/
@[blueprint "thm:opNorm-two-stateTransitionMatrix-add-le-of-opNorm-two-le"
  (title := "Robustness via the transition matrix: the bound")
  (statement := /-- Let $A, F : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), let $M \ge 1$, $\mu > 0$ with
    $\lVert\Phi_A(t, t_0)\rVert_2 \le Me^{-\mu(t - t_0)}$ for all $t \ge t_0 \ge 0$, where
    $\Phi_A$ is the state transition matrix of $\dot x = A(t)x$ (\cref{def:stateTransitionMatrix},
    \cref{def:vectorNorm-opNorm}), and let $\lVert F(t)\rVert_2 \le \beta$ for all $t \ge 0$. Then
    the
    state transition matrix $\Phi_{A+F}$ of $\dot x = (A(t) + F(t))x$ satisfies
    \[
    \lVert\Phi_{A+F}(t, t_0)\rVert_2 \le Me^{-(\mu - M\beta)(t - t_0)}
    \qquad \text{for all } t \ge t_0 \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.9.
  -/)
  (proof := /-- Regard $F(t)x(t)$ as an input to $\dot x = A(t)x + u$. By variation of
    constants, the solution from $x(t_0) = x_0$ is
    $x(t) = \Phi_A(t, t_0)x_0 + \int_{t_0}^t \Phi_A(t, \tau)F(\tau)x(\tau)\,d\tau$, so
    $w(t) = e^{\mu(t - t_0)}\lVert x(t)\rVert_2$ satisfies
    $w(t) \le M\lVert x_0\rVert_2 + M\beta\int_{t_0}^t w(\tau)\,d\tau$. The right-hand side $z$
    has $\dot z = M\beta w \le M\beta z$, so
    $z(t) \le e^{M\beta(t - t_0)}M\lVert x_0\rVert_2$
    (\cref{thm:le-exp-integral-mul-of-deriv-le-mul}), and $w \le z$ gives
    $\lVert x(t)\rVert_2 \le Me^{-(\mu - M\beta)(t - t_0)}\lVert x_0\rVert_2$. Take $x_0$ of
    norm one. -/)]
theorem opNorm_two_stateTransitionMatrix_add_le_of_opNorm_two_le (A F : ℝ →
    Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (β : ℝ) (hβ : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) :
    ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (lpNorm ℝ 2).opNorm (stateTransitionMatrix (fun s => A s + F s) t t₀) ≤
          M * Real.exp (-(μ - M * β) * (t - t₀)) :=
  (isUniformlyExponentiallyStableLTV_add_of_stateTransitionMatrix_bound A F hA hF M μ hM hμ hΦ β
      hβ).1

-- Robustness via the transition matrix: uniform exponential stability
/-- Under the hypotheses of `opNorm_two_stateTransitionMatrix_add_le_of_opNorm_two_le`, if `β <
    μ/M` the origin of
`ẋ = (A(t) + F(t))x` is uniformly exponentially stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.9. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-add-of-lt-div"
  (title := "Robustness via the transition matrix")
  (statement :=
      /-- Under the hypotheses of
          \cref{thm:opNorm-two-stateTransitionMatrix-add-le-of-opNorm-two-le}, if
    $\beta < \mu/M$ then the origin of $\dot x = (A(t) + F(t))x$ is uniformly exponentially
    stable (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.9.
  -/)
  (proof := /-- When $\beta < \mu/M$, the rate $\mu - M\beta$ is positive, and
    \cref{thm:opNorm-two-stateTransitionMatrix-add-le-of-opNorm-two-le} bounds every solution by
    $\lVert x(t)\rVert_2 \le \lVert\Phi_{A+F}(t, t_0)\rVert_2\lVert x(t_0)\rVert_2
    \le Me^{-(\mu - M\beta)(t - t_0)}\lVert x(t_0)\rVert_2$. -/)]
theorem isUniformlyExponentiallyStableLTV_add_of_lt_div (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (stateTransitionMatrix A t t₀) ≤
        M * Real.exp (-μ * (t - t₀)))
    (β : ℝ) (hβ : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (F t) ≤ β) :
    β < μ / M → IsUniformlyExponentiallyStableLTV (fun s => A s + F s) :=
  (isUniformlyExponentiallyStableLTV_add_of_stateTransitionMatrix_bound A F hA hF M μ hM hμ hΦ β
      hβ).2

end PartsB

/-! ## The chapter 11 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

section PartsC

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm

variable {n : ℕ}

-- Periodic systems: stability is uniform
/-- If `ẋ = A(t)x` is `T`-periodic and its origin is stable, the origin is uniformly stable: the
`δ` of stability can be chosen independently of the initial time `t₀ ≥ 0`. ControlLib has no
stability result for periodic systems; its LTV stability bridges assume `A` continuous on `ℝ`,
while a periodic `A` here is only piecewise continuous.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 11.2. -/
@[blueprint "thm:isUniformlyStableLTV-of-isPeriodicLTV-of-isLyapunovStableLTV"
  (title := "Periodic systems: stability is uniform")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, and
    let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}). If the origin is stable
    (\cref{def:isLyapunovStableLTV}), it is uniformly stable (\cref{def:isUniformlyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~11.2.
  -/)
  (proof := /-- Write any $t_0 \ge 0$ as $t_0 = t_0' + jT$ with $t_0' \in [0, T)$ and $j \in
    \mathbb{N}$. By shift invariance (\cref{thm:stateTransitionMatrix-add-add-of-isPeriodicLTV}),
    $\Phi(t, t_0) = \Phi(t - jT, t_0')$ (\cref{def:stateTransitionMatrix}),
        so it suffices to consider
    $t_0 \in [0, T)$. There, by the composition rule,
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \lVert \Phi(t, 0)\rVert_2\,\lVert \Phi(0, t_0)\rVert_2
    \le c\,\lVert \Phi(t, 0)\rVert_2 , \qquad c = \max_{0 \le \tau \le T}\lVert \Phi(0,
    \tau)\rVert_2 ,
    \]
    a maximum of a continuous function on a compact interval (\cref{def:vectorNorm-opNorm}).
    Stability at
    $t_0 = 0$ gives $\lVert \Phi(t, 0)\rVert_2 \le \gamma$ for $t \ge 0$, so
    $\lVert \Phi(t, t_0)\rVert_2 \le c\gamma$ for all $t \ge t_0 \ge 0$; given $\varepsilon > 0$,
    $\delta = \varepsilon/(c\gamma + 1)$ works for every $t_0$. -/)]
theorem isUniformlyStableLTV_of_isPeriodicLTV_of_isLyapunovStableLTV
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    IsLyapunovStableLTV A → IsUniformlyStableLTV A :=
  (isUniformlyStableLTV_of_isPeriodicLTV A T hA).1

-- Periodic systems: asymptotic stability is uniform
/-- If `ẋ = A(t)x` is `T`-periodic and its origin is asymptotically stable, the origin is
uniformly asymptotically stable. ControlLib has no stability result for periodic systems.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 11.2. -/
@[blueprint "thm:isUniformlyAsymptoticallyStableLTV-of-isPeriodicLTV-of-isAsymptoticallyStableLTV"
  (title := "Periodic systems: asymptotic stability is uniform")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, and
    let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}). If the origin is
    asymptotically stable (\cref{def:isAsymptoticallyStableLTV}), it is uniformly asymptotically
    stable (\cref{def:isUniformlyAsymptoticallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~11.2.
  -/)
  (proof := /-- As in \cref{thm:isUniformlyStableLTV-of-isPeriodicLTV-of-isLyapunovStableLTV},
    shift invariance reduces to $t_0 \in [0, T)$, where
    $\lVert \Phi(t, t_0)\rVert_2 \le c\,\lVert \Phi(t, 0)\rVert_2$ with
    $c = \max_{0 \le \tau \le T}\lVert \Phi(0, \tau)\rVert_2$ (\cref{def:stateTransitionMatrix},
    \cref{def:vectorNorm-opNorm}). Asymptotic stability gives $\Phi(t, 0)x_0 \to 0$ for every
    $x_0$, so
    $\Phi(t, 0) \to 0$, and
    \[
    \sup_{t_0 \ge 0}\lVert \Phi(t_0 + s, t_0)\rVert_2 \le c \sup_{u \ge s}\lVert \Phi(u,
    0)\rVert_2 \longrightarrow 0 \qquad (s \to \infty) .
    \]
    Uniform stability is the previous part, and the uniform decay of $\Phi(t_0 + s, t_0)$ gives
    the uniform attraction time $T(\varepsilon)$ for initial states with
    $\lVert x(t_0)\rVert_2 \le \delta_0$. -/)]
theorem isUniformlyAsymptoticallyStableLTV_of_isPeriodicLTV_of_isAsymptoticallyStableLTV
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    IsAsymptoticallyStableLTV A → IsUniformlyAsymptoticallyStableLTV A :=
  fun h => ((isUniformlyStableLTV_of_isPeriodicLTV A T hA).2 h).1

-- Periodic systems: asymptotic stability is exponential
/-- If `ẋ = A(t)x` is `T`-periodic and its origin is asymptotically stable, the origin is
uniformly exponentially stable. ControlLib has no stability result for periodic systems.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 11.2. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-of-isPeriodicLTV-of-isAsymptoticallyStableLTV"
  (title := "Periodic systems: asymptotic stability is exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, and
    let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}). If the origin is
    asymptotically stable (\cref{def:isAsymptoticallyStableLTV}), it is uniformly exponentially
    stable (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~11.2.
  -/)
  (proof := /-- By
    \cref{thm:isUniformlyAsymptoticallyStableLTV-of-isPeriodicLTV-of-isAsymptoticallyStableLTV}
    the origin is uniformly asymptotically stable, and for $\dot x = A(t)x$ uniform asymptotic
    stability implies uniform exponential stability (Theorem~11.3): choose $s$ with
    $\lVert \Phi(t_0 + s,
        t_0)\rVert_2 \le \frac12$ for all $t_0 \ge 0$ (\cref{def:stateTransitionMatrix},
    \cref{def:vectorNorm-opNorm}) and iterate the composition rule over intervals of length $s$.
    -/)]
theorem isUniformlyExponentiallyStableLTV_of_isPeriodicLTV_of_isAsymptoticallyStableLTV
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    IsAsymptoticallyStableLTV A → IsUniformlyExponentiallyStableLTV A :=
  fun h => ((isUniformlyStableLTV_of_isPeriodicLTV A T hA).2 h).2

-- Periodic systems: exponential stability from the Floquet multipliers
/-- A `T`-periodic system `ẋ = A(t)x` is uniformly exponentially stable iff its monodromy matrix
`M = Φ(T, 0)` is Schur, i.e. every Floquet multiplier `μ ∈ σ(M)` has `|μ| < 1`. ControlLib has
no stability result for periodic systems.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.10. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-iff-isSchur-monodromy"
  (title := "Periodic systems: exponential stability from the Floquet multipliers")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, let
    $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}), and let $M = \Phi(T, 0)$ be its
    monodromy matrix (\cref{def:monodromy}). The origin is uniformly exponentially stable
    (\cref{def:isUniformlyExponentiallyStableLTV}) if and only if $M$ is Schur
    (\cref{def:stability-isSchur}), that is, every Floquet multiplier $\mu$ satisfies
    $\lvert\mu\rvert < 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.10(i).
  -/)
  (proof := /-- By the reduction in
    \cref{thm:isUniformlyStableLTV-of-isPeriodicLTV-of-isLyapunovStableLTV} we may take
    $t_0 \in [0, T)$. For $kT \le t < (k + 1)T$,
    $\Phi(t, 0) =
        \Phi(t - kT, 0)M^k$ (\cref{thm:stateTransitionMatrix-add-nat-mul-of-isPeriodicLTV}), so
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le c_1c_2\,\lVert M^k\rVert_2 , \qquad
    c_1 = \max_{[0, T]}\lVert \Phi(\tau, 0)\rVert_2 ,\quad
    c_2 = \max_{[0, T]}\lVert \Phi(0, \tau)\rVert_2
    \]
    (\cref{def:stateTransitionMatrix}, \cref{def:vectorNorm-opNorm}), while $M^k =
        \Phi(kT, 0)$ exactly. If $M$ is
    Schur,
    $\lVert M^k\rVert_2 \le c_3\theta^k$ with $\theta \in (0, 1)$, and $k \ge (t - t_0)/T - 1$
    turns the display into $\lVert \Phi(t, t_0)\rVert_2 \le (c_1c_2c_3/\theta)\,
    e^{-\frac{\ln(1/\theta)}{T}(t - t_0)}$. Conversely, uniform exponential stability gives
    $\lVert M^k\rVert_2 = \lVert \Phi(kT, 0)\rVert_2 \le c_0e^{-\mu_0kT} \to 0$, so every
    eigenvalue of $M$ has modulus less than $1$. -/)]
theorem isUniformlyExponentiallyStableLTV_iff_isSchur_monodromy
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    IsUniformlyExponentiallyStableLTV A ↔ IsSchur (monodromy A T) :=
  (isPeriodicLTV_stability_iff_monodromy A T hA).1

-- Periodic systems: uniform stability from the Floquet multipliers
/-- A `T`-periodic system `ẋ = A(t)x` is uniformly stable iff every Floquet multiplier
`μ ∈ σ(M)` of its monodromy matrix `M = Φ(T, 0)` has `|μ| ≤ 1` and every multiplier with
`|μ| = 1` is a semisimple eigenvalue of `M`. The right-hand side is exactly the condition of
ControlLib's `Matrix.exists_bound_pow_iff` for `M`, i.e. boundedness of the powers `Mᵏ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.10. -/
@[blueprint "thm:isUniformlyStableLTV-iff-monodromy-norm-le-one-semisimple"
  (title := "Periodic systems: uniform stability from the Floquet multipliers")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, let
    $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}), let $M = \Phi(T, 0)$ be its
    monodromy matrix (\cref{def:monodromy}), and let $\sigma(M)$ be the spectrum of its
    complexification (\cref{def:matrix-complexify}), the Floquet multipliers. The origin is
    uniformly stable (\cref{def:isUniformlyStableLTV}) if and only if
    \begin{itemize}
    \item $\lvert\mu\rvert \le 1$ for every $\mu \in \sigma(M)$, and
    \item every $\mu \in \sigma(M)$ with $\lvert\mu\rvert = 1$ is a semisimple eigenvalue of the
    complexification of $M$ (\cref{def:isSemisimpleEigenvalue}).
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.10(ii).
  -/)
  (proof := /-- The eigenvalue condition holds if and only if the powers $M^k$, $k \in
    \mathbb{N}$, are bounded (\cref{thm:exists-bound-pow-iff}). If
    $\lVert M^k\rVert_2 \le b$ for all $k$, the bound
    $\lVert \Phi(t, t_0)\rVert_2 \le c_1c_2\lVert M^k\rVert_2$ from the proof of
    \cref{thm:isUniformlyExponentiallyStableLTV-iff-isSchur-monodromy} gives
    $\lVert \Phi(t,
        t_0)\rVert_2 \le c_1c_2b$ for all $t \ge t_0 \ge 0$ (\cref{def:stateTransitionMatrix},
    \cref{def:vectorNorm-opNorm}), which is uniform stability. Conversely, uniform stability bounds
    $\lVert \Phi(t, 0)\rVert_2$ for $t \ge 0$, and $M^k = \Phi(kT, 0)$. -/)]
theorem isUniformlyStableLTV_iff_monodromy_norm_le_one_semisimple
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    IsUniformlyStableLTV A ↔
      (∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (complexify (monodromy A T)) μ :=
  (isPeriodicLTV_stability_iff_monodromy A T hA).2.1

-- Periodic systems: instability from the Floquet multipliers
/-- If the Floquet multipliers of a `T`-periodic system `ẋ = A(t)x` fail the condition of
uniform stability (every `|μ| ≤ 1`, and those with `|μ| = 1` semisimple eigenvalues of the
monodromy matrix `M = Φ(T, 0)`), the origin is not stable. The failed condition is that of
ControlLib's `Matrix.exists_bound_pow_iff`: the powers `Mᵏ` are unbounded.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.10. -/
@[blueprint "thm:not-isLyapunovStableLTV-of-not-monodromy-norm-le-one-semisimple"
  (title := "Periodic systems: instability from the Floquet multipliers")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, let
    $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}), let $M = \Phi(T, 0)$ be its
    monodromy matrix (\cref{def:monodromy}), and let $\sigma(M)$ be the spectrum of its
    complexification (\cref{def:matrix-complexify}). Suppose it is not the case that
    $\lvert\mu\rvert \le 1$ for every $\mu \in \sigma(M)$ and every $\mu \in \sigma(M)$ with
    $\lvert\mu\rvert = 1$ is a semisimple eigenvalue of the complexification of $M$
    (\cref{def:isSemisimpleEigenvalue}). Then the origin is not stable
    (\cref{def:isLyapunovStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.10(iii).
  -/)
  (proof := /-- By \cref{thm:exists-bound-pow-iff} the powers $M^k$ are unbounded. Since
    $M^k = \Phi(kT, 0)$ (\cref{thm:stateTransitionMatrix-add-nat-mul-of-isPeriodicLTV}),
        the solutions
    $\Phi(t, 0)x_0$ from $t_0 =
        0$ (\cref{def:stateTransitionMatrix}) are not uniformly bounded in terms of
    $\lVert x_0\rVert_2$, so no $\delta$ works for $\varepsilon = 1$ at $t_0 = 0$. -/)]
theorem not_isLyapunovStableLTV_of_not_monodromy_norm_le_one_semisimple
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    ¬ ((∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (complexify (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (complexify (monodromy A T)) μ) → ¬ IsLyapunovStableLTV A :=
  (isPeriodicLTV_stability_iff_monodromy A T hA).2.2

-- Discrete-time Lyapunov theorem: uniform stability
/-- Let `P(t)`, `t ≥ 0`, be symmetric with `ηI ≤ P(t) ≤ ρI`, `η, ρ > 0`. If
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ 0` for every integer `t ≥ 0`, the origin of `x(t + 1) = A(t)x(t)` is
uniformly stable. ControlLib's `DiscreteSystem.uniformlyStable_of_lyapunov` needs a
time-invariant system and Lyapunov function.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.11. -/
@[blueprint "thm:isUniformlyStableDTLTV-of-dtLyapunov-nonpos"
  (title := "Discrete-time Lyapunov theorem: uniform stability")
  (statement := /-- Let $A(t), P(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$ and let
    $\eta, \rho > 0$. Suppose that for every integer $t \ge 0$, $P(t)^{\mathsf T} = P(t)$ and
    \[
    \eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2 \qquad
    \text{for all } x \in \mathbb{R}^n ,
    \]
    so that $P$ is uniformly bounded and positive definite (\cref{def:isUniformlyBoundedPosDef}).
    If
    \[
    x^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x \le 0
    \]
    for every integer $t \ge 0$ and every $x \in \mathbb{R}^n$, then the origin of
    $x(t + 1) = A(t)x(t)$ is uniformly stable (\cref{def:isUniformlyStableDTLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.11(i).
  -/)
  (proof := /-- By \cref{thm:opNorm-two-dtSTM-le-sqrt-of-dtLyapunov-nonpos},
    $\gamma = \sqrt{\rho/\eta}$ bounds $\lVert \Phi(t, t_0)\rVert_2$ for all integers
    $t \ge t_0 \ge 0$. -/)]
theorem isUniformlyStableDTLTV_of_dtLyapunov_nonpos (A P : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ 0) :
    IsUniformlyStableDTLTV A :=
  (isUniformlyStableDTLTV_of_lyapunov A P η ρ hη hρ hPs hPb hdec).1

-- Discrete-time Lyapunov theorem: the bound on the transition matrix
/-- Under the hypotheses of the discrete-time Lyapunov theorem for uniform stability, the state
transition matrix satisfies `‖Φ(t, t₀)‖₂ ≤ √(ρ/η)` for all integers `t ≥ t₀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.11. -/
@[blueprint "thm:opNorm-two-dtSTM-le-sqrt-of-dtLyapunov-nonpos"
  (title := "Discrete-time Lyapunov theorem: bound on the transition matrix")
  (statement := /-- Under the hypotheses of
    \cref{thm:isUniformlyStableDTLTV-of-dtLyapunov-nonpos}, namely $A(t), P(t) \in
    \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, $\eta, \rho > 0$, and for every integer
    $t \ge 0$: $P(t)^{\mathsf T} = P(t)$,
    $\eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2$ and
    $x^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x \le 0$ for all
    $x \in \mathbb{R}^n$, the state transition matrix (\cref{def:dtSTM}) satisfies
    (\cref{def:vectorNorm-opNorm})
    \[
    \lVert \Phi(t, t_0)\rVert_2 \le \sqrt{\frac{\rho}{\eta}} \qquad
    \text{for all integers } t \ge t_0 \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.11(i).
  -/)
  (proof := /-- Fix $v$ and let $x(t) = \Phi(t, t_0)v$, a solution from $x(t_0) = v$. With
    $V(t) = x(t)^{\mathsf T}P(t)x(t)$,
    \[
    V(t + 1) - V(t) = x(t)^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x(t) \le 0 ,
    \]
    since $x(t + 1) = A(t)x(t)$. So $V(t) \le V(t_0)$, and the sandwich gives
    $\eta\lVert x(t)\rVert_2^2 \le V(t) \le V(t_0) \le \rho\lVert v\rVert_2^2$, i.e.
    $\lVert \Phi(t, t_0)v\rVert_2 \le \sqrt{\rho/\eta}\,\lVert v\rVert_2$. -/)]
theorem opNorm_two_dtSTM_le_sqrt_of_dtLyapunov_nonpos (A P : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ 0) :
    ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → (lpNorm ℝ 2).opNorm (dtSTM A t t₀) ≤ Real.sqrt (ρ / η) :=
  (isUniformlyStableDTLTV_of_lyapunov A P η ρ hη hρ hPs hPb hdec).2

-- Discrete-time Lyapunov theorem: the decay rate is at most the upper bound
/-- Let `n ≥ 1` and let `P(t)`, `t ≥ 0`, be symmetric with `ηI ≤ P(t) ≤ ρI`, `η, ρ > 0`. If
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ -νI` for every integer `t ≥ 0`, then `ν ≤ ρ`. The hypothesis
`n ≥ 1` is needed: for `n = 0` every `ν` satisfies the decrease condition.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.11. -/
@[blueprint "thm:le-of-dtLyapunov-le-neg"
  (title := "Discrete-time Lyapunov theorem: the decrease rate is at most the upper bound")
  (statement := /-- Let $n \ge 1$, let $A(t), P(t) \in \mathbb{R}^{n\times n}$ for
    $t \in \mathbb{Z}$, and let $\eta, \rho > 0$. Suppose that for every integer $t \ge 0$,
    $P(t)^{\mathsf T} = P(t)$ and
    $\eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2$ for all
    $x \in \mathbb{R}^n$ (so $P$ is uniformly bounded and positive definite,
    \cref{def:isUniformlyBoundedPosDef}). If $\nu > 0$ and
    \[
    x^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x \le -\nu\lVert x\rVert_2^2
    \]
    for every integer $t \ge 0$ and every $x \in \mathbb{R}^n$, then $\nu \le \rho$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.11(ii).
  -/)
  (proof := /-- Take a unit vector $e$ (it exists since $n \ge 1$) and $t = 0$. Since
    $e^{\mathsf T}A(0)^{\mathsf T}P(1)A(0)e = (A(0)e)^{\mathsf T}P(1)(A(0)e) \ge
    \eta\lVert A(0)e\rVert_2^2 \ge 0$, the hypothesis gives
    $\nu = \nu\lVert e\rVert_2^2 \le e^{\mathsf T}P(0)e \le \rho$. -/)]
theorem le_of_dtLyapunov_le_neg (hn : 0 < n) (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    ν ≤ ρ :=
  (isUniformlyExponentiallyStableDTLTV_of_lyapunov hn A P η ρ hη hρ hPs hPb ν hν hdec).1

-- Discrete-time Lyapunov theorem: uniform exponential stability
/-- Let `n ≥ 1` and let `P(t)`, `t ≥ 0`, be symmetric with `ηI ≤ P(t) ≤ ρI`, `η, ρ > 0`. If
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ -νI` for some `ν > 0` and every integer `t ≥ 0`, the origin of
`x(t + 1) = A(t)x(t)` is uniformly exponentially stable. ControlLib's
`DiscreteSystem.globallyExponentiallyStable_of_lyapunov` has the same rate but needs a
time-invariant system and Lyapunov function.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.11. -/
@[blueprint "thm:isUniformlyExponentiallyStableDTLTV-of-dtLyapunov-le-neg"
  (title := "Discrete-time Lyapunov theorem: uniform exponential stability")
  (statement := /-- Under the hypotheses of \cref{thm:le-of-dtLyapunov-le-neg}, namely $n \ge 1$,
    $A(t), P(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, $\eta, \rho, \nu > 0$, and
    for every integer $t \ge 0$: $P(t)^{\mathsf T} = P(t)$,
    $\eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2$ and
    $x^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x \le -\nu\lVert x\rVert_2^2$
    for all $x \in \mathbb{R}^n$, the origin of $x(t + 1) = A(t)x(t)$ is uniformly exponentially
    stable (\cref{def:isUniformlyExponentiallyStableDTLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.11(ii).
  -/)
  (proof := /-- Apply \cref{thm:lpNorm-two-le-rpow-of-dtLyapunov-le-neg} to the solutions
    $x(t) = \Phi(t, t_0)v$ (\cref{def:dtSTM}): with $\theta_0 = \sqrt{1 - \nu/\rho} \in [0, 1)$
    (by \cref{thm:le-of-dtLyapunov-le-neg}),
    $\lVert \Phi(t, t_0)\rVert_2 \le \sqrt{\rho/\eta}\,\theta_0^{t - t_0}$
    (\cref{def:vectorNorm-opNorm}). Then $M = \max\{\sqrt{\rho/\eta}, 1\} \ge 1$ and
    $\theta = \max\{\theta_0, \tfrac12\} \in (0, 1)$ give
    $\lVert \Phi(t, t_0)\rVert_2 \le M\theta^{t - t_0}$. -/)]
theorem isUniformlyExponentiallyStableDTLTV_of_dtLyapunov_le_neg (hn : 0 < n)
    (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    IsUniformlyExponentiallyStableDTLTV A :=
  (isUniformlyExponentiallyStableDTLTV_of_lyapunov hn A P η ρ hη hρ hPs hPb ν hν hdec).2.1

-- Discrete-time Lyapunov theorem: the exponential bound on solutions
/-- Under the hypotheses of the discrete-time Lyapunov theorem for uniform exponential stability,
every solution of `x(t + 1) = A(t)x(t)` from `t₀ ≥ 0` satisfies
`‖x(t)‖₂ ≤ √(ρ/η)(1 - ν/ρ)^{(t - t₀)/2}‖x(t₀)‖₂` for all integers `t ≥ t₀` (a real power).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 11.11. -/
@[blueprint "thm:lpNorm-two-le-rpow-of-dtLyapunov-le-neg"
  (title := "Discrete-time Lyapunov theorem: exponential bound on solutions")
  (statement := /-- Under the hypotheses of \cref{thm:le-of-dtLyapunov-le-neg}, namely $n \ge 1$,
    $A(t), P(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, $\eta, \rho, \nu > 0$, and
    for every integer $t \ge 0$: $P(t)^{\mathsf T} = P(t)$,
    $\eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2$ and
    $x^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x \le -\nu\lVert x\rVert_2^2$
    for all $x \in \mathbb{R}^n$: let $t_0 \ge 0$ be an integer and let
    $x : \mathbb{Z} \to \mathbb{R}^n$ satisfy $x(t + 1) = A(t)x(t)$ for all integers
    $t \ge t_0$. Then for all integers $t \ge t_0$,
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\rho}{\eta}}\Bigl(1 -
    \frac{\nu}{\rho}\Bigr)^{(t - t_0)/2}\lVert x(t_0)\rVert_2 ,
    \]
    a real power of the base $1 - \nu/\rho \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~11.11(ii).
  -/)
  (proof := /-- Let $V(t) = x(t)^{\mathsf T}P(t)x(t)$. Since $x(t + 1) = A(t)x(t)$,
    \[
    V(t + 1) - V(t) = x(t)^{\mathsf T}\bigl(A(t)^{\mathsf T}P(t + 1)A(t) - P(t)\bigr)x(t)
    \le -\nu\lVert x(t)\rVert_2^2 \le -\frac{\nu}{\rho}V(t) ,
    \]
    so $V(t + 1) \le (1 - \nu/\rho)V(t)$, the factor lying in $[0, 1)$ by
    \cref{thm:le-of-dtLyapunov-le-neg}. By induction
    $V(t) \le (1 - \nu/\rho)^{t - t_0}V(t_0)$, and the sandwich
    $\eta\lVert x\rVert_2^2 \le x^{\mathsf T}P(t)x \le \rho\lVert x\rVert_2^2$ gives
    $\eta\lVert x(t)\rVert_2^2 \le \rho(1 - \nu/\rho)^{t - t_0}\lVert x(t_0)\rVert_2^2$; take
    square roots. -/)]
theorem lpNorm_two_le_rpow_of_dtLyapunov_le_neg (hn : 0 < n)
    (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * lpNorm ℝ 2 x ^ 2)
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -ν * lpNorm ℝ 2 x ^ 2) :
    ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t → lpNorm ℝ 2 (x t) ≤
        Real.sqrt (ρ / η) * (1 - ν / ρ) ^ (((t - t₀ : ℤ) : ℝ) / 2) * lpNorm ℝ 2 (x t₀) :=
  (isUniformlyExponentiallyStableDTLTV_of_lyapunov hn A P η ρ hη hρ hPs hPb ν hν hdec).2.2

end PartsC

end LinearSystems
