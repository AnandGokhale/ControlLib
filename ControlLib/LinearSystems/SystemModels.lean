/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Continuous
public import ControlLib.LinearSystems.Discrete
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ControlLib.Analysis.FrechetDerivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Architect

/-!
# Linear system models

Results of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Chapter 5, that are not already in Mathlib or ControlLib. The state-space models themselves are
ControlLib's `LinearSystems.ContinuousLTV`, `ContinuousLTI`, `DiscreteLTV` and `DiscreteLTI`; an
equilibrium of `ẋ = f(x, u)` is written `f x̄ ū = 0`, and a fixed point of `x⁺ = f(x, u)` is
Mathlib's `Function.IsFixedPt (f · ū) x̄`.

* `Matrix.companion`, `LinearSystems.ContinuousLTI.companion` — the companion form
  `(A_c, B_c, C_c, 0)` of an input–output model;
* `LinearSystems.IsIOSolution` — the input–output model `y⁽ⁿ⁾ + Σ αᵢ y⁽ⁱ⁾ = β₀ u`;
* `ContinuousSystem.linearization` — the linearized dynamics `x̂' = A(t) x̂ + B(t) û` of a
  continuous-time system along a reference `(x̄, ū)`;
* `ContinuousSystemWithOutput.linearization` — the linearization of a system with outputs, a
  `ContinuousLTV` of partial Fréchet derivatives, whose dynamics are the previous ones;
* `ContinuousSystem.deviation`, `ContinuousSystemWithOutput.deviation` — the dynamics of the
  deviations `x - x̄`, `u - ū`;
* `DiscreteSystem.linearization`, `DiscreteSystemWithOutput.linearization` — the same in discrete
  time; with outputs, a `DiscreteLTV` of Jacobian matrices.
-/

@[expose] public section

namespace Matrix

/-- The **companion matrix** of the coefficients `α₀, …, α_{n-1}`: ones on the superdiagonal, last
row `-α₀, …, -α_{n-1}`, zeros elsewhere. Its characteristic polynomial is
`sⁿ + α_{n-1} sⁿ⁻¹ + ⋯ + α₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "def:matrix-companion"
  (title := "Companion matrix")
  (statement := /-- The \emph{companion matrix} of $\alpha_0, \dots, \alpha_{n-1}$ is
    \[
    A_c = \begin{bmatrix}0 & 1 & 0 & \cdots & 0\\
                0 & 0 & 1 & \cdots & 0\\
                \vdots & & & \ddots & \vdots\\
                0 & 0 & 0 & \cdots & 1\\
                -\alpha_0 & -\alpha_1 & -\alpha_2 & \cdots & -\alpha_{n-1}\end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)]
def companion {R : Type*} [Zero R] [One R] [Neg R] {n : ℕ} (α : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  of fun i j => if (i : ℕ) + 1 = n then -α j else if (j : ℕ) = i + 1 then 1 else 0

end Matrix

namespace LinearSystems

/-- The **companion form** of the input–output model `y⁽ⁿ⁾ + α_{n-1} y⁽ⁿ⁻¹⁾ + ⋯ + α₀ y = β₀ u`:
the single-input single-output LTI system with `A_c = Matrix.companion α`,
`B_c = (0, …, 0, β₀)ᵀ`, `C_c = (1, 0, …, 0)` and `D_c = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "def:continuousLTI-companion"
  (title := "Companion form")
  (statement := /-- The \emph{companion form} of the I/O model
    (\cref{def:isIOSolution}) with coefficients $\alpha_0, \dots, \alpha_{n-1}, \beta_0$ is the
    single-input single-output LTI model $(A_c, B_c, C_c, 0)$, where $A_c$ is the companion
    matrix (\cref{def:matrix-companion}) and
    \[
    B_c = \begin{bmatrix}0\\ \vdots\\ 0\\ \beta_0\end{bmatrix}, \qquad
    C_c = \begin{bmatrix}1 & 0 & \cdots & 0\end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)]
def ContinuousLTI.companion {R : Type*} [Ring R] {n : ℕ} (α : Fin n → R) (β₀ : R) :
    ContinuousLTI (Fin n) (Fin 1) (Fin 1) R where
  A := Matrix.companion α
  B := Matrix.of fun i _ => if (i : ℕ) + 1 = n then β₀ else 0
  C := Matrix.of fun _ j => if (j : ℕ) = 0 then 1 else 0
  D := 0

/-- The scalar signals `u`, `y` satisfy the **input–output model** of order `n`,
`y⁽ⁿ⁾ + α_{n-1} y⁽ⁿ⁻¹⁾ + ⋯ + α₁ ẏ + α₀ y = β₀ u` at every time `t`. The derivatives are classical:
`y, ẏ, …, y⁽ⁿ⁻¹⁾` are differentiable everywhere, so that every derivative in the equation exists.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.2. -/
@[blueprint "def:isIOSolution"
  (title := "Input–output model")
  (statement := /-- An \emph{input--output} (I/O) model of order $n$ is a linear differential
    equation relating a scalar output $y$ and a scalar input $u$,
    \[
    \frac{d^n y}{dt^n} + \alpha_{n-1}\frac{d^{n-1} y}{dt^{n-1}} + \dots
    + \alpha_1 \frac{dy}{dt} + \alpha_0\, y
    = \beta_0\, u ,
    \]
    with constant real coefficients $\alpha_0, \dots, \alpha_{n-1}, \beta_0$. The pair $(u, y)$
    satisfies it when $y, \dot y, \dots, y^{(n-1)}$ are differentiable on $\mathbb{R}$ and the
    equation holds at every $t \in \mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.2.
  -/)]
def IsIOSolution {n : ℕ} (α : Fin n → ℝ) (β₀ : ℝ) (u y : ℝ → ℝ) : Prop :=
  (∀ k < n, Differentiable ℝ (iteratedDeriv k y)) ∧
    ∀ t, iteratedDeriv n y t + ∑ i : Fin n, α i * iteratedDeriv i y t = β₀ * u t

end LinearSystems

namespace ContinuousSystem

/-- The **linearization** of the system `ẋ = F(t, x, u)` along the reference `(x̄, ū)`: the
system `x̂' = A(t) x̂ + B(t) û` with the partial derivatives `A(t) = ∂F/∂x`, `B(t) = ∂F/∂u`
evaluated at `(t, x̄(t), ū(t))`.

The definition makes no assumption; the theorems about it assume that `(x̄, ū)` is a trajectory,
or an equilibrium, and that `F` is differentiable there.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "def:continuousSystem-linearization"
  (title := "Linearized dynamics along a reference")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system
    (\cref{def:continuousSystem}) on normed spaces, and let $(\bar x(t), \bar u(t))$ be a
    reference. The \emph{linearization} of the system along $(\bar x, \bar u)$ is the system
    \[
    \dot{\hat x} = A(t)\hat x + B(t)\hat u, \qquad
    A(t) = \frac{\partial F}{\partial x}, \quad B(t) = \frac{\partial F}{\partial u},
    \]
    with the partial derivatives evaluated at $(t, \bar x(t), \bar u(t))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)]
noncomputable def linearization {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (s : ContinuousSystem E U) (xbar : ℝ → E)
    (ubar : ℝ → U) : ContinuousSystem E U where
  F t x u := fderiv ℝ (fun x => s.F t x (ubar t)) (xbar t) x +
    fderiv ℝ (fun u => s.F t (xbar t) u) (ubar t) u

@[simp] lemma linearization_F {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (s : ContinuousSystem E U) (xbar : ℝ → E)
    (ubar : ℝ → U) (t : ℝ) (x : E) (u : U) :
    (s.linearization xbar ubar).F t x u = fderiv ℝ (fun x => s.F t x (ubar t)) (xbar t) x +
      fderiv ℝ (fun u => s.F t (xbar t) u) (ubar t) u := rfl

/-- The **deviation system** of `ẋ = F(t, x, u)` about the reference `(x̄, ū)`: the system in the
deviations `x̂ = x - x̄`, `û = u - ū`, `x̂' = F(t, x̄ + x̂, ū + û) - F(t, x̄, ū)`.

Its right-hand side is the linearization's plus a remainder that is small near `(0, 0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "def:continuousSystem-deviation"
  (title := "Deviation system")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system
    (\cref{def:continuousSystem}) and $(\bar x(t), \bar u(t))$ a reference. The \emph{deviation
    system} about $(\bar x, \bar u)$ is
    \[
    \dot{\hat x} = F(t, \bar x + \hat x, \bar u + \hat u) - F(t, \bar x, \bar u),
    \]
    with $\bar x$, $\bar u$ evaluated at $t$. Its right-hand side is that of the linearization
    (\cref{def:continuousSystem-linearization}) plus a remainder.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)]
def deviation {E U : Type*} [AddCommGroup E] [AddCommGroup U] (s : ContinuousSystem E U)
    (xbar : ℝ → E) (ubar : ℝ → U) : ContinuousSystem E U where
  F t xhat uhat := s.F t (xbar t + xhat) (ubar t + uhat) - s.F t (xbar t) (ubar t)

end ContinuousSystem

namespace ContinuousSystemWithOutput

/-- The **linearization** of the system `ẋ = F(t, x, u)`, `y = h(t, x, u)` along the reference
`(x̄, ū)`: the linear time-varying system with the partial derivatives
`A(t) = ∂F/∂x`, `B(t) = ∂F/∂u`, `C(t) = ∂h/∂x`, `D(t) = ∂h/∂u`, evaluated at `(t, x̄(t), ū(t))`.

The definition makes no assumption; the theorems about it assume that `(x̄, ū)` is a trajectory,
or an equilibrium, and that `F` and `h` are differentiable there.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[simps, blueprint "def:continuousSystemWithOutput-linearization"
  (title := "Linearization along a reference")
  (statement := /-- Let $\dot x = F(t, x, u)$, $y = h(t, x, u)$ be a continuous-time system with
    outputs (\cref{def:continuousSystemWithOutput}) on normed spaces, and let
    $(\bar x(t), \bar u(t))$ be a reference. The \emph{linearization} of the system along
    $(\bar x, \bar u)$ is the LTV model
    $\dot{\hat x} = A(t)\hat x + B(t)\hat u$, $\hat y = C(t)\hat x + D(t)\hat u$ with
    \[
    A(t) = \frac{\partial F}{\partial x}, \quad B(t) = \frac{\partial F}{\partial u}, \quad
    C(t) = \frac{\partial h}{\partial x}, \quad D(t) = \frac{\partial h}{\partial u},
    \]
    all evaluated at $(t, \bar x(t), \bar u(t))$. For a time-invariant system at an equilibrium
    this is the book's linearization (Theorem 5.2); along a trajectory it is the linearization
    along a trajectory.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)]
noncomputable def linearization {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : ContinuousSystemWithOutput E U Y) (xbar : ℝ → E) (ubar : ℝ → U) :
    LinearSystems.ContinuousLTV E U Y where
  A t := fderiv ℝ (fun x => s.F t x (ubar t)) (xbar t)
  B t := fderiv ℝ (fun u => s.F t (xbar t) u) (ubar t)
  C t := fderiv ℝ (fun x => s.h t x (ubar t)) (xbar t)
  D t := fderiv ℝ (fun u => s.h t (xbar t) u) (ubar t)

/-- The dynamics of the linearization are the linearization of the dynamics: without its output
equation, the LTV system `s.linearization x̄ ū` is `ContinuousSystem.linearization`. -/
@[blueprint "lem:continuousSystemWithOutput-toContinuousSystem-linearization"
  (title := "The dynamics of the linearization")
  (latexEnv := "lemma")
  (statement := /-- The state equation of the linearization
    (\cref{def:continuousSystemWithOutput-linearization}) of a system with outputs along
    $(\bar x, \bar u)$ is the linearization (\cref{def:continuousSystem-linearization}) of its
    state equation along $(\bar x, \bar u)$. -/)]
theorem toContinuousSystem_linearization {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : ContinuousSystemWithOutput E U Y) (xbar : ℝ → E) (ubar : ℝ → U) :
    (s.linearization xbar ubar).toContinuousSystem.toContinuousSystem =
      s.toContinuousSystem.linearization xbar ubar := rfl

/-- The **deviation system** of `ẋ = F(t, x, u)`, `y = h(t, x, u)` about the reference `(x̄, ū)`:
the system in the deviations `x̂ = x - x̄`, `û = u - ū`, `ŷ = y - ȳ`,
`x̂' = F(t, x̄ + x̂, ū + û) - F(t, x̄, ū)`, `ŷ = h(t, x̄ + x̂, ū + û) - h(t, x̄, ū)`.

Its dynamics are `ContinuousSystem.deviation`, and its output is the linearization's plus a
remainder that is small near `(0, 0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "def:continuousSystemWithOutput-deviation"
  (title := "Deviation system with outputs")
  (statement := /-- Let $\dot x = F(t, x, u)$, $y = h(t, x, u)$ be a continuous-time system with
    outputs (\cref{def:continuousSystemWithOutput}) and $(\bar x(t), \bar u(t))$ a reference. The
    \emph{deviation system} about $(\bar x, \bar u)$ has the dynamics of
    \cref{def:continuousSystem-deviation} and the output deviation as output:
    \[
    \dot{\hat x} = F(t, \bar x + \hat x, \bar u + \hat u) - F(t, \bar x, \bar u), \qquad
    \hat y = h(t, \bar x + \hat x, \bar u + \hat u) - h(t, \bar x, \bar u),
    \]
    with $\bar x$, $\bar u$ evaluated at $t$. Its right-hand side is that of the linearization
    (\cref{def:continuousSystemWithOutput-linearization}) plus a remainder.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)]
def deviation {E U Y : Type*} [AddCommGroup E] [AddCommGroup U] [AddCommGroup Y]
    (s : ContinuousSystemWithOutput E U Y) (xbar : ℝ → E) (ubar : ℝ → U) :
    ContinuousSystemWithOutput E U Y where
  toContinuousSystem := s.toContinuousSystem.deviation xbar ubar
  h t xhat uhat := s.h t (xbar t + xhat) (ubar t + uhat) - s.h t (xbar t) (ubar t)

end ContinuousSystemWithOutput

namespace DiscreteSystem

/-- The **linearization** of the discrete-time system `x⁺ = F(k, x, u)` along the reference
`(x̄, ū)`: the system `x̂⁺ = A(k) x̂ + B(k) û` with the partial derivatives `A(k) = ∂F/∂x`,
`B(k) = ∂F/∂u` evaluated at `(k, x̄(k), ū(k))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[blueprint "def:discreteSystem-linearization"
  (title := "Linearized dynamics of a discrete-time system")
  (statement := /-- Let $x(k+1) = F(k, x(k), u(k))$ be a discrete-time system
    (\cref{def:discreteSystem}) on normed spaces, and let $(\bar x(k), \bar u(k))$ be a
    reference. The \emph{linearization} of the system along $(\bar x, \bar u)$ is the system
    \[
    \hat x(k+1) = A(k)\hat x(k) + B(k)\hat u(k), \qquad
    A(k) = \frac{\partial F}{\partial x}, \quad B(k) = \frac{\partial F}{\partial u},
    \]
    with the partial derivatives evaluated at $(k, \bar x(k), \bar u(k))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)]
noncomputable def linearization {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (s : DiscreteSystem E U) (xbar : ℕ → E)
    (ubar : ℕ → U) : DiscreteSystem E U where
  F k x u := fderiv ℝ (fun x => s.F k x (ubar k)) (xbar k) x +
    fderiv ℝ (fun u => s.F k (xbar k) u) (ubar k) u

@[simp] lemma linearization_F {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (s : DiscreteSystem E U) (xbar : ℕ → E)
    (ubar : ℕ → U) (k : ℕ) (x : E) (u : U) :
    (s.linearization xbar ubar).F k x u = fderiv ℝ (fun x => s.F k x (ubar k)) (xbar k) x +
      fderiv ℝ (fun u => s.F k (xbar k) u) (ubar k) u := rfl

end DiscreteSystem

namespace DiscreteSystemWithOutput

/-- The **linearization** of the discrete-time system `x⁺ = F(k, x, u)`, `y = h(k, x, u)` on
`ℝ^X`, `ℝ^U`, `ℝ^Y` along the reference `(x̄, ū)`: the linear time-varying system whose matrices
are the Jacobians `A(k) = ∂F/∂x`, `B(k) = ∂F/∂u`, `C(k) = ∂h/∂x`, `D(k) = ∂h/∂u` at
`(k, x̄(k), ū(k))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[simps, blueprint "def:discreteSystemWithOutput-linearization"
  (title := "Linearization of a discrete-time system")
  (statement := /-- Let $x(k+1) = F(k, x(k), u(k))$, $y(k) = h(k, x(k), u(k))$ be a discrete-time
    system with outputs (\cref{def:discreteSystemWithOutput}) on $\mathbb{R}^n$, $\mathbb{R}^m$,
    $\mathbb{R}^p$, and let $(\bar x(k), \bar u(k))$ be a reference. The \emph{linearization} along
    $(\bar x, \bar u)$ is the discrete-time LTV model
    $\hat x(k+1) = A(k)\hat x(k) + B(k)\hat u(k)$, $\hat y(k) = C(k)\hat x(k) + D(k)\hat u(k)$
    with the Jacobian matrices
    \[
    A(k) = \frac{\partial F}{\partial x}, \quad B(k) = \frac{\partial F}{\partial u}, \quad
    C(k) = \frac{\partial h}{\partial x}, \quad D(k) = \frac{\partial h}{\partial u}
    \]
    at $(k, \bar x(k), \bar u(k))$. At a fixed point $(\bar x, \bar u)$ of a time-invariant
    iteration this is the book's linearization of a map.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)]
noncomputable def linearization {X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] (s : DiscreteSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ)) (xbar : ℕ → X → ℝ)
    (ubar : ℕ → U → ℝ) : LinearSystems.DiscreteLTV X U Y ℝ where
  A k := LinearMap.toMatrix'
    (fderiv ℝ (fun x => s.F k x (ubar k)) (xbar k) : (X → ℝ) →ₗ[ℝ] X → ℝ)
  B k := LinearMap.toMatrix'
    (fderiv ℝ (fun u => s.F k (xbar k) u) (ubar k) : (U → ℝ) →ₗ[ℝ] X → ℝ)
  C k := LinearMap.toMatrix'
    (fderiv ℝ (fun x => s.h k x (ubar k)) (xbar k) : (X → ℝ) →ₗ[ℝ] Y → ℝ)
  D k := LinearMap.toMatrix'
    (fderiv ℝ (fun u => s.h k (xbar k) u) (ubar k) : (U → ℝ) →ₗ[ℝ] Y → ℝ)

/-- The dynamics of the linearization are the linearization of the dynamics: without its output
equation, the LTV system `s.linearization x̄ ū` is `DiscreteSystem.linearization`. -/
@[blueprint "lem:discreteSystemWithOutput-toDiscreteSystem-linearization"
  (title := "The dynamics of the discrete-time linearization")
  (latexEnv := "lemma")
  (statement := /-- The state equation of the linearization
    (\cref{def:discreteSystemWithOutput-linearization}) of a discrete-time system with outputs
    along $(\bar x, \bar u)$ is the linearization (\cref{def:discreteSystem-linearization}) of its
    state equation along $(\bar x, \bar u)$. -/)
  (proof := /-- The matrix of a linear map times a vector is the map applied to the vector. -/)]
theorem toDiscreteSystem_linearization {X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] (s : DiscreteSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ)) (xbar : ℕ → X → ℝ)
    (ubar : ℕ → U → ℝ) :
    (s.linearization xbar ubar).toDiscreteSystem.toDiscreteSystem =
      s.toDiscreteSystem.linearization xbar ubar := by
  ext k x u i
  simp [LinearMap.toMatrix'_mulVec]

end DiscreteSystemWithOutput

section timeinv

/-!
## Linearization at a constant reference is time-invariant (N8, N10)

The book's statements that the linearization of a time-invariant system at an equilibrium
(continuous time) or a fixed point (discrete time) is an LTI model. The equilibrium and
fixed-point hypotheses are not needed for time invariance: any constant reference will do.
-/

namespace ContinuousSystemWithOutput

/-- The linearization of a time-invariant system at a constant reference `(x̄, ū)` is
time-invariant: its coefficients `A(t)`, `B(t)`, `C(t)`, `D(t)` do not depend on `t`, so it is an
LTI model. In particular this holds at an equilibrium `F(t, x̄, ū) = 0`, which is the book's
setting; the equilibrium itself is not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "lem:continuousSystemWithOutput-isTimeInvariant-linearization"
  (title := "Linearization at a constant reference is time-invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = F(t, x, u)$, $y = h(t, x, u)$ be a time-invariant
    continuous-time system (\cref{def:continuousSystemWithOutput-isTimeInvariant}) on real normed
    spaces $E$, $U$, $Y$, and let $\bar x \in E$, $\bar u \in U$. Then the linearization
    (\cref{def:continuousSystemWithOutput-linearization}) along the constant reference
    $(\bar x, \bar u)$ is time-invariant (\cref{def:continuousLTV-isTimeInvariant}): its
    coefficients
    \[
    A(t) = \frac{\partial F}{\partial x}, \quad B(t) = \frac{\partial F}{\partial u}, \quad
    C(t) = \frac{\partial h}{\partial x}, \quad D(t) = \frac{\partial h}{\partial u},
    \]
    evaluated at $(t, \bar x, \bar u)$, are the same at every time $t$, so it is an LTI model
    $\dot{\hat x} = A\hat x + B\hat u$, $\hat y = C\hat x + D\hat u$. In particular this holds
    at an equilibrium, $F(t, \bar x, \bar u) = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2.
  -/)
  (proof := /-- At every time $t$ the coefficients are partial derivatives of $F(t, \cdot, \cdot)$
    and $h(t, \cdot, \cdot)$ at the same point $(\bar x, \bar u)$, and by time invariance these
    functions are the same for every $t$. -/)]
theorem IsTimeInvariant.linearization {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : ContinuousSystemWithOutput E U Y} (hs : s.IsTimeInvariant) (xbar : E) (ubar : U) :
    (s.linearization (fun _ => xbar) (fun _ => ubar)).IsTimeInvariant := by
  intro t t'
  -- By time invariance, `F(t, ·, ·) = F(t', ·, ·)` and `h(t, ·, ·) = h(t', ·, ·)`.
  obtain ⟨hF, hh⟩ := hs t t'
  -- Each coefficient is a partial derivative of `F t` or `h t` at the same point `(x̄, ū)`.
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearization_A, linearization_A, hF]
  · rw [linearization_B, linearization_B, hF]
  · rw [linearization_C, linearization_C, hh]
  · rw [linearization_D, linearization_D, hh]

/-- The linearization of `ẋ = f(x, u)`, `y = g(x, u)` at a constant reference `(x̄, ū)`, for
instance an equilibrium `f(x̄, ū) = 0`, is time-invariant: an LTI model.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[simp, blueprint "lem:continuousSystemWithOutput-isTimeInvariant-linearization-controlledTI"
  (title := "Linearization at an equilibrium is an LTI model")
  (latexEnv := "lemma")
  (statement := /-- Let $f : E \times U \to E$ and $g : E \times U \to Y$ on real normed spaces,
    and let $\bar x \in E$, $\bar u \in U$. The linearization
    (\cref{def:continuousSystemWithOutput-linearization}) of $\dot x = f(x, u)$, $y = g(x, u)$
    (\cref{def:continuousSystemWithOutput-controlledTI}) along the constant reference
    $(\bar x, \bar u)$ is time-invariant (\cref{def:continuousLTV-isTimeInvariant}): its
    coefficients $A = \partial f/\partial x$, $B = \partial f/\partial u$,
    $C = \partial g/\partial x$, $D = \partial g/\partial u$, evaluated at $(\bar x, \bar u)$,
    are the same at every time, so it is an LTI model $\dot{\hat x} = A\hat x + B\hat u$,
    $\hat y = C\hat x + D\hat u$. In particular this holds at an equilibrium,
    $f(\bar x, \bar u) = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2.
  -/)
  (proof := /-- The system is time-invariant
    (\cref{lem:continuousSystemWithOutput-isTimeInvariant-controlledTI}); apply
    \cref{lem:continuousSystemWithOutput-isTimeInvariant-linearization}. -/)]
theorem isTimeInvariant_linearization_controlledTI {E U Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (f : E → U → E) (g : E → U → Y) (xbar : E) (ubar : U) :
    ((controlledTI f g).linearization (fun _ => xbar) (fun _ => ubar)).IsTimeInvariant :=
  (isTimeInvariant_controlledTI f g).linearization xbar ubar

end ContinuousSystemWithOutput

namespace DiscreteSystemWithOutput

/-- The linearization of a time-invariant discrete-time system at a constant reference `(x̄, ū)`
is time-invariant: its Jacobian matrices `A(k)`, `B(k)`, `C(k)`, `D(k)` do not depend on `k`, so it
is a discrete-time LTI model. In particular this holds at a fixed point `F(k, x̄, ū) = x̄`, which is
the book's setting; the fixed point itself is not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[blueprint "lem:discreteSystemWithOutput-isTimeInvariant-linearization"
  (title := "Linearization of a map at a constant reference is time-invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $x(k+1) = F(k, x(k), u(k))$, $y(k) = h(k, x(k), u(k))$ be a
    time-invariant discrete-time system (\cref{def:discreteSystemWithOutput-isTimeInvariant}) on
    $\mathbb{R}^n$, $\mathbb{R}^m$, $\mathbb{R}^p$, and let $\bar x \in \mathbb{R}^n$,
    $\bar u \in \mathbb{R}^m$. Then the linearization
    (\cref{def:discreteSystemWithOutput-linearization}) along the constant reference
    $(\bar x, \bar u)$ is time-invariant (\cref{def:discreteLTV-isTimeInvariant}): its Jacobian
    matrices
    \[
    A(k) = \frac{\partial F}{\partial x}, \quad B(k) = \frac{\partial F}{\partial u}, \quad
    C(k) = \frac{\partial h}{\partial x}, \quad D(k) = \frac{\partial h}{\partial u},
    \]
    evaluated at $(k, \bar x, \bar u)$, are the same at every step $k$, so it is a discrete-time
    LTI model $\hat x(k+1) = A\hat x(k) + B\hat u(k)$, $\hat y(k) = C\hat x(k) + D\hat u(k)$.
    In particular this holds at a fixed point, $F(k, \bar x, \bar u) = \bar x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)
  (proof := /-- At every step $k$ the coefficients are Jacobians of $F(k, \cdot, \cdot)$ and
    $h(k, \cdot, \cdot)$ at the same point $(\bar x, \bar u)$, and by time invariance these
    functions are the same for every $k$. -/)]
theorem IsTimeInvariant.linearization {X U Y : Type*} [Fintype X] [DecidableEq X] [Fintype U]
    [DecidableEq U] {s : DiscreteSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ)}
    (hs : s.IsTimeInvariant) (xbar : X → ℝ) (ubar : U → ℝ) :
    (s.linearization (fun _ => xbar) (fun _ => ubar)).IsTimeInvariant := by
  intro k k'
  -- By time invariance, `F(k, ·, ·) = F(k', ·, ·)` and `h(k, ·, ·) = h(k', ·, ·)`.
  obtain ⟨hF, hh⟩ := hs k k'
  -- Each coefficient is the Jacobian of `F k` or `h k` at the same point `(x̄, ū)`.
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearization_A, linearization_A, hF]
  · rw [linearization_B, linearization_B, hF]
  · rw [linearization_C, linearization_C, hh]
  · rw [linearization_D, linearization_D, hh]

/-- The linearization of the iteration `x⁺ = f(x, u)`, `y = g(x, u)` at a constant reference
`(x̄, ū)`, for instance a fixed point `f(x̄, ū) = x̄`, is time-invariant: a discrete-time LTI
model.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[simp, blueprint "lem:discreteSystemWithOutput-isTimeInvariant-linearization-controlledTI"
  (title := "Linearization of a map at a fixed point is an LTI model")
  (latexEnv := "lemma")
  (statement := /-- Let $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^n$ and
    $g : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^p$, and let $\bar x \in \mathbb{R}^n$,
    $\bar u \in \mathbb{R}^m$. The linearization
    (\cref{def:discreteSystemWithOutput-linearization}) of the iteration
    $x(k+1) = f(x(k), u(k))$, $y(k) = g(x(k), u(k))$
    (\cref{def:discreteSystemWithOutput-controlledTI}) along the constant reference
    $(\bar x, \bar u)$ is time-invariant (\cref{def:discreteLTV-isTimeInvariant}): its Jacobian
    matrices $A = \partial f/\partial x$, $B = \partial f/\partial u$, $C = \partial g/\partial x$,
    $D = \partial g/\partial u$, evaluated at $(\bar x, \bar u)$, are the same at every step, so
    it is a discrete-time LTI model $\hat x(k+1) = A\hat x(k) + B\hat u(k)$,
    $\hat y(k) = C\hat x(k) + D\hat u(k)$. In particular this holds at a fixed point,
    $f(\bar x, \bar u) = \bar x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)
  (proof := /-- The system is time-invariant
    (\cref{lem:discreteSystemWithOutput-isTimeInvariant-controlledTI}); apply
    \cref{lem:discreteSystemWithOutput-isTimeInvariant-linearization}. -/)]
theorem isTimeInvariant_linearization_controlledTI {X U Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype U] [DecidableEq U] (f : (X → ℝ) → (U → ℝ) → X → ℝ)
    (g : (X → ℝ) → (U → ℝ) → Y → ℝ) (xbar : X → ℝ) (ubar : U → ℝ) :
    ((controlledTI f g).linearization (fun _ => xbar) (fun _ => ubar)).IsTimeInvariant :=
  (isTimeInvariant_controlledTI f g).linearization xbar ubar

end DiscreteSystemWithOutput

end timeinv

section equilibrium

/-!
## Equilibria are constant trajectories (Pappas, Definition 5.4)

The equilibrium condition `f x̄ ū = 0` is written inline (decision D3). The direction
"equilibrium ⇒ constant trajectory" is ControlLib's `ContinuousSystem.isTrajectoryOn_const`;
the results below give the equivalence.
-/

namespace ContinuousSystem

/-- **A constant state is a trajectory exactly when the field vanishes there almost always.**
The constant map `t ↦ x̄` is a trajectory of `ẋ = F(t, x, u)` under the input `u` if and only if
`F(t, x̄, u(t)) = 0` for almost every `t`. Trajectories are Carathéodory solutions, so the field
can be changed on a null set of times without changing the trajectories: "for every `t`" would
be false.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.4. -/
@[blueprint "thm:continuousSystem-isTrajectory-const-iff-ae"
  (title := "Constant trajectories of a continuous-time system")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system
    (\cref{def:continuousSystem}) whose state space $E$ is a real Banach space, let
    $u : \mathbb{R} \to U$ be an input and let $\bar x \in E$. The constant map
    $x(t) \equiv \bar x$ is a trajectory (\cref{def:continuousSystem-isTrajectory}) of the system
    forced by $u$ (\cref{def:continuousSystem-forcedBy}) if and only if
    $F(t, \bar x, u(t)) = 0$ for almost every $t \in \mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.4.
  -/)]
theorem isTrajectory_const_iff_ae {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : ContinuousSystem E U) (u : ℝ → U) (xbar : E) :
    (s.forcedBy u).IsTrajectory (fun _ => xbar) ↔ ∀ᵐ t, s.F t xbar (u t) = 0 := by
  constructor
  · -- A trajectory has derivative `F(t, x(t), u(t))` at almost every `t`; the constant map
    -- has derivative `0` everywhere, so the two agree almost everywhere.
    intro htraj
    filter_upwards [IsTrajectoryOn.ae_hasDerivAt htraj] with t hderiv
    rw [interior_univ] at hderiv
    rw [← forcedBy_vectorField s u t xbar]
    exact (hderiv (Set.mem_univ t)).unique (hasDerivAt_const t xbar)
  · -- If the field vanishes almost everywhere, it is integrable with integral `0` on every
    -- interval, which is the increment `x̄ - x̄` of the constant map.
    intro hzero a b _ _
    have hzero_on_interval :
        ∀ᵐ t, t ∈ Set.uIoc a b → (s.forcedBy u).vectorField t xbar = (0 : ℝ → E) t := by
      filter_upwards [hzero] with t ht _
      simpa using ht
    have hintegrable :
        IntervalIntegrable (fun τ => (s.forcedBy u).vectorField τ xbar)
          MeasureTheory.volume a b :=
      (intervalIntegrable_const (c := (0 : E))).congr_ae
        (MeasureTheory.ae_restrict_of_ae (by
          filter_upwards [hzero] with t ht
          simpa using ht.symm))
    have hintegral : ∫ τ in a..b, (s.forcedBy u).vectorField τ xbar = 0 := by
      rw [intervalIntegral.integral_congr_ae hzero_on_interval]
      simp
    refine ⟨hintegrable, ?_⟩
    rw [hintegral, sub_self]

/-- **An equilibrium is a constant trajectory, and conversely.** For the time-invariant system
`ẋ = f(x, u)`, the constant map `x(t) ≡ x̄` is a trajectory under the constant
input `u(t) ≡ ū` if and only if `(x̄, ū)` is an equilibrium, `f(x̄, ū) = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.4. -/
@[blueprint "thm:continuousSystem-isTrajectory-controlledTI-const-iff"
  (title := "Equilibria are constant trajectories")
  (statement := /-- Let $\dot x = f(x, u)$ be a time-invariant continuous-time system
    (\cref{def:continuousSystem-controlledTI}) whose state space $E$ is a real Banach space, and
    let $\bar x \in E$ and $\bar u \in U$. The constant map $x(t) \equiv \bar x$ is a
    trajectory (\cref{def:continuousSystem-isTrajectory}) under the constant input
    $u(t) \equiv \bar u$ if and only if $f(\bar x, \bar u) = 0$, that is, if and only if
    $(\bar x, \bar u)$ is an \emph{equilibrium}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.4.
  -/)]
theorem isTrajectory_controlledTI_const_iff {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : E → U → E) (xbar : E) (ubar : U) :
    ((controlledTI f).forcedBy fun _ => ubar).IsTrajectory (fun _ => xbar) ↔
      f xbar ubar = 0 := by
  -- By the general result the condition is `f x̄ ū = 0` for almost every `t`; it does not
  -- depend on `t`, so "almost every `t`" is the same as "always".
  rw [isTrajectory_const_iff_ae]
  simp

end ContinuousSystem

end equilibrium

section deviation

/-!
## Deviation dynamics (Pappas, Theorem 5.2 and Definition 5.5)

The deviations `x̂ = x - x̄`, `û = u - ū` of a trajectory from a reference trajectory are a
trajectory of the deviation system `ContinuousSystem.deviation`, and conversely. By definition the
deviation system's right-hand side is the linearization's, `A(t) x̂ + B(t) û`, plus the remainder
`r`; the book's `ẋ̂ = A x̂ + B û + r` therefore needs no separate remainder definition, and the
smallness of `r` is a separate result.
-/

namespace ContinuousSystem

/-- **The deviations from a reference trajectory are a trajectory of the deviation system.** If
`x` is a trajectory of `ẋ = F(t, x, u)` under the input `u` on `I`, and `x̄` is a trajectory under
`ū` on `I`, then `x̂ = x - x̄` is a trajectory of the deviation system
`ẋ̂ = F(t, x̄ + x̂, ū + û) - F(t, x̄, ū)` under `û = u - ū` on `I`.

Writing this right-hand side as `A(t) x̂ + B(t) û + r(t, x̂, û)`, with `A`, `B` the coefficients of
the linearization `s.linearization x̄ ū` and `r` the remainder, gives the book's deviation equation;
the statement itself does not involve `r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "thm:continuousSystem-isTrajectoryOn-deviation"
  (title := "Deviation dynamics")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system on a Banach space $E$.
    Let $x$ be a trajectory under the input $u$ on $I$, and let $\bar x$ be a trajectory under
    the input $\bar u$ on $I$ (\cref{def:continuousSystem-isTrajectoryOn}). Then the deviations
    $\hat x = x - \bar x$, $\hat u = u - \bar u$ satisfy
    \[
    \dot{\hat x} = F(t, \bar x + \hat x, \bar u + \hat u) - F(t, \bar x, \bar u),
    \]
    that is, $\hat x$ is a trajectory on $I$ of the deviation system
    (\cref{def:continuousSystem-deviation}) under $\hat u$.

    Writing the right-hand side as $A(t)\hat x + B(t)\hat u + r(t, \hat x, \hat u)$, with $A$,
    $B$ the coefficients of the linearization (\cref{def:continuousSystem-linearization}) and $r$
    the remainder, this is the book's deviation equation
    $\dot{\hat x} = A(t)\hat x + B(t)\hat u + r$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)
  (proof := /-- On each segment $[a, b] \subseteq I$, subtract the integral equation of
    $\bar x$ from that of $x$. -/)]
theorem IsTrajectoryOn.deviation {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [AddCommGroup U] {s : ContinuousSystem E U}
    {u ubar : ℝ → U} {x xbar : ℝ → E} {I : Set ℝ}
    (hx : (s.forcedBy u).IsTrajectoryOn x I)
    (hxbar : (s.forcedBy ubar).IsTrajectoryOn xbar I) :
    ((s.deviation xbar ubar).forcedBy (u - ubar)).IsTrajectoryOn (x - xbar) I := by
  intro a b hab hab_sub
  obtain ⟨hint, heq⟩ := hx a b hab hab_sub
  obtain ⟨hint_bar, heq_bar⟩ := hxbar a b hab hab_sub
  -- Along `x̂ = x - x̄` under `û = u - ū`, the deviation system's right-hand side
  -- `F(t, x̄ + x̂, ū + û) - F(t, x̄, ū)` is the difference of the two right-hand sides.
  have hfield :
      (fun τ => ((s.deviation xbar ubar).forcedBy (u - ubar)).vectorField τ ((x - xbar) τ)) =
        fun τ => (s.forcedBy u).vectorField τ (x τ) - (s.forcedBy ubar).vectorField τ (xbar τ) := by
    funext τ
    simp only [forcedBy_vectorField, ContinuousSystem.deviation, Pi.sub_apply]
    rw [add_sub_cancel, add_sub_cancel]
  rw [hfield]
  refine ⟨hint.sub hint_bar, ?_⟩
  -- Subtract the integral equation of `x̄` from that of `x`.
  rw [intervalIntegral.integral_sub hint hint_bar, ← heq, ← heq_bar]
  simp only [Pi.sub_apply]
  abel

/-- **A reference trajectory plus a trajectory of the deviation system is a trajectory.** If `x̄`
is a trajectory of `ẋ = F(t, x, u)` under `ū` on `I`, and `x̂` is a trajectory of the deviation
system about `(x̄, ū)` under `û` on `I`, then `x̄ + x̂` is a trajectory under `ū + û` on `I`. This
is the converse of `ContinuousSystem.IsTrajectoryOn.deviation`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "lem:continuousSystem-isTrajectoryOn-of-deviation"
  (title := "Trajectories from deviations")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system on a Banach space $E$,
    and let $\bar x$ be a trajectory under the input $\bar u$ on $I$
    (\cref{def:continuousSystem-isTrajectoryOn}). If $\hat x$ is a trajectory on $I$ of the
    deviation system about $(\bar x, \bar u)$ (\cref{def:continuousSystem-deviation}) under
    $\hat u$, then $\bar x + \hat x$ is a trajectory of the system under $\bar u + \hat u$ on
    $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)
  (proof := /-- On each segment $[a, b] \subseteq I$, add the integral equations of $\bar x$
    and $\hat x$. -/)]
theorem IsTrajectoryOn.of_deviation {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [AddCommGroup U] {s : ContinuousSystem E U}
    {ubar uhat : ℝ → U} {xbar xhat : ℝ → E} {I : Set ℝ}
    (hxhat : ((s.deviation xbar ubar).forcedBy uhat).IsTrajectoryOn xhat I)
    (hxbar : (s.forcedBy ubar).IsTrajectoryOn xbar I) :
    (s.forcedBy (ubar + uhat)).IsTrajectoryOn (xbar + xhat) I := by
  intro a b hab hab_sub
  obtain ⟨hint_hat, heq_hat⟩ := hxhat a b hab hab_sub
  obtain ⟨hint_bar, heq_bar⟩ := hxbar a b hab hab_sub
  -- Along `x̄ + x̂` under `ū + û`, the right-hand side `F(t, x̄ + x̂, ū + û)` is the deviation
  -- system's right-hand side plus `F(t, x̄, ū)`.
  have hfield : (fun τ => (s.forcedBy (ubar + uhat)).vectorField τ ((xbar + xhat) τ)) =
      fun τ => ((s.deviation xbar ubar).forcedBy uhat).vectorField τ (xhat τ) +
        (s.forcedBy ubar).vectorField τ (xbar τ) := by
    funext τ
    simp only [forcedBy_vectorField, ContinuousSystem.deviation, Pi.add_apply]
    rw [sub_add_cancel]
  rw [hfield]
  refine ⟨hint_hat.add hint_bar, ?_⟩
  -- Add the integral equations of `x̂` and `x̄`.
  rw [intervalIntegral.integral_add hint_hat hint_bar, ← heq_hat, ← heq_bar]
  simp only [Pi.add_apply]
  abel

/-- **The deviations from a reference trajectory are a trajectory of the deviation system**, for
all time. If `x` is a trajectory of `ẋ = F(t, x, u)` under `u`, and `x̄` is a trajectory under
`ū`, then `x̂ = x - x̄` is a trajectory of the deviation system about `(x̄, ū)` under `û = u - ū`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "lem:continuousSystem-isTrajectory-deviation"
  (title := "Deviation dynamics for all time")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system on a Banach space $E$.
    If $x$ is a trajectory under $u$ and $\bar x$ is a trajectory under $\bar u$
    (\cref{def:continuousSystem-isTrajectory}), then $\hat x = x - \bar x$ is a trajectory of the
    deviation system about $(\bar x, \bar u)$ (\cref{def:continuousSystem-deviation}) under
    $\hat u = u - \bar u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)
  (proof := /-- \cref{thm:continuousSystem-isTrajectoryOn-deviation} with
    $I = \mathbb{R}$. -/)]
theorem IsTrajectory.deviation {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [AddCommGroup U] {s : ContinuousSystem E U}
    {u ubar : ℝ → U} {x xbar : ℝ → E}
    (hx : (s.forcedBy u).IsTrajectory x)
    (hxbar : (s.forcedBy ubar).IsTrajectory xbar) :
    ((s.deviation xbar ubar).forcedBy (u - ubar)).IsTrajectory (x - xbar) :=
  IsTrajectoryOn.deviation hx hxbar

/-- **A reference trajectory plus a trajectory of the deviation system is a trajectory**, for all
time. If `x̄` is a trajectory of `ẋ = F(t, x, u)` under `ū`, and `x̂` is a trajectory of the
deviation system about `(x̄, ū)` under `û`, then `x̄ + x̂` is a trajectory under `ū + û`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2 and Definition 5.5. -/
@[blueprint "lem:continuousSystem-isTrajectory-of-deviation"
  (title := "Trajectories from deviations for all time")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system on a Banach space $E$,
    and let $\bar x$ be a trajectory under $\bar u$
    (\cref{def:continuousSystem-isTrajectory}). If $\hat x$ is a trajectory of the deviation
    system about $(\bar x, \bar u)$ (\cref{def:continuousSystem-deviation}) under $\hat u$, then
    $\bar x + \hat x$ is a trajectory of the system under $\bar u + \hat u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2 and Definition 5.5.
  -/)
  (proof := /-- \cref{lem:continuousSystem-isTrajectoryOn-of-deviation} with
    $I = \mathbb{R}$. -/)]
theorem IsTrajectory.of_deviation {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [AddCommGroup U] {s : ContinuousSystem E U}
    {ubar uhat : ℝ → U} {xbar xhat : ℝ → E}
    (hxhat : ((s.deviation xbar ubar).forcedBy uhat).IsTrajectory xhat)
    (hxbar : (s.forcedBy ubar).IsTrajectory xbar) :
    (s.forcedBy (ubar + uhat)).IsTrajectory (xbar + xhat) :=
  IsTrajectoryOn.of_deviation hxhat hxbar

end ContinuousSystem

end deviation

section remainder

/-!
## The linearization remainder (Pappas, Theorem 5.2)

Near a point `(x̄, ū)` where `f` is differentiable, `f(x̄ + x̂, ū + û)` is
`f(x̄, ū) + (∂f/∂x) x̂ + (∂f/∂u) û` up to a remainder that is `o(‖x̂‖ + ‖û‖)`. Stated for any
normed spaces, so one theorem covers the state equation `f` and the output equation `h`; then
in terms of the deviation system and the linearization: the state equation for a
`ContinuousSystem`, the output equation for a `ContinuousSystemWithOutput`.
-/

open Asymptotics Filter Topology

/-- **The linearization remainder is small.** If `f(x, u)` is differentiable at `(x̄, ū)`, the
remainder
`r(x̂, û) = f(x̄ + x̂, ū + û) - f(x̄, ū) - (∂f/∂x) x̂ - (∂f/∂u) û`,
with the partial derivatives taken at `(x̄, ū)`, is `o(‖x̂‖ + ‖û‖)` as `(x̂, û) → 0`: the book's
`‖r‖ / (‖x̂‖ + ‖û‖) → 0`. The codomain `F` is any normed space, so applied to the state equation
`f` this is the state part of the theorem, and applied to the output equation `h` it is the
output part, with `C = ∂h/∂x` and `D = ∂h/∂u`. At an equilibrium `f(x̄, ū) = 0`; without one, it
is the affine approximation of the Remark that follows the theorem.

This is more general than the book: differentiability at the single point `(x̄, ū)` instead of
continuous differentiability, any normed spaces instead of `ℝⁿ`, `ℝᵐ`, and no equilibrium.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "lem:differentiableAt-isLittleO-linearization-remainder"
  (title := "The linearization remainder")
  (latexEnv := "lemma")
  (statement := /-- Let $E$, $U$, $F$ be real normed spaces and let $f : E \times U \to F$ be
    differentiable at $(\bar x, \bar u)$. Let
    \[
    A = \frac{\partial f}{\partial x}(\bar x, \bar u), \qquad
    B = \frac{\partial f}{\partial u}(\bar x, \bar u)
    \]
    be its partial derivatives, and define the remainder
    \[
    r(\hat x, \hat u) = f(\bar x + \hat x, \bar u + \hat u) - f(\bar x, \bar u)
      - A\hat x - B\hat u .
    \]
    Then $r$ is small compared with the deviations:
    \[
    \lim_{(\hat x, \hat u)\to 0}\
    \frac{\left\lVert r(\hat x, \hat u)\right\rVert}{\left\lVert \hat x\right\rVert +
    \left\lVert \hat u\right\rVert} = 0 ,
    \]
    that is, $r(\hat x, \hat u) = o(\lVert \hat x\rVert + \lVert \hat u\rVert)$. Applied to the
    state equation $f$ this is the book's remainder estimate; applied to the output equation $h$
    it is the output part, with $C = \partial h/\partial x$ and $D = \partial h/\partial u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2.
  -/)]
theorem DifferentiableAt.isLittleO_linearization_remainder {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → U → F} {xbar : E} {ubar : U}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (xbar, ubar)) :
    (fun ((xhat, uhat) : E × U) =>
        f (xbar + xhat) (ubar + uhat) - f xbar ubar
          - fderiv ℝ (fun x => f x ubar) xbar xhat - fderiv ℝ (fun u => f xbar u) ubar uhat)
      =o[𝓝 0] fun ((xhat, uhat) : E × U) => ‖xhat‖ + ‖uhat‖ := by
  -- Differentiability of `f` at `(x̄, ū)`: the remainder against the full derivative `Df` is
  -- `o(‖(x̂, û)‖)`.
  have hD := hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt
  -- The partial derivatives are `Df` restricted to the two factors `E` and `U`.
  have hx : fderiv ℝ (fun x => f x ubar) xbar =
      (fderiv ℝ (Function.uncurry f) (xbar, ubar)).comp (ContinuousLinearMap.inl ℝ E U) :=
    fderiv_eq_fderiv_uncurry_comp_inl hf
  have hu : fderiv ℝ (fun u => f xbar u) ubar =
      (fderiv ℝ (Function.uncurry f) (xbar, ubar)).comp (ContinuousLinearMap.inr ℝ E U) :=
    fderiv_eq_fderiv_uncurry_comp_inr hf
  -- The norm on `E × U` is the max norm, so `‖(x̂, û)‖ ≤ ‖x̂‖ + ‖û‖`.
  have hnorm : (fun p : E × U => p) =O[𝓝 0] fun ((xhat, uhat) : E × U) => ‖xhat‖ + ‖uhat‖ := by
    refine isBigO_of_le _ fun ⟨xhat, uhat⟩ => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_prod_le_iff.2
      ⟨le_add_of_nonneg_right (norm_nonneg _), le_add_of_nonneg_left (norm_nonneg _)⟩
  -- Since `Df (x̂, û) = Df (x̂, 0) + Df (0, û) = (∂f/∂x) x̂ + (∂f/∂u) û`, our remainder is the
  -- remainder against `Df`; and `o(‖(x̂, û)‖)` is `o(‖x̂‖ + ‖û‖)`.
  refine (hD.congr_left fun ⟨xhat, uhat⟩ => ?_).trans_isBigO hnorm
  have hsplit : ((xhat, uhat) : E × U) = (xhat, 0) + (0, uhat) := by simp
  rw [hx, hu]
  simp only [Function.uncurry_apply_pair, Prod.mk_add_mk, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [hsplit, map_add, sub_add_eq_sub_sub]

namespace ContinuousSystem

/-- **The deviation dynamics are the linearization plus a small remainder.** Let `(x̄, ū)` be a
reference for `ẋ = F(t, x, u)` and let `F(t, ·, ·)` be differentiable at `(x̄(t), ū(t))`. Then
the right-hand side of the deviation system differs from that of the linearization,
`A(t) x̂ + B(t) û`, by a remainder that is `o(‖x̂‖ + ‖û‖)` as `(x̂, û) → 0`. For a time-invariant
system at an equilibrium this is the book's `x̂' = A x̂ + B û + r(x̂, û)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "thm:continuousSystem-isLittleO-deviation-F-sub-linearization"
  (title := "Jacobian linearization: the state equation")
  (statement := /-- Let $\dot x = F(t, x, u)$ be a continuous-time system on real normed spaces,
    $(\bar x(t), \bar u(t))$ a reference, and $t \in \mathbb{R}$ a time at which
    $F(t, \cdot, \cdot)$ is differentiable at $(\bar x(t), \bar u(t))$. Let
    $A(t) = \partial F/\partial x$, $B(t) = \partial F/\partial u$ at $(t, \bar x(t), \bar u(t))$
    be the coefficients of the linearization (\cref{def:continuousSystem-linearization}). Then
    the right-hand side of the deviation system (\cref{def:continuousSystem-deviation}) at time
    $t$ is
    \[
    F(t, \bar x(t) + \hat x, \bar u(t) + \hat u) - F(t, \bar x(t), \bar u(t))
      = A(t)\hat x + B(t)\hat u + r(\hat x, \hat u), \qquad
    \lim_{(\hat x, \hat u)\to 0}\
    \frac{\left\lVert r(\hat x, \hat u)\right\rVert}{\left\lVert \hat x\right\rVert +
    \left\lVert \hat u\right\rVert} = 0 .
    \]
    For a time-invariant system $\dot x = f(x, u)$ at an equilibrium $(\bar x, \bar u)$ this is
    the book's Jacobian linearization.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2.
  -/)]
theorem isLittleO_deviation_F_sub_linearization {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (s : ContinuousSystem E U) (xbar : ℝ → E) (ubar : ℝ → U) (t : ℝ)
    (hF : DifferentiableAt ℝ (Function.uncurry (s.F t)) (xbar t, ubar t)) :
    (fun ((xhat, uhat) : E × U) =>
        (s.deviation xbar ubar).F t xhat uhat - (s.linearization xbar ubar).F t xhat uhat)
      =o[𝓝 0] fun ((xhat, uhat) : E × U) => ‖xhat‖ + ‖uhat‖ := by
  -- Unfolding the deviation and the linearization, this is the remainder of `F t` at
  -- `(x̄(t), ū(t))`.
  refine (hF.isLittleO_linearization_remainder).congr_left ?_
  rintro ⟨xhat, uhat⟩
  simp only [deviation, linearization, sub_sub, add_assoc]

end ContinuousSystem

namespace ContinuousSystemWithOutput

/-- **The output deviation is the linearization's output plus a small remainder.** Let `(x̄, ū)`
be a reference for the system with output `y = h(t, x, u)`, and let `h(t, ·, ·)` be
differentiable at `(x̄(t), ū(t))`. Then the output of the deviation system differs from that of
the linearization, `C(t) x̂ + D(t) û`, by a remainder that is `o(‖x̂‖ + ‖û‖)` as `(x̂, û) → 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "thm:continuousSystemWithOutput-isLittleO-deviation-h-sub-linearization"
  (title := "Jacobian linearization: the output equation")
  (statement := /-- Let $\dot x = F(t, x, u)$, $y = h(t, x, u)$ be a continuous-time system on
    real normed spaces, $(\bar x(t), \bar u(t))$ a reference, and $t \in \mathbb{R}$ a time at
    which $h(t, \cdot, \cdot)$ is differentiable at $(\bar x(t), \bar u(t))$. Let
    $C(t) = \partial h/\partial x$, $D(t) = \partial h/\partial u$ at
    $(t, \bar x(t), \bar u(t))$ be the coefficients of the linearization
    (\cref{def:continuousSystemWithOutput-linearization}). Then the output equation of the
    deviation system (\cref{def:continuousSystemWithOutput-deviation}) at time $t$ is
    \[
    h(t, \bar x(t) + \hat x, \bar u(t) + \hat u) - h(t, \bar x(t), \bar u(t))
      = C(t)\hat x + D(t)\hat u + r(\hat x, \hat u), \qquad
    \lim_{(\hat x, \hat u)\to 0}\
    \frac{\left\lVert r(\hat x, \hat u)\right\rVert}{\left\lVert \hat x\right\rVert +
    \left\lVert \hat u\right\rVert} = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.2.
  -/)]
theorem isLittleO_deviation_h_sub_linearization {E U Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : ContinuousSystemWithOutput E U Y) (xbar : ℝ → E) (ubar : ℝ → U) (t : ℝ)
    (hh : DifferentiableAt ℝ (Function.uncurry (s.h t)) (xbar t, ubar t)) :
    (fun ((xhat, uhat) : E × U) =>
        (s.deviation xbar ubar).h t xhat uhat
          - ((s.linearization xbar ubar).C t xhat + (s.linearization xbar ubar).D t uhat))
      =o[𝓝 0] fun ((xhat, uhat) : E × U) => ‖xhat‖ + ‖uhat‖ := by
  -- Unfolding the deviation and the linearization, this is the remainder of `h t` at
  -- `(x̄(t), ū(t))`.
  refine (hh.isLittleO_linearization_remainder).congr_left ?_
  rintro ⟨xhat, uhat⟩
  simp only [deviation, linearization, sub_sub, add_assoc]

end ContinuousSystemWithOutput

end remainder

section jacobian

/-!
## Jacobian entries are partial derivatives (N7)

The entry `(i, j)` of the matrix of the Fréchet derivative of `g : 𝕜^ι → 𝕜^κ` at `x` is the
one-variable partial derivative `∂gᵢ/∂xⱼ (x)`. As corollaries, the entries of the matrices
`A(k)` and `B(k)` of `DiscreteSystemWithOutput.linearization` are the partial derivatives of `F`.
-/

-- `Fintype κ` is needed for the norm on `κ → 𝕜`; the linter does not see it.
set_option linter.unusedFintypeInType false in
/-- **Jacobian entries are partial derivatives.** If `g : 𝕜^ι → 𝕜^κ` is differentiable at `x`,
the entry `(i, j)` of the matrix of its derivative at `x` is the partial derivative
`∂gᵢ/∂xⱼ (x)`: the derivative of `gᵢ` along the `j`-th coordinate, with the other coordinates of
`x` held fixed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "thm:toMatrix-fderiv-apply-eq-deriv"
  (title := "The Jacobian matrix has the partial derivatives as entries")
  (statement := /-- Let $g : \mathbb{K}^n \to \mathbb{K}^p$ be differentiable at $x$. Then
    the entry $(i, j)$ of the matrix of the derivative $Dg(x)$ is the partial derivative
    $\partial g_i / \partial x_j\,(x)$: the derivative of $g_i$ along the $j$-th coordinate,
    the other coordinates of $x$ held fixed. In particular the matrices
    $A = \partial f/\partial x$, $B = \partial f/\partial u$, $C = \partial h/\partial x$,
    $D = \partial h/\partial u$ of a linearization are the Jacobians of the book.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~5.2.
  -/)
  (proof := /-- By the chain rule the slice $s \mapsto g(x_1, \dots, s, \dots, x_n)$ has
    derivative $Dg(x) e_j$ at $s = x_j$; its $i$-th component is the entry $(i, j)$. -/)]
theorem DifferentiableAt.toMatrix'_fderiv_apply_eq_deriv {𝕜 ι κ : Type*}
    [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {g : (ι → 𝕜) → κ → 𝕜} {x : ι → 𝕜}
    (hg : DifferentiableAt 𝕜 g x) (i : κ) (j : ι) :
    LinearMap.toMatrix' ↑(fderiv 𝕜 g x) i j =
      deriv (fun s => g (Function.update x j s) i) (x j) := by
  -- Chain rule: the slice `s ↦ g(x with xⱼ := s)` has derivative `Dg(x) eⱼ` at `s = xⱼ`.
  have hslice : HasDerivAt (fun s => g (Function.update x j s))
      (fderiv 𝕜 g x (Pi.single j 1)) (x j) := by
    have hg_at_slice : HasFDerivAt g (fderiv 𝕜 g x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      exact hg.hasFDerivAt
    exact hg_at_slice.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
  -- Taking the `i`-th component, the partial derivative `∂gᵢ/∂xⱼ (x)` is `(Dg(x) eⱼ)ᵢ`.
  have hpartial : deriv (fun s => g (Function.update x j s) i) (x j) =
      fderiv 𝕜 g x (Pi.single j 1) i :=
    ((hasDerivAt_pi.mp hslice) i).deriv
  -- The entry `(i, j)` of the matrix of `Dg(x)` is `(Dg(x) eⱼ)ᵢ` by definition
  -- (`toMatrix'` evaluates on the standard basis vector `eⱼ = Pi.single j 1`).
  rw [LinearMap.toMatrix'_apply, hpartial]
  rfl

namespace DiscreteSystemWithOutput

/-- **The entries of `A(k)` are partial derivatives.** If `x ↦ F(k, x, ū(k))` is differentiable
at `x̄(k)`, the entry `(i, j)` of the matrix `A(k)` of the linearization along `(x̄, ū)` is
`∂Fᵢ/∂xⱼ` at `(k, x̄(k), ū(k))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[blueprint "thm:discreteSystemWithOutput-linearization-A-apply"
  (title := "Entries of the state matrix of a discrete-time linearization")
  (statement := /-- Let $x(k+1) = F(k, x(k), u(k))$, $y(k) = h(k, x(k), u(k))$ be a
    discrete-time system on $\mathbb{R}^n$, $\mathbb{R}^m$, $\mathbb{R}^p$, let
    $(\bar x, \bar u)$ be a reference, and let $x \mapsto F(k, x, \bar u(k))$ be differentiable
    at $\bar x(k)$. Then the matrix $A(k)$ of the linearization
    (\cref{def:discreteSystemWithOutput-linearization}) has the entries
    \[
    A_{ij}(k) = \frac{\partial F_i}{\partial x_j}(k, \bar x(k), \bar u(k)).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)]
theorem linearization_A_apply {X U Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (s : DiscreteSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ))
    (xbar : ℕ → X → ℝ) (ubar : ℕ → U → ℝ) (k : ℕ)
    (hF : DifferentiableAt ℝ (fun x => s.F k x (ubar k)) (xbar k))
    (i j : X) :
    (s.linearization xbar ubar).A k i j =
      deriv (fun r => s.F k (Function.update (xbar k) j r) (ubar k) i) (xbar k j) :=
  hF.toMatrix'_fderiv_apply_eq_deriv i j

/-- **The entries of `B(k)` are partial derivatives.** If `u ↦ F(k, x̄(k), u)` is differentiable
at `ū(k)`, the entry `(i, j)` of the matrix `B(k)` of the linearization along `(x̄, ū)` is
`∂Fᵢ/∂uⱼ` at `(k, x̄(k), ū(k))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.6. -/
@[blueprint "thm:discreteSystemWithOutput-linearization-B-apply"
  (title := "Entries of the input matrix of a discrete-time linearization")
  (statement := /-- Let $x(k+1) = F(k, x(k), u(k))$, $y(k) = h(k, x(k), u(k))$ be a
    discrete-time system on $\mathbb{R}^n$, $\mathbb{R}^m$, $\mathbb{R}^p$, let
    $(\bar x, \bar u)$ be a reference, and let $u \mapsto F(k, \bar x(k), u)$ be differentiable
    at $\bar u(k)$. Then the matrix $B(k)$ of the linearization
    (\cref{def:discreteSystemWithOutput-linearization}) has the entries
    \[
    B_{ij}(k) = \frac{\partial F_i}{\partial u_j}(k, \bar x(k), \bar u(k)).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 5.6.
  -/)]
theorem linearization_B_apply {X U Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (s : DiscreteSystemWithOutput (X → ℝ) (U → ℝ) (Y → ℝ))
    (xbar : ℕ → X → ℝ) (ubar : ℕ → U → ℝ) (k : ℕ)
    (hF : DifferentiableAt ℝ (fun u => s.F k (xbar k) u) (ubar k))
    (i : X) (j : U) :
    (s.linearization xbar ubar).B k i j =
      deriv (fun r => s.F k (xbar k) (Function.update (ubar k) j r) i) (ubar k j) :=
  hF.toMatrix'_fderiv_apply_eq_deriv i j

end DiscreteSystemWithOutput

end jacobian

section companion

/-!
## The companion theorem (Pappas, Theorem 5.1)

An I/O model `y⁽ⁿ⁾ + α_{n-1} y⁽ⁿ⁻¹⁾ + ⋯ + α₀ y = β₀ u` and its companion form
`ẋ = A_c x + B_c u`, `y = C_c x` describe the same signals: the derivative vector
`(y, ẏ, …, y⁽ⁿ⁻¹⁾)` of an I/O solution is a trajectory of the companion form with output `y`, and
the first component of a trajectory of the companion form solves the I/O model.
-/

open MeasureTheory
open scoped Matrix

namespace LinearSystems

/-- The **derivative vector** `(y, ẏ, …, y⁽ⁿ⁻¹⁾)` of a scalar signal `y` at time `t`: the state
of the companion form, `x₁ = y, x₂ = ẏ, …, xₙ = y⁽ⁿ⁻¹⁾` (indices start at `0` in Lean).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "def:iteratedDerivVector"
  (title := "Derivative vector")
  (statement := /-- The \emph{derivative vector} of a scalar signal $y$ is
    \[
    x(t) = \begin{bmatrix} y(t) \\ \dot y(t) \\ \vdots \\ y^{(n-1)}(t) \end{bmatrix}
    \in \mathbb{R}^n,
    \]
    that is, $x_1 = y$, $x_2 = \dot y$, \dots, $x_n = y^{(n-1)}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)]
noncomputable def iteratedDerivVector (n : ℕ) (y : ℝ → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun k => iteratedDeriv k y t

@[simp] private lemma iteratedDerivVector_apply (n : ℕ) (y : ℝ → ℝ) (t : ℝ)
    (k : Fin n) : iteratedDerivVector n y t k = iteratedDeriv k y t :=
  rfl

/-- A non-last row of the companion matrix shifts the vector up by one. -/
private lemma companion_mulVec_apply_of_succ_lt {n : ℕ} (α : Fin n → ℝ) (v : Fin n → ℝ)
    (k : Fin n) (hk : (k : ℕ) + 1 < n) : (Matrix.companion α *ᵥ v) k = v ⟨k + 1, hk⟩ := by
  simp only [Matrix.companion, Matrix.mulVec, dotProduct, Matrix.of_apply,
    ite_eq_right hk.ne]
  -- Row `k` has a single `1`, in column `k + 1`; only that term of the sum survives.
  rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
  · simp
  · intro j _ hj
    rw [ite_eq_right, zero_mul]
    intro h
    exact hj (Fin.ext h)
  · simp

/-- The last row of the companion matrix is `-α`. -/
private lemma companion_mulVec_apply_of_succ_eq {n : ℕ} (α : Fin n → ℝ) (v : Fin n → ℝ)
    (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    (Matrix.companion α *ᵥ v) k = -∑ j, α j * v j := by
  simp [Matrix.companion, Matrix.mulVec, dotProduct, hk]

/-- The `k`-th component of the companion vector field `A_c z + B_c u(t)`. -/
private lemma companion_vectorField_apply {n : ℕ} (α : Fin n → ℝ) (β₀ : ℝ) (u : ℝ → ℝ)
    (t : ℝ) (z : Fin n → ℝ) (k : Fin n) :
    ((ContinuousLTI.companion α β₀).forcedBy fun t => ![u t]).vectorField t z k =
      (Matrix.companion α *ᵥ z) k + if (k : ℕ) + 1 = n then β₀ * u t else 0 := by
  by_cases hk : (k : ℕ) + 1 = n <;>
    simp [ContinuousLTI.companion, Matrix.mulVec, dotProduct, hk, mul_comm]

/-- A scalar as a vector of `ℝ¹` is that multiple of `![1]`. -/
private lemma vec1_eq_smul (r : ℝ) : (![r]) = r • (![(1 : ℝ)]) := by
  ext i
  fin_cases i
  simp

/-- Each component of a classical solution of the companion form has the derivative given by the
corresponding row of `A_c x + B_c u`. -/
private lemma companion_hasDerivAt_component_of_isIntegralCurve {n : ℕ} {α : Fin n → ℝ}
    {β₀ : ℝ} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurve x ((ContinuousLTI.companion α β₀).forcedBy fun t => ![u t]).vectorField)
    (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s => x s k)
      ((Matrix.companion α *ᵥ x t) k + if (k : ℕ) + 1 = n then β₀ * u t else 0) t := by
  have hcomponent := hasDerivAt_pi.1 (hx t) k
  rw [companion_vectorField_apply] at hcomponent
  exact hcomponent

/-- In every row but the last, the companion form has no input: along a trajectory, for any
input, the `k`-th state has classical derivative the `(k + 1)`-st. -/
private lemma companion_hasDerivAt_component_of_isTrajectory_of_lt {n : ℕ} {α : Fin n → ℝ}
    {β₀ : ℝ} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ((ContinuousLTI.companion α β₀).forcedBy fun t => ![u t]).IsTrajectory x) (k : ℕ)
    (hk : k + 1 < n) (t : ℝ) :
    HasDerivAt (fun s => x s ⟨k, by omega⟩) (x t ⟨k + 1, hk⟩) t := by
  set c := ContinuousLTI.companion α β₀
  have hcont : Continuous x :=
    continuousOn_univ.1 (hx.continuousOn Set.ordConnected_univ)
  have hnext : Continuous fun s => x s ⟨k + 1, hk⟩ := (continuous_apply _).comp hcont
  -- The `k`-th row of the field along `x` is `x_{k+1}`: no input in this row.
  have hrow : ∀ τ, (c.forcedBy fun t => ![u t]).vectorField τ (x τ) ⟨k, by omega⟩ =
      x τ ⟨k + 1, hk⟩ := by
    intro τ
    rw [companion_vectorField_apply, companion_mulVec_apply_of_succ_lt _ _ _ hk,
      ite_eq_right (by simp only; omega), add_zero]
  -- The `k`-th row of the integral form: `x_k(b) - x_k(a) = ∫ₐᵇ x_{k+1}`.
  have hint : ∀ a b, a ≤ b →
      x b ⟨k, by omega⟩ - x a ⟨k, by omega⟩ = ∫ τ in a..b, x τ ⟨k + 1, hk⟩ := by
    intro a b hab
    obtain ⟨hI, heq⟩ := hx a b hab (Set.subset_univ _)
    have h := congrFun heq ⟨k, by omega⟩
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
      ⟨k, by omega⟩).intervalIntegral_comp_comm hI
    simp only [ContinuousLinearMap.proj_apply] at hc
    rw [Pi.sub_apply] at h
    rw [h, ← hc]
    exact intervalIntegral.integral_congr fun τ _ => hrow τ
  -- So `x_k(s) = x_k(t - 1) + ∫_{t-1}^s x_{k+1}` near `t`, and the fundamental theorem applies.
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hnext.intervalIntegrable (t - 1) t)
    hnext.aestronglyMeasurable.stronglyMeasurableAtFilter hnext.continuousAt
  refine (hFTC.const_add (x (t - 1) ⟨k, by omega⟩)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (show t - 1 < t by linarith)] with s hs
  rw [← hint (t - 1) s (le_of_lt hs)]
  ring

/-- If every state but the last has classical derivative the next state, the state is the
derivative vector of its first component. -/
private lemma eq_iteratedDerivVector_of_hasDerivAt_succ {n : ℕ} [NeZero n] {x : ℝ → Fin n → ℝ}
    (h : ∀ (k : ℕ) (hk : k + 1 < n) (t : ℝ),
      HasDerivAt (fun s => x s ⟨k, by omega⟩) (x t ⟨k + 1, hk⟩) t) :
    x = iteratedDerivVector n (fun t => x t 0) := by
  -- Induction on `k`: `x₁⁽ᵏ⁾ = x_{k+1}`.
  have hstate : ∀ k (hk : k < n), iteratedDeriv k (fun t => x t 0) = fun t => x t ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hzero : (⟨0, hk⟩ : Fin n) = 0 := Fin.ext (by simp)
      rw [hzero, iteratedDeriv_zero]
    | succ k ih =>
      intro hk
      rw [iteratedDeriv_succ, ih (by omega)]
      funext t
      exact (h k hk t).deriv
  funext t
  ext k
  rw [iteratedDerivVector_apply, hstate k k.isLt]

/-- **From input–output to state space, classically.** If `(u, y)` satisfies the I/O model, for
any input `u`, the derivative vector `x = (y, ẏ, …, y⁽ⁿ⁻¹⁾)` is a classical solution of the
companion form `ẋ = A_c x + B_c u`: it has derivative `A_c x(t) + B_c u(t)` at every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "thm:isIOSolution-isIntegralCurve-companion"
  (title := "From input–output to state space, classically")
  (statement := /-- Let $u$ be any scalar signal and let $(u, y)$ satisfy the I/O model
    (\cref{def:isIOSolution}). Then the derivative vector
    $x = (y, \dot y, \dots, y^{(n-1)})^{\mathsf{T}}$ (\cref{def:iteratedDerivVector}) is
    differentiable with $\dot x(t) = A_c x(t) + B_c u(t)$ for every $t$, where $A_c$, $B_c$ are
    the matrices of the companion form (\cref{def:continuousLTI-companion}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- For $i = 1, \dots, n-1$, $\dot x_i = y^{(i)} = x_{i+1}$, which are the first
    $n - 1$ rows of $A_c$ with no input. For the last state, $\dot x_n = y^{(n)}$, and the I/O
    equation solved for $y^{(n)}$ is the last row of $A_c$ together with the last entry of
    $B_c$. -/)]
theorem IsIOSolution.isIntegralCurve_companion {n : ℕ} {α : Fin n → ℝ} {β₀ : ℝ} {u y : ℝ → ℝ}
    (hy : IsIOSolution α β₀ u y) :
    IsIntegralCurve (iteratedDerivVector n y)
      ((ContinuousLTI.companion α β₀).forcedBy fun t => ![u t]).vectorField := by
  obtain ⟨hdiff, hio⟩ := hy
  intro t
  refine hasDerivAt_pi.2 fun k => ?_
  -- The `k`-th state `y⁽ᵏ⁾` has derivative `y⁽ᵏ⁺¹⁾`.
  have hderiv : HasDerivAt (fun s => iteratedDeriv k y s) (iteratedDeriv (k + 1) y t) t := by
    rw [iteratedDeriv_succ]
    exact (hdiff k k.isLt t).hasDerivAt
  refine hderiv.congr_deriv ?_
  rw [companion_vectorField_apply]
  by_cases hlast : (k : ℕ) + 1 = n
  · -- Last row: `y⁽ⁿ⁾ = -Σ αᵢ y⁽ⁱ⁾ + β₀ u`, which is the I/O equation.
    rw [companion_mulVec_apply_of_succ_eq _ _ _ hlast, ite_eq_left hlast, hlast]
    have hio_t := hio t
    simp only [iteratedDerivVector_apply]
    linarith
  · -- Other rows: `y⁽ᵏ⁺¹⁾` is the next state, with no input.
    rw [companion_mulVec_apply_of_succ_lt _ _ _ (by omega), ite_eq_right hlast, add_zero]
    rfl

/-- **From input–output to state space.** If `(u, y)` satisfies the I/O model and `u` is locally
integrable, the derivative vector `x = (y, ẏ, …, y⁽ⁿ⁻¹⁾)` is a trajectory of the companion form
`ẋ = A_c x + B_c u`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "thm:isIOSolution-isTrajectory-companion"
  (title := "From input–output to state space")
  (statement := /-- Let $u$ be locally integrable and let $(u, y)$ satisfy the I/O model
    (\cref{def:isIOSolution}). Then the derivative vector
    $x = (y, \dot y, \dots, y^{(n-1)})^{\mathsf{T}}$ (\cref{def:iteratedDerivVector}) is a
    trajectory for all time of the companion form (\cref{def:continuousLTI-companion}),
    $\dot x = A_c x + B_c u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- For $i = 1, \dots, n-1$, the definition of the state variables gives directly
    $\dot x_i = y^{(i)} = x_{i+1}$, which are the first $n - 1$ rows of $A_c$ (a single $1$ in
    column $i + 1$) with no input. For the last state, $\dot x_n = y^{(n)}$, and the I/O equation
    solved for $y^{(n)}$ reads
    \[
    \begin{aligned}
    y^{(n)} &= -\alpha_{n-1}\, y^{(n-1)} - \dots - \alpha_1\, \dot y - \alpha_0\, y + \beta_0\, u\\
    &= -\alpha_{n-1}\, x_n - \dots - \alpha_1\, x_2 - \alpha_0\, x_1 + \beta_0\, u ,
    \end{aligned}
    \]
    which is the last row of $A_c$ together with the last entry of $B_c$. So $x$ is a classical
    solution; its right-hand side $A_c x + B_c u$ is locally integrable because $x$ is continuous
    and $u$ is locally integrable, so $x$ is a trajectory. -/)]
theorem IsIOSolution.isTrajectory_companion {n : ℕ} {α : Fin n → ℝ} {β₀ : ℝ} {u y : ℝ → ℝ}
    (hu : LocallyIntegrable u)
    (hy : IsIOSolution α β₀ u y) :
    ((ContinuousLTI.companion α β₀).forcedBy fun t => ![u t]).IsTrajectory
      (iteratedDerivVector n y) := by
  set c := ContinuousLTI.companion α β₀
  -- Step 1: `x = (y, ẏ, …, y⁽ⁿ⁻¹⁾)` is a classical solution of `ẋ = A_c x + B_c u`.
  have hclassical : IsIntegralCurve (iteratedDerivVector n y)
      (c.forcedBy fun t => ![u t]).vectorField :=
    hy.isIntegralCurve_companion
  -- Step 2: the right-hand side `A_c x(τ) + u(τ) • B_c 1` is locally integrable, because `x` is
  -- continuous and `u` is locally integrable; so `x` is a trajectory.
  have hsplit : ∀ τ, (c.forcedBy fun t => ![u t]).vectorField τ (iteratedDerivVector n y τ) =
        c.toLTV.A 0 (iteratedDerivVector n y τ) + u τ • c.toLTV.B 0 (![(1 : ℝ)]) := by
    intro τ
    rw [← map_smul, ← vec1_eq_smul]
    simp only [ContinuousLTV.vectorField_apply, ContinuousLTI.toLTV_A, ContinuousLTI.toLTV_B]
  refine ContinuousSystem.isTrajectoryOn_of_isIntegralCurveOn
    (hclassical.isIntegralCurveOn _) ?_
  intro a b _ _
  simp only [hsplit]
  have hu_ab : IntervalIntegrable u volume a b :=
    intervalIntegrable_iff.mpr <|
      (hu.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
  have hAx_ab : IntervalIntegrable (fun τ => c.toLTV.A 0 (iteratedDerivVector n y τ)) volume a b :=
    ((c.toLTV.A 0).continuous.comp hclassical.continuous).intervalIntegrable a b
  exact hAx_ab.add (hu_ab.smul_continuousOn continuousOn_const)

/-- **The output of the companion form is `y`.** For any scalar signals `u`, `y`, the output of
the companion form at the derivative vector `x(t) = (y(t), ẏ(t), …, y⁽ⁿ⁻¹⁾(t))` is
`C_c x(t) + D_c u(t) = y(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "lem:continuousLTI-outputMap-companion-iteratedDerivVector"
  (title := "Output of the companion form")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 1$ and let $u$, $y$ be any scalar signals. At every time $t$,
    the output of the companion form (\cref{def:continuousLTI-companion}) at the derivative
    vector $x(t) = (y(t), \dot y(t), \dots, y^{(n-1)}(t))^{\mathsf{T}}$
    (\cref{def:iteratedDerivVector}) is $C_c\, x(t) + D_c\, u(t) = y(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- $C_c = (1, 0, \dots, 0)$ picks the first component $x_1 = y$, and $D_c = 0$. -/)]
theorem ContinuousLTI.outputMap_companion_iteratedDerivVector {n : ℕ} [NeZero n]
    (α : Fin n → ℝ) (β₀ : ℝ) (u y : ℝ → ℝ) (t : ℝ) :
    (companion α β₀).outputMap (fun t => ![u t]) t (iteratedDerivVector n y t) = ![y t] := by
  ext i
  fin_cases i
  simp [ContinuousLTI.companion, Matrix.mulVec, dotProduct]

/-- **The state of the companion form is a derivative vector.** For any input `u`, if `x` is a
trajectory of the companion form `ẋ = A_c x + B_c u`, then `x = (x₁, ẋ₁, …, x₁⁽ⁿ⁻¹⁾)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "lem:continuousLTI-eq-iteratedDerivVector-of-isTrajectory-companion"
  (title := "The state of the companion form is a derivative vector")
  (latexEnv := "lemma")
  (statement := /-- Let $n \ge 1$, let $u$ be any scalar signal and let $x$ be a trajectory for
    all time of the companion form (\cref{def:continuousLTI-companion}),
    $\dot x = A_c x + B_c u$. Then $x$ is the derivative vector
    (\cref{def:iteratedDerivVector}) of its first component: $x_{k+1} = x_1^{(k)}$ for
    $k = 0, \dots, n - 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- The first $n - 1$ rows of the companion form contain no input: they say
    $x_{k+1}(b) - x_{k+1}(a) = \int_a^b x_{k+2}$, and $x_{k+2}$ is continuous, so
    $\dot x_{k+1} = x_{k+2}$ everywhere. Inductively $x_{k+1} = x_1^{(k)}$. -/)]
theorem ContinuousLTI.eq_iteratedDerivVector_of_isTrajectory_companion {n : ℕ} [NeZero n]
    {α : Fin n → ℝ} {β₀ : ℝ} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ((companion α β₀).forcedBy fun t => ![u t]).IsTrajectory x) :
    x = iteratedDerivVector n (fun t => x t 0) :=
  eq_iteratedDerivVector_of_hasDerivAt_succ
    (companion_hasDerivAt_component_of_isTrajectory_of_lt hx)

/-- **From state space to input–output, classically.** For any input `u`, if `x` is a classical
solution of the companion form `ẋ = A_c x + B_c u` (derivative at every `t`), then `(u, x₁)`
satisfies the I/O model.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "thm:continuousLTI-isIOSolution-of-isIntegralCurve-companion"
  (title := "From state space to input–output, classically")
  (statement := /-- Let $n \ge 1$, let $u$ be any scalar signal and let $x$ be differentiable with
    $\dot x(t) = A_c x(t) + B_c u(t)$ for every $t$, where $A_c$, $B_c$ are the matrices of the
    companion form (\cref{def:continuousLTI-companion}). Then $(u, x_1)$ satisfies the I/O model
    (\cref{def:isIOSolution}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- Set $y = x_1$. The first $n - 1$ rows give $\dot x_{k+1} = x_{k+2}$, so
    inductively $x_{k+1} = y^{(k)}$ for $k \le n - 1$; in particular
    $y, \dot y, \dots, y^{(n-1)}$ are differentiable, since each $x_k$ is. The last row then says
    $y^{(n)} = \dot x_n = -\sum_{i=0}^{n-1}\alpha_i\, y^{(i)} + \beta_0 u$, which is the I/O
    model. -/)]
theorem ContinuousLTI.isIOSolution_of_isIntegralCurve_companion {n : ℕ} [NeZero n]
    {α : Fin n → ℝ} {β₀ : ℝ} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurve x ((companion α β₀).forcedBy fun t => ![u t]).vectorField) :
    IsIOSolution α β₀ u (fun t => x t 0) := by
  have hcomponent := companion_hasDerivAt_component_of_isIntegralCurve hx
  -- The state is the derivative vector of `y = x₁`: `y⁽ᵏ⁾ = x_{k+1}` for `k < n`.
  have hx_eq : x = iteratedDerivVector n (fun t => x t 0) :=
    eq_iteratedDerivVector_of_hasDerivAt_succ fun k hk t => by
      have h := hcomponent ⟨k, by omega⟩ t
      rwa [companion_mulVec_apply_of_succ_lt _ _ _ hk, ite_eq_right (by simp; omega),
        add_zero] at h
  have hstate : ∀ k (hk : k < n), iteratedDeriv k (fun t => x t 0) = fun t => x t ⟨k, hk⟩ :=
    fun k hk => funext fun t => (congrArg (· ⟨k, hk⟩) (congrFun hx_eq t)).symm
  refine ⟨fun k hk => ?_, fun t => ?_⟩
  · -- Differentiability: `y⁽ᵏ⁾ = x_{k+1}` is differentiable, being a component of `x`.
    rw [hstate k hk]
    exact fun t => (hcomponent ⟨k, hk⟩ t).differentiableAt
  · -- The I/O equation: `y⁽ⁿ⁾ = ẋₙ` is given by the last row, `-Σ αᵢ xᵢ₊₁ + β₀ u`.
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
    rw [iteratedDeriv_succ, hstate m (by omega), (hcomponent ⟨m, by omega⟩ t).deriv,
      companion_mulVec_apply_of_succ_eq _ _ _ rfl, ite_eq_left rfl]
    have hsum : ∑ i : Fin (m + 1), α i * iteratedDeriv i (fun t => x t 0) t =
        ∑ j, α j * x t j :=
      Finset.sum_congr rfl fun i _ => by rw [hstate i i.isLt]
    rw [hsum]
    ring

/-- **From state space to input–output.** If `u` is continuous and `x` is a trajectory of the
companion form `ẋ = A_c x + B_c u`, then `(u, x₁)` satisfies the I/O model.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.1. -/
@[blueprint "thm:continuousLTI-isIOSolution-of-isTrajectory-companion"
  (title := "From state space to input–output")
  (statement := /-- Let $n \ge 1$, let $u$ be continuous and let $x$ be a trajectory for all time
    of the companion form (\cref{def:continuousLTI-companion}), $\dot x = A_c x + B_c u$. Then
    $(u, x_1)$ satisfies the I/O model (\cref{def:isIOSolution}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 5.1.
  -/)
  (proof := /-- With $u$ continuous the trajectory is a classical solution
    (\cref{thm:continuousLTV-isTrajectory-iff-isIntegralCurve}), and
    \cref{thm:continuousLTI-isIOSolution-of-isIntegralCurve-companion} applies. -/)]
theorem ContinuousLTI.isIOSolution_of_isTrajectory_companion {n : ℕ} [NeZero n]
    {α : Fin n → ℝ} {β₀ : ℝ} {u : ℝ → ℝ} {x : ℝ → Fin n → ℝ}
    (hu : Continuous u)
    (hx : ((companion α β₀).forcedBy fun t => ![u t]).IsTrajectory x) :
    IsIOSolution α β₀ u (fun t => x t 0) := by
  set c := companion α β₀
  -- The input term `B_c u(t) = u(t) • B_c 1` is continuous because `u` is.
  have hBu : Continuous fun t => c.toLTV.B t ![u t] := by
    have hBu_eq : (fun t => c.toLTV.B t ![u t]) =
        fun t => u t • c.toLTV.B 0 (![(1 : ℝ)]) := by
      funext t
      rw [vec1_eq_smul (u t), map_smul]
      rfl
    rw [hBu_eq]
    exact hu.smul continuous_const
  exact isIOSolution_of_isIntegralCurve_companion
    ((ContinuousLTV.isTrajectory_iff_isIntegralCurve continuous_const hBu).1 hx)

end LinearSystems

end companion

end
