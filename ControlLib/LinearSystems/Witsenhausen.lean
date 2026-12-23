/-
Copyright (c) 2026 Hassan Munif. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hassan Munif
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Architect

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `LinearSystems.Witsenhausen` — Witsenhausen's counterexample in stochastic optimal control

Formulation of Witsenhausen's (1968) two-stage scalar stochastic optimal control problem
`π(k², σ²)` with nonclassical information pattern, together with the exact cost of affine control
laws, the one-dimensional reduction of the optimal affine cost, and a threshold lower bound on it.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Sections 2 and 4.

## Main definitions

* `WitsenhausenProblem` — parameters `(k, σ)` of the two-stage scalar problem.
* `WitsenhausenProblem.stateMeasure`, `WitsenhausenProblem.jointMeasure` — Gaussian laws
  `N(0, σ²)` and `N(0, σ²) ⊗ N(0, 1)`.
* `WitsenhausenProblem.IsAffineLaw`, `WitsenhausenProblem.IsAdmissible` — affine and square-
  integrable Borel measurable policy pairs.
* `WitsenhausenProblem.cost`, `WitsenhausenProblem.optimalAffineCost`,
  `WitsenhausenProblem.optimalCost` — expected quadratic cost and its infima over affine and
  admissible policies.
* `WitsenhausenProblem.affineReducedObj` — one-dimensional affine objective in the closed-loop
  Stage 1 state gain `r`.

## Main results

* `WitsenhausenProblem.cost_affine` — exact closed-form cost of an affine policy pair.
* `WitsenhausenProblem.cost_linear_le_affine` — setting translation offsets to zero does not
  increase cost.
* `WitsenhausenProblem.optimalAffineCost_eq_iInf_affineReducedObj` — reduction of the optimal
  affine cost to a one-dimensional infimum over the closed-loop Stage 1 state gain.
* `WitsenhausenProblem.min_le_optimalAffineCost` — threshold lower bound on the optimal affine
  cost.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- Parameters `(k, σ)` of Witsenhausen's two-stage scalar stochastic control problem `π(k², σ²)`:
initial state `x₀ ~ N(0, σ²)`, independent channel noise `v ~ N(0, 1)`, state equations
`x₁ = x₀ + u₁` and `x₂ = x₁ - u₂`, output equations `y₀ = x₀` and `y₁ = x₁ + v`, and expected
quadratic cost `E[k² u₁² + x₂²]`. The structure is only the data.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2. -/
@[ext, blueprint "def:witsenhausenProblem"
  (title := "Witsenhausen's two-stage stochastic control problem")
  (statement := /-- Witsenhausen's two-stage scalar stochastic control problem $\pi(k^2, \sigma^2)$
    is specified by two real parameters $k, \sigma \in \mathbb{R}$. The initial state is
    $x_0 \sim \mathcal{N}(0, \sigma^2)$ and the second-stage measurement noise is an independent
    $v \sim \mathcal{N}(0, 1)$. The state and output equations are
    \[
    x_1 = x_0 + u_1, \quad x_2 = x_1 - u_2, \qquad y_0 = x_0, \quad y_1 = x_1 + v,
    \]
    with nonclassical information pattern $u_1 = \gamma_1(y_0)$ and $u_2 = \gamma_2(y_1)$ (the
    second stage does not observe $y_0$) and quadratic cost $k^2 u_1^2 + x_2^2$.

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2. -/)]
structure WitsenhausenProblem where
  /-- Stage 1 control-effort weight `k` (cost penalizes `k² u₁²`). -/
  k : ℝ
  /-- Standard deviation parameter `σ` of the initial Gaussian state `x₀ ~ N(0, σ²)`. -/
  σ : ℝ

namespace WitsenhausenProblem

/-! ### Problem setup -/

/-- Distribution `N(0, σ²)` of the initial state `x₀`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2. -/
@[blueprint "def:witsenhausenProblem-stateMeasure"
  (title := "Initial state distribution")
  (statement := /-- For a Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}), the initial state distribution is the Gaussian probability
    measure $\mathcal{N}(0, \sigma^2)$ on $\mathbb{R}$.

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2. -/)]
noncomputable def stateMeasure (p : WitsenhausenProblem) : Measure ℝ :=
  gaussianReal 0 (NNReal.mk (p.σ ^ 2) (sq_nonneg p.σ))

/-- Joint product distribution `(x₀, v) ~ N(0, σ²) ⊗ N(0, 1)` of the initial state and Stage 2
measurement noise.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2. -/
@[blueprint "def:witsenhausenProblem-jointMeasure"
  (title := "Joint state and noise distribution")
  (statement := /-- For a Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}), the joint distribution of the independent pair $(x_0, v)$ is
    the product measure $\mathcal{N}(0, \sigma^2) \otimes \mathcal{N}(0, 1)$ on
    $\mathbb{R} \times \mathbb{R}$, where $\mathcal{N}(0, \sigma^2)$ is the initial state
    distribution (\cref{def:witsenhausenProblem-stateMeasure}).

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2. -/)]
noncomputable def jointMeasure (p : WitsenhausenProblem) : Measure (ℝ × ℝ) :=
  p.stateMeasure.prod (gaussianReal 0 1)

/-- A control law `γ : ℝ → ℝ` is affine if `γ(x) = a * x + b` for some `a, b : ℝ`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 4. -/
@[blueprint "def:witsenhausenProblem-isAffineLaw"
  (title := "Affine control law")
  (statement := /-- A scalar control law $\gamma : \mathbb{R} \to \mathbb{R}$ is \emph{affine} if
    there exist $a, b \in \mathbb{R}$ such that $\gamma(x) = a x + b$ for all $x \in \mathbb{R}$.

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~4. -/)]
def IsAffineLaw (γ : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, γ = fun x ↦ a * x + b

/-- A pair of control laws `(γ₁, γ₂)` is admissible if both laws are Borel measurable and produce
square-integrable controls `u₁ = γ₁(x₀)` and `u₂ = γ₂(x₀ + γ₁(x₀) + v)`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2. -/
@[blueprint "def:witsenhausenProblem-isAdmissible"
  (title := "Admissible control policies")
  (statement := /-- For a Witsenhausen problem (\cref{def:witsenhausenProblem}), a pair of control
    laws $(\gamma_1, \gamma_2)$ is \emph{admissible} if $\gamma_1, \gamma_2 : \mathbb{R} \to
    \mathbb{R}$ are Borel measurable, $\gamma_1 \in L^2(\mathcal{N}(0, \sigma^2))$
    (\cref{def:witsenhausenProblem-stateMeasure}), and
    $(x_0, v) \mapsto \gamma_2(x_0 + \gamma_1(x_0) + v)$ lies in
    $L^2(\mathcal{N}(0, \sigma^2) \otimes \mathcal{N}(0, 1))$
    (\cref{def:witsenhausenProblem-jointMeasure}).

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2. -/)]
def IsAdmissible (p : WitsenhausenProblem) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  Measurable γ₁ ∧ Measurable γ₂ ∧
    MemLp γ₁ 2 p.stateMeasure ∧
    MemLp (fun q : ℝ × ℝ ↦ γ₂ (q.1 + γ₁ q.1 + q.2)) 2 p.jointMeasure

/-- Expected quadratic cost `J(γ₁, γ₂) = E[k² γ₁(x₀)² + (x₀ + γ₁(x₀) - γ₂(x₀ + γ₁(x₀) + v))²]`
of a control policy pair `(γ₁, γ₂)`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2,
eq. (1). -/
@[blueprint "def:witsenhausenProblem-cost"
  (title := "Expected quadratic cost")
  (statement := /-- For a Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}) and control laws $\gamma_1, \gamma_2 : \mathbb{R} \to
    \mathbb{R}$, the \emph{expected quadratic cost} is
    \[
    J(\gamma_1, \gamma_2) =
      \mathbb{E}\Bigl[k^2 \gamma_1(x_0)^2 + \bigl(x_0 + \gamma_1(x_0) -
        \gamma_2(x_0 + \gamma_1(x_0) + v)\bigr)^2\Bigr],
    \]
    evaluated as the Bochner integral with respect to the joint distribution
    (\cref{def:witsenhausenProblem-jointMeasure}).

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2, eq.~(1). -/)]
noncomputable def cost (p : WitsenhausenProblem) (γ₁ γ₂ : ℝ → ℝ) : ℝ :=
  ∫ q, (p.k ^ 2 * γ₁ q.1 ^ 2 + (q.1 + γ₁ q.1 - γ₂ (q.1 + γ₁ q.1 + q.2)) ^ 2) ∂p.jointMeasure

/-- Infimum `J_a*` of the expected cost over all affine policy pairs `(γ₁, γ₂)`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 4. -/
@[blueprint "def:witsenhausenProblem-optimalAffineCost"
  (title := "Optimal affine cost")
  (statement := /-- For a Witsenhausen problem (\cref{def:witsenhausenProblem}), the
    \emph{optimal affine cost} is the infimum of the expected cost
    (\cref{def:witsenhausenProblem-cost}) over all pairs of affine control laws
    (\cref{def:witsenhausenProblem-isAffineLaw}):
    \[
    J_a^* = \inf \{ J(\gamma_1, \gamma_2) \mid \gamma_1, \gamma_2 \text{ affine} \}.
    \]

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~4. -/)]
noncomputable def optimalAffineCost (p : WitsenhausenProblem) : ℝ :=
  sInf { J | ∃ γ₁ γ₂ : ℝ → ℝ, IsAffineLaw γ₁ ∧ IsAffineLaw γ₂ ∧ J = p.cost γ₁ γ₂ }

/-- Infimum `J*` of the expected cost over all admissible measurable policy pairs `(γ₁, γ₂)`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 2 and
Lemma 1(a). -/
@[blueprint "def:witsenhausenProblem-optimalCost"
  (title := "Optimal cost")
  (statement := /-- For a Witsenhausen problem (\cref{def:witsenhausenProblem}), the
    \emph{optimal cost} is the infimum of the expected cost (\cref{def:witsenhausenProblem-cost})
    over all admissible control policy pairs (\cref{def:witsenhausenProblem-isAdmissible}):
    \[
    J^* = \inf \{ J(\gamma_1, \gamma_2) \mid (\gamma_1, \gamma_2) \text{ admissible} \}.
    \]

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~2 and Lemma~1(a). -/)]
noncomputable def optimalCost (p : WitsenhausenProblem) : ℝ :=
  sInf { J | ∃ γ₁ γ₂ : ℝ → ℝ, p.IsAdmissible γ₁ γ₂ ∧ J = p.cost γ₁ γ₂ }

/-- One-dimensional affine reduced objective
`J_{2a}*(r) = k² σ² (r - 1)² + r² σ² / (r² σ² + 1)` as a function of the closed-loop Stage 1
state gain `r` (corresponding to controller gain `a = r - 1`, so `u₁ = (r - 1) x₀`, `x₁ = r x₀`,
and optimal Stage 2 linear gain `c = r² σ² / (r² σ² + 1)`).

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 4. -/
@[blueprint "def:witsenhausenProblem-affineReducedObj"
  (title := "Affine reduced objective")
  (statement := /-- For a Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}) and closed-loop first-stage state gain $r \in \mathbb{R}$
    (corresponding to $u_1 = (r - 1) x_0$, $x_1 = r x_0$, and optimal second-stage linear gain
    $c = r^2 \sigma^2 / (r^2 \sigma^2 + 1)$), the \emph{affine reduced objective} is
    \[
    J_{2a}^*(r) = k^2 \sigma^2 (r - 1)^2 + \frac{r^2 \sigma^2}{r^2 \sigma^2 + 1}.
    \]

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~4. -/)]
noncomputable def affineReducedObj (p : WitsenhausenProblem) (r : ℝ) : ℝ :=
  p.k ^ 2 * p.σ ^ 2 * (r - 1) ^ 2 + r ^ 2 * p.σ ^ 2 / (r ^ 2 * p.σ ^ 2 + 1)

/-! ### Private Gaussian moment and integrability helpers -/

private instance instIsProbabilityMeasureStateMeasure (p : WitsenhausenProblem) :
    IsProbabilityMeasure p.stateMeasure := by
  unfold stateMeasure
  infer_instance

private instance instIsProbabilityMeasureJointMeasure (p : WitsenhausenProblem) :
    IsProbabilityMeasure p.jointMeasure := by
  unfold jointMeasure
  infer_instance

private lemma integral_id_stateMeasure (p : WitsenhausenProblem) :
    ∫ x, x ∂p.stateMeasure = 0 := by
  simp [stateMeasure]

private lemma integral_sq_stateMeasure (p : WitsenhausenProblem) :
    ∫ x, x ^ 2 ∂p.stateMeasure = p.σ ^ 2 := by
  have hvar : Var[id; p.stateMeasure] = p.σ ^ 2 := by simp [stateMeasure]
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa [integral_id_stateMeasure] using hvar

private lemma integral_sq_noiseMeasure : ∫ v, v ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simpa using hvar

private lemma memLp_id_stateMeasure (p : WitsenhausenProblem) :
    MemLp id 2 p.stateMeasure :=
  memLp_id_gaussianReal 2

private lemma memLp_fst_jointMeasure (p : WitsenhausenProblem) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 p.jointMeasure :=
  (memLp_id_stateMeasure p).comp_fst (gaussianReal 0 1)

private lemma memLp_snd_jointMeasure (p : WitsenhausenProblem) :
    MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 p.jointMeasure :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_snd p.stateMeasure

private lemma cost_nonneg (p : WitsenhausenProblem) (γ₁ γ₂ : ℝ → ℝ) :
    0 ≤ p.cost γ₁ γ₂ :=
  integral_nonneg fun _ ↦ by positivity

private lemma affineReducedObj_nonneg (p : WitsenhausenProblem) (r : ℝ) :
    0 ≤ p.affineReducedObj r := by
  unfold affineReducedObj
  positivity

private lemma isAffineLaw_zero : IsAffineLaw 0 :=
  ⟨0, 0, by ext x; simp⟩

private lemma integral_affine_sq_stateMeasure (p : WitsenhausenProblem) (α β : ℝ) :
    ∫ x, (α * x + β) ^ 2 ∂p.stateMeasure = α ^ 2 * p.σ ^ 2 + β ^ 2 := by
  have hX : MemLp id 2 p.stateMeasure := memLp_id_stateMeasure p
  have h1 : Integrable (fun x : ℝ ↦ α ^ 2 * x ^ 2) p.stateMeasure :=
    hX.integrable_sq.const_mul (α ^ 2)
  have h2 : Integrable (fun x : ℝ ↦ (2 * α * β) * x) p.stateMeasure :=
    (hX.integrable one_le_two).const_mul (2 * α * β)
  have h3 : Integrable (fun _ : ℝ ↦ β ^ 2) p.stateMeasure := integrable_const (β ^ 2)
  have h12 : Integrable (fun x : ℝ ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x) p.stateMeasure := h1.add h2
  have hexpand : (fun x : ℝ ↦ (α * x + β) ^ 2) =
      fun x ↦ α ^ 2 * x ^ 2 + (2 * α * β) * x + β ^ 2 := by
    ext x; ring
  rw [hexpand, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_sq_stateMeasure, integral_id_stateMeasure, integral_const]
  simp

private lemma integral_affine_sq_jointMeasure (p : WitsenhausenProblem) (α β γ : ℝ) :
    ∫ q, (α * q.1 + β * q.2 + γ) ^ 2 ∂p.jointMeasure = α ^ 2 * p.σ ^ 2 + β ^ 2 + γ ^ 2 := by
  set P := p.jointMeasure
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := memLp_fst_jointMeasure p
  have hV : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := memLp_snd_jointMeasure p
  have h1 : Integrable (fun q : ℝ × ℝ ↦ α ^ 2 * q.1 ^ 2) P := hX.integrable_sq.const_mul _
  have h2 : Integrable (fun q : ℝ × ℝ ↦ β ^ 2 * q.2 ^ 2) P := hV.integrable_sq.const_mul _
  have h3 : Integrable (fun _ : ℝ × ℝ ↦ γ ^ 2) P := integrable_const _
  have h4 : Integrable (fun q : ℝ × ℝ ↦ (2 * α * β) * (q.1 * q.2)) P :=
    (memLp_one_iff_integrable.mp (hX.mul hV)).const_mul _
  have h5 : Integrable (fun q : ℝ × ℝ ↦ (2 * α * γ) * q.1) P :=
    (hX.integrable one_le_two).const_mul _
  have h6 : Integrable (fun q : ℝ × ℝ ↦ (2 * β * γ) * q.2) P :=
    (hV.integrable one_le_two).const_mul _
  have h12 : Integrable (fun q : ℝ × ℝ ↦ α ^ 2 * q.1 ^ 2 + β ^ 2 * q.2 ^ 2) P := h1.add h2
  have h123 : Integrable (fun q : ℝ × ℝ ↦ α ^ 2 * q.1 ^ 2 + β ^ 2 * q.2 ^ 2 + γ ^ 2) P :=
    h12.add h3
  have h1234 : Integrable (fun q : ℝ × ℝ ↦
      α ^ 2 * q.1 ^ 2 + β ^ 2 * q.2 ^ 2 + γ ^ 2 + (2 * α * β) * (q.1 * q.2)) P := h123.add h4
  have h12345 : Integrable (fun q : ℝ × ℝ ↦
      α ^ 2 * q.1 ^ 2 + β ^ 2 * q.2 ^ 2 + γ ^ 2 +
        (2 * α * β) * (q.1 * q.2) + (2 * α * γ) * q.1) P := h1234.add h5
  have hexpand : (fun q : ℝ × ℝ ↦ (α * q.1 + β * q.2 + γ) ^ 2) = fun q ↦
      α ^ 2 * q.1 ^ 2 + β ^ 2 * q.2 ^ 2 + γ ^ 2 +
        (2 * α * β) * (q.1 * q.2) + (2 * α * γ) * q.1 + (2 * β * γ) * q.2 := by
    ext q; ring
  have hEX2 : ∫ q : ℝ × ℝ, q.1 ^ 2 ∂P = p.σ ^ 2 := by
    rw [show P = p.stateMeasure.prod (gaussianReal 0 1) from rfl, integral_prod _ hX.integrable_sq]
    simp [integral_sq_stateMeasure]
  have hEV2 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂P = 1 := by
    rw [show P = p.stateMeasure.prod (gaussianReal 0 1) from rfl, integral_prod _ hV.integrable_sq]
    simp [integral_sq_noiseMeasure]
  have hEX : ∫ q : ℝ × ℝ, q.1 ∂P = 0 := by
    rw [show P = p.stateMeasure.prod (gaussianReal 0 1) from rfl,
      integral_prod _ (hX.integrable one_le_two)]
    simp [integral_id_stateMeasure]
  have hEV : ∫ q : ℝ × ℝ, q.2 ∂P = 0 := by
    rw [show P = p.stateMeasure.prod (gaussianReal 0 1) from rfl,
      integral_prod _ (hV.integrable one_le_two)]
    simp
  have hEXV : ∫ q : ℝ × ℝ, q.1 * q.2 ∂P = 0 := by
    have h := integral_prod_mul (μ := p.stateMeasure) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x) (g := fun v : ℝ ↦ v)
    simpa [P, jointMeasure, integral_id_stateMeasure] using h
  rw [hexpand, integral_add h12345 h6, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hEX2, hEV2, hEXV, hEX, hEV, integral_const]
  simp

private lemma stage2_linear_sub_mmse (σ r c : ℝ) :
    r ^ 2 * (1 - c) ^ 2 * σ ^ 2 + c ^ 2 - r ^ 2 * σ ^ 2 / (r ^ 2 * σ ^ 2 + 1) =
      (r ^ 2 * σ ^ 2 + 1) * (c - r ^ 2 * σ ^ 2 / (r ^ 2 * σ ^ 2 + 1)) ^ 2 := by
  have hden : r ^ 2 * σ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Admissibility and optimal affine cost -/

/-- Every affine policy pair is admissible. -/
@[blueprint "lem:witsenhausenProblem-isAffineLaw-isAdmissible"
  (title := "Affine policies are admissible")
  (latexEnv := "lemma")
  (statement := /-- For any Witsenhausen problem (\cref{def:witsenhausenProblem}), every pair of
    affine control laws (\cref{def:witsenhausenProblem-isAffineLaw}) is admissible
    (\cref{def:witsenhausenProblem-isAdmissible}). -/)
  (proof := /-- Affine functions are Borel measurable, and since the Gaussian marginals $x_0$ and
    $v$ are square integrable, any affine combination of $x_0$ and $v$ lies in $L^2$. -/)]
theorem IsAffineLaw.isAdmissible (p : WitsenhausenProblem) {γ₁ γ₂ : ℝ → ℝ}
    (h₁ : IsAffineLaw γ₁) (h₂ : IsAffineLaw γ₂) : p.IsAdmissible γ₁ γ₂ := by
  rcases h₁ with ⟨a, b, rfl⟩
  rcases h₂ with ⟨c, d, rfl⟩
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 p.jointMeasure := memLp_fst_jointMeasure p
  have hV : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 p.jointMeasure := memLp_snd_jointMeasure p
  have hγ₁ : MemLp (fun x : ℝ ↦ a * x + b) 2 p.stateMeasure :=
    ((memLp_id_stateMeasure p).const_mul a).add (memLp_const b)
  have hobs : MemLp (fun q : ℝ × ℝ ↦ q.1 + (a * q.1 + b) + q.2) 2 p.jointMeasure :=
    (hX.add ((hX.const_mul a).add (memLp_const b))).add hV
  exact ⟨by fun_prop, by fun_prop, hγ₁, (hobs.const_mul c).add (memLp_const d)⟩

/-- Every admissible policy pair has expected cost at least `optimalCost`. -/
@[blueprint "lem:witsenhausenProblem-optimalCost-le"
  (title := "Optimal cost bounds admissible cost")
  (latexEnv := "lemma")
  (statement := /-- For any Witsenhausen problem (\cref{def:witsenhausenProblem}) and any
    admissible policy pair $(\gamma_1, \gamma_2)$ (\cref{def:witsenhausenProblem-isAdmissible}),
    \[
    J^* \le J(\gamma_1, \gamma_2),
    \]
    where $J^*$ is the optimal cost (\cref{def:witsenhausenProblem-optimalCost}) and
    $J(\gamma_1, \gamma_2)$ is the expected cost (\cref{def:witsenhausenProblem-cost}). -/)
  (proof := /-- Every expected cost is nonnegative, so the set of admissible costs is bounded below
    by $0$; the inequality follows from the definition of the infimum. -/)]
theorem optimalCost_le (p : WitsenhausenProblem) {γ₁ γ₂ : ℝ → ℝ}
    (h : p.IsAdmissible γ₁ γ₂) : p.optimalCost ≤ p.cost γ₁ γ₂ :=
  csInf_le ⟨0, by rintro J ⟨_, _, -, rfl⟩; exact cost_nonneg p _ _⟩ ⟨γ₁, γ₂, h, rfl⟩

/-- The globally optimal cost is at most the optimal affine cost. -/
@[blueprint "lem:witsenhausenProblem-optimalCost-le-optimalAffineCost"
  (title := "Optimal cost is at most optimal affine cost")
  (latexEnv := "lemma")
  (statement := /-- For any Witsenhausen problem (\cref{def:witsenhausenProblem}),
    $J^* \le J_a^*$ (\cref{def:witsenhausenProblem-optimalCost},
    \cref{def:witsenhausenProblem-optimalAffineCost}). -/)
  (proof := /-- Every affine policy pair is admissible
    (\cref{lem:witsenhausenProblem-isAffineLaw-isAdmissible}), the zero pair is affine, and all
    costs are nonnegative, so the infimum over admissible policies is at most the infimum over
    affine policies. -/)]
theorem optimalCost_le_optimalAffineCost (p : WitsenhausenProblem) :
    p.optimalCost ≤ p.optimalAffineCost := by
  refine csInf_le_csInf
    ⟨0, by rintro J ⟨_, _, -, rfl⟩; exact cost_nonneg p _ _⟩
    ⟨p.cost 0 0, 0, 0, isAffineLaw_zero, isAffineLaw_zero, rfl⟩ ?_
  rintro J ⟨γ₁, γ₂, h₁, h₂, rfl⟩
  exact ⟨γ₁, γ₂, h₁.isAdmissible p h₂, rfl⟩

/-- Exact closed-form expected cost of an affine policy pair `γ₁(x) = a x + b`, `γ₂(y) = c y + d`,
where `a` is the Stage 1 controller gain (yielding closed-loop state gain `r = a + 1`).

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 4. -/
@[blueprint "thm:witsenhausenProblem-cost-affine"
  (title := "Exact cost of an affine policy pair")
  (statement := /-- For a Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}) and affine control laws $\gamma_1(x) = a x + b$ and
    $\gamma_2(y) = c y + d$, the expected cost (\cref{def:witsenhausenProblem-cost}) is
    \[
    J(\gamma_1, \gamma_2) =
      k^2 (a^2 \sigma^2 + b^2) + (a + 1)^2 (1 - c)^2 \sigma^2 + c^2 + \bigl((1 - c) b - d\bigr)^2.
    \]

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~4. -/)
  (proof := /-- Expand the stage-1 cost $k^2 (a x_0 + b)^2$ and the stage-2 error
    $(a + 1)(1 - c) x_0 - c v + ((1 - c) b - d)$ and integrate using independence and the first
    two moments of $x_0 \sim \mathcal{N}(0, \sigma^2)$ and $v \sim \mathcal{N}(0, 1)$. -/)]
theorem cost_affine (p : WitsenhausenProblem) (a b c d : ℝ) :
    p.cost (fun x ↦ a * x + b) (fun y ↦ c * y + d) =
      p.k ^ 2 * (a ^ 2 * p.σ ^ 2 + b ^ 2) +
        ((a + 1) ^ 2 * (1 - c) ^ 2 * p.σ ^ 2 + c ^ 2 + ((1 - c) * b - d) ^ 2) := by
  have hX : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 p.jointMeasure := memLp_fst_jointMeasure p
  have hV : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 p.jointMeasure := memLp_snd_jointMeasure p
  have h1 : Integrable (fun q : ℝ × ℝ ↦ p.k ^ 2 * (a * q.1 + b) ^ 2) p.jointMeasure :=
    (((hX.const_mul a).add (memLp_const b)).integrable_sq).const_mul (p.k ^ 2)
  have h2_mem : MemLp (fun q : ℝ × ℝ ↦
      q.1 + (a * q.1 + b) - (c * (q.1 + (a * q.1 + b) + q.2) + d)) 2 p.jointMeasure := by
    have hobs : MemLp (fun q : ℝ × ℝ ↦ q.1 + (a * q.1 + b) + q.2) 2 p.jointMeasure :=
      (hX.add ((hX.const_mul a).add (memLp_const b))).add hV
    exact (hX.add ((hX.const_mul a).add (memLp_const b))).sub
      ((hobs.const_mul c).add (memLp_const d))
  have h2 : Integrable (fun q : ℝ × ℝ ↦
      (q.1 + (a * q.1 + b) - (c * (q.1 + (a * q.1 + b) + q.2) + d)) ^ 2) p.jointMeasure :=
    h2_mem.integrable_sq
  unfold cost
  rw [integral_add h1 h2]
  have hstage1 : ∫ q : ℝ × ℝ, p.k ^ 2 * (a * q.1 + b) ^ 2 ∂p.jointMeasure =
      p.k ^ 2 * (a ^ 2 * p.σ ^ 2 + b ^ 2) := by
    have h1_int : Integrable (fun q : ℝ × ℝ ↦ (a * q.1 + b) ^ 2) p.jointMeasure :=
      ((hX.const_mul a).add (memLp_const b)).integrable_sq
    rw [integral_const_mul, jointMeasure, integral_prod _ h1_int]
    simp [integral_affine_sq_stateMeasure]
  have hstage2 : ∫ q : ℝ × ℝ,
      (q.1 + (a * q.1 + b) - (c * (q.1 + (a * q.1 + b) + q.2) + d)) ^ 2 ∂p.jointMeasure =
      (a + 1) ^ 2 * (1 - c) ^ 2 * p.σ ^ 2 + c ^ 2 + ((1 - c) * b - d) ^ 2 := by
    have heq : (fun q : ℝ × ℝ ↦
        (q.1 + (a * q.1 + b) - (c * (q.1 + (a * q.1 + b) + q.2) + d)) ^ 2) =
        fun q ↦ (((a + 1) * (1 - c)) * q.1 + (-c) * q.2 + ((1 - c) * b - d)) ^ 2 := by
      ext q; ring
    rw [heq, integral_affine_sq_jointMeasure]
    ring
  rw [hstage1, hstage2]

/-- Setting affine translation offsets to `0` does not increase the expected cost.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Lemma 1(b) and
Section 4. -/
@[blueprint "thm:witsenhausenProblem-cost-linear-le-affine"
  (title := "Zeroing affine offsets does not increase cost")
  (statement := /-- For a Witsenhausen problem (\cref{def:witsenhausenProblem}) and any
    $a, b, c, d \in \mathbb{R}$,
    \[
    J(x \mapsto a x, y \mapsto c y) \le J(x \mapsto a x + b, y \mapsto c y + d)
    \]
    (\cref{def:witsenhausenProblem-cost}).

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Lemma~1(b) and Section~4. -/)
  (proof := /-- By \cref{thm:witsenhausenProblem-cost-affine}, the difference between the two costs
    is $k^2 b^2 + ((1 - c) b - d)^2 \ge 0$. -/)]
theorem cost_linear_le_affine (p : WitsenhausenProblem) (a b c d : ℝ) :
    p.cost (fun x ↦ a * x) (fun y ↦ c * y) ≤
      p.cost (fun x ↦ a * x + b) (fun y ↦ c * y + d) := by
  have hlin : p.cost (fun x ↦ a * x) (fun y ↦ c * y) =
      p.cost (fun x ↦ a * x + 0) (fun y ↦ c * y + 0) := by
    simp only [add_zero]
  rw [hlin, cost_affine, cost_affine]
  nlinarith [sq_nonneg (p.k * b), sq_nonneg ((1 - c) * b - d)]

/-- The optimal affine cost equals the one-dimensional infimum
`⨅ r : ℝ, (k² σ² (r - 1)² + r² σ² / (r² σ² + 1))` over the closed-loop Stage 1 state gain `r`.

Reference: Witsenhausen, *A Counterexample in Stochastic Optimum Control* (1968), Section 4. -/
@[blueprint "thm:witsenhausenProblem-optimalAffineCost-eq-iInf-affineReducedObj"
  (title := "One-dimensional reduction of the optimal affine cost")
  (statement := /-- For a Witsenhausen problem (\cref{def:witsenhausenProblem}), the optimal affine
    cost (\cref{def:witsenhausenProblem-optimalAffineCost}) equals the one-dimensional infimum of
    the affine reduced objective (\cref{def:witsenhausenProblem-affineReducedObj}):
    \[
    J_a^* = \inf_{r \in \mathbb{R}} J_{2a}^*(r) =
      \inf_{r \in \mathbb{R}} \left(k^2 \sigma^2 (r - 1)^2 +
        \frac{r^2 \sigma^2}{r^2 \sigma^2 + 1}\right).
    \]

    Reference: Witsenhausen, \emph{A Counterexample in Stochastic Optimum Control} (1968),
    Section~4. -/)
  (proof := /-- Setting $r = a + 1$, \cref{thm:witsenhausenProblem-cost-affine} and completing the
    square in the second-stage gain $c$ show that every affine policy pair costs at least
    $J_{2a}^*(r)$, with equality when $b = d = 0$ and $c = r^2 \sigma^2 / (r^2 \sigma^2 + 1)$. -/)]
theorem optimalAffineCost_eq_iInf_affineReducedObj (p : WitsenhausenProblem) :
    p.optimalAffineCost = ⨅ r : ℝ, p.affineReducedObj r := by
  have hbdd_aff : BddBelow { J | ∃ γ₁ γ₂ : ℝ → ℝ,
      IsAffineLaw γ₁ ∧ IsAffineLaw γ₂ ∧ J = p.cost γ₁ γ₂ } :=
    ⟨0, by rintro J ⟨_, _, -, -, rfl⟩; exact cost_nonneg p _ _⟩
  have hne_aff : { J | ∃ γ₁ γ₂ : ℝ → ℝ,
      IsAffineLaw γ₁ ∧ IsAffineLaw γ₂ ∧ J = p.cost γ₁ γ₂ }.Nonempty :=
    ⟨p.cost 0 0, 0, 0, isAffineLaw_zero, isAffineLaw_zero, rfl⟩
  have hbdd_red : BddBelow (Set.range p.affineReducedObj) :=
    ⟨0, by rintro _ ⟨r, rfl⟩; exact affineReducedObj_nonneg p r⟩
  apply le_antisymm
  · refine le_ciInf fun r ↦ ?_
    set c : ℝ := r ^ 2 * p.σ ^ 2 / (r ^ 2 * p.σ ^ 2 + 1)
    have hcost : p.cost (fun x ↦ (r - 1) * x + 0) (fun y ↦ c * y + 0) = p.affineReducedObj r := by
      rw [cost_affine, affineReducedObj]
      have hsq := stage2_linear_sub_mmse p.σ r c
      have hc0 : c - r ^ 2 * p.σ ^ 2 / (r ^ 2 * p.σ ^ 2 + 1) = 0 := sub_self c
      rw [hc0] at hsq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_add_cancel] at hsq ⊢
      linarith
    rw [← hcost]
    exact csInf_le hbdd_aff ⟨_, _, ⟨r - 1, 0, rfl⟩, ⟨c, 0, rfl⟩, rfl⟩
  · refine le_csInf hne_aff ?_
    rintro J ⟨_, _, ⟨a, b, rfl⟩, ⟨c, d, rfl⟩, rfl⟩
    refine (ciInf_le hbdd_red (a + 1)).trans ?_
    rw [cost_affine, affineReducedObj]
    have hsq := stage2_linear_sub_mmse p.σ (a + 1) c
    have hnonneg :
        0 ≤ ((a + 1) ^ 2 * p.σ ^ 2 + 1) *
          (c - (a + 1) ^ 2 * p.σ ^ 2 / ((a + 1) ^ 2 * p.σ ^ 2 + 1)) ^ 2 := by
      positivity
    have h1 : p.k ^ 2 * p.σ ^ 2 * (a + 1 - 1) ^ 2 = p.k ^ 2 * (a ^ 2 * p.σ ^ 2) := by ring
    nlinarith [sq_nonneg (p.k * b), sq_nonneg ((1 - c) * b - d)]

/-- Threshold lower bound on the optimal affine cost: for any `t ∈ [0, 1]`,
`min (k² σ² (1 - t)²) (t² σ² / (t² σ² + 1)) ≤ optimalAffineCost p`. -/
@[blueprint "lem:witsenhausenProblem-min-le-optimalAffineCost"
  (title := "Threshold lower bound on the optimal affine cost")
  (latexEnv := "lemma")
  (statement := /-- For any Witsenhausen problem with parameters $(k, \sigma)$
    (\cref{def:witsenhausenProblem}) and any $t \in [0, 1]$,
    \[
    \min\left(k^2 \sigma^2 (1 - t)^2,\; \frac{t^2 \sigma^2}{t^2 \sigma^2 + 1}\right) \le J_a^*
    \]
    (\cref{def:witsenhausenProblem-optimalAffineCost}). -/)
  (proof := /-- By \cref{thm:witsenhausenProblem-optimalAffineCost-eq-iInf-affineReducedObj} it
    suffices to bound $J_{2a}^*(r)$ from below for every $r \in \mathbb{R}$. If $|r| \le t$ then
    $k^2 \sigma^2 (r - 1)^2 \ge k^2 \sigma^2 (1 - t)^2$; if $|r| > t$ then
    $r^2 \sigma^2 / (r^2 \sigma^2 + 1) \ge t^2 \sigma^2 / (t^2 \sigma^2 + 1)$. -/)]
theorem min_le_optimalAffineCost (p : WitsenhausenProblem) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min (p.k ^ 2 * p.σ ^ 2 * (1 - t) ^ 2) (t ^ 2 * p.σ ^ 2 / (t ^ 2 * p.σ ^ 2 + 1)) ≤
      p.optimalAffineCost := by
  rw [optimalAffineCost_eq_iInf_affineReducedObj]
  refine le_ciInf fun r ↦ ?_
  unfold affineReducedObj
  by_cases hr : |r| ≤ t
  · refine min_le_of_left_le ?_
    have hr_le : r ≤ t := (le_abs_self r).trans hr
    have hsq : (1 - t) ^ 2 ≤ (r - 1) ^ 2 := by
      rw [show (r - 1) ^ 2 = (1 - r) ^ 2 by ring]
      nlinarith
    have h2 : 0 ≤ r ^ 2 * p.σ ^ 2 / (r ^ 2 * p.σ ^ 2 + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ p.k ^ 2 * p.σ ^ 2 by positivity)]
  · refine min_le_of_right_le ?_
    have ht_lt : t < |r| := lt_of_not_ge hr
    have hr2 : t ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs r]
      nlinarith
    have hfrac : t ^ 2 * p.σ ^ 2 / (t ^ 2 * p.σ ^ 2 + 1) ≤
        r ^ 2 * p.σ ^ 2 / (r ^ 2 * p.σ ^ 2 + 1) := by
      have hd1 : 0 < t ^ 2 * p.σ ^ 2 + 1 := by positivity
      have hd2 : 0 < r ^ 2 * p.σ ^ 2 + 1 := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      nlinarith [sq_nonneg p.σ]
    have h1 : 0 ≤ p.k ^ 2 * p.σ ^ 2 * (r - 1) ^ 2 := by positivity
    linarith

end WitsenhausenProblem
