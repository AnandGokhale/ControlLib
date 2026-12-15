/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.ContinuousTimeLQR
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Architect

/-!
# Random vectors, stochastic linear systems and stochastic LQ control

Chapter 23 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
random vectors with finite second moments, their mean, covariance and second-moment matrices;
affine maps, quadratic forms and sums of uncorrelated vectors; independence; linear stochastic
systems, the propagation of mean and covariance and its steady state under a Schur matrix;
stochastic LQ control: admissible policies, the Bellman recursion, the optimal state feedback
through the Riccati recursion, average cost and the value of information.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Probability.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `HasFiniteSecondMoments x`: the random vector `x : Ω → ℝⁿ` has finite second moments, every
component is square integrable, `xᵢ ∈ L²` (Mathlib's `MemLp _ 2`, which includes almost-everywhere
strong measurability). For measurable `x` this is `E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`
(`hasFiniteSecondMoments_iff_integrable_dotProduct_self`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "def:hasFiniteSecondMoments"
  (title := "Finite second moments")
  (statement := /-- Let $\Omega$ be a probability space. A \emph{random vector} in
    $\mathbb{R}^n$ is a function $x = (x_1, \dots, x_n)^{\mathsf{T}} : \Omega \to \mathbb{R}^n$.
    It has \emph{finite second moments} if every component $x_i$ is square integrable,
    $x_i \in L^2(\Omega)$ (in particular $x_i$ is almost everywhere strongly measurable and
    $\mathbb{E}[x_i^2] < \infty$). For measurable $x$ this is the condition
    $\mathbb{E}\bigl[\lVert x\rVert_2^2\bigr] = \sum_i \mathbb{E}[x_i^2] < \infty$
    (\cref{thm:hasFiniteSecondMoments-iff-integrable-dotProduct-self}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)]
def HasFiniteSecondMoments (x : Ω → Fin n → ℝ) : Prop :=
  ∀ i, MemLp (fun ω => x ω i) 2

/-- `meanVec x`: the mean `μ = E[x]` of the random vector `x`, entry by entry,
`μᵢ = E[xᵢ] = ∫ xᵢ`. The integral is Mathlib's Bochner integral, which is `0` for a
non-integrable component; for `x` with finite second moments every component is integrable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "def:meanVec"
  (title := "Mean of a random vector")
  (statement := /-- Let $\Omega$ be a probability space and $x : \Omega \to \mathbb{R}^n$. The
    \emph{mean} of $x$ is $\mu = \mathbb{E}[x] \in \mathbb{R}^n$, the expectation taken entry by
    entry,
    \[
    \mu_i = \mathbb{E}[x_i] = \int_\Omega x_i \, d\Pr .
    \]
    The integral is the Bochner integral, taken to be $0$ when $x_i$ is not integrable; when
    $x$ has finite second moments (\cref{def:hasFiniteSecondMoments}) every $x_i$ is integrable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)]
noncomputable def meanVec (x : Ω → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∫ ω, x ω i

/-- `covMat x`: the covariance `Σ = E[(x - μ)(x - μ)ᵀ]` of the random vector `x`, entry by
entry, `Σᵢⱼ = E[(xᵢ - μᵢ)(xⱼ - μⱼ)]`, with `μ = meanVec x`. The integral is Mathlib's Bochner
integral (`0` for a non-integrable integrand); for `x` with finite second moments every entry
is a genuine expectation.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "def:covMat"
  (title := "Covariance of a random vector")
  (statement := /-- Let $\Omega$ be a probability space and $x : \Omega \to \mathbb{R}^n$ with
    mean $\mu$ (\cref{def:meanVec}). The \emph{covariance} of $x$ is
    $\Sigma = \mathbb{E}[(x - \mu)(x - \mu)^{\mathsf{T}}] \in \mathbb{R}^{n\times n}$, the
    expectation taken entry by entry,
    \[
    \Sigma_{ij} = \mathbb{E}[(x_i - \mu_i)(x_j - \mu_j)] .
    \]
    The integral is the Bochner integral, taken to be $0$ for a non-integrable integrand; when
    $x$ has finite second moments (\cref{def:hasFiniteSecondMoments}) every integrand is
    integrable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)]
noncomputable def covMat (x : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)

/-- `secondMomentMat x`: the second-moment matrix `M = E[xxᵀ]` of the random vector `x`, entry
by entry, `Mᵢⱼ = E[xᵢxⱼ]`. The integral is Mathlib's Bochner integral (`0` for a
non-integrable integrand); for `x` with finite second moments every entry is a genuine
expectation.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "def:secondMomentMat"
  (title := "Second-moment matrix of a random vector")
  (statement := /-- Let $\Omega$ be a probability space and $x : \Omega \to \mathbb{R}^n$. The
    \emph{second-moment matrix} of $x$ is $M = \mathbb{E}[xx^{\mathsf{T}}] \in
    \mathbb{R}^{n\times n}$, the expectation taken entry by entry,
    \[
    M_{ij} = \mathbb{E}[x_ix_j] .
    \]
    The integral is the Bochner integral, taken to be $0$ for a non-integrable integrand; when
    $x$ has finite second moments (\cref{def:hasFiniteSecondMoments}) every integrand is
    integrable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)]
noncomputable def secondMomentMat (x : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, x ω i * x ω j

/-- `crossCovMat x y`: the cross-covariance `E[(x - μ_x)(y - μ_y)ᵀ]` of the random vectors
`x : Ω → ℝⁿ` and `y : Ω → ℝᵖ`, entry by entry, with `μ_x = meanVec x`, `μ_y = meanVec y`.
`x` and `y` are uncorrelated when it is `0`; for `x`, `y` with finite second moments this is
`E[xyᵀ] = μ_xμ_yᵀ` (`crossCovMat_eq_zero_iff`). Independence is Mathlib's `IndepFun`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.2. -/
@[blueprint "def:crossCovMat"
  (title := "Cross-covariance; uncorrelated random vectors")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$ and
    $y : \Omega \to \mathbb{R}^p$ have means $\mu_x$, $\mu_y$ (\cref{def:meanVec}). The
    \emph{cross-covariance} of $x$ and $y$ is
    $\mathbb{E}[(x - \mu_x)(y - \mu_y)^{\mathsf{T}}] \in \mathbb{R}^{n\times p}$, the
    expectation taken entry by entry,
    \[
    \mathbb{E}[(x - \mu_x)(y - \mu_y)^{\mathsf{T}}]_{ij} =
    \mathbb{E}[(x_i - \mu_{x,i})(y_j - \mu_{y,j})] ,
    \]
    with the Bochner integral ($0$ for a non-integrable integrand). The random vectors $x$ and
    $y$ are \emph{uncorrelated} if their cross-covariance is $0$; for $x$, $y$ with finite
    second moments this is $\mathbb{E}[xy^{\mathsf{T}}] = \mu_x\mu_y^{\mathsf{T}}$
    (\cref{thm:crossCovMat-eq-zero-iff}). They are \emph{independent} if
    $\Pr(x \in S,\, y \in T) = \Pr(x \in S)\Pr(y \in T)$ for all Borel sets
    $S \subseteq \mathbb{R}^n$, $T \subseteq \mathbb{R}^p$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.2.
  -/)]
noncomputable def crossCovMat {p : ℕ} (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j)

theorem HasFiniteSecondMoments.integrable [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) :
    Integrable (fun ω => x ω i) := (hx i).integrable one_le_two

theorem HasFiniteSecondMoments.centered [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) (c : ℝ) :
    MemLp (fun ω => x ω i - c) 2 := (hx i).sub (memLp_const c)

/-- `E[(f - a)(g - b)]` for square-integrable `f, g`. -/
theorem integral_centered_mul [IsProbabilityMeasure (volume : Measure Ω)] {f g : Ω → ℝ}
    (hf : MemLp f 2) (hg : MemLp g 2) (a b : ℝ) :
    ∫ ω, (f ω - a) * (g ω - b) = (∫ ω, f ω * g ω) - a * (∫ ω, g ω) - b * (∫ ω, f ω) + a * b := by
  have h1 := hf.integrable one_le_two
  have h2 := hg.integrable one_le_two
  have h12 : Integrable (fun ω => f ω * g ω) := hf.integrable_mul hg
  have : (fun ω => (f ω - a) * (g ω - b)) =
      fun ω => f ω * g ω - a * g ω - b * f ω + a * b := by funext ω; ring
  have i1 : Integrable (fun ω => f ω * g ω - a * g ω) := h12.sub (h2.const_mul a)
  have i2 : Integrable (fun ω => f ω * g ω - a * g ω - b * f ω) := i1.sub (h1.const_mul b)
  rw [this, MeasureTheory.integral_add i2 (integrable_const _),
    MeasureTheory.integral_sub i1 (h1.const_mul b), MeasureTheory.integral_sub h12 (h2.const_mul a),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  simp

/-- `vᵀΣv = E[(vᵀ(x - μ))²]`. -/
theorem dot_covMat_mulVec [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    v ⬝ᵥ (covMat x *ᵥ v) = ∫ ω, (∑ i, v i * (x ω i - meanVec x i)) ^ 2 := by
  have hI : ∀ i j, Integrable fun ω =>
      v i * ((x ω i - meanVec x i) * (x ω j - meanVec x j)) * v j := fun i j =>
    (((hx.centered i _).integrable_mul (hx.centered j _)).const_mul (v i)).mul_const (v j)
  have : (fun ω => (∑ i, v i * (x ω i - meanVec x i)) ^ 2) = fun ω =>
      ∑ i, ∑ j, v i * ((x ω i - meanVec x i) * (x ω j - meanVec x j)) * v j := by
    funext ω; rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [this, MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [dotProduct, mulVec, covMat, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring

theorem meanVec_dot [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    ∫ ω, v ⬝ᵥ x ω = v ⬝ᵥ meanVec x := by
  simp only [dotProduct]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hx.integrable i).const_mul (v i)]
  simp [meanVec, MeasureTheory.integral_const_mul]

theorem HasFiniteSecondMoments.dot [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (a : Fin n → ℝ) :
    MemLp (fun ω => ∑ i, a i * x ω i) 2 := by
  exact memLp_finsetSum Finset.univ fun i _ => (hx i).const_mul (a i)

/-- `E[(aᵀ(x - μ_x))(bᵀ(y - μ_y))] = aᵀ Σ_xy b`. -/
theorem integral_dot_centered_mul [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin p → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) (a : Fin n → ℝ)
    (b : Fin p → ℝ) :
    ∫ ω, (∑ i, a i * (x ω i - meanVec x i)) * (∑ j, b j * (y ω j - meanVec y j)) =
      a ⬝ᵥ (crossCovMat x y *ᵥ b) := by
  have hI : ∀ i j, Integrable fun ω =>
      a i * ((x ω i - meanVec x i) * (y ω j - meanVec y j)) * b j := fun i j =>
    (((hx.centered i _).integrable_mul (hy.centered j _)).const_mul (a i)).mul_const (b j)
  have : (fun ω => (∑ i, a i * (x ω i - meanVec x i)) * (∑ j, b j * (y ω j - meanVec y j))) =
      fun ω => ∑ i, ∑ j, a i * ((x ω i - meanVec x i) * (y ω j - meanVec y j)) * b j := by
    funext ω; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [this, MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [dotProduct, mulVec, crossCovMat, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring

/-- `l23:def:randomvector` A random vector in `ℝⁿ` has finite second moments if
`E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`; then its mean, covariance and second-moment matrix are
`μ = E[x]`, `Σ = E[(x - μ)(x - μ)ᵀ]`, `M = E[xxᵀ]`, entry by entry.
DECISION: a random vector is a measurable `x : Ω → ℝⁿ`; "finite second moments" is the
`HasFiniteSecondMoments` (each component in `L²`), stated equivalent to integrability of `‖x‖₂²`
with `E‖x‖₂² = ∑ᵢ E[xᵢ²]`; `μ`, `Σ`, `M` are the `meanVec`, `covMat`, `secondMomentMat`,
stated as their entrywise unfoldings. -/
private theorem hasFiniteSecondMoments_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω →
    Fin n → ℝ)
    (_hx : Measurable x) :
    (HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω)) ∧
    (HasFiniteSecondMoments x → ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2) ∧
    (∀ i, meanVec x i = ∫ ω, x ω i) ∧
    (∀ i j, covMat x i j = ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) ∧
    (∀ i j, secondMomentMat x i j = ∫ ω, x ω i * x ω j) := by
  have hdot : ∀ ω, x ω ⬝ᵥ x ω = ∑ i, x ω i ^ 2 := fun ω => by
    simp [dotProduct, sq]
  have hmi : ∀ i, Measurable fun ω => x ω i := fun i => (measurable_pi_apply i).comp _hx
  refine ⟨⟨fun h => ?_, fun h i => ?_⟩, fun h => ?_, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩
  · simp_rw [hdot]
    exact integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)
  · rw [memLp_two_iff_integrable_sq (hmi i).aestronglyMeasurable]
    refine h.mono' ((hmi i).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdot]
    exact Finset.single_le_sum (f := fun j => x ω j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  · simp_rw [hdot]
    exact MeasureTheory.integral_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)

/-- `l23:pro:covariance` For a random vector with finite second moments, mean `μ`, covariance `Σ`
and second-moment matrix `M`: (i) `M = Σ + μμᵀ`, so `M = Σ` when `μ = 0`; (ii) `Σ`, `M` are
symmetric and positive semidefinite, and `vᵀΣv = var(vᵀx)` for every `v`; (iii) `Σ = 0` iff
`x = μ` with probability one. -/
private theorem covMat_eq_secondMoment_sub [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin
    n → ℝ)
    (_hx : HasFiniteSecondMoments x) :
    let μ := meanVec x
    let S := covMat x
    let M := secondMomentMat x
    M = S + vecMulVec μ μ ∧ (μ = 0 → M = S) ∧
    Sᵀ = S ∧ Mᵀ = M ∧ S.PosSemidef ∧ M.PosSemidef ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume) ∧
    (S = 0 ↔ ∀ᵐ ω, x ω = μ) := by
  intro μ S M
  have hMS : M = S + vecMulVec μ μ := by
    ext i j
    change ∫ ω, x ω i * x ω j = (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
      meanVec x i * meanVec x j
    rw [integral_centered_mul (_hx i) (_hx j)]
    simp only [meanVec]; ring
  have hSt : Sᵀ = S := by
    ext i j; simp only [S, covMat, transpose_apply, of_apply]; simp_rw [mul_comm]
  have hSpsd : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian] using hSt) fun v => ?_
    simp only [star_trivial]
    rw [dot_covMat_mulVec _hx]; exact MeasureTheory.integral_nonneg fun ω => sq_nonneg _
  have hvar : ∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume := by
    intro v
    have hmeas : AEMeasurable (fun ω => v ⬝ᵥ x ω) := by
      simp only [dotProduct]
      exact Finset.aemeasurable_fun_sum _ fun i _ =>
        ((_hx i).aestronglyMeasurable.aemeasurable.const_mul (v i))
    rw [variance_eq_integral hmeas, meanVec_dot _hx, dot_covMat_mulVec _hx]
    congr 1; funext ω
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  refine ⟨hMS, fun h => by rw [hMS, h]; simp, hSt, ?_, hSpsd, ?_, hvar, ?_⟩
  · rw [hMS, transpose_add, hSt]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  · rw [hMS]; exact hSpsd.add (by simpa using posSemidef_vecMulVec_self_star μ)
  · constructor
    · intro h0
      have hi : ∀ i, ∀ᵐ ω, x ω i = μ i := by
        intro i
        have hz : ∫ ω, (x ω i - μ i) ^ 2 = 0 := by
          have := congrFun (congrFun h0 i) i
          simpa [S, covMat, sq] using this
        have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (x ω i - μ i))
          ((memLp_two_iff_integrable_sq (_hx.centered i _).aestronglyMeasurable).1
            (_hx.centered i _))).1 hz
        filter_upwards [this] with ω hω
        simpa [sub_eq_zero] using hω
      filter_upwards [ae_all_iff.2 hi] with ω hω
      funext i; exact hω i
    · intro h
      ext i j
      change ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j) = 0
      rw [integral_eq_zero_of_ae]
      filter_upwards [h] with ω hω
      simp [hω, μ]

/-- `l23:pro:affine` If `x` has finite second moments, mean `μ` and covariance `Σ`, and
`y = Fx + c` with deterministic `F ∈ ℝ^{p×n}`, `c ∈ ℝᵖ`, then `y` has finite second moments, mean
`Fμ + c` and covariance `FΣFᵀ`. -/
private theorem meanVec_covMat_affine [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    let y : Ω → Fin p → ℝ := fun ω => F *ᵥ x ω + c
    HasFiniteSecondMoments y ∧ meanVec y = F *ᵥ meanVec x + c ∧
      covMat y = F * covMat x * Fᵀ := by
  intro y
  have hyi : ∀ ω i, y ω i = (∑ k, F i k * x ω k) + c i := fun ω i => by
    simp [y, mulVec, dotProduct]
  have hy : HasFiniteSecondMoments y := fun i => by
    simp_rw [hyi]; exact (_hx.dot (F i)).add (memLp_const _)
  have hmean : meanVec y = F *ᵥ meanVec x + c := by
    funext i
    simp only [meanVec, hyi]
    rw [MeasureTheory.integral_add ((_hx.dot (F i)).integrable one_le_two) (integrable_const _),
      MeasureTheory.integral_finsetSum _ fun k _ => (_hx.integrable k).const_mul _]
    simp [mulVec, dotProduct, MeasureTheory.integral_const_mul, meanVec]
  refine ⟨hy, hmean, ?_⟩
  ext i j
  have hc : ∀ ω i, y ω i - meanVec y i = ∑ k, F i k * (x ω k - meanVec x k) := fun ω i => by
    rw [hyi, hmean]; simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  change ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j) = _
  simp_rw [hc]
  rw [integral_dot_centered_mul _hx _hx]
  simp only [dotProduct, mulVec, crossCovMat, of_apply, mul_comm, Finset.mul_sum, covMat,
    Matrix.mul_apply, transpose_apply, mul_left_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 3; funext ω; ring

/-- `l23:pro:trace` For `x` with finite second moments, mean `μ`, covariance `Σ`, second-moment
matrix `M`, and `P = Pᵀ`: `E[xᵀPx] = Tr(PM) = Tr(PΣ) + μᵀPμ`; in particular `E[xᵀPx] = Tr(PΣ)` when
`μ = 0`. -/
private theorem expectation_quadratic_trace [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω →
    Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) ∧
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) ∧
    (meanVec x = 0 → ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x)) := by
  have hI : ∀ i j, Integrable fun ω => x ω i * (P i j * x ω j) := fun i j =>
    by simpa [mul_left_comm] using ((_hx i).integrable_mul (_hx j)).const_mul (P i j)
  have h1 : ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
  have h2 : trace (P * secondMomentMat x) =
      trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) := by
    rw [(covMat_eq_secondMoment_sub x _hx).1, Matrix.mul_add, trace_add]
    congr 1
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun _hP j) i
    simp only [transpose_apply] at this
    rw [← this]; ring
  exact ⟨h1, h2, fun h => by rw [h1, h2, h]; simp⟩

/-- `l23:def:independent` Random vectors `x ∈ ℝⁿ`, `y ∈ ℝᵖ` are independent if
`Pr(x ∈ S, y ∈ T) = Pr(x ∈ S)Pr(y ∈ T)` for all Borel `S`, `T`; a family `x⁽¹⁾, x⁽²⁾, …` is
independent if every finite subfamily satisfies the product rule. `x`, `y` are uncorrelated if the
cross-covariance `E[(x - μ_x)(y - μ_y)ᵀ]` vanishes, i.e. `E[xyᵀ] = μ_xμ_yᵀ`.
DECISION: independence is Mathlib's `IndepFun` / `iIndepFun` (stated equivalent to the product
rules, for measurable vectors); the cross-covariance is the `crossCovMat`; the equivalence
with `E[xyᵀ] = μ_xμ_yᵀ` is stated for finite second moments. -/
private theorem independent_spec [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) (_hx : Measurable x) (_hy : Measurable y) :
    (IndepFun x y ↔ ∀ S T, MeasurableSet S → MeasurableSet T →
      volume (x ⁻¹' S ∩ y ⁻¹' T) = volume (x ⁻¹' S) * volume (y ⁻¹' T)) ∧
    (∀ f : ℕ → Ω → Fin n → ℝ, (∀ k, Measurable (f k)) →
      (iIndepFun f ↔ ∀ (s : Finset ℕ) (S : ℕ → Set (Fin n → ℝ)), (∀ k, MeasurableSet (S k)) →
        volume (⋂ k ∈ s, f k ⁻¹' S k) = ∏ k ∈ s, volume (f k ⁻¹' S k))) ∧
    (∀ i j, crossCovMat x y i j = ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j)) ∧
    (HasFiniteSecondMoments x → HasFiniteSecondMoments y →
      (crossCovMat x y = 0 ↔
        Matrix.of (fun i j => ∫ ω, x ω i * y ω j) = vecMulVec (meanVec x) (meanVec y))) := by
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul, fun f _ => ?_, fun _ _ => rfl,
    fun hx hy => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    refine ⟨fun h s S hS => h s fun k _ => hS k, fun h s S hS => ?_⟩
    classical
    have := h s (fun k => if k ∈ s then S k else Set.univ) fun k => by
      by_cases hk : k ∈ s <;> simp [hk, hS k]
    calc volume (⋂ k ∈ s, f k ⁻¹' S k)
        = volume (⋂ k ∈ s, f k ⁻¹' (if k ∈ s then S k else Set.univ)) := by
          congr 1; refine Set.iInter_congr fun k => Set.iInter_congr fun hk => ?_; simp [hk]
      _ = _ := this
      _ = _ := Finset.prod_congr rfl fun k hk => by simp [hk]
  · have hc : ∀ i j, crossCovMat x y i j =
        (∫ ω, x ω i * y ω j) - meanVec x i * meanVec y j := fun i j => by
      change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = _
      rw [integral_centered_mul (hx i) (hy j)]; simp only [meanVec]; ring
    constructor
    · intro h; ext i j
      have := hc i j; rw [h] at this
      change (0 : ℝ) = _ at this
      change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j; linarith
    · intro h; ext i j
      have := congrFun (congrFun h i) j
      change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j at this
      change crossCovMat x y i j = 0
      rw [hc, this]; simp

/-- `l23:pro:sum` If `x, y ∈ ℝⁿ` (finite second moments) are uncorrelated, `x + y` has mean
`μ_x + μ_y` and covariance `Σ_x + Σ_y`; in particular when `x`, `y` are independent. -/
private theorem covMat_add_of_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω →
    Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y) :
    (crossCovMat x y = 0 →
      meanVec (x + y) = meanVec x + meanVec y ∧ covMat (x + y) = covMat x + covMat y) ∧
    (IndepFun x y → crossCovMat x y = 0) := by
  have hmean : meanVec (x + y) = meanVec x + meanVec y := by
    funext i
    simp only [meanVec, Pi.add_apply]
    exact MeasureTheory.integral_add (_hx.integrable i) (_hy.integrable i)
  refine ⟨fun h0 => ⟨hmean, ?_⟩, fun hind => ?_⟩
  · ext i j
    have h1 := congrFun (congrFun h0 i) j
    have h2 := congrFun (congrFun h0 j) i
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0 at h1
    change ∫ ω, (x ω j - meanVec x j) * (y ω i - meanVec y i) = 0 at h2
    change ∫ ω, ((x + y) ω i - meanVec (x + y) i) * ((x + y) ω j - meanVec (x + y) j) =
      (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
        ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j)
    rw [hmean]
    have e : (fun ω => ((x + y) ω i - (meanVec x + meanVec y) i) *
        ((x + y) ω j - (meanVec x + meanVec y) j)) = fun ω =>
        ((x ω i - meanVec x i) * (x ω j - meanVec x j) +
          (y ω i - meanVec y i) * (y ω j - meanVec y j)) +
        ((x ω i - meanVec x i) * (y ω j - meanVec y j) +
          (x ω j - meanVec x j) * (y ω i - meanVec y i)) := by
      funext ω; simp only [Pi.add_apply]; ring
    have ixx : Integrable fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) :=
      (_hx.centered i _).integrable_mul (_hx.centered j _)
    have iyy : Integrable fun ω => (y ω i - meanVec y i) * (y ω j - meanVec y j) :=
      (_hy.centered i _).integrable_mul (_hy.centered j _)
    have ixy : Integrable fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) :=
      (_hx.centered i _).integrable_mul (_hy.centered j _)
    have iyx : Integrable fun ω => (x ω j - meanVec x j) * (y ω i - meanVec y i) :=
      (_hx.centered j _).integrable_mul (_hy.centered i _)
    rw [e, MeasureTheory.integral_add (f := fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) +
        (y ω i - meanVec y i) * (y ω j - meanVec y j))
      (g := fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) +
        (x ω j - meanVec x j) * (y ω i - meanVec y i)) (ixx.add iyy) (ixy.add iyx),
      MeasureTheory.integral_add ixx iyy,
      MeasureTheory.integral_add ixy iyx]
    rw [h1, h2]; ring
  · ext i j
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0
    have hij : IndepFun (fun ω => x ω i - meanVec x i) (fun ω => y ω j - meanVec y j) :=
      hind.comp ((measurable_pi_apply i).sub_const _) ((measurable_pi_apply j).sub_const _)
    have := hij.integral_mul_eq_mul_integral (_hx.centered i _).aestronglyMeasurable
      (_hy.centered j _).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, MeasureTheory.integral_sub (_hx.integrable i) (integrable_const _)]
    simp [meanVec]

/-- Substitution rule: let `x : Ω → ℝⁿ` and `w : Ω → ℝᵖ` be measurable and independent, and let
`g : ℝⁿ × ℝᵖ → ℝ` be measurable with `g(x, w)` integrable, `E|g(x, w)| < ∞`. With
`h(z) = E[g(z, w)]`, the expectation over `w` with `z` held fixed, `E[g(x, w)] = E[h(x)]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.5. -/
@[blueprint "thm:expectation-substitution-indep"
  (title := "Substitution rule")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ and
    $w : \Omega \to \mathbb{R}^p$ be measurable and independent, and let
    $g : \mathbb{R}^n\times\mathbb{R}^p \to \mathbb{R}$ be measurable with
    $\mathbb{E}\bigl[\lvert g(x, w)\rvert\bigr] < \infty$. Define $h : \mathbb{R}^n \to \mathbb{R}$
    by $h(z) = \mathbb{E}[g(z, w)]$, the expectation over $w$ with $z$ held fixed. Then
    \[
    \mathbb{E}[g(x, w)] = \mathbb{E}[h(x)] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.5.
  -/)
  (proof := /-- Let $\Pr_x$ and $\Pr_w$ be the distributions of $x$ and $w$. By independence the
    distribution of $(x, w)$ is the product $\Pr_x \otimes \Pr_w$, so $g$ is integrable for the
    product measure and, by the change of variables and Fubini's theorem,
    \[
    \mathbb{E}[g(x, w)] = \int g \, d(\Pr_x \otimes \Pr_w)
    = \int\!\Bigl(\int g(z, v)\, d\Pr_w(v)\Bigr) d\Pr_x(z)
    = \int h(z)\, d\Pr_x(z) = \mathbb{E}[h(x)] ,
    \]
    using $h(z) = \mathbb{E}[g(z, w)] = \int g(z, v)\, d\Pr_w(v)$ for every $z$. -/)]
theorem expectation_substitution_indep [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ)
    (w : Ω → Fin p → ℝ) (_hx : Measurable x) (_hw : Measurable w) (_hind : IndepFun x w)
    (g : (Fin n → ℝ) × (Fin p → ℝ) → ℝ) (_hg : Measurable g)
    (_hint : Integrable (fun ω => g (x ω, w ω))) :
    let h : (Fin n → ℝ) → ℝ := fun z => ∫ ω, g (z, w ω)
    ∫ ω, g (x ω, w ω) = ∫ ω, h (x ω) := by
  intro h
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map _hx.aemeasurable _hw.aemeasurable).1 _hind
  have hxw : Measurable fun ω => (x ω, w ω) := _hx.prodMk _hw
  have hgi : Integrable g ((Measure.map x volume).prod (Measure.map w volume)) := by
    rw [← hlaw]; exact (integrable_map_measure _hg.aestronglyMeasurable hxw.aemeasurable).2 _hint
  have hh : ∀ z, h z = ∫ v, g (z, v) ∂(Measure.map w volume) := fun z =>
    (integral_map (f := fun v => g (z, v)) _hw.aemeasurable
      (_hg.comp measurable_prodMk_left).aestronglyMeasurable).symm
  have hhi : Integrable h (Measure.map x volume) := by
    have := hgi.integral_prod_left
    simp_rw [← hh] at this; exact this
  calc ∫ ω, g (x ω, w ω) = ∫ q, g q ∂(Measure.map (fun ω => (x ω, w ω)) volume) := by
        rw [integral_map hxw.aemeasurable _hg.aestronglyMeasurable]
    _ = ∫ z, ∫ v, g (z, v) ∂(Measure.map w volume) ∂(Measure.map x volume) := by
        rw [hlaw, integral_prod _ hgi]
    _ = ∫ z, h z ∂(Measure.map x volume) := by simp_rw [hh]
    _ = ∫ ω, h (x ω) := integral_map _hx.aemeasurable hhi.aestronglyMeasurable

end S7

/-! ## From `Structure/Controllability.lean` -/

section S20

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
private theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  (not_controllableOn_iff_exists_left_eigenvector A B hT).trans
    ⟨fun ⟨η, h0, μ, hA, hB⟩ => ⟨η, μ, h0, hA, hB⟩, fun ⟨η, μ, h0, hA, hB⟩ => ⟨η, h0, μ, hA, hB⟩⟩

/-- `l13:thm:gramian` (part: invertible, reachable set, orthogonal complement) The approved
`controllableOn_iff_gramian_posDef` states "controllable iff `W_c(0, T) > 0`". The theorem
also says: controllable iff `W_c(0, T)` is invertible; "the set of states reachable from the
origin at time $T$ is $\RR(\mathcal L_r) = \RR(W_c(0, T))$, and its orthogonal complement is
$\nullspace(W_c(0, T)) = \{z : z^\T e^{At}B = 0 \text{ for all } t \in [0, T]\}$".
DECISION: invertible = `IsUnit det`; `𝓡(𝓛_r)` is the image of the admissible inputs under
`reachOp`; `⊥` is with respect to the dot product. -/
private theorem gramian_test_parts (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ControllableOn A B T ↔ IsUnit (gramian A B T).det) ∧
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    {z : Fin n → ℝ | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x},
      x ⬝ᵥ z = 0} = (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) =
      {z | ∀ t ∈ Set.Icc 0 T, z ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0} :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨controllableOn_iff_isUnit_det A B hT, reachOp_image_eq A B hT,
    orthogonal_reachOp_image_eq_ker_gramian A B T hT,
    Set.ext fun z => gramian_mulVec_eq_zero_iff A B hT z⟩

end S20

/-! ## From `Structure/Observability.lean` -/

section S21

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:pbhrank` Observable iff `rank [sI - A; C] = n` for every `s ∈ ℂ`; it suffices to
check the eigenvalues `s ∈ σ(A)`.
DECISION: on a fixed `[0, T]`, `T > 0` (as the approved `controllableOn_iff_pbh_rank`);
`[sI - A; C]` is `fromRows`. -/
private theorem pbh_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
          n) ∧
    (ObservableOn A C T ↔ ∀ μ ∈ spectrum ℂ (complexify A),
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨observableOn_iff_pbh_rank_all A C T hT, observableOn_iff_pbh_rank A C T hT⟩

end S21

/-! ## From `Structure/Kalman.lean` -/

section S24

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l15:pro:extremal` (part: i) `ℛ(𝒞)` is the smallest `A`-invariant subspace containing
`ℛ(B)`: it is `A`-invariant, it contains the columns of `B`, and every `A`-invariant subspace
containing `ℛ(B)` contains it. -/
private theorem reachSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ x ∈ reachableSubspace A B, A *ᵥ x ∈ reachableSubspace A B) ∧
    (∀ j : Fin m, (fun i => B i j) ∈ reachableSubspace A B) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      LinearMap.range B.mulVecLin ≤ V → reachableSubspace A B ≤ V := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨v, rfl⟩
    change A *ᵥ (controllabilityMatrix A B *ᵥ v) ∈ LinearMap.range (controllabilityMatrix A
        B).mulVecLin
    rw [ctrbMatrix_mulVec_eq_sum, mulVec_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    exact pow_mul_mulVec_mem_range A B _ _
  · intro j
    have h := pow_mul_mulVec_mem_range A B 0 (Pi.single j 1)
    rw [pow_zero, Matrix.one_mul, mulVec_single_one] at h
    exact h
  · intro V hV hB
    rintro x ⟨v, rfl⟩
    change controllabilityMatrix A B *ᵥ v ∈ V
    rw [ctrbMatrix_mulVec_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have key : ∀ (l : ℕ) (w : Fin m → ℝ), (A ^ l * B) *ᵥ w ∈ V := by
      intro l
      induction l with
      | zero => intro w; rw [pow_zero, Matrix.one_mul]; exact hB ⟨w, rfl⟩
      | succ l ih =>
        intro w; rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hV _ (ih w)
    exact key _ _

/-- `l15:thm:ctrb` Controllability decomposition. Let `dim ℛ(𝒞) = k`, `0 < k < n`, and let `P`
be the matrix of a basis of `ℝⁿ` whose first `k` vectors form a basis of `ℛ(𝒞)`. Then
`z = P⁻¹x` turns `ẋ = Ax + Bu` into `ż = Âz + B̂u`, `Â = P⁻¹AP`, `B̂ = P⁻¹B`; the blocks
`z₁ ∈ ℝᵏ`, `z₂ ∈ ℝ^{n-k}` have sizes `k`, `n - k`; `A₂₁ = 0` and `B₂ = 0`; and `(A₁₁, B₁)` is
controllable: `rank [B₁  A₁₁B₁  ⋯  A₁₁^{k-1}B₁] = k`.
DECISION: "the system becomes" is stated on the variation-of-constants solution: for every
`t ≥ 0`, initial state and admissible input, `P⁻¹x(t)` is the state of the new system from
`P⁻¹x(0)`. DECISION: the zero blocks are stated entrywise (`i ≥ k`, `j < k`). -/
private theorem ctrb_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let B₁ := rowsOf (idxSet 0 k) Bhat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0) ∧
    (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0) ∧
    (controllabilityMatrix A₁₁ B₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
  have _ := hk0 -- `0 < k` is not needed: the argument works for every `k ≤ n`
  exact ctrb_decomposition_of_le A B k hk hkn.le P hP

/-- `l15:cor:ctrbmodes` Uncontrollable modes. In the setting of `l15:thm:ctrb`, for every
`s ∈ ℂ`: `rank [sI - A, B] = k + rank (sI - A₂₂)`; hence `rank [sI - A, B] < n` iff
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity `dim 𝓝(sI - A₂₂)`; `σ(A₂₂)` does
not depend on the choice of `P`; and `det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`.
DECISION: ranks over `ℂ` (pbh-matrix); the determinant identity is the factorization of
characteristic polynomials. -/
private theorem ctrb_modes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
      k + (s • 1 - complexify A₂₂).rank) ∧
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank <
        n ↔
      s ∈ spectrum ℂ (complexify A₂₂)) ∧
    (∀ s : ℂ, n - (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
        B)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' →
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (complexify A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨_, hc2, -, hA21, -, -, -⟩ := ctrb_decomposition A B k hk hk0 hkn P hP
  have key : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' → ∀ s : ℂ,
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
        k + (s • 1 - complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))).rank := by
    intro P' hP' s
    obtain ⟨_, hc2', -, hA21', hB2', -, hctrl'⟩ :=
      ctrb_decomposition A B k hk hk0 hkn P' hP'
    rw [← rank_pbh_similarity A B P' hP'.1 s]
    have hpbh : ∀ x, x ᵥ* blk (idxSet 0 k) (idxSet 0 k) (complexify (P'⁻¹ * A * P')) = s • x →
        x ᵥ* rowsOf (idxSet 0 k) (complexify (P'⁻¹ * B)) = 0 → x = 0 := by
      intro x h1 h2
      by_contra hx
      exact (not_controllableOn_iff_exists_left_eigvec _ _ one_pos).mpr ⟨x, s, hx, h1, h2⟩
        (hctrl' 1 one_pos)
    have hL := finrank_ker_pbh_transpose_eq_blk k hkn.le (complexify (P'⁻¹ * A * P')) (complexify
        (P'⁻¹ * B)) s
      (fun i j hi hj => by simp [complexify, hA21' i j hi hj])
      (fun i l hi => by simp [complexify, hB2' i l hi]) hpbh
    have h1 := rank_add_finrank_ker_transpose_mulVecLin
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify (P'⁻¹ * A * P')) (complexify (P'⁻¹
          * B)))
    have h2 := (rank_add_finrank_ker_transpose_mulVecLin
      (s • (1 : Matrix _ _ ℂ) - blk (idxSet k n) (idxSet k n) (complexify (P'⁻¹ * A * P')))).trans
          hc2'
    change _ = k + (s • 1 - blk (idxSet k n) (idxSet k n) (complexify (P'⁻¹ * A * P'))).rank
    omega
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  have hle : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank ≤ n - k := fun s => by
    have := hnull s; omega
  refine ⟨key P hP, fun s => ?_, fun s => ?_, fun P' hP' => ?_, ?_⟩
  · rw [key P hP s, mem_spectrum_iff_rank_lt]
    have := hle s
    omega
  · rw [key P hP s]
    have := hnull s
    omega
  · ext s
    rw [mem_spectrum_iff_rank_lt, mem_spectrum_iff_rank_lt]
    have := (key P' hP' s).symm.trans (key P hP s)
    omega
  · have hu := (Matrix.isUnit_iff_isUnit_det P).mpr hP.1
    have hconj := charpoly_units_conj' hu.unit A
    simp only [IsUnit.unit_spec] at hconj
    rw [← hconj]
    exact charpoly_eq_mul_blk_of_blockTriangular k _ hA21

/-- `l15:cor:obsvmodes` Unobservable modes. In the setting of `l15:thm:obsv`, for every
`s ∈ ℂ`: `rank [sI - A; C] = k + rank (sI - A₂₂)`; the PBH test fails exactly at
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity; `σ(A₂₂)` does not depend on `P`;
`det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`. -/
private theorem obsv_modes (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
      k + (s • 1 - complexify A₂₂).rank) ∧
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank <
        n ↔
      s ∈ spectrum ℂ (complexify A₂₂)) ∧
    (∀ s : ℂ, n - (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
        C)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P' →
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (complexify A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, -⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨h1, h2, -, h4, h5⟩ := ctrb_modes Aᵀ Cᵀ k (hfin.trans hk) hk0 hkn (P⁻¹)ᵀ hQ
  have hT : ∀ (lo hi : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      blk (idxSet lo hi) (idxSet lo hi) Mᵀ = (blk (idxSet lo hi) (idxSet lo hi) M)ᵀ :=
    fun _ _ _ => rfl
  have hrkT : ∀ {r : ℕ} (N : Matrix (Fin r) (Fin r) ℝ) (s : ℂ),
      (s • (1 : Matrix (Fin r) (Fin r) ℂ) - complexify Nᵀ).rank =
        (s • (1 : Matrix (Fin r) (Fin r) ℂ) - complexify N).rank := by
    intro r N s
    rw [complexify_transpose, ← rank_transpose, transpose_sub, transpose_smul, transpose_one,
      transpose_transpose]
  rw [hQA, hT] at h1 h2
  rw [hQA, hT, hT] at h5
  rw [charpoly_transpose, charpoly_transpose, charpoly_transpose] at h5
  have hc2 : (idxSet k n : Finset (Fin n)).card = n - k := idxSet_card k n le_rfl
  have hR : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
        k + (s • 1 - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank := by
    intro s
    rw [rank_fromRows_eq, h1 s, hrkT]
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  refine ⟨hR, fun s => ?_, fun s => ?_, fun P' hP' => ?_, h5⟩
  · rw [rank_fromRows_eq, h2 s, spectrum_complexify_transpose]
  · rw [hR s]
    have := hnull s
    omega
  · obtain ⟨-, hQ'⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P' hP'
    obtain ⟨hQA', -⟩ := similarity_transpose_inv A C P' hP'.1
    have := h4 _ hQ'
    rw [hQA', hQA, hT, hT, spectrum_complexify_transpose, spectrum_complexify_transpose] at this
    exact this

end S24

/-! ## From `Structure/Stabilizability.lean` -/

section S26

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l15:thm:pbhstab` (part: i) `(A, B)` is stabilizable iff `rank [sI - A, B] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no left eigenvector `ηᵀA = ληᵀ` with `Re λ ≥ 0` has `ηᵀB = 0`. -/
private theorem pbh_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n) ∧
    (IsStabilizable A B ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ 0 ≤ μ.re ∧ η ᵥ* complexify B = 0) := by
  have hmodes : ∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have e1 : IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n :=
    (uncontrollable_modes_iff_pbh_rank A B (fun μ => μ.re < 0) hmodes).trans
      (forall_congr' fun s => by simp only [not_lt])
  refine ⟨e1, e1.trans ?_⟩
  simp only [rank_pbh_iff]
  constructor
  · rintro H ⟨η, μ, hη, hA, hre, hB⟩
    exact hη (H μ hre η hA hB)
  · intro H s hs η hA hB
    by_contra hη
    exact H ⟨η, s, hη, hA, hs, hB⟩

/-- `l15:thm:dt` (part: iii) Discrete-time stabilizability (every uncontrollable mode has
`|λ| < 1`) holds iff `rank [λI - A, B] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`; detectability
iff `rank [λI - A; C] = n` for every such `λ` (`IsStabilizableDT`, `IsDetectableDT`). -/
private theorem dt_pbh (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizableDT A B ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n) ∧
    (IsDetectableDT A C ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) := by
  have hm1 : ∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have hm2 : ∀ k : ℕ, (observabilityMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  exact ⟨(uncontrollable_modes_iff_pbh_rank A B (fun μ => ‖μ‖ < 1) hm1).trans
      (forall_congr' fun s => by simp only [not_lt]),
    (unobservable_modes_iff_pbh_rank A C (fun μ => ‖μ‖ < 1) hm2).trans
      (forall_congr' fun s => by simp only [not_lt])⟩

end S26

/-! ## From `Feedback/StateFeedback.lean` -/

section S29

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:pro:ccfplacement` For `(A_c, b_c)` in controllable canonical form with coefficients
`α₀, …, α_{n-1}` and `u = kᵀx`, `A_c + b_ckᵀ` is again in controllable canonical form, with last
row `(k₁ - α₀, …, kₙ - α_{n-1})`, and
`det(λI - A_c - b_ckᵀ) = λⁿ + (α_{n-1} - kₙ)λ^{n-1} + ⋯ + (α₀ - k₁)`. Consequently for every monic
real `χ_d(λ) = λⁿ + β_{n-1}λ^{n-1} + ⋯ + β₀` exactly one gain achieves
`det(λI - A_c - b_ckᵀ) = χ_d(λ)`, namely `kᵢ = α_{i-1} - β_{i-1}`.
DECISION: indices from `0` (the book's `kᵢ`, `α_{i-1}` are `k i`, `α i`); "exactly one gain,
namely" is: a gain achieves `χ_d` iff it equals the formula. -/
private theorem ccf_placement (α : Fin n → ℝ) :
    (∀ k : Fin n → ℝ, Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k =
        Matrix.companion (fun i => α i - k i) ∧
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly =
        X ^ n + ∑ i : Fin n, Polynomial.C (α i - k i) * X ^ (i : ℕ)) ∧
    ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n → ∀ k : Fin n → ℝ,
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly = χd ↔
        k = fun i => α i - χd.coeff i := by
  have hfeed : ∀ k : Fin n → ℝ,
      Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k = Matrix.companion (fun i => α i
          - k i) := by
    intro k
    ext i j
    simp only [Matrix.companion, ccfB, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> ring
  refine ⟨fun k => ⟨hfeed k, by rw [hfeed, charpoly_ccfA]⟩, fun χd hm hd k => ?_⟩
  rw [hfeed, charpoly_ccfA]
  constructor
  · intro h
    funext i
    have := coeff_X_pow_add_sum_fin (fun i => α i - k i) i
    rw [h] at this
    linarith
  · intro hk
    rw [eq_X_pow_add_sum_fin_of_monic hm hd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk]
    ring_nf

/-- `l17:thm:convert` Let `(A, b)` be controllable, `p` the last row of `𝒞⁻¹`, and `P` the matrix
with rows `p, pA, …, pA^{n-1}`. Then `P` is invertible, and in the coordinates `z = Px` the system
`ẋ = Ax + bu` is in controllable canonical form: `PAP⁻¹ = A_c` with last row `(-α₀, …, -α_{n-1})`,
`α₀, …, α_{n-1}` the coefficients of `χ_A(λ) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₀`, and `Pb = e_n`.
DECISION: "in the coordinates `z = Px` the system is in controllable canonical form" is stated both
as the two matrix identities and on solutions (`x` solves `ẋ = Ax + bu` iff `Px` solves
`ż = A_cz + b_cu`, approved `IsCTSolution`). -/
private theorem ccf_conversion (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    IsUnit P.det ∧ P * A * P⁻¹ = Matrix.companion (fun i => A.charpoly.coeff i) ∧ P * b = ccfB 1 ∧
    ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => b) u x ↔
        IsCTSolution (fun _ => Matrix.companion (fun i => A.charpoly.coeff i)) (fun _ => ccfB 1) u
          (fun t => P *ᵥ x t) := by
  intro 𝒞 p P
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  have hlr : ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 :=
    ctrb_lastRow_spec A b hc
  have hdet𝒞 : IsUnit 𝒞.det :=
    isUnit_iff_ne_zero.2 ((controllableOn_iff_det_ctrb A b one_pos).1 (hc 1 one_pos))
  -- `P b = e_n`
  have hPb : P * b = ccfB 1 := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have := hlr i i.2
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply]
    rw [this]
    simp [ccfB]
  -- Cayley–Hamilton: `Aⁿ = -∑ αₗ Aˡ`
  have hCH : A ^ n = -∑ l : Fin n, α l • A ^ (l : ℕ) := by
    have h := Matrix.aeval_self_charpoly A
    rw [eq_X_pow_add_sum_fin_of_monic (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])] at h
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the rows of `P A` are `p A^{i+1}`
  have hrow : ∀ (i : Fin n) (j : Fin n), (P * A) i j = (p * A ^ ((i : ℕ) + 1)) 0 j := by
    intro i j
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hPA : P * A = Matrix.companion α * P := by
    ext i j
    rw [hrow]
    by_cases hi : (i : ℕ) + 1 = n
    · rw [hi, hCH, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_sum, Matrix.sum_apply,
        Matrix.mul_apply]
      simp only [Matrix.companion, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    · conv_rhs => rw [Matrix.mul_apply]
      simp only [Matrix.companion, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by have := i.2; omega⟩]
      · simp
      · intro l _ hl
        rw [ite_eq_right_iff.2 (fun h => absurd (Fin.ext h) hl), zero_mul]
      · simp
  -- `P` is invertible: `P 𝒞` with reversed columns is unit lower triangular
  have hPdet : IsUnit P.det := by
    set N := P * 𝒞.submatrix id Fin.rev
    have hN : ∀ i j : Fin n, N i j = (p * A ^ ((i : ℕ) + (n - ((j : ℕ) + 1))) * b) 0 0 := by
      intro i j
      have : N i j = (p * A ^ (i : ℕ) * (A ^ (n - ((j : ℕ) + 1)) * b)) 0 0 := by
        simp only [N, P, 𝒞, Matrix.mul_apply, Matrix.submatrix_apply, id, controllabilityMatrix,
          Matrix.of_apply, Fin.val_rev]
      rw [this, ← Matrix.mul_assoc, Matrix.mul_assoc p, ← pow_add]
    have hlow : N.IsLowerTriangular := by
      intro i j hij
      have h1 : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
      have h2 := j.2
      rw [hN, hlr _ (by omega), ite_eq_right_iff.2 (fun h => by omega)]
    have hdiag : ∀ i : Fin n, N i i = 1 := fun i => by
      have h2 := i.2
      rw [hN, hlr _ (by omega), ite_eq_left_iff.2 (fun h => by omega)]
    have hNdet : N.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular N hlow]
      simp [hdiag]
    have h𝒞r : IsUnit (𝒞.submatrix id Fin.rev).det := by
      rw [show (𝒞.submatrix id Fin.rev) = 𝒞.submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) from
        rfl, Matrix.det_permute']
      exact (isUnit_iff_ne_zero.2 (by simp)).mul hdet𝒞
    have : IsUnit (P.det * (𝒞.submatrix id Fin.rev).det) := by
      rw [← Matrix.det_mul]
      exact hNdet ▸ isUnit_one
    exact isUnit_of_mul_isUnit_left this
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPAP : P * A * P⁻¹ = Matrix.companion α := by
    rw [hPA, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  refine ⟨hPdet, hPAP, hPb, fun u x => ⟨fun hx => ?_, fun hz => ?_⟩⟩
  · have := (change_of_state A b (0 : Matrix (Fin 0) (Fin n) ℝ) 0 P hPdet u x hx).1
    rwa [hPAP, hPb] at this
  · intro t
    have h := hasDerivAt_const_mulVec P⁻¹ (hz t)
    have hx : (fun s => P⁻¹ *ᵥ (P *ᵥ x s)) = x := funext fun s => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]
    rw [hx] at h
    convert h using 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [← hPA, ← hPb, Matrix.nonsing_inv_mul_cancel_left P A hPdet,
      Matrix.nonsing_inv_mul_cancel_left P b hPdet]

/-- `l17:cor:ackermann` Let `(A, b)` be controllable, `χ_d` a monic real polynomial of degree `n`,
and `p = e_nᵀ𝒞⁻¹`. Then the unique gain with `det(λI - A - bkᵀ) = χ_d(λ)` is
`kᵀ = -pχ_d(A) = -e_nᵀ𝒞⁻¹χ_d(A)`, where `χ_d(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I`.
DECISION: "the unique gain" is: this gain achieves `χ_d`, and every gain achieving `χ_d` equals
it. -/
private theorem ackermann (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) ∧
    (A + b * k).charpoly = χd ∧
    ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly = χd → k' = k := by
  intro 𝒞 p k
  obtain ⟨hPdet, hPAP, hPb, -⟩ := ccf_conversion A b hc
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j with hPdef
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  set β : Fin n → ℝ := fun i => χd.coeff i
  have hχA : Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) :=
    aeval_eq_pow_add_sum_of_monic A hm hd
  have hCH : A ^ n = -∑ i : Fin n, α i • A ^ (i : ℕ) := by
    have h := aeval_eq_pow_add_sum_of_monic A (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    rw [Matrix.aeval_self_charpoly] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hrowP : ∀ c : Fin n → ℝ,
      Matrix.replicateRow (Fin 1) c * P = ∑ i : Fin n, c i • (p * A ^ (i : ℕ)) := by
    intro c
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, P, Matrix.sum_apply]
  have hk : k = Matrix.replicateRow (Fin 1) (fun i => α i - β i) * P := by
    rw [hrowP]
    simp only [k, hχA, hCH, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul,
      sub_smul, Finset.sum_sub_distrib, β]
    abel
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hrow : ∀ r : Matrix (Fin 1) (Fin n) ℝ, r = Matrix.replicateRow (Fin 1) (r 0) := by
    intro r
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  have hconj : ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly =
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) ((k' * P⁻¹) 0)).charpoly := by
    intro k'
    rw [← hrow, charpoly_feedback_conj hPdet hPAP hPb]
  have hplace := (ccf_placement α).2 χd hm hd
  refine ⟨hχA, ?_, fun k' hk' => ?_⟩
  · rw [hconj, hplace, hk, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    rfl
  · rw [hconj, hplace] at hk'
    rw [hrow k', hk]
    have : k' = k' * P⁻¹ * P := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
    rw [this, hrow (k' * P⁻¹), hk']
    rfl

/-- `l17:thm:mimo` Let `(A, B)` be controllable with `B ≠ 0`. For every monic real `χ_d` of degree
`n` there is a real gain `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. One such gain is
`K = K₀ + vkᵀ`, where `Bv ≠ 0`, `K₀` is a gain of l17:lem:heymann for `b = Bv` (`(A + BK₀, b)`
controllable) and `kᵀ = -pχ_d(A + BK₀)` is Ackermann's gain for `(A + BK₀, b)`
(`p = e_nᵀ𝒞(A + BK₀, b)⁻¹`).
DECISION: "`K₀` is the gain of Lemma l17:lem:heymann" is any `K₀` with `(A + BK₀, b)`
controllable (the lemma's conclusion; the book's construction is one of them); "one such gain" is
stated for every such `v` and `K₀`. -/
private theorem mimo_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (hB : B ≠ 0) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (controllabilityMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
  have h2 : ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (controllabilityMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
    intro v _ K₀ hc₀ A₀ 𝒞 p k
    have hBv : B * Matrix.replicateCol (Fin 1) v = Matrix.replicateCol (Fin 1) (B *ᵥ v) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have : A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k) =
        A₀ + Matrix.replicateCol (Fin 1) (B *ᵥ v) * k := by
      rw [Matrix.mul_add, ← add_assoc, ← Matrix.mul_assoc, hBv]
    rw [this]
    exact (ackermann A₀ _ hc₀ χd hm hd).2.1
  refine ⟨?_, h2⟩
  obtain ⟨v, hv⟩ : ∃ v, B *ᵥ v ≠ 0 := by
    by_contra! h
    refine hB (Matrix.ext fun i j => ?_)
    have := congrFun (h (Pi.single j 1)) i
    rwa [mulVec_single_one] at this
  obtain ⟨K₀, hK₀⟩ := heymann A B hc v hv
  exact ⟨_, h2 v hv K₀ hK₀⟩

/-- `l17:thm:placement` For real `A`, `B` the following are equivalent: (i) `(A, B)` is
controllable; (ii) for every conjugate-closed multiset `{μ₁, …, μₙ}` of complex numbers there is a
real gain `K ∈ ℝ^{m×n}` such that the eigenvalues of `A + BK`, counted with multiplicity, are
`μ₁, …, μₙ`; (iii) for every monic real polynomial `χ_d` of degree `n` there is a real gain `K` with
`det(λI - A - BK) = χ_d(λ)`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii); the multiset is a list `μ : Fin n → ℂ` with the
`IsConjClosed`, "eigenvalues counted with multiplicity" is the factorization of the
complexified characteristic polynomial.
The book proves (i) ⇒ (iii) in §17.3–17.5 and completes it with l17:thm:mimo; the converses use
an uncontrollable mode (PBH left eigenvector), which no feedback moves. -/
private theorem eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (complexify (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) := by
  have fwd : (∀ T, 0 < T → ControllableOn A B T) →
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd := by
    intro hc χd hm hd
    by_cases hB : B = 0
    · subst hB
      have hn : Module.finrank ℝ (reachableSubspace A (0 : Matrix (Fin n) (Fin m) ℝ)) = n :=
        (controllableOn_iff_rank_ctrb A 0 one_pos).1 (hc 1 one_pos)
      have h0 : controllabilityMatrix A (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
        ext i q
        simp [controllabilityMatrix]
      have h0' : Module.finrank ℝ (reachableSubspace A (0 : Matrix (Fin n) (Fin m) ℝ)) = 0 := by
        rw [reachableSubspace, h0]
        simp
      obtain rfl : n = 0 := hn.symm.trans h0'
      refine ⟨0, ?_⟩
      rw [hm.natDegree_eq_zero.1 hd]
      exact Matrix.charpoly_isEmpty
    · exact (mimo_placement A B hc hB χd hm hd).1
  -- a real `c` that differs from the fixed mode `μ`
  have bwd : ∀ (μ : ℂ), (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly =
      (X - Polynomial.C (μ.re + 1)) ^ n) →
      (∀ K : Matrix (Fin m) (Fin n) ℝ, ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0) →
      False := by
    rintro μ ⟨K, hK⟩ hμ
    have h := hμ K
    rw [hK] at h
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C, eval_pow,
      eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h
    have := congrArg Complex.re h.1
    simp at this
  have hpow : ∀ c : ℝ, ((X - Polynomial.C c) ^ n : ℝ[X]).Monic ∧
      ((X - Polynomial.C c) ^ n : ℝ[X]).natDegree = n :=
    fun c => ⟨(monic_X_sub_C c).pow n, by rw [natDegree_pow, natDegree_X_sub_C, mul_one]⟩
  refine ⟨⟨fun hc μ hμ => ?_, fun h => ?_⟩, ⟨fwd, fun h => ?_⟩⟩
  · obtain ⟨χ, hχm, hχd, hmap⟩ := exists_real_of_isConjClosed μ hμ
    obtain ⟨K, hK⟩ := fwd hc χ hχm hχd
    exact ⟨K, by rw [charpoly_complexify_eq_map, hK, hmap]⟩
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    refine bwd μ ?_ hμ
    obtain ⟨K, hK⟩ := h (fun _ => ((μ.re + 1 : ℝ) : ℂ)) (by
      simp [IsConjClosed, Complex.conj_ofReal])
    refine ⟨K, (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective) ?_⟩
    rw [← charpoly_complexify_eq_map, hK, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
    rfl
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    exact bwd μ (h _ (hpow _).1 (hpow _).2) hμ

/-- `l17:thm:stab` `(A, B)` is stabilizable iff some gain `K ∈ ℝ^{m×n}` makes `A + BK` Hurwitz.
More precisely, with `P`, `r = dim ℛ(𝒞)`, `A₁₁`, `A₂₂`, `B₁` as in the controllability
decomposition (l15:thm:ctrb; `x = Pz`), for every `K₁ ∈ ℝ^{m×r}` the gain `K = [K₁ 0]P⁻¹` gives
`σ(A + BK) = σ(A₁₁ + B₁K₁) ∪ σ(A₂₂)`; the first set can be made any conjugate-closed multiset of
size `r` by choosing `K₁`; and `A + BK` is Hurwitz whenever `A₂₂` is Hurwitz and `K₁` places
`σ(A₁₁ + B₁K₁)` in the open left half-plane.
DECISION: stabilizable is the `IsStabilizable`; `P` is any basis matrix of the
decomposition (`IsCtrbBasis`; it includes the book's `P = I` when `r = n` and when
`B = 0`, `r = 0`, where `A₂₂ = P⁻¹AP`); `[K₁ 0]` is a gain `K̂ ∈ ℝ^{m×n}` whose columns `j ≥ r`
vanish, with `K₁ = colsOf (idxSet 0 r) K̂`; "any conjugate-closed multiset of size `r`" is a list
`μ` of length `r` with the `IsConjClosed`, placed with multiplicity. -/
private theorem isStabilizable_iff_exists_hurwitz_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K)) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify
              A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
  have hblock : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify
              A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
    intro P hP r A₁₁ A₂₂ B₁
    have hrn : r ≤ n := (Submodule.finrank_le _).trans (by simp)
    obtain ⟨-, -, -, -, -, -, hctrl⟩ := ctrb_decomposition_of_le A B r rfl hrn P hP
    have hspec : ∀ Kh : Matrix (Fin m) (Fin n) ℝ,
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify A₂₂)
              :=
      spectrum_feedback_ctrbBasis A B P hP rfl
    refine ⟨fun Kh _ => hspec Kh, fun μ hμ => ?_, fun Kh _ h2 h1 =>
        (isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
    · obtain ⟨K₁, hK₁⟩ := ((eigenvalue_placement A₁₁ B₁).1.1 hctrl) μ hμ
      have her : ∀ a, (((idxSet (n := n) 0 r).orderEmbOfFin rfl a : Fin n) : ℕ) < r := fun a =>
        (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ a)).2
      set E : Matrix (Fin (idxSet (n := n) 0 r).card) (Fin n) ℝ :=
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix ((idxSet (n := n) 0 r).orderEmbOfFin rfl) id
      refine ⟨K₁ * E, fun i j hj => ?_, ?_⟩
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : (idxSet (n := n) 0 r).orderEmbOfFin rfl a ≠ j := fun h => by
          have := her a
          rw [h] at this
          omega
        simp [E, this]
      · have hE : colsOf (idxSet 0 r) (K₁ * E) = K₁ := by
          ext i b
          simp [colsOf, E, Matrix.mul_apply, Matrix.one_apply]
        rw [hE, hK₁]
    · rw [hspec Kh] at hμ
      rcases hμ with hμ | hμ
      · exact (isHurwitz_iff_forall_mem_spectrum _).1 h1 μ hμ
      · exact (isHurwitz_iff_forall_mem_spectrum _).1 h2 μ hμ
  refine ⟨⟨fun hst => ?_, fun ⟨K, hK⟩ => ?_⟩, hblock⟩
  · obtain ⟨P, hP⟩ := exists_isCtrbBasis A B
    obtain ⟨-, hplace, hhur⟩ := hblock P hP
    obtain ⟨Kh, hKh, hcp⟩ := hplace (fun _ => (-1 : ℂ)) (by simp [IsConjClosed])
    refine ⟨Kh * P⁻¹, hhur Kh hKh ((isHurwitz_iff_forall_mem_spectrum _).2 (hst P hP))
        ((isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_)⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Finset.prod_const, IsRoot,
      eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hμ
    rw [hμ.1]
    norm_num
  · rw [(pbh_stabilizable A B).2]
    rintro ⟨η, μ, hη, hηA, hre, hηB⟩
    have hsplit : complexify (A + B * K) = complexify A + complexify B * complexify K := by
      ext i j
      simp [complexify, Matrix.mul_apply]
    have hmem : μ ∈ spectrum ℂ (complexify (A + B * K)) := by
      refine mem_spectrum_of_left_eigvec hη ?_
      rw [hsplit, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηA, hηB, Matrix.zero_vecMul,
        add_zero]
    exact absurd ((isHurwitz_iff_forall_mem_spectrum _).1 hK μ hmem) (not_lt.2 hre)

/-- `l17:thm:dt` (part: general) `(A, B)` is reachable, `rank 𝒞(A, B) = n`, iff for every monic
real `χ_d` of degree `n` there is `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. If `(A, B)` is
not reachable, the eigenvalues of the unreachable block are eigenvalues of `A + BK` for every `K`,
and `A + BK` can be made Schur iff those eigenvalues lie in the open unit disk.
DECISION: "the unreachable block" is `A₂₂` of the controllability decomposition for any admissible
basis `P` (approved `IsCtrbBasis`, discrete-time decomposition l15:thm:dt). -/
private theorem dt_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((controllabilityMatrix A B).rank = n ↔ ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
      ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ((controllabilityMatrix A B).rank ≠ n → ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      (∀ K : Matrix (Fin m) (Fin n) ℝ, spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A + B
          * K))) ∧
      ((∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K)) ↔
        ∀ μ ∈ spectrum ℂ (complexify A₂₂), ‖μ‖ < 1)) := by
  refine ⟨(rank_ctrb_eq_iff_controllable A B).trans (eigenvalue_placement A B).2,
    fun _ P hP => ?_⟩
  intro r A₂₂
  have hPu := hP.1
  have hsub : ∀ K : Matrix (Fin m) (Fin n) ℝ,
      spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A + B * K)) := by
    intro K μ hμ
    have h := spectrum_feedback_ctrbBasis A B P hP rfl (K * P)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one] at h
    rw [h]
    exact Or.inr hμ
  refine ⟨hsub, ⟨fun ⟨K, hK⟩ μ hμ => (isSchur_iff_forall_mem_spectrum _).1 hK μ (hsub K hμ), fun h
      => ?_⟩⟩
  obtain ⟨-, hplace, -⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).2 P hP
  obtain ⟨Kh, -, hcp⟩ := hplace (fun _ => 0) (by simp [IsConjClosed])
  refine ⟨Kh * P⁻¹, (isSchur_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
  rw [spectrum_feedback_ctrbBasis A B P hP rfl Kh] at hμ
  rcases hμ with hμ | hμ
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hμ
    simp only [map_zero, sub_zero, Finset.prod_const, IsRoot, eval_pow, eval_X,
      pow_eq_zero_iff'] at hμ
    rw [hμ.1, norm_zero]
    exact one_pos
  · exact h μ hμ

/-- `l17:pro:deadbeat` If `u = Kx` is deadbeat then `(A + BK)ⁿ = 0`, so the closed-loop state
satisfies `x(k) = 0` for every `k ≥ n` and every `x(0)`. If `(A, B)` is reachable, a deadbeat gain
exists.
DECISION: the closed-loop state is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`; reachable is
`rank 𝒞(A, B) = n` (l17:thm:dt). -/
private theorem deadbeat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) →
      (A + B * K) ^ n = 0 ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) →
        ∀ k, n ≤ k → x k = 0) ∧
    ((controllabilityMatrix A B).rank = n → ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B *
        K)) := by
  refine ⟨fun K hK => ?_, fun hr => ?_⟩
  · have hn : (A + B * K) ^ n = 0 := by
      have := Matrix.aeval_self_charpoly (A + B * K)
      rwa [(isNilpotent_iff_charpoly_eq_X_pow _).1 hK, map_pow, aeval_X] at this
    refine ⟨hn, fun x hx k hk => ?_⟩
    have hpow : ∀ j, x j = (A + B * K) ^ j *ᵥ x 0 := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mulVec]
      | succ j ih =>
        rw [hx, ih, pow_succ', ← mulVec_mulVec, Matrix.add_mulVec, ← mulVec_mulVec]
    rw [hpow, ← Nat.add_sub_cancel' hk, pow_add, hn, Matrix.zero_mul, zero_mulVec]
  · obtain ⟨K, hK⟩ := (dt_placement A B).1.1 hr (X ^ n) (monic_X_pow n) (natDegree_X_pow n)
    exact ⟨K, (isNilpotent_iff_charpoly_eq_X_pow _).2 hK⟩

end S29

/-! ## From `OptimalControl/ScalarMatrix.lean` -/

section S35

open Matrix

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): the inverse of a `1 × 1` matrix. -/
lemma inv_one_one (s : ℝ) : (!![s] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![s⁻¹] := by
  by_cases hs : s = 0
  · subst hs
    rw [show (!![0] : Matrix (Fin 1) (Fin 1) ℝ) = 0 by ext i j; fin_cases i; fin_cases j; rfl,
      Matrix.inv_zero, _root_.inv_zero]
    ext i j; fin_cases i; fin_cases j; rfl
  · exact Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [hs])

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): equal entries give equal `1 × 1`
matrices. -/
lemma one_one_congr {x y : ℝ} (h : x = y) : (!![x] : Matrix (Fin 1) (Fin 1) ℝ) = !![y] := by
  rw [h]

/-- Helper (no book label, Ch. 23, Ch. 25): the `1 × 1` identity. -/
lemma one_eq_one_one : (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![1] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (no book label, l21:ex:scalar, Ch. 23): `R + BᵀPB` for scalar data. -/
lemma gain_S_one_one (b r p : ℝ) :
    (!![r] : Matrix (Fin 1) (Fin 1) ℝ) + !![b]ᵀ * !![p] * !![b] = !![r + b * p * b] := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper (no book label, l21:ex:scalar, Ch. 23): the scalar Riccati step. -/
lemma riccatiStep_one_one (a b q r p : ℝ) :
    riccatiStep !![a] !![b] !![q] !![r] !![p] =
      !![q + a * p * a - a * p * b * (r + b * p * b)⁻¹ * b * p * a] := by
  have hS : (!![r] : Matrix (Fin 1) (Fin 1) ℝ) + !![b]ᵀ * !![p] * !![b] = !![r + b * p * b] :=
    gain_S_one_one b r p
  rw [riccatiStep, hS, inv_one_one]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

end S35

/-! ## From `OptimalControl/LQRInfinite.lean` -/

section S37

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l21:thm:dare` Let `(A, B)` be stabilizable, `P^{(0)} = 0`, `P^{(N+1)}` the Riccati step of
`P^{(N)}`, so that `zᵀP^{(N)}z` is the minimum `N`-step cost from `z` with no terminal cost.
(i) `0 = P^{(0)} ≤ P^{(1)} ≤ ⋯ ≤ P_K̃` for every `K̃` with `A + BK̃` Schur, and `P^{(N)}` converges
to `P = Pᵀ ≥ 0`; (ii) `P` solves the DARE; (iii) `V(z) = zᵀPz` for every `z`; `u(t) = Kx(t)`,
`K = -(R + BᵀPB)⁻¹BᵀPA`, is an optimal input from every initial state, and the unique one.
DECISION: `P^{(N)} = (riccatiStep A B Q R)^[N] 0`; "the minimum `N`-step cost with no terminal
cost" is the approved `lqrValue` with `Q_f = 0` (a stated conjunct); `P_K̃` is any solution of the
Stein equation of l21:pro:feedbackcost; the limit is in the matrix topology; "unique optimal
input" is the standing reading. -/
private theorem riccatiSeq_tendsto_dare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z)) ∧
    Pit 0 = 0 ∧ (∀ N, (Pit (N + 1) - Pit N).PosSemidef) ∧
    (∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ), IsSchur (A + B * Kt) →
      PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N, (PKt - Pit N).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto Pit atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P ∧
      (∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℕ → Fin n → ℝ, x 0 = z → (∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) →
          ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z) ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
          (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
          ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = lqrGain A B R P *ᵥ x t := by
  intro Pit
  have hPit_psd : ∀ N, (Pit N).PosSemidef := fun N =>
    iterate_riccatiStep_posSemidef _hQ _hR PosSemidef.zero N
  have hPit_symm : ∀ N, (Pit N)ᵀ = Pit N := fun N => lqr_transpose_of_psd (hPit_psd N)
  have hval : ∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z) := by
    intro N z
    rw [lqrValue_eq_riccati (fun _ => _hQ) (fun _ => _hR) PosSemidef.zero (Nat.zero_le N),
      riccatiSeq_const_eq_iterate A B Q 0 R N N 0 (by omega)]
  have hle : ∀ N (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      x 0 ⬝ᵥ (Pit N *ᵥ x 0) ≤ ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
    intro N x u hx
    simpa using iterate_quad_le _hQ _hR PosSemidef.zero N x u hx
  have hmono : ∀ z N, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (Pit (N + 1) *ᵥ z) := by
    intro z N
    obtain ⟨x, u, hx0, hx, he⟩ :=
      iterate_quad_attained (A := A) (B := B) _hQ _hR PosSemidef.zero (N + 1) z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at he
    have h1 := hle N x u hx
    rw [hx0] at h1
    change z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ ((riccatiStep A B Q R)^[N + 1] 0 *ᵥ z)
    rw [← he, Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg _hQ _hR (x N) (u N)]
  have hdiff_psd : ∀ N, (Pit (N + 1) - Pit N).PosSemidef := fun N =>
    psd_of_quad (by rw [transpose_sub, hPit_symm, hPit_symm]) fun z => by
      rw [sub_mulVec, dotProduct_sub]; linarith [hmono z N]
  have hub : ∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ),
      IsSchur (A + B * Kt) → PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N z, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (PKt *ᵥ z) := by
    intro Kt PKt hKt hPKt N z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * Kt) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (Kt *ᵥ x t) := fun t => by
      rw [hx', add_mulVec, mulVec_mulVec]
    have h1 := hle N x _ hdyn
    have h2 := (ihlqr_partial_mono _hQ _hR x (fun t => Kt *ᵥ x t)).ge_of_tendsto
      (feedback_partial_tendsto hKt hPKt x hx') N
    rw [hx0] at h1 h2
    exact h1.trans h2
  obtain ⟨K0, hK0⟩ := exists_isSchur_of_isStabilizableDT _hAB
  obtain ⟨P0, -, hP0⟩ := exists_stein_solution hK0 (_hQ.add (lqr_psd_conj _hR.posSemidef K0))
  rw [← add_assoc] at hP0
  have hconv : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (Pit N *ᵥ z)) atTop (𝓝 c) := fun z =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (hmono z))
      ⟨z ⬝ᵥ (P0 *ᵥ z), by rintro _ ⟨N, rfl⟩; exact hub K0 P0 hK0 hP0 N z⟩⟩
  obtain ⟨P, hP⟩ := exists_tendsto_of_quad hPit_symm hconv
  have hPs : Pᵀ = P := by
    have h1 : Tendsto (fun N => (Pit N)ᵀ) atTop (𝓝 Pᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P).comp hP
    simp only [hPit_symm] at h1
    exact tendsto_nhds_unique h1 hP
  have hPpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    ge_of_tendsto' (tendsto_quad hP z) fun N => quad_nonneg (hPit_psd N) z
  have hS : (R + Bᵀ * P * B).PosDef := _hR.add_posSemidef (lqr_psd_conj hPpsd B)
  have hdare : IsDARESolution A B Q R P := by
    refine ⟨hPs, hS, ?_⟩
    have h1 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 (riccatiStep A B Q R P)) :=
      (riccatiStep_continuousAt A B Q R P hS.det_pos.ne').tendsto.comp hP
    have h2 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 P) := by
      refine (hP.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      simp only [Function.comp_apply, Pit, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h1
  set K := lqrGain A B R P with hK
  have hlow : ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) ≤ ihlqrCost Q R x u := by
    intro x u hx
    have hlim : Tendsto (fun N => ((x 0 ⬝ᵥ (Pit N *ᵥ x 0) : ℝ) : EReal)) atTop
        (𝓝 ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (tendsto_quad hP (x 0))
    exact le_of_tendsto' hlim fun N =>
      (EReal.coe_le_coe_iff.2 (hle N x u hx)).trans (partial_le_ihlqrCost Q R x u N)
  have hopt : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) ≤ ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) := by
    intro x hx
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
      rw [hx, add_mulVec, mulVec_mulVec]
    rw [ihlqrCost_eq_iSup]
    refine iSup_le fun N => EReal.coe_le_coe_iff.2 ?_
    rw [dare_telescope _hR hdare x _ hdyn N]
    simp only [← hK, sub_self, zero_dotProduct, Finset.sum_const_zero, add_zero]
    linarith [quad_nonneg hPpsd (x N)]
  have hdyn_of : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun x hx t => by
    rw [hx, add_mulVec, mulVec_mulVec]
  have hV : ∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
    intro z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    refine le_antisymm ?_ ?_
    · calc ihlqrValue A B Q R z ≤ ihlqrCost Q R x (fun t => K *ᵥ x t) := by
            rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx')
        _ ≤ _ := by rw [← hx0]; exact hopt x hx'
    · exact le_ihlqrValue A B Q R z _ fun x u hx0 hx => by rw [← hx0]; exact hlow x u hx
  have huniq : ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = K *ᵥ x t := by
    intro z x u hx0 hx hc t
    rw [hV, ← hx0] at hc
    have hb : ∀ M, (∑ s ∈ Finset.range (t + 1), (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) +
        x (t + 1) ⬝ᵥ (Pit M *ᵥ x (t + 1)) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
      intro M
      have h1 := hle M (fun k => x (t + 1 + k)) (fun k => u (t + 1 + k)) (fun k => by
        show x (t + 1 + (k + 1)) = _
        rw [← add_assoc]; exact hx _)
      have h2 := partial_le_ihlqrCost Q R x u (t + 1 + M)
      rw [hc, Finset.sum_range_add] at h2
      simp only [add_zero] at h1
      have h2' := EReal.coe_le_coe_iff.1 h2
      linarith
    have hb' := le_of_tendsto' ((tendsto_quad hP (x (t + 1))).const_add _) hb
    have htel := dare_telescope _hR hdare x u hx (t + 1)
    have hnn : ∀ s ∈ Finset.range (t + 1), 0 ≤ (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) := fun s _ => lqr_res_nonneg hS _
    have hres : ∑ s ∈ Finset.range (t + 1), (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) ≤ 0 := by linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hres (Finset.sum_nonneg hnn)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
    exact sub_eq_zero.1 ((lqr_res_eq_zero hS _).1 h0)
  refine ⟨hval, rfl, hdiff_psd, fun Kt PKt hKt hPKt N => ?_, P, hP, hPpsd, hdare, hV, rfl,
    fun z => ⟨fun x hx0 hx => ?_, fun x u hx0 hx hc => huniq z x u hx0 hx hc⟩⟩
  · have hPKt := (feedbackcost_aux A B Q R _hQ _hR Kt hKt PKt hPKt).2.1
    refine psd_of_quad (by rw [transpose_sub, lqr_transpose_of_psd hPKt, hPit_symm]) fun z => ?_
    rw [sub_mulVec, dotProduct_sub]
    linarith [hub Kt PKt hKt (by assumption) N z]
  · refine le_antisymm ?_ ?_
    · rw [hV, ← hx0]; exact hopt x hx
    · rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx)

/-- `l21:thm:stability` Let `(A, B)` be stabilizable and `(A, C)` detectable, `Q = CᵀC`, and `P`
the limit of l21:thm:dare. (i) `P` is stabilizing: the closed loop `x(t + 1) = (A + BK)x(t)` is
exponentially stable; (ii) `P` is the only positive semidefinite solution of the DARE, and the only
stabilizing solution; (iii) `P > 0` iff `(A, C)` is observable.
DECISION: "the limit of l21:thm:dare" is the hypothesis `P^{(N)} → P`; "exponentially stable" is
the approved `IsExponentiallyStableDT` of `y ↦ (A + BK)y` on `ℝⁿ`; "observable" is
`rank 𝒪(A, C) = n`. -/
private theorem ihlqr_stabilizing_solution {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    (IsStabilizingDARESolution A B Q R P ∧
      IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsStabilizingDARESolution A B Q R P' → P' = P) ∧
    (P.PosDef ↔ (observabilityMatrix A C).rank = n) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, hV, -,
      hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  set K := lqrGain A B R P with hK
  have hS : IsSchur (A + B * K) :=
    isSchur_of_dare_detectable _hR _hQC _hAC hdare (quad_nonneg hP0psd)
  have hloop : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ), ∃ x : ℕ → Fin n → ℝ,
      x 0 = z ∧ ∀ t, x (t + 1) = (A + B * G) *ᵥ x t := fun G z => by
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * G) *ᵥ v) 0 z
    exact ⟨x, hx0, fun t => hx t (Nat.zero_le t)⟩
  have hdyn : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ t, x (t + 1) = (A + B * G) *ᵥ x t) → ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (G *ᵥ x t) :=
    fun G x hx t => by rw [hx, add_mulVec, mulVec_mulVec]
  -- every DARE solution is below `P`
  have hle_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      ∀ z, z ⬝ᵥ (P' *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro P' hP' z
    obtain ⟨x, hx0, hx⟩ := hloop K z
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hS x hx
    have hlim1 := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim1
    have hlim2 := feedback_partial_tendsto hS (dare_joseph hdare) x hx
    rw [← hx0]
    exact le_of_tendsto_of_tendsto' hlim1 hlim2
      (dare_quad_sub_le _hR hP' x _ (hdyn K x hx))
  -- `P` is below every DARE solution with bounded closed-loop partial costs
  have hge_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * lqrGain A B R P') *ᵥ x t) →
        ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (lqrGain A B R P' *ᵥ x t) ⬝ᵥ (R *ᵥ (lqrGain A B R P' *ᵥ x t))) ≤
            x 0 ⬝ᵥ (P' *ᵥ x 0)) →
      ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (P' *ᵥ z) := by
    intro P' hP' hb z
    obtain ⟨x, hx0, hx⟩ := hloop (lqrGain A B R P') z
    refine le_of_tendsto' (tendsto_quad _hP z) fun N => ?_
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N x _
      (hdyn (lqrGain A B R P') x hx)
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h1
    rw [← hx0]
    exact h1.trans (hb x hx N)
  have hPs : Pᵀ = P := hdare.1
  refine ⟨⟨⟨hdare, hS⟩, isExponentiallyStableDT_of_isSchur hS⟩, fun P' hP' hP'psd => ?_,
    fun P' hP' => ?_, ?_⟩
  · refine eq_of_quad_eq hP'.1 hPs fun z => le_antisymm (hle_P P' hP' z) (hge_P P' hP' ?_ z)
    intro x hx N
    rw [dare_loop_partial _hR hP' x hx N]
    linarith [quad_nonneg hP'psd (x N)]
  · refine eq_of_quad_eq hP'.1.1 hPs fun z => le_antisymm (hle_P P' hP'.1 z)
      (hge_P P' hP'.1 ?_ z)
    intro x hx N
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hP'.2 x hx
    have hlim := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim
    refine (ihlqr_partial_mono hQ _hR x (fun t => lqrGain A B R P' *ᵥ x t)).ge_of_tendsto
      (hlim.congr fun M => (dare_loop_partial _hR hP'.1 x hx M).symm) N
  · constructor
    · intro hPd
      rw [rank_eq_iff_mulVec]
      intro z hz
      by_contra hz0
      have hCz : ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ z) = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).1 hz
      set x : ℕ → Fin n → ℝ := fun t => A ^ t *ᵥ z with hxdef
      have hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (0 : ℕ → Fin m → ℝ) t := fun t => by
        simp only [hxdef, Pi.zero_apply, mulVec_zero, add_zero, mulVec_mulVec, pow_succ']
      have hc : ihlqrCost Q R x 0 = ((0 : ℝ) : EReal) := by
        refine ihlqrCost_eq_of_tendsto hQ _hR x 0 (tendsto_const_nhds.congr fun N => ?_)
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        simp only [Pi.zero_apply, mulVec_zero, dotProduct_zero, add_zero, _hQC]
        rw [obsg_quad_gram, hxdef]
        simp only [hCz t, dotProduct_zero]
      have h1 := ihlqrValue_le_cost A B Q R x 0 hx
      rw [hc, show x 0 = z by simp [hxdef], hV] at h1
      have h2 := hPd.dotProduct_mulVec_pos hz0
      simp only [star_trivial] at h2
      have := EReal.coe_le_coe_iff.1 h1
      linarith
    · intro hobs
      refine PosDef.of_dotProduct_mulVec_pos
        (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPs]) fun z hz0 => ?_
      simp only [star_trivial]
      by_contra hle
      have hz : z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (not_lt.1 hle) (quad_nonneg hP0psd z)
      obtain ⟨x, hx0, hx⟩ := hloop K z
      have hpart : ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) = 0 := fun N => by
        have h1 := dare_loop_partial _hR hdare x hx N
        rw [← hK, hx0, hz] at h1
        have h2 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range N) =>
          ihlqr_stage_nonneg hQ _hR (x t) (K *ᵥ x t)
        linarith [quad_nonneg hP0psd (x N)]
      have hstage : ∀ t, x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)) = 0 := fun t =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => ihlqr_stage_nonneg hQ _hR (x s) _)).1
          (hpart (t + 1)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
      have hCx : ∀ t, C *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact dotProduct_self_eq_zero.1 (by linarith)
      have hKx : ∀ t, K *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact (lqr_res_eq_zero _hR _).1 (by linarith)
      have hxA : ∀ t, x (t + 1) = A *ᵥ x t := fun t => by
        rw [hdyn K x hx t, hKx, mulVec_zero, add_zero]
      have hpow := eq_pow_mulVec_of_rec hxA
      have hz0' : observabilityMatrix A C *ᵥ z = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).2 fun k
          => by
        rw [← hx0, ← hpow k]; exact hCx k
      exact hz0 ((rank_eq_iff_mulVec _).1 hobs z hz0')

end S37

/-! ## From `OptimalControl/LQStochastic.lean` -/

section S39

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsLinStochSystem N W μ₀ S₀ x₀ w`: the initial state `x(0) = x₀` and the noise `w` form a
linear stochastic system on the horizon `{0, …, N}`, with noise covariance `W`, initial mean `μ₀`
and initial covariance `S₀ = Σ₀`: `W ≥ 0`; each `w(t)`, `t < N`, has finite second moments, mean
`0` and covariance `W`; `x(0)` has finite second moments, mean `μ₀` and covariance `Σ₀`; and the
family `x(0), w(0), …, w(N-1)` is independent. The noise is a sequence `w : ℕ → Ω → ℝⁿ` of which
only `w(0), …, w(N-1)` are constrained. The dynamics `x(t+1) = Ax(t) + Bu(t) + w(t)` are
`stochTraj`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.3. -/
@[blueprint "def:isLinStochSystem"
  (title := "Linear stochastic system")
  (statement := /-- Let $\Omega$ be a probability space, $N \in \mathbb{N}$,
    $W \in \mathbb{R}^{n\times n}$, $\mu_0 \in \mathbb{R}^n$ and
    $\Sigma_0 \in \mathbb{R}^{n\times n}$. Random vectors $x(0) : \Omega \to \mathbb{R}^n$ and
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ form a \emph{linear stochastic system on
    $\{0, \dots, N\}$} with noise covariance $W$, initial mean $\mu_0$ and initial covariance
    $\Sigma_0$ when:
    \begin{enumerate}[label=(\roman*)]
    \item $W = W^{\mathsf{T}} \ge 0$, and the \emph{process noise} $w(0), \dots, w(N-1)$
    consists of random vectors with finite second moments
    (\cref{def:hasFiniteSecondMoments}), each with mean zero (\cref{def:meanVec}) and
    covariance $W$ (\cref{def:covMat});
    \item the \emph{initial state} $x(0)$ has finite second moments, mean $\mu_0$ and
    covariance $\Sigma_0$;
    \item the family $x(0), w(0), w(1), \dots, w(N-1)$ is independent.
    \end{enumerate}
    For matrices $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and an input
    $u(0), u(1), \ldots$, the states are
    \[
    x(t+1) = Ax(t) + Bu(t) + w(t), \qquad t = 0, \dots, N-1
    \]
    (\cref{def:stochTraj}). The second-moment matrix of $x(0)$ is
    $X = \Sigma_0 + \mu_0\mu_0^{\mathsf{T}}$ (\cref{def:secondMomentMat}), and for inputs with
    finite second moments the states $x(1), \dots, x(N)$ have finite second moments
    (\cref{thm:stochTraj-hasFiniteSecondMoments}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.3.
  -/)]
def IsLinStochSystem (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) : Prop :=
  W.PosSemidef ∧
  (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
  HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
  iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)

/-- `stochTraj A B t ξ w u`: the states of `x(j+1) = Ax(j) + Bu(j) + w(j)` started at time `t`
from the random vector `ξ`, path by path: `x(j) = ξ` for `j ≤ t`, and the recursion for `j ≥ t`
(`stochTraj_succ`). The input `u` and the noise `w` are sequences of random vectors. The system
of Definition 23.3 is `t = 0`, `ξ = x(0)`; a deterministic start `z` at time `t` (the
cost-to-go of Definition 23.6) is `ξ = fun _ => z`; a deterministic input `u` enters as
`fun t _ => u t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.3. -/
@[blueprint "def:stochTraj"
  (title := "States of a linear stochastic system")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $t \in \mathbb{N}$, $\xi : \Omega \to \mathbb{R}^n$, and let
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The \emph{states started at time $t$ from
    $\xi$} are the maps $x(j) : \Omega \to \mathbb{R}^n$, $j \in \mathbb{N}$, given pointwise
    in $\omega \in \Omega$ by
    \[
    x(0) = \xi, \qquad
    x(j+1) = \begin{cases} \xi & j < t, \\ Ax(j) + Bu(j) + w(j) & j \ge t . \end{cases}
    \]
    So $x(j) = \xi$ for $j \le t$, and $x(j+1) = Ax(j) + Bu(j) + w(j)$ for $j \ge t$
    (\cref{thm:stochTraj-succ}). For $t = 0$ and $\xi = x(0)$ these are the states of the
    linear stochastic system $x(t+1) = Ax(t) + Bu(t) + w(t)$ (\cref{def:isLinStochSystem}); a
    deterministic start $z$ at time $t$ is the constant $\xi = z$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.3.
  -/)]
noncomputable def stochTraj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    ℕ → Ω → Fin n → ℝ
  | 0 => ξ
  | j + 1 => fun ω => if j < t then ξ ω else
      A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω

/-- `IsNonanticipativeInput t N ξ w u`: the input `u` is nonanticipative from `(t, ξ)` on
`{t, …, N - 1}`: for `t ≤ j < N`, `u(j)` has finite second moments and
`u(j) = ψ_j(ξ, w(t), …, w(j-1))` on all of `Ω` for a measurable `ψ_j`. From time `0` with
`ξ = x(0)` this is the book's nonanticipative (causal) input, equivalently a measurable function
of the states `x(0), …, x(t)` (`isNonanticipativeInput_zero_iff_stateHistory`); from `(t, z)`
with `ξ = fun _ => z` it is the class of inputs of the value function (`lqsValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.4. -/
@[blueprint "def:isNonanticipativeInput"
  (title := "Nonanticipative input")
  (statement := /-- Let $\Omega$ be a measure space, $t, N \in \mathbb{N}$,
    $\xi : \Omega \to \mathbb{R}^n$, and let $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The input $u$ is \emph{nonanticipative}
    (or \emph{causal}) from $(t, \xi)$ if for every $j$ with $t \le j < N$ the input $u(j)$ has
    finite second moments (\cref{def:hasFiniteSecondMoments}) and there is a measurable
    $\psi_j : \mathbb{R}^n \times (\mathbb{R}^n)^{j-t} \to \mathbb{R}^m$ with
    \[
    u(j) = \psi_j\bigl(\xi, w(t), \dots, w(j-1)\bigr) \quad \text{on } \Omega :
    \]
    $u(j)$ depends on the starting state and on the disturbances that have already struck. For
    the system of \cref{def:isLinStochSystem}, $t = 0$ and $\xi = x(0)$, and this is
    equivalently $u(j) = \psi_j(x(0), \dots, x(j))$
    (\cref{thm:isNonanticipativeInput-zero-iff-stateHistory}); from a deterministic state
    $x(t) = z$ ($\xi = z$) it is $u(j) = \psi_j(w(t), \dots, w(j-1))$, the class of inputs of
    the value function (\cref{def:lqsValue}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.4 and Definition~23.6.
  -/)]
def IsNonanticipativeInput (t N : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j) ∧
    ∃ ψ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u j ω = ψ (ξ ω, fun i => w (t + i) ω)

/-- `IsOpenLoopInput N x₀ u`: the input `u` is open-loop on `{0, …, N - 1}`: for `t < N`,
`u(t)` has finite second moments and `u(t) = ψ_t(x(0))` on all of `Ω` for a measurable `ψ_t`;
it depends on the initial state only.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.4. -/
@[blueprint "def:isOpenLoopInput"
  (title := "Open-loop input")
  (statement := /-- Let $\Omega$ be a measure space, $N \in \mathbb{N}$,
    $x(0) : \Omega \to \mathbb{R}^n$ and $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The
    input $u$ is \emph{open-loop} if for every $t < N$ the input $u(t)$ has finite second
    moments (\cref{def:hasFiniteSecondMoments}) and there is a measurable
    $\psi_t : \mathbb{R}^n \to \mathbb{R}^m$ with
    \[
    u(t) = \psi_t\bigl(x(0)\bigr) \quad \text{on } \Omega ,
    \]
    so that $u(t)$ depends on the initial state only.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.4.
  -/)]
def IsOpenLoopInput (N : ℕ) (x₀ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t < N, HasFiniteSecondMoments (u t) ∧
    ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)

/-- `IsPrescientInput N x₀ w u`: the input `u` is prescient on `{0, …, N - 1}`: for `t < N`,
`u(t)` has finite second moments and `u(t) = ψ_t(x(0), w(0), …, w(N-1))` on all of `Ω` for a
measurable `ψ_t`; it may depend on the disturbances still to come.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.4. -/
@[blueprint "def:isPrescientInput"
  (title := "Prescient input")
  (statement := /-- Let $\Omega$ be a measure space, $N \in \mathbb{N}$,
    $x(0) : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The input $u$ is \emph{prescient} if for
    every $t < N$ the input $u(t)$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}) and there is a measurable
    $\psi_t : \mathbb{R}^n \times (\mathbb{R}^n)^N \to \mathbb{R}^m$ with
    \[
    u(t) = \psi_t\bigl(x(0), w(0), \dots, w(N-1)\bigr) \quad \text{on } \Omega ,
    \]
    so that $u(t)$ may depend on all the disturbances, including those still to come.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.4.
  -/)]
def IsPrescientInput (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t < N, HasFiniteSecondMoments (u t) ∧
    ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)

/-- `IsStateFeedbackInput A B t₀ N ξ w u`: the input `u` is a state-feedback policy from
`(t₀, ξ)` on `{t₀, …, N - 1}`: there are measurable control laws `π_t : ℝⁿ → ℝᵐ` such that for
`t₀ ≤ t < N`, `u(t)` has finite second moments and `u(t) = π_t(x(t))` on all of `Ω`, where `x(t)`
are the states of `x(t+1) = Ax(t) + Bu(t) + w(t)` from `x(t₀) = ξ` (`stochTraj`). The state
`x(t)` depends on `u` only before `t`, so the condition is not circular. The book's policy is
`t₀ = 0`, `ξ = x(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.4. -/
@[blueprint "def:isStateFeedbackInput"
  (title := "State-feedback policy")
  (statement := /-- Let $\Omega$ be a measure space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $t_0, N \in \mathbb{N}$, $\xi : \Omega \to \mathbb{R}^n$,
    and let $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. Let $x(t)$ be the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(t_0) = \xi$ (\cref{def:stochTraj}). The input $u$ is
    a \emph{state-feedback policy} from $(t_0, \xi)$ if there are measurable functions
    $\pi_t : \mathbb{R}^n \to \mathbb{R}^m$, $t \in \mathbb{N}$, such that for
    $t_0 \le t < N$ the input $u(t)$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}) and
    \[
    u(t) = \pi_t\bigl(x(t)\bigr) \quad \text{on } \Omega .
    \]
    The sequence $\pi = (\pi_{t_0}, \dots, \pi_{N-1})$ is the \emph{policy} and $\pi_t$ its
    \emph{control law} at time $t$. Since $x(t)$ depends on $u$ only through
    $u(t_0), \dots, u(t-1)$, the condition is not circular. For the system of
    \cref{def:isLinStochSystem}, $t_0 = 0$ and $\xi = x(0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.4.
  -/)]
def IsStateFeedbackInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t₀ N : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
    ∀ t, t₀ ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∀ ω, u t ω = π t (stochTraj A B t₀ ξ w u t ω)

/-- `stochCost Q R Qf t N x u`: the expected cost-to-go from time `t` of the states `x` and
inputs `u` (sequences of random vectors),
`E[∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)]`, the expectation of chapter 20's
path cost `lqrCost` with constant weights. The integral is Mathlib's Bochner integral (`0` for a
non-integrable cost). With `t = 0` and the states of the system this is the expected cost `J`
of an input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.5. -/
@[blueprint "def:stochCost"
  (title := "Expected LQ cost")
  (statement := /-- Let $\Omega$ be a probability space, $Q, Q_f \in \mathbb{R}^{n\times n}$,
    $R \in \mathbb{R}^{m\times m}$, $t, N \in \mathbb{N}$, and let
    $x(0), x(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The \emph{expected cost-to-go} from time $t$
    is the expectation of the LQR cost-to-go (\cref{def:lqrCost}) with constant weights,
    \[
    J_t(x, u) = \mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) +
    u(j)^{\mathsf{T}} Ru(j)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] ,
    \]
    the Bochner integral, taken to be $0$ when the cost is not integrable. For the system of
    \cref{def:isLinStochSystem}, weights $Q, Q_f \ge 0$, $R > 0$, $t = 0$ and $x$ the states of
    an input $u$ (\cref{def:stochTraj}), this is the \emph{expected cost}
    \[
    J = \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}}
    Ru(t)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.5 and Definition~23.6.
  -/)]
noncomputable def stochCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (t N : ℕ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : ℝ :=
  ∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω) (fun j => u j ω)

/-- `lqsMinCost A B Q R Qf N x₀ w C`: the least expected cost (`stochCost` from time `0` of the
states `stochTraj A B 0 x₀ w u`) over the inputs `u` of a class `C`, as a real `sInf` (like
chapter 20's `lqrValue`; `0` for an empty or unbounded-below set). The book's optimal cost `J⋆`
of the LQ stochastic control problem is the class `IsNonanticipativeInput 0 N x₀ w`, equivalently
`IsStateFeedbackInput A B 0 N x₀ w` (`lqsMinCost_nonanticipative_eq_stateFeedback`); `J_ol` is
`IsOpenLoopInput N x₀` and `J_pre` is `IsPrescientInput N x₀ w`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.5. -/
@[blueprint "def:lqsMinCost"
  (title := "LQ stochastic control problem")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q, Q_f \in \mathbb{R}^{n\times n}$,
    $R \in \mathbb{R}^{m\times m}$, $N \in \mathbb{N}$, $x(0) : \Omega \to \mathbb{R}^n$ and
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$, and let $\mathcal{C}$ be a class of input
    sequences $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. The \emph{least expected cost}
    over $\mathcal{C}$ is
    \[
    \inf_{u \in \mathcal{C}} J(u) ,
    \]
    where $J(u)$ is the expected cost (\cref{def:stochCost}) from time $0$ of $u$ and its states
    from $x(0)$ (\cref{def:stochTraj}); the infimum of a set of reals is taken to be $0$ when the
    set is empty or unbounded below. For the system of \cref{def:isLinStochSystem} and weights
    $Q, Q_f \ge 0$, $R > 0$, the \emph{linear quadratic stochastic control problem} is to
    minimize $J$ over the nonanticipative inputs (\cref{def:isNonanticipativeInput}),
    equivalently over the state-feedback policies (\cref{def:isStateFeedbackInput},
    \cref{thm:lqsMinCost-nonanticipative-eq-stateFeedback}); its minimum value is
    $J^\star$. Over the open-loop inputs (\cref{def:isOpenLoopInput}) and the prescient inputs
    (\cref{def:isPrescientInput}) it is $J_{\mathrm{ol}}$ and $J_{\mathrm{pre}}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.5.
  -/)]
noncomputable def lqsMinCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (C : (ℕ → Ω → Fin m → ℝ) → Prop) : ℝ :=
  sInf {J | ∃ u, C u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u}

/-- `lqsValue A B Q R Qf N w t z`: the value function `V_t(z)`, the least expected cost-to-go
(`stochCost` from time `t`) from the deterministic state `x(t) = z` over the inputs
nonanticipative from `(t, z)` (`IsNonanticipativeInput t N (fun _ => z) w`), the states being
`stochTraj A B t (fun _ => z) w u`; a real `sInf`. In particular `V_N(z) = zᵀQ_f z`
(`lqsValue_self`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.6. -/
@[blueprint "def:lqsValue"
  (title := "Value function")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q, Q_f \in \mathbb{R}^{n\times n}$,
    $R \in \mathbb{R}^{m\times m}$, $N \in \mathbb{N}$ and
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$. For $t \in \mathbb{N}$ and
    $z \in \mathbb{R}^n$ the \emph{value function} is the least expected cost-to-go from the
    deterministic state $z$ at time $t$,
    \[
    V_t(z) = \inf_u\ \mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) +
    u(j)^{\mathsf{T}} Ru(j)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)\Bigr]
    \]
    (\cref{def:stochCost}), where $x(t) = z$, $x(j+1) = Ax(j) + Bu(j) + w(j)$ for $j \ge t$
    (\cref{def:stochTraj}), and the infimum (of a set of reals, $0$ when empty or unbounded
    below) is over the inputs nonanticipative from $(t, z)$,
    $u(j) = \psi_j(w(t), \dots, w(j-1))$ (\cref{def:isNonanticipativeInput}). In particular
    $V_N(z) = z^{\mathsf{T}} Q_fz$ (\cref{thm:lqsValue-self}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.6.
  -/)]
noncomputable def lqsValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (w : ℕ → Ω → Fin n → ℝ) (t : ℕ) (z : Fin n → ℝ) : ℝ :=
  sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
    J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}

/-- `avgCost Q R x u`: the average cost
`J_av = limsup_N (1/N) E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]` of the states `x` and inputs `u`
(on the infinite horizon), a `limsup` in the extended reals `EReal` (`⊤` when the running
averages are unbounded). The expectation is Mathlib's Bochner integral (`0` for a non-integrable
integrand). The average-cost LQ stochastic control problem minimizes it over the inputs that are
nonanticipative on every horizon, with `x` the states of the system driven by `u` (`stochTraj`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.7. -/
@[blueprint "def:avgCost"
  (title := "Average cost")
  (statement := /-- Let $\Omega$ be a probability space, $Q \in \mathbb{R}^{n\times n}$ and
    $R \in \mathbb{R}^{m\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$, $t \in \mathbb{N}$, be states and inputs. Their
    \emph{average cost} is
    \[
    J_{\rm av} = \limsup_{N\to\infty}\,\frac1N\,\mathbb{E}\Bigl[\sum_{t=0}^{N-1}
    \bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)\Bigr]
    \in [-\infty, \infty] ,
    \]
    the expectation being the Bochner integral ($0$ for a non-integrable integrand). For the
    linear stochastic system on the infinite horizon (\cref{def:isLinStochSystem} for every
    $N$), with $Q = Q^{\mathsf{T}} \ge 0$ and $R = R^{\mathsf{T}} > 0$, the
    \emph{average-cost LQ stochastic control problem} is to minimize $J_{\rm av}$ over the
    inputs $u$ that are nonanticipative on every horizon (\cref{def:isNonanticipativeInput}),
    with $x$ the state of the system driven by $u$ (\cref{def:stochTraj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.7.
  -/)]
noncomputable def avgCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : EReal :=
  limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
    (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop

/-- Helper (no book label, l23:lem:noisysquare): if `ξ` is independent of the vector
`(W 0, …, W (K-1))` and the `W k` are independent, then `ξ, W 0, …, W (K-1)` are independent. -/
theorem iIndepFun_cons [IsProbabilityMeasure (volume : Measure Ω)] {E : Type*}
    [MeasurableSpace E] {K : ℕ} (ξ : Ω → E) (W : Fin K → Ω → E) (hξ : AEMeasurable ξ)
    (hW : ∀ k, AEMeasurable (W k)) (h1 : IndepFun ξ (fun ω k => W k ω)) (h2 : iIndepFun W) :
    iIndepFun (Fin.cons ξ W : Fin (K + 1) → Ω → E) := by
  have hF : ∀ i, AEMeasurable ((Fin.cons ξ W : Fin (K + 1) → Ω → E) i) :=
    fun i => Fin.cases hξ hW i
  rw [iIndepFun_iff_map_fun_eq_pi_map hF]
  rw [iIndepFun_iff_map_fun_eq_pi_map hW] at h2
  have hWv : AEMeasurable (fun ω k => W k ω) := AEMeasurable.of_eval hW
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hξ hWv).1 h1
  set μs : Fin (K + 1) → Measure E :=
    fun i => (volume : Measure Ω).map ((Fin.cons ξ W : Fin (K + 1) → Ω → E) i)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => E) 0
  have hmp := measurePreserving_piFinSuccAbove μs 0
  have h0 : μs 0 = volume.map ξ := rfl
  have hs : (fun j => μs (Fin.succAbove 0 j)) = fun j => volume.map (W j) := by
    funext j; simp [μs]
  have hpi : Measure.pi μs = (((volume : Measure Ω).map (fun ω => (ξ ω, fun k => W k ω)))).map
      e.symm := by
    rw [hlaw, h2, ← h0, ← hs, ← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [hpi, AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable (hξ.prodMk hWv)]
  congr 1
  funext ω i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv]

/-- Helper (no book label, l23:def:system): the noise `w(t), …, w(N-1)` of a linear stochastic
system is an independent family. -/
theorem IsLinStochSystem.iIndepFun_noise [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (t : ℕ) : iIndepFun (fun k : Fin (N - t) => w (t + k)) := by
  have h := hsys.2.2.2.2.2.precomp (g := fun k : Fin (N - t) => (⟨t + k, by omega⟩ : Fin N).succ)
    (fun a b hab => by simp only [Fin.succ_inj, Fin.mk.injEq] at hab; exact Fin.ext (by omega))
  convert h using 1
  funext k; rw [Fin.cons_succ]

/-- Helper (no book label, l23:def:system): `x(0)` is independent of `(w(0), …, w(N-1))`. -/
theorem IsLinStochSystem.indepFun_init [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    IndepFun x₀ (fun ω (k : Fin (N - 0)) => w (0 + k) ω) := by
  have hF := hsys.2.2.2.2.2
  have hm : ∀ i, AEMeasurable ((Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → _) i) :=
    fun i => Fin.cases
      (AEMeasurable.of_eval fun j => (hsys.2.2.1 j).aestronglyMeasurable.aemeasurable)
      (fun k => AEMeasurable.of_eval fun j =>
        ((hsys.2.1 k k.2).1 j).aestronglyMeasurable.aemeasurable) i
  have h := hF.indepFun_finset₀ {0} (Finset.univ.erase 0) (by simp) hm
  have g1 : Measurable fun v : ({0} : Finset (Fin (N + 1))) → Fin n → ℝ => v ⟨0, by simp⟩ :=
    measurable_pi_apply _
  have g2 : Measurable fun (v : (Finset.univ.erase (0 : Fin (N + 1))) → Fin n → ℝ)
      (k : Fin (N - 0)) => v ⟨(⟨k, by omega⟩ : Fin N).succ, by simp [Fin.succ_ne_zero]⟩ :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω; simp only [Function.comp_apply, Fin.cons_zero]
  · funext ω k; simp only [Function.comp_apply, Fin.cons_succ, zero_add]

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:system): before the start time the state is `ξ`. -/
theorem stochTraj_of_le {t j : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hj : j ≤ t) : stochTraj A B t ξ w u j = ξ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext ω
    simp only [stochTraj, show j < t by omega, ite_true]
end

section
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

omit [MeasureSpace Ω] in
/-- The states `x = stochTraj A B t ξ w u` of the stochastic system started at time `t` follow
the recursion `x(j+1) = Ax(j) + Bu(j) + w(j)` at every sample point, for every `j ≥ t`. For
`t = 0`, `ξ = x(0)` this is the dynamics of the linear stochastic system.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.3. -/
@[blueprint "thm:stochTraj-succ"
  (title := "The recursion of a linear stochastic system")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $t \in \mathbb{N}$, $\xi : \Omega \to \mathbb{R}^n$,
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$, and let $x(j)$ be the states started at time
    $t$ from $\xi$ (\cref{def:stochTraj}). Then for every $j \ge t$ and every $\omega \in \Omega$,
    \[
    x(j+1)(\omega) = Ax(j)(\omega) + Bu(j)(\omega) + w(j)(\omega) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.3.
  -/)
  (proof := /-- Since $j \ge t$, the definition of $x(j+1)$ takes its second case. -/)]
theorem stochTraj_succ {t j : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hj : t ≤ j) (ω : Ω) :
    stochTraj A B t ξ w u (j + 1) ω =
      A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω := by
  simp only [stochTraj, show ¬ j < t by omega, ite_false]
end

section
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): what is determined by `ξ, w(t), …, w(j-1)` is
determined by `ξ, w(t), …, w(j)`. -/
theorem noiseDet_succ {t j : ℕ} (htj : t ≤ j) {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω)) :
    ∃ φ : (Fin n → ℝ) × (Fin (j + 1 - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  refine ⟨fun v => φ (v.1, fun i => v.2 (Fin.castLE (by omega) i)), ?_, fun ω => hY ω⟩
  exact hφ.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp measurable_snd))
end

section
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `w(j)` is determined by `ξ, w(t), …, w(j)`. -/
theorem noiseDet_noise {t j : ℕ} (htj : t ≤ j) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    ∃ φ : (Fin n → ℝ) × (Fin (j + 1 - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, w j ω = φ (ξ ω, fun i => w (t + i) ω) := by
  refine ⟨fun v => v.2 ⟨j - t, by omega⟩, (measurable_pi_apply _).comp measurable_snd,
    fun ω => ?_⟩
  simp only [Nat.add_sub_cancel' htj]
end

section
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `ξ` is determined by `ξ, w(t), …, w(j-1)`. -/
theorem noiseDet_init (t j : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, ξ ω = φ (ξ ω, fun i => w (t + i) ω) :=
  ⟨Prod.fst, measurable_fst, fun _ => rfl⟩
end

section
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): measurable images of determined quantities. -/
theorem noiseDet_map {t j : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω)) {g : β → γ} (hg : Measurable g) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → γ, Measurable φ ∧
      ∀ ω, g (Y ω) = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  exact ⟨g ∘ φ, hg.comp hφ, fun ω => by rw [hY]; rfl⟩
end

section
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): pairs of determined quantities. -/
theorem noiseDet_pair {t j : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} {Z : Ω → γ}
    (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω))
    (h' : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → γ, Measurable φ ∧
      ∀ ω, Z ω = φ (ξ ω, fun i => w (t + i) ω)) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β × γ, Measurable φ ∧
      ∀ ω, (Y ω, Z ω) = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  obtain ⟨φ', hφ', hZ⟩ := h'
  exact ⟨fun v => (φ v, φ' v), hφ.prodMk hφ', fun ω => by rw [hY, hZ]⟩
end

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): along any input that is a measurable function of
`ξ, w(t), …, w(j-1)` at each `j`, every state `x(j)`, `t ≤ j ≤ N`, is one too. -/
theorem stochTraj_noiseDet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {t N : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ j, t ≤ j → j < N →
      ∃ ψ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u j ω = ψ (ξ ω, fun i => w (t + i) ω)) :
    ∀ j, t ≤ j → j ≤ N →
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
  intro j htj hjN
  induction j, htj using Nat.le_induction with
  | base =>
    rw [stochTraj_of_le A B ξ w u le_rfl]; exact noiseDet_init t t ξ w
  | succ j htj ih =>
    have h1 := noiseDet_succ htj (ih (by omega))
    have h2 := noiseDet_succ htj (hu j htj (by omega))
    have h3 := noiseDet_noise htj ξ w
    have h12 := noiseDet_pair (noiseDet_pair h1 h2) h3
    have hg : Measurable fun q : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) =>
        A *ᵥ q.1.1 + B *ᵥ q.1.2 + q.2 := by fun_prop
    obtain ⟨φ, hφ, hY⟩ := noiseDet_map h12 hg
    exact ⟨φ, hφ, fun ω => by rw [stochTraj_succ A B ξ w u htj ω]; exact hY ω⟩

/-- Helper (no book label, l23:lem:noisysquare): for a start `ξ` independent of
`w(t), …, w(N-1)`, the history `ξ, w(t), …, w(j-1)` is independent of `w(j)`, `t ≤ j < N`. -/
theorem noise_history_indep [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : AEMeasurable ξ)
    (hind : IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω)) {j : ℕ} (htj : t ≤ j)
    (hjN : j < N) :
    IndepFun (fun ω => (ξ ω, fun i : Fin (j - t) => w (t + i) ω)) (w j) := by
  have hW : ∀ k : Fin (N - t), AEMeasurable (w (t + k)) := fun k =>
    AEMeasurable.of_eval fun i =>
      ((hsys.2.1 (t + k) (by omega)).1 i).aestronglyMeasurable.aemeasurable
  have hF := iIndepFun_cons ξ (fun k : Fin (N - t) => w (t + k)) hξ hW hind
    (hsys.iIndepFun_noise t)
  set F : Fin (N - t + 1) → Ω → Fin n → ℝ := Fin.cons ξ (fun k : Fin (N - t) => w (t + k))
  have hm : ∀ i, AEMeasurable (F i) := fun i => Fin.cases hξ hW i
  let S : Finset (Fin (N - t + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j - t
  let e : Fin (N - t + 1) := (⟨j - t, by omega⟩ : Fin (N - t)).succ
  have hST : Disjoint S {e} := by
    simp only [Finset.disjoint_singleton_right, S, Finset.mem_filter, Finset.mem_univ, true_and,
      e, Fin.val_succ, not_le]
    omega
  have h := hF.indepFun_finset₀ S {e} hST hm
  have g1 : Measurable fun v : S → Fin n → ℝ =>
      ((v ⟨0, by simp [S]⟩ : Fin n → ℝ), fun i : Fin (j - t) =>
        v ⟨(⟨i, by omega⟩ : Fin (N - t)).succ, by simp [S]⟩) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have g2 : Measurable fun v : ({e} : Finset (Fin (N - t + 1))) → Fin n → ℝ =>
      v ⟨e, Finset.mem_singleton_self e⟩ := measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω
    simp only [Function.comp_apply, F, Fin.cons_zero, Fin.cons_succ]
  · funext ω
    simp only [Function.comp_apply, F, e, Fin.cons_succ, Nat.add_sub_cancel' htj]

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Helper (no book label, l23:def:randomvector): matrix images keep finite second moments. -/
theorem HasFiniteSecondMoments.matMulVec {k : ℕ} {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (M : Matrix (Fin k) (Fin n) ℝ) : HasFiniteSecondMoments (fun ω => M *ᵥ x ω) := fun i =>
  hx.dot (M i)
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:def:randomvector): sums keep finite second moments. -/
theorem HasFiniteSecondMoments.addVec {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:def:randomvector): differences keep finite second moments. -/
theorem HasFiniteSecondMoments.subVec {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω - y ω) :=
  fun i => (hx i).sub (hy i)
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Helper (no book label, l23:def:randomvector): a constant has finite second moments. -/
theorem hasFiniteSecondMoments_const (z : Fin n → ℝ) :
    HasFiniteSecondMoments (fun _ : Ω => z) := fun _ => memLp_const _
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:pro:trace): `aᵀMb` is integrable for `a`, `b` with finite second
moments. -/
theorem HasFiniteSecondMoments.integrable_bilin {k l : ℕ} {a : Ω → Fin k → ℝ}
    {b : Ω → Fin l → ℝ} (ha : HasFiniteSecondMoments a) (hb : HasFiniteSecondMoments b)
    (M : Matrix (Fin k) (Fin l) ℝ) : Integrable (fun ω => a ω ⬝ᵥ (M *ᵥ b ω)) := by
  have hI : ∀ i j, Integrable fun ω => a ω i * (M i j * b ω j) := fun i j =>
    (((ha i).integrable_mul (hb j)).const_mul (M i j)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  have e : ∀ ω, a ω ⬝ᵥ (M *ᵥ b ω) = ∑ i, ∑ j, a ω i * (M i j * b ω j) := fun ω => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:lem:noisysquare): `E[aᵀMb] = 0` for independent `a`, `b` with
finite second moments and `E[a] = 0`. -/
theorem integral_bilin_indep_eq_zero {k l : ℕ} {a : Ω → Fin k → ℝ} {b : Ω → Fin l → ℝ}
    (ha : HasFiniteSecondMoments a) (hb : HasFiniteSecondMoments b) (hab : IndepFun a b)
    (h0 : meanVec a = 0) (M : Matrix (Fin k) (Fin l) ℝ) :
    ∫ ω, a ω ⬝ᵥ (M *ᵥ b ω) = 0 := by
  have hI : ∀ i j, Integrable fun ω => a ω i * (M i j * b ω j) := fun i j =>
    (((ha i).integrable_mul (hb j)).const_mul (M i j)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hij : IndepFun (fun ω => a ω i) (fun ω => b ω j) :=
    hab.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have := hij.integral_mul_eq_mul_integral (ha i).aestronglyMeasurable
    (hb j).aestronglyMeasurable
  have hai : ∫ ω, a ω i = 0 := congrFun h0 i
  simp only [Pi.mul_apply] at this
  calc ∫ ω, a ω i * (M i j * b ω j) = M i j * ∫ ω, a ω i * b ω j := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
    _ = 0 := by rw [this, hai]; ring
end

section
variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Helper (no book label, l23:pro:onestep): `E[wᵀPw] = Tr(WP)` for `w` of mean `0` and
covariance `W`, `P = Pᵀ`. -/
theorem integral_quad_noise {w : Ω → Fin n → ℝ} (hw : HasFiniteSecondMoments w)
    (h0 : meanVec w = 0) {W P : Matrix (Fin n) (Fin n) ℝ} (hW : covMat w = W) (hP : Pᵀ = P) :
    ∫ ω, w ω ⬝ᵥ (P *ᵥ w ω) = trace (W * P) := by
  rw [(expectation_quadratic_trace w hw P hP).2.2 h0, hW, trace_mul_comm]
end

/-- Along an input with finite second moments, every state `x(j)`, `j ≤ N`, of the stochastic
system started at `(t, ξ)` has finite second moments, provided `ξ` and the noise
`w(0), …, w(N-1)` do. For `t = 0`, `ξ = x(0)`: an input sequence with finite second moments makes
`x(1), …, x(N)` random vectors with finite second moments.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.3. -/
@[blueprint "thm:stochTraj-hasFiniteSecondMoments"
  (title := "The states have finite second moments")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $t, N \in \mathbb{N}$, and let
    $\xi : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. Suppose $\xi$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}), $w(j)$ has finite second moments for every $j < N$, and
    $u(j)$ has finite second moments for every $t \le j < N$. Then the states $x(j)$ started at
    time $t$ from $\xi$ (\cref{def:stochTraj}) have finite second moments for every $j \le N$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.3.
  -/)
  (proof := /-- Induction on $j$. For $j \le t$, $x(j) = \xi$. For $t \le j < N$,
    $x(j+1) = Ax(j) + Bu(j) + w(j)$ (\cref{thm:stochTraj-succ}); a matrix times a random vector
    with finite second moments has finite second moments, and so does a sum of two such random
    vectors. -/)]
theorem stochTraj_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ}
    {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hξ : HasFiniteSecondMoments ξ) (hw : ∀ j < N, HasFiniteSecondMoments (w j))
    (hu : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j)) :
    ∀ j ≤ N, HasFiniteSecondMoments (stochTraj A B t ξ w u j) := by
  intro j hj
  induction j with
  | zero => exact hξ
  | succ j ih =>
    by_cases htj : t ≤ j
    · have e : stochTraj A B t ξ w u (j + 1) =
          fun ω => A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω :=
        funext (stochTraj_succ A B ξ w u htj)
      rw [e]
      exact (((ih (by omega)).matMulVec A).addVec ((hu j htj (by omega)).matMulVec B)).addVec
        (hw j (by omega))
    · rw [stochTraj_of_le A B ξ w u (by omega)]; exact hξ

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): one step of the noisy completion of squares,
`xᵀQx + uᵀRu + (y + w)ᵀP'(y + w) = xᵀPx + (u - Kx)ᵀS(u - Kx) + 2wᵀP'y + wᵀP'w`, `y = Ax + Bu`. -/
theorem lqs_step_identity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ)
    (hR : Rᵀ = R) (hP : P'ᵀ = P') (hS : IsUnit (R + Bᵀ * P' * B).det) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u + v) ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u + v)) =
      x ⬝ᵥ (riccatiStep A B Q R P' *ᵥ x) +
        (u - lqrGain A B R P' *ᵥ x) ⬝ᵥ ((R + Bᵀ * P' * B) *ᵥ (u - lqrGain A B R P' *ᵥ x)) +
        (2 * (v ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u))) + v ⬝ᵥ (P' *ᵥ v)) := by
  have e := lqr_step_identity A B Q R P' hR hP hS x u
  have key : ∀ y : Fin n → ℝ, (y + v) ⬝ᵥ (P' *ᵥ (y + v)) =
      y ⬝ᵥ (P' *ᵥ y) + 2 * (v ⬝ᵥ (P' *ᵥ y)) + v ⬝ᵥ (P' *ᵥ v) := by
    intro y
    have hsw : y ⬝ᵥ (P' *ᵥ v) = v ⬝ᵥ (P' *ᵥ y) := by rw [lqr_dot_swap, hP]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw]; ring
  rw [key]; linear_combination e

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): along any path of `x(j+1) = Ax(j) + Bu(j) + v(j)`
from time `t`, the cost-to-go is `x(t)ᵀP_t x(t) + ∑_j [(u - K_jx)ᵀS_j(u - K_jx) + 2vᵀP_{j+1}y
+ vᵀP_{j+1}v]`. -/
theorem lqrCost_noisy_riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) {N t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j + v j) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = x t ⬝ᵥ (P t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        ((u j - lqrGain A B R (P (j + 1)) *ᵥ x j) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j - lqrGain A B R (P (j + 1)) *ᵥ x j)) +
          (2 * (v j ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ x j + B *ᵥ u j))) + v j ⬝ᵥ (P (j + 1) *ᵥ v j))) := by
  intro P
  suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j + v j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = x t ⬝ᵥ (P t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        ((u j - lqrGain A B R (P (j + 1)) *ᵥ x j) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j - lqrGain A B R (P (j + 1)) *ᵥ x j)) +
          (2 * (v j ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ x j + B *ᵥ u j))) + v j ⬝ᵥ (P (j + 1) *ᵥ v j))) from
    h (N - t) t (by omega) hx
  intro k
  induction k with
  | zero =>
    intro t ht _
    obtain rfl : t = N := by omega
    simp [lqrCost, P, riccatiSeq_self]
  | succ k ih =>
    intro t ht hx
    have htN : t < N := by omega
    have hP1 := riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
      (fun _ => hR) hQf (t + 1) htN
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
      (fun _ => hR) hQf htN
    have e := lqs_step_identity A B Q R (P (t + 1))
      (lqr_transpose_of_psd hR.posSemidef) (lqr_transpose_of_psd hP1)
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') (x t) (u t) (v t)
    rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
      hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN]
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N htN
    rw [hPt]
    linear_combination e

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `∑_{j=t}^{N-1} f(j+1) = ∑_{j=t+1}^{N} f(j)`. -/
theorem sum_Ico_succ_eq_sum_Ioc (f : ℕ → ℝ) (t N : ℕ) :
    ∑ j ∈ Finset.Ico t N, f (j + 1) = ∑ j ∈ Finset.Ioc t N, f j := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_add']

/-- Completing the square with noise, from a random state: for `t ≤ N`, a random vector `ξ`
with finite second moments independent of `(w(t), …, w(N-1))`, and every input `u`
nonanticipative from `(t, ξ)` (`IsNonanticipativeInput`), with states `x(j)` from `x(t) = ξ`
(`stochTraj`), the expected cost-to-go (`stochCost`) is
`E[ξᵀP_tξ] + ∑_{j=t+1}^N tr(WP_j) + E[∑_{j=t}^{N-1} (u(j) - K_jx(j))ᵀS_j(u(j) - K_jx(j))]`,
with `P_t` the Riccati recursion (`riccatiSeq`), `K_j = lqrGain A B R P_{j+1}` and
`S_j = R + BᵀP_{j+1}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.2. -/
@[blueprint "thm:lqs-cost-decomp"
  (title := "Completing the square with noise from a random state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $x(0)$ and $w(0), w(1), \ldots$
    form a linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$
    (\cref{def:isLinStochSystem}). Let $P_t$ be the backward Riccati recursion of the constant
    data with $P_N = Q_f$ (\cref{def:riccatiSeq}), $K_t = -S_t^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}) and $S_t = R + B^{\mathsf{T}} P_{t+1}B$. Let $t \le N$, let
    $\xi : \Omega \to \mathbb{R}^n$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}) and be independent of $(w(t), \dots, w(N-1))$, let $u$
    be nonanticipative from $(t, \xi)$ (\cref{def:isNonanticipativeInput}), and let $x(j)$ be
    the states from $x(t) = \xi$ (\cref{def:stochTraj}). Then the expected cost-to-go
    (\cref{def:stochCost}) is
    \[
    \begin{aligned}
    &\mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) + u(j)^{\mathsf{T}}
    Ru(j)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)\Bigr]\\
    &\qquad = \mathbb{E}\bigl[\xi^{\mathsf{T}} P_t\xi\bigr] +
    \sum_{j=t+1}^{N}\operatorname{tr}(WP_j) +
    \mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(u(j) - K_jx(j)\bigr)^{\mathsf{T}} S_j\bigl(u(j) -
    K_jx(j)\bigr)\Bigr] .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.2.
  -/)
  (proof := /-- Fix $j$ with $t \le j < N$ and write $x = x(j)$, $u = u(j)$, $w = w(j)$, so
    $x(j+1) = Ax + Bu + w$. Completing the square (Lemma~23.1) with $P' = P_{j+1}$, whose
    Riccati step is $P_j$,
    \[
    x(j+1)^{\mathsf{T}} P_{j+1}x(j+1) = x^{\mathsf{T}} P_jx - x^{\mathsf{T}} Qx -
    u^{\mathsf{T}} Ru + (u - K_jx)^{\mathsf{T}} S_j(u - K_jx) + 2w^{\mathsf{T}} P_{j+1}(Ax + Bu)
    + w^{\mathsf{T}} P_{j+1}w .
    \]
    The input is nonanticipative, so $x(j)$ and $u(j)$ are measurable functions of
    $\xi, w(t), \dots, w(j-1)$ with finite second moments; since $\xi, w(t), \dots, w(N-1)$ are
    independent, they are independent of $w(j)$. So the cross term has expectation
    $2\,\mathbb{E}[w]^{\mathsf{T}}\mathbb{E}[P_{j+1}(Ax + Bu)] = 0$, and the last term has
    expectation $\operatorname{tr}(WP_{j+1})$
    (\cref{thm:integral-dotProduct-mulVec-eq-trace-mul-covMat}). Taking expectations and summing
    over $j = t, \dots, N-1$, the terms $\mathbb{E}[x(j)^{\mathsf{T}} P_jx(j)]$ telescope to
    $\mathbb{E}[x(N)^{\mathsf{T}} Q_fx(N)] - \mathbb{E}[\xi^{\mathsf{T}} P_t\xi]$, which
    rearranges to the identity. -/)]
theorem lqs_cost_decomp [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (ht : t ≤ N) {ξ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hξ : HasFiniteSecondMoments ξ) (hind : IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω))
    (hu : IsNonanticipativeInput t N ξ w u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let x := stochTraj A B t ξ w u
    stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) +
      (∑ j ∈ Finset.Ioc t N, trace (W * P j)) +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) := by
  intro P K S x
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (hsys.2.1 j hj).1
  have hxF : ∀ j ≤ N, HasFiniteSecondMoments (x j) :=
    stochTraj_hasFiniteSecondMoments A B hξ hw fun j h1 h2 => (hu j h1 h2).1
  have hPs : ∀ j ≤ N, (P j)ᵀ = P j := fun j hj => lqr_transpose_of_psd
    (riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ) (fun _ => hR) hQf j hj)
  -- the pathwise identity
  set r : ℕ → Ω → ℝ := fun j ω => (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))
  set y : ℕ → Ω → Fin n → ℝ := fun j ω => A *ᵥ x j ω + B *ᵥ u j ω
  set e : ℕ → Ω → ℝ := fun j ω =>
    2 * (w j ω ⬝ᵥ (P (j + 1) *ᵥ y j ω)) + w j ω ⬝ᵥ (P (j + 1) *ᵥ w j ω)
  have hpath : ∀ ω, lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω) (fun j => u j ω) =
      ξ ω ⬝ᵥ (P t *ᵥ ξ ω) + ∑ j ∈ Finset.Ico t N, (r j ω + e j ω) := by
    intro ω
    have := lqrCost_noisy_riccati A B hQ hQf hR ht (fun j => x j ω) (fun j => u j ω)
      (fun j => w j ω) fun j h1 _ => stochTraj_succ A B ξ w u h1 ω
    have hxt : x t = ξ := stochTraj_of_le A B ξ w u le_rfl
    rw [this, hxt]
  -- integrability
  have ir : ∀ j ∈ Finset.Ico t N, Integrable (r j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have h1 : HasFiniteSecondMoments fun ω => u j ω - K j *ᵥ x j ω :=
      (hu j hj.1 hj.2).1.subVec ((hxF j hj.2.le).matMulVec _)
    exact h1.integrable_bilin h1 _
  have hyF : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (y j) := fun j h1 hj =>
    ((hxF j hj.le).matMulVec A).addVec (((hu j h1 hj).1).matMulVec B)
  have ie : ∀ j ∈ Finset.Ico t N, Integrable (e j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    exact (((hw j hj.2).integrable_bilin (hyF j hj.1 hj.2) _).const_mul 2).add
      ((hw j hj.2).integrable_bilin (hw j hj.2) _)
  have ia : Integrable fun ω => ξ ω ⬝ᵥ (P t *ᵥ ξ ω) := hξ.integrable_bilin hξ _
  have hξae : AEMeasurable ξ :=
    AEMeasurable.of_eval fun i => (hξ i).aestronglyMeasurable.aemeasurable
  -- the noise terms
  have hie : ∀ j ∈ Finset.Ico t N, ∫ ω, e j ω = trace (W * P (j + 1)) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    obtain ⟨φ, hφ, hyφ⟩ := noiseDet_map (noiseDet_pair
      (stochTraj_noiseDet A B ξ w u (fun j h1 h2 => (hu j h1 h2).2) j hj.1 hj.2.le)
      (hu j hj.1 hj.2).2) (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => A *ᵥ q.1 + B *ᵥ q.2)
      (by fun_prop)
    have hind' : IndepFun (w j) (y j) := by
      have := (noise_history_indep hsys hξae hind hj.1 hj.2).comp hφ measurable_id
      have hy : y j = φ ∘ (fun ω => (ξ ω, fun i : Fin (j - t) => w (t + i) ω)) :=
        funext fun ω => hyφ ω
      rw [hy]; exact this.symm
    have h0 := (hsys.2.1 j hj.2).2.1
    have hW := (hsys.2.1 j hj.2).2.2
    simp only [e]
    rw [MeasureTheory.integral_add
      (((hw j hj.2).integrable_bilin (hyF j hj.1 hj.2) _).const_mul 2)
      ((hw j hj.2).integrable_bilin (hw j hj.2) _), MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (hw j hj.2) (hyF j hj.1 hj.2) hind' h0,
      integral_quad_noise (hw j hj.2) h0 hW (hPs (j + 1) hj.2)]
    ring
  -- assemble
  have hsum : ∑ j ∈ Finset.Ico t N, ∫ ω, (r j ω + e j ω) =
      (∑ j ∈ Finset.Ico t N, ∫ ω, r j ω) + ∑ j ∈ Finset.Ioc t N, trace (W * P j) := by
    rw [← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [MeasureTheory.integral_add (ir j hj) (ie j hj), hie j hj]
  have ire : ∀ j ∈ Finset.Ico t N, Integrable (fun ω => r j ω + e j ω) :=
    fun j hj => (ir j hj).add (ie j hj)
  have isum : Integrable (fun ω => ∑ j ∈ Finset.Ico t N, (r j ω + e j ω)) :=
    integrable_finsetSum _ ire
  unfold stochCost
  simp_rw [hpath]
  rw [MeasureTheory.integral_add ia isum, MeasureTheory.integral_finsetSum _ ire, hsum,
    MeasureTheory.integral_finsetSum _ ir]
  ring

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:thm:solution): for any gains `G_j` there is an input following
`u(j) = G_j x(j)` along its own states from `(t, ξ)`. -/
theorem exists_feedback_input (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (G : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, ∀ j ω, u j ω = G j *ᵥ stochTraj A B t ξ w u j ω := by
  let y : ℕ → Ω → Fin n → ℝ := fun j => Nat.rec ξ
    (fun j yj ω => if j < t then ξ ω else (A + B * G j) *ᵥ yj ω + w j ω) j
  let u : ℕ → Ω → Fin m → ℝ := fun j ω => G j *ᵥ y j ω
  have hy : ∀ j, stochTraj A B t ξ w u j = y j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext ω
      change (if j < t then ξ ω else A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω) =
        (if j < t then ξ ω else (A + B * G j) *ᵥ y j ω + w j ω)
      rw [ih]
      split_ifs
      · rfl
      · simp only [u, add_mulVec, mulVec_mulVec]
  exact ⟨u, fun j ω => by rw [hy]⟩

/-- A linear state feedback is nonanticipative: for any gains `G_j`, an input that follows
`u(j) = G_jx(j)` along its own states from time `t` (`stochTraj` from `(t, ξ)`) for
`t ≤ j < N` is nonanticipative from `(t, ξ)` (`IsNonanticipativeInput`), provided the start `ξ`
and the noise `w(j)`, `j < N`, have finite second moments.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorems 23.2 and 23.3. -/
@[blueprint "thm:feedback-isNonanticipative"
  (title := "Linear state feedback is nonanticipative")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $t, N \in \mathbb{N}$, let $\xi : \Omega \to \mathbb{R}^n$
    and $w(j) : \Omega \to \mathbb{R}^n$, $j < N$, have finite second moments
    (\cref{def:hasFiniteSecondMoments}), and let $G_j \in \mathbb{R}^{m\times n}$ for
    $j \in \mathbb{N}$. Let $u$ be an input with $u(j) = G_jx(j)$ for $t \le j < N$ and every
    outcome, where $x$ is the state of $x(j+1) = Ax(j) + Bu(j) + w(j)$ driven by $u$ from
    $x(t) = \xi$ (\cref{def:stochTraj}). Then $u$ is nonanticipative from $(t, \xi)$
    (\cref{def:isNonanticipativeInput}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorems~23.2 and~23.3.
  -/)
  (proof := /-- By induction on $j \ge t$, $x(j)$ has finite second moments and is a measurable
    function of $(\xi, w(t), \dots, w(j-1))$: $x(t) = \xi$, and
    $x(j+1) = (A + BG_j)x(j) + w(j)$ is a linear image of $x(j)$ plus $w(j)$. Hence
    $u(j) = G_jx(j)$ is a measurable function of $(\xi, w(t), \dots, w(j-1))$ with finite second
    moments. -/)]
theorem feedback_isNonanticipative [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ}
    {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {G : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {u : ℕ → Ω → Fin m → ℝ} (hξ : HasFiniteSecondMoments ξ)
    (hw : ∀ j < N, HasFiniteSecondMoments (w j))
    (hu : ∀ j, t ≤ j → j < N → ∀ ω, u j ω = G j *ᵥ stochTraj A B t ξ w u j ω) :
    IsNonanticipativeInput t N ξ w u := by
  have key : ∀ j, t ≤ j → j ≤ N → HasFiniteSecondMoments (stochTraj A B t ξ w u j) ∧
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
    intro j htj hjN
    induction j, htj using Nat.le_induction with
    | base => rw [stochTraj_of_le A B ξ w u le_rfl]; exact ⟨hξ, noiseDet_init t t ξ w⟩
    | succ j htj ih =>
      obtain ⟨hF, hD⟩ := ih (by omega)
      have e : stochTraj A B t ξ w u (j + 1) =
          fun ω => (A + B * G j) *ᵥ stochTraj A B t ξ w u j ω + w j ω := by
        funext ω
        rw [stochTraj_succ A B ξ w u htj ω, hu j htj (by omega) ω, add_mulVec, mulVec_mulVec]
      rw [e]
      refine ⟨(hF.matMulVec _).addVec (hw j (by omega)), ?_⟩
      have h12 := noiseDet_pair (noiseDet_succ htj hD) (noiseDet_noise htj ξ w)
      exact noiseDet_map h12 (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => (A + B * G j) *ᵥ q.1 + q.2)
        (by fun_prop)
  intro j htj hjN
  obtain ⟨hF, φ, hφ, hx⟩ := key j htj hjN.le
  refine ⟨?_, fun v => G j *ᵥ φ v, (by fun_prop : Measurable fun x : Fin n → ℝ => G j *ᵥ x).comp hφ,
    fun ω => by rw [hu j htj hjN ω, hx ω]⟩
  have : u j = fun ω => G j *ᵥ stochTraj A B t ξ w u j ω := funext (hu j htj hjN)
  rw [this]; exact hF.matMulVec _

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:problem): the LQ path cost is nonnegative. -/
theorem lqrCost_const_nonneg {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t N : ℕ) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) : 0 ≤ lqrCost (fun _ => Q) (fun _ => R) Qf t N x u := by
  unfold lqrCost
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef → ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) :=
    fun M hM v => by simpa using hM.dotProduct_mulVec_nonneg v
  exact add_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (hq Q hQ _)
    (lqr_res_nonneg hR _)) (hq Qf hQf _)

/-- Helper (no book label, l23:def:problem): expected costs are nonnegative. -/
theorem stochCost_nonneg {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t N : ℕ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : 0 ≤ stochCost Q R Qf t N x u :=
  integral_nonneg fun _ => lqrCost_const_nonneg hQ hQf hR t N _ _

/-- Helper (no book label, l23:def:policy, l23:def:problem): an input `u(j) = π_j(x(j))` with
measurable laws and finite second moments from `(t, ξ)` is nonanticipative. -/
theorem stateFeedback_isNonanticipative (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {π : ℕ → (Fin n → ℝ) → Fin m → ℝ} {u : ℕ → Ω → Fin m → ℝ} (hπ : ∀ j, Measurable (π j))
    (hF : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j))
    (hu : ∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t ξ w u j ω)) :
    IsNonanticipativeInput t N ξ w u := by
  have key : ∀ j, t ≤ j → j ≤ N →
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
    intro j htj hjN
    induction j, htj using Nat.le_induction with
    | base => rw [stochTraj_of_le A B ξ w u le_rfl]; exact noiseDet_init t t ξ w
    | succ j htj ih =>
      have hD := ih (by omega)
      have hU := noiseDet_map hD (hπ j)
      have h12 := noiseDet_pair (noiseDet_pair (noiseDet_succ htj hD) (noiseDet_succ htj hU))
        (noiseDet_noise htj ξ w)
      obtain ⟨φ, hφ, hY⟩ := noiseDet_map h12
        (g := fun q : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) =>
          A *ᵥ q.1.1 + B *ᵥ q.1.2 + q.2) (by fun_prop)
      refine ⟨φ, hφ, fun ω => ?_⟩
      rw [stochTraj_succ A B ξ w u htj ω, hu j htj (by omega) ω]
      exact hY ω
  intro j htj hjN
  obtain ⟨φ, hφ, hx⟩ := key j htj hjN.le
  exact ⟨hF j htj hjN, π j ∘ φ, (hπ j).comp hφ, fun ω => by
    rw [hu j htj hjN ω, hx ω]; rfl⟩

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:thm:bellman): an infimum attained at `v₀`. -/
theorem ciInf_eq_of_le {ι : Type*} {G : ι → ℝ} (v₀ : ι) (h : ∀ v, G v₀ ≤ G v) :
    ⨅ v, G v = G v₀ :=
  haveI : Nonempty ι := ⟨v₀⟩
  le_antisymm (ciInf_le ⟨G v₀, by rintro _ ⟨v, rfl⟩; exact h v⟩ v₀) (le_ciInf h)

/-- Helper (no book label, l23:pro:propagation): the past `x(0), w(0), …, w(t-1)` is independent
of the future noise `w(t), …, w(N-1)`, `t ≤ N`. -/
theorem noise_past_future_indep [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (htN : t ≤ N) :
    IndepFun (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω))
      (fun ω (k : Fin (N - t)) => w (t + k) ω) := by
  have hξ : AEMeasurable x₀ :=
    AEMeasurable.of_eval fun i => (hsys.2.2.1 i).aestronglyMeasurable.aemeasurable
  have hW : ∀ k : Fin (N - 0), AEMeasurable (w (0 + k)) := fun k =>
    AEMeasurable.of_eval fun i =>
      ((hsys.2.1 (0 + k) (by omega)).1 i).aestronglyMeasurable.aemeasurable
  have hF := iIndepFun_cons x₀ (fun k : Fin (N - 0) => w (0 + k)) hξ hW hsys.indepFun_init
    (hsys.iIndepFun_noise 0)
  set F : Fin (N - 0 + 1) → Ω → Fin n → ℝ := Fin.cons x₀ (fun k : Fin (N - 0) => w (0 + k))
  have hm : ∀ i, AEMeasurable (F i) := fun i => Fin.cases hξ hW i
  let S : Finset (Fin (N - 0 + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ t
  let T : Finset (Fin (N - 0 + 1)) := Finset.univ.filter fun i => t < (i : ℕ)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]; intro i _ h; omega
  have h := hF.indepFun_finset₀ S T hST hm
  have g1 : Measurable fun v : S → Fin n → ℝ =>
      ((v ⟨0, by simp [S]⟩ : Fin n → ℝ), fun i : Fin (t - 0) =>
        v ⟨(⟨i, by omega⟩ : Fin (N - 0)).succ, by simp [S]⟩) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have g2 : Measurable fun (v : T → Fin n → ℝ) (k : Fin (N - t)) =>
      v ⟨(⟨t + k, by omega⟩ : Fin (N - 0)).succ, by simp [T]⟩ :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω
    simp only [Function.comp_apply, F, Fin.cons_zero, Fin.cons_succ]
  · funext ω k
    simp only [Function.comp_apply, F, Fin.cons_succ, zero_add]

theorem isSchur_pow_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A) :
    ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t := by
  exact matNorm2_pow_le_of_spectrum_lt_one A ((isSchur_iff_forall_mem_spectrum A).1 hA)

/-- Helper (no book label, l23:pro:propagation): one step of the mean and covariance recursion
for an input determined by the past: `x(t+1) = Ax(t) + Bu(t) + w(t)` has mean `Aμ + Bū` and, when
`u(t)` is deterministic, covariance `AΣAᵀ + W`. -/
theorem stochTraj_step_moments [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (ht : t < N) (y : Ω → Fin n → ℝ) (hy : HasFiniteSecondMoments y)
    (hdet : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, y ω = φ (x₀ ω, fun i => w (0 + i) ω)) :
    HasFiniteSecondMoments (y + w t) ∧ meanVec (y + w t) = meanVec y ∧
      covMat (y + w t) = covMat y + W := by
  obtain ⟨φ, hφ, hyφ⟩ := hdet
  have hw := hsys.2.1 t ht
  have hξ : AEMeasurable x₀ :=
    AEMeasurable.of_eval fun i => (hsys.2.2.1 i).aestronglyMeasurable.aemeasurable
  have hind : IndepFun y (w t) := by
    have := (noise_history_indep hsys hξ hsys.indepFun_init (Nat.zero_le t) ht).comp hφ
      measurable_id
    have e : y = φ ∘ (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω)) := funext hyφ
    rw [e]; exact this
  obtain ⟨h1, h2⟩ := covMat_add_of_uncorrelated y (w t) hy hw.1
  obtain ⟨hm, hc⟩ := h1 (h2 hind)
  refine ⟨hy.addVec hw.1, by rw [hm, hw.2.1, add_zero], by rw [hc, hw.2.2]⟩

/-- Helper (no book label, l23:pro:steady): for `‖Aᵗ‖₂ ≤ Mρᵗ`, the entries of `AᵏY(Aᵀ)ᵏ` decay
like `(ρ²)ᵏ`. -/
theorem pow_conj_entry_le {A : Matrix (Fin n) (Fin n) ℝ} {M ρ : ℝ}
    (hb : ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) (Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (i j : Fin n) :
    |(A ^ k * Y * Aᵀ ^ k) i j| ≤ n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k := by
  have hent : ∀ a b, |(A ^ k) a b| ≤ M * ρ ^ k := fun a b =>
    (abs_apply_le_matNorm2 _ a b).trans (hb k)
  have hentT : ∀ a b, |(Aᵀ ^ k) a b| ≤ M * ρ ^ k := fun a b => by
    rw [← transpose_pow, transpose_apply]; exact hent b a
  refine (abs_mul_apply_le_of_abs_le _ _ _ _ (abs_mul_apply_le_of_abs_le _ _ _ _ hent
    (fun a b => abs_apply_le_matNorm2 Y a b)) hentT i j).trans (le_of_eq ?_)
  ring

/-- Helper (no book label, l23:pro:steady): for `A` Schur, `AᵗY(Aᵀ)ᵗ → 0`. -/
theorem tendsto_pow_conj_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun t : ℕ => A ^ t * Y * Aᵀ ^ t) atTop (𝓝 0) := by
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ := isSchur_pow_bound hA
  have hlim : Tendsto (fun k : ℕ => n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith : ρ ^ 2 < 1)).const_mul (n * (n * (M ^ 2 * matNorm2 Y)))
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact pow_conj_entry_le hb Y k i j)
    hlim

/-- Helper (no book label, l23:pro:steady, l23:pro:feedback): for `A` Schur and `W ≥ 0`,
`∑ AʲW(Aᵀ)ʲ` converges to the unique solution of `Σ = AΣAᵀ + W`, which is positive
semidefinite. -/
theorem stein_series {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    HasSum (fun j : ℕ => A ^ j * W * Aᵀ ^ j) (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) ∧
    (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) = A * (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = ∑' j : ℕ, A ^ j * W * Aᵀ ^ j) ∧
    (∑' j : ℕ, A ^ j * W * Aᵀ ^ j).PosSemidef := by
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ := isSchur_pow_bound hA
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => A ^ k * W * Aᵀ ^ k with hf
  set Sss := ∑' j : ℕ, f j
  have hgeom : Summable fun k : ℕ => (n * (n * (M ^ 2 * matNorm2 W))) * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hsum : Summable f := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
    exact Summable.of_norm_bounded hgeom fun k => by
      rw [Real.norm_eq_abs]; exact pow_conj_entry_le hb W k i j
  have hP : HasSum f Sss := hsum.hasSum
  have hshift : HasSum (fun k => f (k + 1)) (Sss - W) := by
    have := (hasSum_nat_add_iff' 1).2 hP
    simpa [hf] using this
  have hASA : A * Sss * Aᵀ = Sss - W := by
    refine ((hP.mul_left A).mul_right Aᵀ).unique ?_
    convert hshift using 1
    funext k
    simp only [hf]
    rw [pow_succ' A, pow_succ Aᵀ]
    simp only [mul_assoc]
  have hStein : Sss = A * Sss * Aᵀ + W := by rw [hASA]; abel
  refine ⟨hP, hStein, fun S hS => ?_, ?_⟩
  · set D := S - Sss
    have hD : A * D * Aᵀ = D := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, hASA]
      conv_rhs => rw [hS]
      abel
    have hDk : ∀ k, A ^ k * D * Aᵀ ^ k = D := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, show A * A ^ k * D * (Aᵀ ^ k * Aᵀ) =
          A * (A ^ k * D * Aᵀ ^ k) * Aᵀ by simp only [mul_assoc], ih, hD]
    have hlim := tendsto_pow_conj_zero hA D
    simp only [hDk] at hlim
    have : D = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact sub_eq_zero.1 this
  · have hWs : Wᵀ = W := lqr_transpose_of_psd hW
    have hterm : ∀ k, (f k).PosSemidef := fun k => by
      have := lqr_psd_conj hW (Aᵀ ^ k)
      rwa [transpose_pow, transpose_transpose] at this
    have hPs : Sssᵀ = Sss := by
      refine (hP.matrix_transpose.unique ?_).symm ▸ rfl
      convert hP using 1
      funext k
      simp only [hf, transpose_mul, transpose_pow, transpose_transpose, hWs, mul_assoc]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian] using hPs)
      fun x => ?_
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => x ⬝ᵥ (Y *ᵥ x)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have hL := hP.map L L.continuous_of_finiteDimensional
    simp only [star_trivial]
    exact hL.nonneg fun k => quad_nonneg (hterm k) x

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:feedback): `(Fv)(Fv)ᵀ = F(vvᵀ)Fᵀ`. -/
theorem vecMulVec_mulVec_self {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    vecMulVec (F *ᵥ v) (F *ᵥ v) = F * vecMulVec v v * Fᵀ := by
  ext i j
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:feedback): a solution of `X(t+1) = FX(t)Fᵀ + W` is
`X(t) = FᵗX(0)(Fᵀ)ᵗ + ∑_{j<t} FʲW(Fᵀ)ʲ`. -/
theorem stein_recursion_closed {F W : Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {T : ℕ} (hX : ∀ t < T, X (t + 1) = F * X t * Fᵀ + W) :
    ∀ t ≤ T, X t = F ^ t * X 0 * Fᵀ ^ t + ∑ j ∈ Finset.range t, F ^ j * W * Fᵀ ^ j := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hX t (by omega), ih (by omega), Finset.sum_range_succ', Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul]
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, pow_succ']
    simp only [Matrix.mul_assoc, pow_mul_comm']
    abel

/-- `l23:def:system` A linear stochastic system on `{0, …, N}`: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`t = 0, …, N-1`, with (i) noise `w(0), …, w(N-1)` of mean zero and covariance `W = Wᵀ ≥ 0`;
(ii) `x(0)` of mean `μ₀`, covariance `Σ₀` and second-moment matrix `X = Σ₀ + μ₀μ₀ᵀ`; (iii)
`x(0), w(0), …, w(N-1)` independent. An input sequence makes `x(1), …, x(N)` random vectors.
DECISION: the `IsLinStochSystem` (noise and initial state have finite second moments) and
`stochTraj` (stated: its recursion); "random vectors" for inputs with finite second moments is:
the states have finite second moments. -/
private theorem isLinStochSystem_spec [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    (IsLinStochSystem N W μ₀ S₀ x₀ w ↔ W.PosSemidef ∧
      (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
      HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
      iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochTraj A B 0 x₀ w u 0 = x₀ ∧
      ∀ t ω, stochTraj A B 0 x₀ w u (t + 1) ω =
        A *ᵥ stochTraj A B 0 x₀ w u t ω + B *ᵥ u t ω + w t ω) ∧
    (IsLinStochSystem N W μ₀ S₀ x₀ w →
      Wᵀ = W ∧ secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ ∧
      ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t < N, HasFiniteSecondMoments (u t)) →
        ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t)) := by
  refine ⟨Iff.rfl, fun u => ⟨rfl, fun t ω => stochTraj_succ A B x₀ w u (Nat.zero_le t) ω⟩,
    fun hsys => ⟨lqr_transpose_of_psd hsys.1, ?_, fun u hu => ?_⟩⟩
  · have := (covMat_eq_secondMoment_sub x₀ hsys.2.2.1).1
    rw [this, hsys.2.2.2.2.1, hsys.2.2.2.1]
  · exact stochTraj_hasFiniteSecondMoments A B hsys.2.2.1 (fun j hj => (hsys.2.1 j hj).1)
      fun j _ hj => hu j hj

/-- `l23:pro:propagation` For a deterministic input `u(0), …, u(N-1)`, with `μ(t)`, `Σ(t)` the mean
and covariance of `x(t)`: `x(t)` is independent of `w(t), …, w(N-1)`, and for `t < N`,
`μ(t+1) = Aμ(t) + Bu(t)`, `Σ(t+1) = AΣ(t)Aᵀ + W`; consequently
`μ(t) = Aᵗμ₀ + ∑_{j<t} A^{t-1-j}Bu(j)` and `Σ(t) = AᵗΣ₀(Aᵀ)ᵗ + ∑_{j<t} AʲW(Aᵀ)ʲ`.
DECISION: "independent of `w(t), …, w(N-1)`" is independence of `x(t)` and the vector
`(w(t), …, w(N-1))`, for `t ≤ N`; the closed forms for `t ≤ N`. -/
private theorem stochSystem_mean_cov_propagation [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Fin m → ℝ) :
    let x := stochTraj A B 0 x₀ w (fun t _ => u t)
    (∀ t ≤ N, IndepFun (x t) (fun ω (k : Fin (N - t)) => w (t + k) ω)) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    ∀ t ≤ N, meanVec (x t) = (A ^ t) *ᵥ μ₀ + ∑ j ∈ Finset.range t, (A ^ (t - 1 - j) * B) *ᵥ u j ∧
      covMat (x t) = A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j := by
  intro x
  have hdet : ∀ t ≤ N, ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ,
      Measurable φ ∧ ∀ ω, x t ω = φ (x₀ ω, fun i => w (0 + i) ω) := fun t ht =>
    stochTraj_noiseDet A B x₀ w (fun t _ => u t)
      (fun j _ _ => ⟨fun _ => u j, measurable_const, fun _ => rfl⟩) t (Nat.zero_le t) ht
  have hxF : ∀ t ≤ N, HasFiniteSecondMoments (x t) :=
    stochTraj_hasFiniteSecondMoments A B _hsys.2.2.1 (fun j hj => (_hsys.2.1 j hj).1)
      fun j _ _ => hasFiniteSecondMoments_const (u j)
  have hstep : ∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W := by
    intro t ht
    obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x t) (hxF t ht.le) A (B *ᵥ u t)
    obtain ⟨φ, hφ, hxφ⟩ := hdet t ht.le
    have hd : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, A *ᵥ x t ω + B *ᵥ u t = φ (x₀ ω, fun i => w (0 + i) ω) :=
      ⟨fun v => A *ᵥ φ v + B *ᵥ u t, by fun_prop, fun ω => by rw [hxφ]⟩
    obtain ⟨-, hm, hc⟩ := stochTraj_step_moments _hsys ht _ hyF hd
    have e : x (t + 1) = (fun ω => A *ᵥ x t ω + B *ᵥ u t) + w t := by
      funext ω; exact stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω
    rw [e, hm, hc, hym, hyc]
    exact ⟨rfl, rfl⟩
  have h0m : meanVec (x 0) = μ₀ := _hsys.2.2.2.1
  have h0c : covMat (x 0) = S₀ := _hsys.2.2.2.2.1
  refine ⟨fun t ht => ?_, h0m, h0c, hstep, fun t ht => ?_⟩
  · obtain ⟨φ, hφ, hxφ⟩ := hdet t ht
    have := (noise_past_future_indep _hsys ht).comp hφ measurable_id
    have e : x t = φ ∘ (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω)) := funext hxφ
    rw [e]; exact this
  · induction t with
    | zero => simp [h0m, h0c]
    | succ t ih =>
      obtain ⟨ihm, ihc⟩ := ih (by omega)
      obtain ⟨hm, hc⟩ := hstep t (by omega)
      refine ⟨?_, ?_⟩
      · rw [hm, ihm, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
          mulVec_sum]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
        rw [add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show t - 1 - j + 1 = t - j by omega]
      · rw [hc, ihc, Finset.sum_range_succ', Matrix.mul_add, Matrix.add_mul, Finset.mul_sum,
          Finset.sum_mul]
        simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, pow_succ']
        simp only [Matrix.mul_assoc, pow_mul_comm']
        abel

/-- `l23:pro:steady` If `A` is Schur, the Stein equation `Σ = AΣAᵀ + W` has exactly one solution,
`Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`, symmetric and positive semidefinite, and for every `Σ₀` the covariances
of l23:pro:propagation (any deterministic input) satisfy `Σ(t) → Σ_ss`.
DECISION: `W = Wᵀ ≥ 0` (the noise covariance); the series is summable with sum `Σ_ss`; the
covariances are those of every system on the infinite horizon (`∀ N, IsLinStochSystem N …`) with
initial covariance `Σ₀`, under every deterministic input. -/
private theorem stochSystem_steady_covariance [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (_hA : IsSchur A) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : W.PosSemidef) :
    let Sss := ∑' j : ℕ, A ^ j * W * Aᵀ ^ j
    Summable (fun j : ℕ => A ^ j * W * Aᵀ ^ j) ∧ Sss = A * Sss * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = Sss) ∧ Sss.PosSemidef ∧
    ∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ), (∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) →
      ∀ u : ℕ → Fin m → ℝ,
        Tendsto (fun t => covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t)) atTop (𝓝 Sss) := by
  intro Sss
  obtain ⟨hP, hStein, huniq, hpsd⟩ := stein_series _hA _hW
  refine ⟨hP.summable, hStein, huniq, hpsd, fun μ₀ S₀ x₀ w hsys u => ?_⟩
  have hc : ∀ t, covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t) =
      A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j := fun t =>
    ((stochSystem_mean_cov_propagation A B t W μ₀ S₀ x₀ w (hsys t) u).2.2.2.2 t le_rfl).2
  simp_rw [hc]
  simpa using (tendsto_pow_conj_zero _hA S₀).add hP.tendsto_sum_nat

/-- `l23:pro:feedback` Under `u(t) = Kx(t)`, `A_K = A + BK`, the closed-loop mean, covariance and
second-moment matrix satisfy `μ(t+1) = A_Kμ(t)`, `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`,
`M(t+1) = A_KM(t)A_Kᵀ + W`, and for `Q ≥ 0`, `R > 0` the expected stage cost is
`E[xᵀQx + uᵀRu] = Tr((Q + KᵀRK)M(t))`.
DECISION: `u` is the input process with `u(t) = Kx(t)` along its own states (`stochTraj`); the
recursions for `t < N`, the stage cost for `t ≤ N`; the Schur part is `feedback_steady`. -/
private theorem stochSystem_feedback_covariance [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (K : Matrix (Fin m) (Fin n) ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    (∀ t < N, meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) ∧
      covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W ∧
      secondMomentMat (x (t + 1)) = AK * secondMomentMat (x t) * AKᵀ + W) ∧
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      ∀ t ≤ N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := by
  intro x AK
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hna : IsNonanticipativeInput 0 N x₀ w u :=
    feedback_isNonanticipative A B (G := fun _ => K) _hsys.2.2.1 hw fun j _ _ ω => _hu j ω
  have hxF : ∀ t ≤ N, HasFiniteSecondMoments (x t) :=
    stochTraj_hasFiniteSecondMoments A B _hsys.2.2.1 hw fun j h1 h2 => (hna j h1 h2).1
  have hdet := stochTraj_noiseDet A B x₀ w u (fun j h1 h2 => (hna j h1 h2).2)
  refine ⟨fun t ht => ?_, fun Q R hQ hR t ht => ?_⟩
  · obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x t) (hxF t ht.le) AK 0
    obtain ⟨φ, hφ, hxφ⟩ := hdet t (Nat.zero_le t) ht.le
    have hd : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, AK *ᵥ x t ω + 0 = φ (x₀ ω, fun i => w (0 + i) ω) :=
      ⟨fun v => AK *ᵥ φ v + 0, by fun_prop, fun ω => by
        change AK *ᵥ stochTraj A B 0 x₀ w u t ω + 0 = _; rw [hxφ]⟩
    obtain ⟨hF1, hm, hc⟩ := stochTraj_step_moments _hsys ht _ hyF hd
    have e : x (t + 1) = (fun ω => AK *ᵥ x t ω + 0) + w t := by
      funext ω
      simp only [Pi.add_apply, add_zero, x, stochTraj_succ A B x₀ w u (Nat.zero_le t) ω,
        _hu t ω, AK, add_mulVec, mulVec_mulVec]
    have hmean : meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) := by
      rw [e, hm, hym, add_zero]
    have hcov : covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W := by
      rw [e, hc, hyc]
    refine ⟨hmean, hcov, ?_⟩
    rw [(covMat_eq_secondMoment_sub _ (hxF (t + 1) ht)).1, (covMat_eq_secondMoment_sub _
      (hxF t ht.le)).1, hcov, hmean, vecMulVec_mulVec_self, Matrix.mul_add AK,
      Matrix.add_mul (AK * covMat (x t))]
    abel
  · have e : ∀ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω) =
        x t ω ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t ω) := fun ω => by
      rw [_hu t ω]; exact feedback_stage Q R K _
    simp_rw [e]
    have hs : (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
        lqr_transpose_of_psd hQ, lqr_transpose_of_psd hR.posSemidef, Matrix.mul_assoc]
    exact (expectation_quadratic_trace (x t) (hxF t ht) _ hs).1

/-- `l23:pro:feedback` (part: steady) If `A_K` is Schur, then `M(t) → Σ_ss^K`, the unique solution
of `Σ = A_KΣA_Kᵀ + W`, and the expected stage cost converges to `Tr((Q + KᵀRK)Σ_ss^K)`.
DECISION: on the infinite horizon (`∀ N, IsLinStochSystem N …`). -/
private theorem stochSystem_feedback_steady [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (_hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = AK * SK * AKᵀ + W ∧
      (∀ S, S = AK * S * AKᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (x t)) atTop (𝓝 SK) ∧
      Tendsto (fun t => ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
        (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) := by
  intro x AK
  obtain ⟨hP, hStein, huniq, -⟩ := stein_series _hK (_hsys 0).1
  have hMt : Tendsto (fun t => secondMomentMat (x t)) atTop
      (𝓝 (∑' j : ℕ, AK ^ j * W * AKᵀ ^ j)) := by
    have hM : ∀ t, secondMomentMat (x t) = AK ^ t * secondMomentMat (x 0) * AKᵀ ^ t +
        ∑ j ∈ Finset.range t, AK ^ j * W * AKᵀ ^ j := fun t =>
      stein_recursion_closed (F := AK) (W := W) (X := fun t => secondMomentMat (x t)) (T := t)
        (fun s _ => ((stochSystem_feedback_covariance A B (s + 1) W μ₀ S₀ x₀ w (_hsys (s + 1)) K
          u _hu).1 s (Nat.lt_succ_self s)).2.2) t le_rfl
    have h := (tendsto_pow_conj_zero _hK (secondMomentMat (x 0))).add hP.tendsto_sum_nat
    rw [zero_add] at h
    exact h.congr fun t => (hM t).symm
  refine ⟨_, hStein, huniq, hMt, ?_⟩
  · have hc : ∀ t, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := fun t =>
      (stochSystem_feedback_covariance A B t W μ₀ S₀ x₀ w (_hsys t) K u _hu).2 Q R _hQ _hR t
        le_rfl
    simp_rw [hc]
    exact ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto _).comp hMt

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:policy): a nonanticipative input is a measurable function of
the state history `x(0), …, x(t)`. -/
theorem stateHist_of_nonanticipative (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N : ℕ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hu : ∀ t, 0 ≤ t → t < N → ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) :
    ∀ t < N, ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω) := by
  suffices h : ∀ T, ∀ s < T, s < N → ∃ ψ : (Fin (s + 1) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u s ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω) from
    fun t ht => h (t + 1) t (Nat.lt_succ_self t) ht
  intro T
  induction T with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs hsN
    rcases Nat.lt_or_ge s t with hst | hst
    · exact ih s hst hsN
    obtain rfl : s = t := by omega
    choose g hg hgeq using ih
    obtain ⟨ψ, hψ, hψeq⟩ := hu s (Nat.zero_le s) hsN
    refine ⟨fun X => ψ (X 0, fun i : Fin (s - 0) => X ⟨i + 1, by omega⟩ - A *ᵥ X ⟨i, by omega⟩ -
      B *ᵥ g i (by omega) (by omega) (fun j : Fin (i + 1) => X ⟨j, by omega⟩)), ?_, fun ω => ?_⟩
    · refine hψ.comp ((measurable_pi_apply _).prodMk (Measurable.of_eval fun i => ?_))
      have hmv : ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ), Measurable fun v : Fin k → ℝ => M *ᵥ v :=
        fun M => (continuous_const.matrix_mulVec continuous_id).measurable
      exact ((measurable_pi_apply _).sub ((hmv A).comp (measurable_pi_apply _))).sub
        ((hmv B).comp ((hg i _ _).comp (Measurable.of_eval fun j => measurable_pi_apply _)))
    · rw [hψeq ω]
      congr 1
      refine Prod.ext rfl ?_
      funext i
      have h1 := stochTraj_succ A B x₀ w u (Nat.zero_le (i : ℕ)) ω
      rw [hgeq i (by omega) (by omega) ω] at h1
      simp only [zero_add]
      rw [h1]
      change w i ω = A *ᵥ stochTraj A B 0 x₀ w u i ω +
        B *ᵥ g i _ _ (fun j : Fin (i + 1) => stochTraj A B 0 x₀ w u j ω) + w i ω -
        A *ᵥ stochTraj A B 0 x₀ w u i ω -
        B *ᵥ g i _ _ (fun j : Fin (i + 1) => stochTraj A B 0 x₀ w u j ω)
      abel

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:policy): a measurable function of the state history is
nonanticipative. -/
theorem nonanticipative_of_stateHist (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N : ℕ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hu : ∀ t < N, ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) :
    ∀ t, 0 ≤ t → t < N → ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω) := by
  suffices h : ∀ T, ∀ s < T, s < N → ∃ ψ : (Fin n → ℝ) × (Fin (s - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u s ω = ψ (x₀ ω, fun i => w (0 + i) ω) from
    fun t _ ht => h (t + 1) t (Nat.lt_succ_self t) ht
  intro T
  induction T with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs hsN
    rcases Nat.lt_or_ge s t with hst | hst
    · exact ih s hst hsN
    obtain rfl : s = t := by omega
    have hdet := stochTraj_noiseDet A B (N := s) x₀ w u
      (fun j _ hj => ih j hj (by omega))
    choose φ hφ hφeq using hdet
    obtain ⟨ψ, hψ, hψeq⟩ := hu s hsN
    refine ⟨fun v => ψ (fun j : Fin (s + 1) => φ j (Nat.zero_le _) (by omega)
      (v.1, fun i : Fin (j - 0) => v.2 ⟨i, by omega⟩)), ?_, fun ω => ?_⟩
    · exact hψ.comp (Measurable.of_eval fun j => (hφ j _ _).comp (measurable_fst.prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)))
    · rw [hψeq ω]
      congr 1
      funext j
      exact hφeq j _ _ ω

/-- `l23:def:policy` Information patterns: (i) state feedback `u(t) = π_t(x(t))`; (ii)
nonanticipative `u(t) = ψ_t(x(0), w(0), …, w(t-1))`, equivalently a function of
`x(0), …, x(t)`; (iii) open-loop `u(t) = ψ_t(x(0))`; (iv) prescient, a function of
`x(0), w(0), …, w(N-1)`; each `u(t)` must have finite second moments.
DECISION: the `IsStateFeedbackInput`, `IsNonanticipativeInput`, `IsOpenLoopInput`,
`IsPrescientInput` (measurable laws), stated as unfoldings; the equivalence in (ii) is stated for
the system's states; the names (policy, control law) are not formalized. -/
private theorem stochPolicy_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Ω → Fin m → ℝ) :
    (IsStateFeedbackInput A B 0 N x₀ w u ↔ ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      (∀ t, Measurable (π t)) ∧ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
        ∀ ω, u t ω = π t (stochTraj A B 0 x₀ w u t ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) ∧
    (IsOpenLoopInput N x₀ u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)) ∧
    (IsPrescientInput N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)) := by
  refine ⟨Iff.rfl, Iff.rfl, ⟨fun h t ht => ⟨(h t (Nat.zero_le t) ht).1,
    stateHist_of_nonanticipative A B (fun s _ hs => (h s (Nat.zero_le s) hs).2) t ht⟩,
    fun h t _ ht => ⟨(h t ht).1, nonanticipative_of_stateHist A B (fun s hs => (h s hs).2) t
      (Nat.zero_le t) ht⟩⟩, Iff.rfl, Iff.rfl⟩

/-- `l23:def:value` `V_t(z)`, the least expected cost-to-go from the deterministic `x(t) = z` over
nonanticipative inputs from time `t` on, `u(j) = ψ_j(w(t), …, w(j-1))`; in particular
`V_N(z) = zᵀQ_f z`.
DECISION: the `lqsValue` (stated: its unfolding). -/
private theorem lqsValue_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (w : ℕ → Ω → Fin n → ℝ) :
    (∀ t z, lqsValue A B Q R Qf N w t z =
      sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
        J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}) ∧
    ∀ z, lqsValue A B Q R Qf N w N z = z ⬝ᵥ (Qf *ᵥ z) := by
  refine ⟨fun _ _ => rfl, fun z => ?_⟩
  have : {J | ∃ u, IsNonanticipativeInput N N (fun _ => z) w u ∧
      J = stochCost Q R Qf N N (stochTraj A B N (fun _ => z) w u) u} = {z ⬝ᵥ (Qf *ᵥ z)} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hc : ∀ u : ℕ → Ω → Fin m → ℝ,
        stochCost Q R Qf N N (stochTraj A B N (fun _ => z) w u) u = z ⬝ᵥ (Qf *ᵥ z) := by
      intro u
      simp [stochCost, lqrCost, stochTraj_of_le A B (fun _ => z) w u le_rfl]
    constructor
    · rintro ⟨u, -, rfl⟩; exact hc u
    · rintro rfl
      exact ⟨fun _ _ => 0, fun j h1 h2 => absurd h2 (by omega), (hc _).symm⟩
  rw [lqsValue, this, csInf_singleton]

/-- One step through the noise: for `P = Pᵀ`, `c ∈ ℝ` and a random vector `w` with finite second
moments, mean `0` (`meanVec`) and covariance `W` (`covMat`),
`E[(y + w)ᵀP(y + w) + c] = yᵀPy + Tr(WP) + c` for every `y ∈ ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.9. -/
@[blueprint "thm:expectation-quadratic-onestep"
  (title := "One step through the noise")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $w : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}), mean zero (\cref{def:meanVec})
    and covariance $W$ (\cref{def:covMat}), and let
    $P = P^{\mathsf{T}} \in \mathbb{R}^{n\times n}$ and $c \in \mathbb{R}$. Then for every
    $y \in \mathbb{R}^n$,
    \[
    \mathbb{E}\bigl[(y + w)^{\mathsf{T}} P(y + w) + c\bigr] = y^{\mathsf{T}} Py +
    \operatorname{tr}(WP) + c .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.9.
  -/)
  (proof := /-- Expanding, $(y + w)^{\mathsf{T}} P(y + w) = y^{\mathsf{T}} Py +
    2(Py)^{\mathsf{T}} w + w^{\mathsf{T}} Pw$, using $P = P^{\mathsf{T}}$; each term is
    integrable since $w$ has finite second moments. The first term is deterministic; the second
    has expectation $2(Py)^{\mathsf{T}}\mathbb{E}[w] = 0$; the third has expectation
    $\operatorname{tr}(PW) = \operatorname{tr}(WP)$ by
    \cref{thm:integral-dotProduct-mulVec-eq-trace-mul-covMat}. -/)]
theorem expectation_quadratic_onestep [IsProbabilityMeasure (volume : Measure Ω)]
    (w : Ω → Fin n → ℝ)
    (_hw : HasFiniteSecondMoments w) (_hμ : meanVec w = 0) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : covMat w = W) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) (c : ℝ) :
    ∀ y : Fin n → ℝ, ∫ ω, ((y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c) =
      y ⬝ᵥ (P *ᵥ y) + trace (W * P) + c := by
  intro y
  have e : ∀ ω, (y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c =
      (y ⬝ᵥ (P *ᵥ y) + c) + (2 * ((P *ᵥ y) ⬝ᵥ w ω) + w ω ⬝ᵥ (P *ᵥ w ω)) := fun ω => by
    have hsw : y ⬝ᵥ (P *ᵥ w ω) = (P *ᵥ y) ⬝ᵥ w ω := by
      rw [lqr_dot_swap, _hP, dotProduct_comm]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw,
      dotProduct_comm (w ω) (P *ᵥ y)]
    ring
  simp_rw [e]
  have i1 : Integrable fun ω => (P *ᵥ y) ⬝ᵥ w ω := by
    simpa using (hasFiniteSecondMoments_const (Ω := Ω) (P *ᵥ y)).integrable_bilin _hw 1
  have i2 : Integrable fun ω => w ω ⬝ᵥ (P *ᵥ w ω) := _hw.integrable_bilin _hw P
  have i3 : Integrable fun ω => 2 * ((P *ᵥ y) ⬝ᵥ w ω) := i1.const_mul 2
  have i4 : Integrable fun ω => 2 * ((P *ᵥ y) ⬝ᵥ w ω) + w ω ⬝ᵥ (P *ᵥ w ω) := i3.add i2
  rw [MeasureTheory.integral_add (integrable_const _) i4,
    MeasureTheory.integral_add i3 i2, MeasureTheory.integral_const_mul,
    meanVec_dot _hw, _hμ, integral_quad_noise _hw _hμ _hW _hP]
  simp; ring

/-- `l23:lem:square` For `P' = P'ᵀ ≥ 0`, `S = R + BᵀP'B` (so `S > 0`), `K = -S⁻¹BᵀP'A` and
`P = Q + AᵀP'A - AᵀP'BS⁻¹BᵀP'A`: for all `z`, `v`,
`zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv) = zᵀPz + (v - Kz)ᵀS(v - Kz)`; so the left side is minimized
uniquely at `v = Kz`, with minimum `zᵀPz`, and `P = Pᵀ ≥ 0`.
DECISION: the chapter's weights `Q ≥ 0`, `R > 0`; `K` and `P` are also stated to be the approved
`lqrGain A B R P'` and `riccatiStep A B Q R P'`. -/
private theorem riccatiStep_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (_hP' : P'.PosSemidef) :
    let S := R + Bᵀ * P' * B
    let K := -(S⁻¹ * Bᵀ * P' * A)
    let P := Q + Aᵀ * P' * A - Aᵀ * P' * B * S⁻¹ * Bᵀ * P' * A
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    S.PosDef ∧
    (∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z))) ∧
    (∀ z, L z (K *ᵥ z) = z ⬝ᵥ (P *ᵥ z)) ∧ (∀ z v, v ≠ K *ᵥ z → z ⬝ᵥ (P *ᵥ z) < L z v) ∧
    P.PosSemidef ∧ K = lqrGain A B R P' ∧ P = riccatiStep A B Q R P' := by
  intro S K P L
  have hS : S.PosDef := _hR.add_posSemidef (lqr_psd_conj _hP' B)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hK : K = lqrGain A B R P' := rfl
  have hP : P = riccatiStep A B Q R P' := rfl
  have hL : ∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := fun z v =>
    lqr_step_identity A B Q R P' (lqr_transpose_of_psd _hR.posSemidef)
      (lqr_transpose_of_psd _hP') hu z v
  refine ⟨hS, hL, fun z => by rw [hL]; simp, fun z v hv => ?_, ?_, hK, hP⟩
  · rw [hL]
    have : 0 < (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := by
      have := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hv)
      simpa using this
    linarith
  · rw [hP, (riccatiStep_eq_gain A B Q R P' hu).2.2]
    exact (_hQ.add (lqr_psd_conj _hR.posSemidef _)).add (lqr_psd_conj _hP' _)

/-- `l23:lem:noisysquare` With `P_t`, `K_t` of l20:thm:riccati (`P_N = Q_f`),
`S_t = R + BᵀP_{t+1}B`, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})` (the sum of `Tr(WP_j)`,
`j = t+1, …, N`): for every nonanticipative input from time `t` and deterministic `x(t) = z`,
`E[∑_{j=t}^{N-1} (xᵀQx + uᵀRu) + x(N)ᵀQ_f x(N)]`
`= zᵀP_tz + c_t + E[∑_{j=t}^{N-1} (u - K_jx)ᵀS_j(u - K_jx)]`.
The same holds from a random `x(t)` independent of `w(t), …, w(N-1)`, with `E[x(t)ᵀP_tx(t)]`.
DECISION: under the system's noise hypotheses and the chapter's weights; `P_t` is the approved
`riccatiSeq`, `K_t` the approved `lqrGain A B R P_{t+1}`; the random `x(t)` has finite second
moments and the inputs are nonanticipative from `(t, x(t))`. -/
private theorem lqs_noisy_completion_of_squares [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    c N = 0 ∧ (∀ t < N, c t = c (t + 1) + trace (W * P (t + 1))) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsNonanticipativeInput t N (fun _ => z) w u →
      let x := stochTraj A B t (fun _ => z) w u
      stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))) ∧
    ∀ t ≤ N, ∀ (ξ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      IsNonanticipativeInput t N ξ w u →
      let x := stochTraj A B t ξ w u
      stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) := by
  intro P K S c
  refine ⟨by simp [c], fun t ht => ?_, fun t ht z u hu => ?_,
    fun t ht ξ u hξ hind hu => lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu⟩
  · simp only [c]
    rw [← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)),
      ← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)), Finset.sum_eq_sum_Ico_succ_bot ht]
    ring
  · have := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _) hu
    simpa using this

/-- `l23:thm:solution` With `P_N = Q_f`, `S_t`, `K_t`, `P_t` the Riccati recursion and gains of
l20:thm:riccati, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})`: (i) `V_t(z) = zᵀP_tz + c_t`,
`t = 0, …, N`; (ii) `u(t) = K_tx(t)` is optimal from every state at every time, and any optimal
nonanticipative input has `u(t) = K_tx(t)` with probability one for each `t`; (iii)
`J⋆ = E[x(0)ᵀP_0x(0)] + c_0 = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t)`, `X = E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`.
DECISION: `P_t`, `K_t` as in `noisysquare`; "optimal from every state at every time" is: from
every `(t, z)` (value `V_t(z)`) and from `x(0)` (value `J⋆`), every input following `K_t x(t)`
along its own states is nonanticipative and attains the optimum; "any optimal input" is one from
`x(0)` attaining `J⋆`; certainty equivalence (the gains do not involve `W`, `μ₀`, `Σ₀`) is the
form of `K_t`. -/
private theorem lqs_riccati_solution [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w)
    (∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      IsNonanticipativeInput t N (fun _ => z) w u ∧
        stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u =
          lqsValue A B Q R Qf N w t z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      IsNonanticipativeInput 0 N x₀ w u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω) ∧
    Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 ∧
    (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) ∧
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ := by
  intro P K c Jstar
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hSpd : ∀ j < N, (R + Bᵀ * P (j + 1) * B).PosDef := fun j hj =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
      _hQf hj
  -- the decomposition, its lower bound and the feedback that attains it
  have claim : ∀ t ≤ N, ∀ ξ : Ω → Fin n → ℝ, HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      (∀ u, IsNonanticipativeInput t N ξ w u →
        (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t ≤ stochCost Q R Qf t N (stochTraj A B t ξ w u) u) ∧
      (∀ u, (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t ξ w u j ω) →
        IsNonanticipativeInput t N ξ w u ∧
          stochCost Q R Qf t N (stochTraj A B t ξ w u) u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t) := by
    intro t ht ξ hξ hind
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu
      dsimp only at h
      rw [h]
      have : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj =>
          lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
      linarith
    · have hna := feedback_isNonanticipative A B hξ hw hu
      refine ⟨hna, ?_⟩
      have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hna
      dsimp only at h
      rw [h]
      have : ∀ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) = 0 :=
        fun ω => Finset.sum_eq_zero fun j hj => by
          have hj := Finset.mem_Ico.1 hj
          rw [hu j hj.1 hj.2 ω]; simp [K]
      rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ)) (Eventually.of_forall this),
        MeasureTheory.integral_zero, add_zero]
  -- the value function
  have hV : ∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t := by
    intro t ht z
    obtain ⟨hlow, hatt⟩ := claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)
    obtain ⟨u, hu⟩ := exists_feedback_input A B t (fun _ => z) w K
    obtain ⟨hna, hcost⟩ := hatt u fun j _ _ ω => hu j ω
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hlow hcost
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow u' hu'
  -- from x(0)
  obtain ⟨hlow0, hatt0⟩ := claim 0 (Nat.zero_le N) x₀ _hsys.2.2.1 _hsys.indepFun_init
  have hJ : Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 := by
    obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
    obtain ⟨hna, hcost⟩ := hatt0 u fun j _ _ ω => hu j ω
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow0 u' hu'
  refine ⟨hV, fun t ht z u hu => ?_, fun u hu => ?_, fun u hu hcost => ?_, hJ, ?_, ?_⟩
  · obtain ⟨hna, hcost⟩ := (claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)).2 u hu
    refine ⟨hna, ?_⟩
    rw [hcost, hV t ht z]; simp
  · obtain ⟨hna, hcost⟩ := hatt0 u fun j _ hj ω => hu j hj ω
    exact ⟨hna, by rw [hcost, hJ]⟩
  · have hx0 := _hsys.2.2.1
    have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys (Nat.zero_le N) hx0 _hsys.indepFun_init hu
    dsimp only at h
    rw [hJ] at hcost
    have hxF : ∀ j ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u j) :=
      stochTraj_hasFiniteSecondMoments A B hx0 hw fun j h1 h2 => (hu j h1 h2).1
    set f : Ω → ℝ := fun ω => ∑ j ∈ Finset.Ico 0 N,
      (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
        ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) with hf
    have hI : ∫ ω, f ω = 0 := by linarith
    have hfi : Integrable f := integrable_finsetSum _ fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      have h1 : HasFiniteSecondMoments fun ω => u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω :=
        (hu j hj.1 hj.2).1.subVec ((hxF j hj.2.le).matMulVec _)
      exact h1.integrable_bilin h1 _
    have hnn : ∀ ω, ∀ j ∈ Finset.Ico 0 N, 0 ≤
        (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
      fun ω j hj => lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => Finset.sum_nonneg (hnn ω)) hfi).1 hI
    intro t ht
    filter_upwards [hae] with ω hω
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn ω)).1 hω t
      (Finset.mem_Ico.2 ⟨Nat.zero_le t, ht⟩)
    exact sub_eq_zero.1 ((lqr_res_eq_zero (hSpd t ht) _).1 h0)
  · rw [(expectation_quadratic_trace x₀ _hsys.2.2.1 (P 0) (lqr_transpose_of_psd
      (riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
        _hQf 0 (Nat.zero_le N)))).1, trace_mul_comm]
    congr 1
  · exact (covMat_eq_secondMoment_sub x₀ _hsys.2.2.1).1.trans
      (by rw [_hsys.2.2.2.2.1, _hsys.2.2.2.1])

/-- `l23:def:problem` For weights `Q, Q_f ≥ 0`, `R > 0`, the expected cost of an input is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)]`; the LQ stochastic control problem is to
minimize `J` over nonanticipative inputs, equivalently state-feedback policies; `J⋆` is the
minimum value.
DECISION: `J` is the `stochCost` (stated: its unfolding), `J⋆` the `lqsMinCost`
over `IsNonanticipativeInput 0 N x₀ w`; "equivalently the state-feedback policy" is stated: the
infimum over state-feedback inputs is the same. -/
private theorem lqsProblem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      sInf {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) := by
  refine ⟨fun u => by simp only [stochCost, lqrCost, Finset.range_eq_Ico], rfl, ?_⟩
  obtain ⟨-, -, hatt, -⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys
  set K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R
    (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1))
  obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
  obtain ⟨hna, hcost⟩ := hatt u fun j _ ω => hu j ω
  have hbdd : BddBelow {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
      J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨u, ⟨fun t => fun z => K t *ᵥ z, fun t => by fun_prop,
    fun t _ ht => ⟨(hna t (Nat.zero_le t) ht).1, hu t⟩⟩, hcost.symm⟩, ?_⟩
  rintro J ⟨u', ⟨π, hπ, hu'⟩, rfl⟩
  have hna' := stateFeedback_isNonanticipative A B hπ (fun j h1 h2 => (hu' j h1 h2).1)
    fun j h1 h2 => (hu' j h1 h2).2
  exact csInf_le hbdd ⟨u', hna', rfl⟩

/-- `l23:thm:bellman` For `t = N-1, …, 0` and every `z`,
`V_t(z) = zᵀQz + inf_v (vᵀRv + E[V_{t+1}(Az + Bv + w(t))])`, the expectation over `w(t)` alone;
the infimum is attained, and the state-feedback policy whose law `π_t(z)` is the minimizer attains
`V_t(z)` from every `(t, z)`.
DECISION: under the system's noise hypotheses; the infimum is `⨅ v`; "the minimizer" is a
measurable selection `π` of minimizers (stated to exist); "attains from every `(t, z)`" is: every
input that follows `π` along its own states from `(t, z)` is nonanticipative and has cost
`V_t(z)`. -/
private theorem lqsValue_bellman [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let V := lqsValue A B Q R Qf N w
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v =>
      v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) + ⨅ v, G t z v) ∧
    (∀ t < N, ∀ z, ∃ v, G t z v = ⨅ v', G t z v') ∧
    ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
      (∀ t < N, ∀ z, G t z (π t z) = ⨅ v, G t z v) ∧
      ∀ t ≤ N, ∀ z (u : ℕ → Ω → Fin m → ℝ),
        (∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t (fun _ => z) w u j ω)) →
        IsNonanticipativeInput t N (fun _ => z) w u ∧
          stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = V t z := by
  intro V G
  obtain ⟨hV, hfb, -⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys
  obtain ⟨-, hc, -⟩ := lqs_noisy_completion_of_squares A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w
    _hsys
  set P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N with hPdef
  have hPsd : ∀ j ≤ N, (P j).PosSemidef := fun j hj =>
    riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
      _hQf j hj
  -- `G` in closed form
  have hG : ∀ t < N, ∀ z v, G t z v = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
      (v - lqrGain A B R (P (t + 1)) *ᵥ z) ⬝ᵥ
        ((R + Bᵀ * P (t + 1) * B) *ᵥ (v - lqrGain A B R (P (t + 1)) *ᵥ z)) +
      trace (W * P (t + 1)) + ∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j) := by
    intro t ht z v
    have hw := _hsys.2.1 t ht
    have e1 : ∀ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω) =
        (A *ᵥ z + B *ᵥ v + w t ω) ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v + w t ω)) +
          ∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j) := fun ω => hV (t + 1) ht _
    have e2 := expectation_quadratic_onestep (w t) hw.1 hw.2.1 W hw.2.2 (P (t + 1))
      (lqr_transpose_of_psd (hPsd (t + 1) ht)) (∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j))
      (A *ᵥ z + B *ᵥ v)
    have e3 := (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1))
      (hPsd (t + 1) ht)).2.1 z v
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
    simp only [G]
    simp_rw [e1]
    rw [e2, hPt]
    simp only [riccatiStep, lqrGain] at e3 ⊢
    linear_combination e3
  have hmin : ∀ t < N, ∀ z, ⨅ v, G t z v = G t z (lqrGain A B R (P (t + 1)) *ᵥ z) := by
    intro t ht z
    refine ciInf_eq_of_le _ fun v => ?_
    rw [hG t ht, hG t ht]
    have := lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
      (fun _ => _hQ) (fun _ => _hR) _hQf ht) (v - lqrGain A B R (P (t + 1)) *ᵥ z)
    simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero]
    linarith
  refine ⟨fun t ht z => ?_, fun t ht z => ⟨_, (hmin t ht z).symm⟩,
    fun t z => lqrGain A B R (P (t + 1)) *ᵥ z, fun t => by fun_prop,
    fun t ht z => (hmin t ht z).symm, fun t ht z u hu => hfb t ht z u hu⟩
  rw [hmin t ht z, hG t ht]
  change lqsValue A B Q R Qf N w t z = _
  rw [hV t ht.le, hc t ht]
  simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero]
  ring

/-- `l23:def:average` On the infinite horizon, with `Q ≥ 0`, `R > 0`, the average cost of a
nonanticipative input is `J_av = limsup_N (1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]`; the
average-cost problem is to minimize it over such inputs.
DECISION: the `avgCost` (`EReal`; stated: its unfolding); the infinite horizon is
`∀ N, IsLinStochSystem N …` and nonanticipative is `∀ N, IsNonanticipativeInput 0 N x₀ w u`; the
problem is a name. -/
private theorem avgCost_spec (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    avgCost Q R x u = limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
      (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop := by
  rfl

/-- Dual trace identity: for Schur `F`, symmetric `W` and `Q̃`, and any `Σ`, `P` with
`Σ = FΣFᵀ + W` and `P = FᵀPF + Q̃`, `Tr(Q̃Σ) = Tr(WP)`. The Schur hypothesis is not used:
it only makes `Σ` and `P` the unique solutions.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.3. -/
@[blueprint "thm:stein-dual-trace"
  (title := "Dual trace identity")
  (latexEnv := "lemma")
  (statement := /-- Let $F \in \mathbb{R}^{n\times n}$ be Schur (\cref{def:stability-isSchur}),
    let $W = W^{\mathsf{T}}$ and $\tilde Q = \tilde Q^{\mathsf{T}}$ in $\mathbb{R}^{n\times n}$,
    and let $\Sigma, P \in \mathbb{R}^{n\times n}$ satisfy
    \[
    \Sigma = F\Sigma F^{\mathsf{T}} + W, \qquad P = F^{\mathsf{T}} PF + \tilde Q .
    \]
    Then $\operatorname{tr}(\tilde Q\Sigma) = \operatorname{tr}(WP)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.3.
  -/)
  (proof := /-- Substituting $\tilde Q = P - F^{\mathsf{T}} PF$ and $W = \Sigma - F\Sigma
    F^{\mathsf{T}}$ and using the cyclic property of the trace,
    \[
    \operatorname{tr}(\tilde Q\Sigma) = \operatorname{tr}(P\Sigma) -
    \operatorname{tr}(F^{\mathsf{T}} PF\Sigma) = \operatorname{tr}(\Sigma P) -
    \operatorname{tr}(F\Sigma F^{\mathsf{T}} P) = \operatorname{tr}(WP) .
    \] -/)]
theorem stein_dual_trace (F : Matrix (Fin n) (Fin n) ℝ) (_hF : IsSchur F)
    (W Qt : Matrix (Fin n) (Fin n) ℝ)
    (_hW : Wᵀ = W) (_hQt : Qtᵀ = Qt) (S P : Matrix (Fin n) (Fin n) ℝ) (_hS : S = F * S * Fᵀ + W)
    (_hP : P = Fᵀ * P * F + Qt) :
    trace (Qt * S) = trace (W * P) := by
  have hQ : Qt = P - Fᵀ * P * F := by rw [_hP]; abel_nf; rw [← _hP]; abel
  have hW : W = S - F * S * Fᵀ := by rw [_hS]; abel_nf; rw [← _hS]; abel
  rw [hQ, hW, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub]
  have h1 : trace (Fᵀ * P * F * S) = trace (F * S * Fᵀ * P) :=
    calc trace (Fᵀ * P * F * S) = trace (Fᵀ * (P * F * S)) := by simp only [Matrix.mul_assoc]
      _ = trace ((P * F * S) * Fᵀ) := trace_mul_comm _ _
      _ = trace (P * (F * S * Fᵀ)) := by simp only [Matrix.mul_assoc]
      _ = trace ((F * S * Fᵀ) * P) := trace_mul_comm _ _
  rw [trace_mul_comm P S, h1]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): the state is the noiseless state plus the noise
response, `x(t) = x̄(t) + e(t)`. -/
theorem stochTraj_superpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    stochTraj A B 0 x₀ w u t ω = stochTraj A B 0 x₀ (fun _ _ => 0) u t ω +
      stochTraj A B 0 (fun _ => 0) w (fun _ _ => 0) t ω := by
  induction t with
  | zero => simp [stochTraj]
  | succ t ih =>
    rw [stochTraj_succ A B _ _ _ (Nat.zero_le t), stochTraj_succ A B _ _ _ (Nat.zero_le t),
      stochTraj_succ A B _ _ _ (Nat.zero_le t), ih, mulVec_add, mulVec_zero]
    abel

/-- Helper (no book label, l23:pro:openloop): the noise alone, from `x(0) = 0`, is a linear
stochastic system with `μ₀ = 0`, `Σ₀ = 0`. -/
theorem IsLinStochSystem.zero_start [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    IsLinStochSystem N W 0 0 (fun _ => 0) w := by
  have hW : iIndepFun (fun k : Fin N => w k) := by
    have h := hsys.2.2.2.2.2.precomp (g := Fin.succ) (Fin.succ_injective N)
    convert h using 1
    funext k; rw [Fin.cons_succ]
  refine ⟨hsys.1, hsys.2.1, hasFiniteSecondMoments_const 0, by funext i; simp [meanVec], ?_,
    iIndepFun_cons _ _ aemeasurable_const (fun k => AEMeasurable.of_eval fun i =>
      ((hsys.2.1 k k.2).1 i).aestronglyMeasurable.aemeasurable) (indepFun_const_left _ _) hW⟩
  ext i j; simp [covMat, meanVec]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): `(a + b)ᵀM(a + b) = aᵀMa + 2bᵀMa + bᵀMb`, `M = Mᵀ`. -/
theorem quad_add_sym {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (a b : Fin n → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hsw : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by rw [lqr_dot_swap, hM]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw]; ring

/-- Helper (no book label, l23:pro:openloop): the expected LQ cost of a path with states and inputs
of finite second moments is finite. -/
theorem integrable_lqrCost {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {t N : ℕ} {x : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hx : ∀ j ≤ N, HasFiniteSecondMoments (x j)) (hu : ∀ j < N, HasFiniteSecondMoments (u j)) :
    Integrable fun ω => lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω)
      (fun j => u j ω) := by
  unfold lqrCost
  refine (integrable_finsetSum _ fun j hj => ?_).add
    ((hx N le_rfl).integrable_bilin (hx N le_rfl) _)
  have hj := (Finset.mem_Ico.1 hj).2
  exact ((hx j hj.le).integrable_bilin (hx j hj.le) _).add ((hu j hj).integrable_bilin (hu j hj) _)

/-- Helper (no book label, l23:pro:openloop): the expected cost of an open-loop input is the
expected noiseless cost plus `∑_{t<N} Tr(QE_t) + Tr(Q_fE_N)`. -/
theorem lqs_openloop_decomp [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) {N : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) {u : ℕ → Ω → Fin m → ℝ}
    (hu : IsOpenLoopInput N x₀ u) :
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      (∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
        (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) u j ω) (fun j => u j ω)) +
      ((∑ t ∈ Finset.Ico 0 N, trace (Q * ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j)) +
        trace (Qf * ∑ j ∈ Finset.range N, A ^ j * W * Aᵀ ^ j)) := by
  set xb := stochTraj A B 0 x₀ (fun _ _ => 0) u with hxb
  set e := stochTraj A B 0 (fun _ => 0) w (fun _ _ => (0 : Fin m → ℝ)) with he
  set E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (hsys.2.1 j hj).1
  have huF : ∀ j < N, HasFiniteSecondMoments (u j) := fun j hj => (hu j hj).1
  have hxbF : ∀ t ≤ N, HasFiniteSecondMoments (xb t) :=
    stochTraj_hasFiniteSecondMoments A B hsys.2.2.1
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ hj => huF j hj
  have heF : ∀ t ≤ N, HasFiniteSecondMoments (e t) :=
    stochTraj_hasFiniteSecondMoments A B (hasFiniteSecondMoments_const 0) hw
      fun _ _ _ => hasFiniteSecondMoments_const 0
  have hprop := stochSystem_mean_cov_propagation A B N W 0 0 (fun _ => 0) w hsys.zero_start
    (fun _ => 0)
  have hem : ∀ t ≤ N, meanVec (e t) = 0 := fun t ht => by
    rw [((hprop.2.2.2.2) t ht).1]; simp
  have hec : ∀ t ≤ N, covMat (e t) = E t := fun t ht => by
    rw [((hprop.2.2.2.2) t ht).2]; simp [E]
  -- independence of the noiseless state and the noise response
  have hind : ∀ t ≤ N, IndepFun (e t) (xb t) := by
    intro t ht
    obtain ⟨φ, hφ, hxφ⟩ := stochTraj_noiseDet A B x₀ (fun _ _ => 0) u (fun j _ hj => by
      obtain ⟨-, ψ, hψ, hu'⟩ := hu j hj
      exact ⟨fun v => ψ v.1, hψ.comp measurable_fst, hu'⟩) t (Nat.zero_le t) ht
    obtain ⟨φ', hφ', heφ⟩ := stochTraj_noiseDet A B (fun _ => (0 : Fin n → ℝ)) w
      (fun _ _ => (0 : Fin m → ℝ)) (fun j _ _ => ⟨fun _ => 0, measurable_const, fun _ => rfl⟩)
      t (Nat.zero_le t) ht
    have g1 : Measurable fun z : Fin n → ℝ => φ (z, fun _ => 0) :=
      hφ.comp (measurable_id.prodMk measurable_const)
    have g2 : Measurable fun v : Fin (N - 0) → Fin n → ℝ =>
        φ' (0, fun i : Fin (t - 0) => v ⟨i, by omega⟩) :=
      hφ'.comp (measurable_const.prodMk (Measurable.of_eval fun i => measurable_pi_apply _))
    have := (hsys.indepFun_init.comp g1 g2).symm
    convert this using 1
    · funext ω; exact heφ ω
    · funext ω; exact hxφ ω
  -- the pathwise decomposition
  have hQs := lqr_transpose_of_psd hQ
  have hQfs := lqr_transpose_of_psd hQf
  set nt : ℕ → Ω → ℝ := fun t ω => 2 * (e t ω ⬝ᵥ (Q *ᵥ xb t ω)) + e t ω ⬝ᵥ (Q *ᵥ e t ω)
  set nN : Ω → ℝ := fun ω => 2 * (e N ω ⬝ᵥ (Qf *ᵥ xb N ω)) + e N ω ⬝ᵥ (Qf *ᵥ e N ω)
  have hpath : ∀ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
      (fun j => stochTraj A B 0 x₀ w u j ω) (fun j => u j ω) =
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (fun j => xb j ω) (fun j => u j ω) +
        (∑ t ∈ Finset.Ico 0 N, nt t ω + nN ω) := by
    intro ω
    simp only [lqrCost, stochTraj_superpose A B x₀ w u _ ω, quad_add_sym hQs, quad_add_sym hQfs,
      nt, nN, xb, e, Finset.sum_add_distrib]
    ring
  have hnt : ∀ t ≤ N, Integrable (nt t) ∧ ∫ ω, nt t ω = trace (Q * E t) := by
    intro t ht
    have i1 := ((heF t ht).integrable_bilin (hxbF t ht) Q).const_mul 2
    have i2 := (heF t ht).integrable_bilin (heF t ht) Q
    refine ⟨i1.add i2, ?_⟩
    simp only [nt]
    rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (heF t ht) (hxbF t ht) (hind t ht) (hem t ht),
      integral_quad_noise (heF t ht) (hem t ht) (hec t ht) hQs, trace_mul_comm]
    ring
  have hnN : Integrable nN ∧ ∫ ω, nN ω = trace (Qf * E N) := by
    have i1 := ((heF N le_rfl).integrable_bilin (hxbF N le_rfl) Qf).const_mul 2
    have i2 := (heF N le_rfl).integrable_bilin (heF N le_rfl) Qf
    refine ⟨i1.add i2, ?_⟩
    simp only [nN]
    rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (heF N le_rfl) (hxbF N le_rfl) (hind N le_rfl)
        (hem N le_rfl),
      integral_quad_noise (heF N le_rfl) (hem N le_rfl) (hec N le_rfl) hQfs, trace_mul_comm]
    ring
  have iL := integrable_lqrCost (Q := Q) (R := R) (Qf := Qf) (t := 0) hxbF huF
  have isum : Integrable fun ω => ∑ t ∈ Finset.Ico 0 N, nt t ω :=
    integrable_finsetSum _ fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).1
  have isum2 : Integrable fun ω => ∑ t ∈ Finset.Ico 0 N, nt t ω + nN ω := isum.add hnN.1
  unfold stochCost
  simp_rw [hpath]
  rw [MeasureTheory.integral_add iL isum2, MeasureTheory.integral_add isum hnN.1,
    MeasureTheory.integral_finsetSum _ fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).1, hnN.2]
  congr 2
  exact Finset.sum_congr rfl fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).2

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): along the noiseless path, the deterministic cost is
`x(0)ᵀP₀x(0)` plus the nonnegative completion-of-squares residuals. -/
theorem noiseless_cost_riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (x₀ : Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let xb := stochTraj A B 0 x₀ (fun _ _ => 0) u
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (fun j => xb j ω) (fun j => u j ω) =
      x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) + ∑ j ∈ Finset.Ico 0 N,
        ((u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω))) ∧
      ∀ j < N, 0 ≤ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω)) := by
  intro P xb
  refine ⟨?_, fun j hj => lqr_res_nonneg
    (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ) (fun _ => hR) hQf
      hj) _⟩
  have h := lqrCost_noisy_riccati A B hQ hQf hR (Nat.zero_le N) (fun j => xb j ω)
    (fun j => u j ω) (fun _ => 0) (fun j hj _ => by
      simp only [xb, stochTraj_succ A B _ _ _ hj ω])
  simp only [zero_dotProduct, mulVec_zero, dotProduct_zero, mul_zero, add_zero] at h
  exact h

/-- `l23:thm:average` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
stabilizing DARE solution of l21:thm:stability, `K = -(R + BᵀPB)⁻¹BᵀPA`. (i) Every nonanticipative
input has `J_av ≥ Tr(WP)`; (ii) `u = Kx` has `J_av = Tr(WP)` and its running average converges;
(iii) the optimal average cost is `Tr(WP)`, independent of the distribution of `x(0)`, and the
optimal policy depends on neither `X` nor `W`.
DECISION: "the stabilizing DARE solution" is written out from approved pieces (`Pᵀ = P`,
`R + BᵀPB > 0`, `P = riccatiStep A B Q R P`, `A + B·lqrGain A B R P` Schur), not the Ch. 21
definitions; `K = lqrGain A B R P`; stabilizable / detectable are the approved discrete-time
notions; the system is on the infinite horizon; (iii) is the infimum of `avgCost` over
nonanticipative inputs; "independent of `x(0)`" and "depends on neither `X` nor `W`" are the form
of the statement (the value and `K` do not involve them). -/
private theorem lqs_average_cost_optimal [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (_hR : R.PosDef)
    (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B) (_hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hPsym : Pᵀ = P) (_hPd : (R + Bᵀ * P * B).PosDef)
    (_hP : P = riccatiStep A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let K := lqrGain A B R P
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P)))) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) := by
  intro K
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa using lqr_psd_conj (PosSemidef.one (n := Fin p) (R := ℝ)) C
  have hW : W.PosSemidef := (_hsys 0).1
  have hx₀ : HasFiniteSecondMoments x₀ := (_hsys 0).2.2.1
  have hw : ∀ N, ∀ j < N, HasFiniteSecondMoments (w j) := fun N j hj => ((_hsys N).2.1 j hj).1
  set Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0 with hPit
  -- the value iteration converges to `P`
  have hlim : Tendsto Pit atTop (𝓝 P) := by
    obtain ⟨P', hP', -⟩ := (riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB).2.2.2.2
    have := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P' hP').2.2.1 P
      ⟨⟨_hPsym, _hPd, _hP⟩, _hPs⟩
    rwa [this]
  have htr : Tendsto (fun k => trace (W * Pit k)) atTop (𝓝 (trace (W * P))) :=
    ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto P).comp hlim
  -- part 1: lower bound for every nonanticipative input
  have hlow : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    intro u hu
    have hb : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, trace (W * Pit k) ≤
        (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
      intro N
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      have hc := (lqs_noisy_completion_of_squares A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀
        w (_hsys N)).2.2.2 0 (Nat.zero_le N) x₀ u hx₀ (_hsys N).indepFun_init (hu N)
      dsimp only at hc
      rw [(lqsProblem_spec A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀ w (_hsys N)).1 u] at hc
      simp only [zero_mulVec, dotProduct_zero, add_zero] at hc
      rw [hc]
      have hPs : ∀ j ≤ N, (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N
          j).PosSemidef := riccatiSeq_posSemidef (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
      have h1 : 0 ≤ ∫ ω, x₀ ω ⬝ᵥ (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
          (fun _ => R) 0 N 0 *ᵥ x₀ ω) :=
        integral_nonneg fun ω => quad_nonneg (hPs 0 (Nat.zero_le N)) _
      have h3 : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico 0 N,
          (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N (j + 1) *
            B) *ᵥ (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj => lqr_res_nonneg
          (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
            (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
            (Finset.mem_Ico.1 hj).2) _
      have h2 : ∑ j ∈ Finset.Ioc 0 N, trace (W * riccatiSeq (fun _ => A) (fun _ => B)
          (fun _ => Q) (fun _ => R) 0 N j) = ∑ k ∈ Finset.range N, trace (W * Pit k) := by
        rw [← sum_Ico_succ_eq_sum_Ioc, ← Finset.range_eq_Ico, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [riccatiSeq_const_eq_iterate A B Q 0 R N j (N - 1 - j + 1) (by omega)]
      linarith
    have hh := htr.cesaro
    unfold avgCost
    rw [← (EReal.tendsto_coe.2 hh).limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun N => EReal.coe_le_coe_iff.2 (hb N))
  -- part 2: the stationary feedback attains it
  have hfb : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
    intro u hu
    have hna : ∀ N, IsNonanticipativeInput 0 N x₀ w u := fun N =>
      feedback_isNonanticipative A B (N := N) (G := fun _ => K) hx₀ (hw N)
        fun j _ _ ω => hu j ω
    have hxF : ∀ t, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t) := fun t =>
      stochTraj_hasFiniteSecondMoments A B hx₀ (hw t) (fun j h1 h2 => (hna t j h1 h2).1) t le_rfl
    have huF : ∀ t, HasFiniteSecondMoments (u t) := fun t =>
      (hna (t + 1) t (Nat.zero_le t) (Nat.lt_succ_self t)).1
    obtain ⟨SK, hSK, -, -, hcost⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w _hsys K _hPs u
      hu Q R hQ _hR
    have hL : trace ((Q + Kᵀ * R * K) * SK) = trace (W * P) := by
      refine stein_dual_trace (A + B * K) _hPs W (Q + Kᵀ * R * K) (lqr_transpose_of_psd hW) ?_
        SK P hSK ?_
      · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
          lqr_transpose_of_psd hQ, lqr_transpose_of_psd _hR.posSemidef, Matrix.mul_assoc]
      · rw [← add_assoc]; exact dare_joseph ⟨_hPsym, _hPd, _hP⟩
    rw [hL] at hcost
    have hsw : ∀ N : ℕ, (∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) = ∑ t ∈ Finset.range N, ∫ ω,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω)) := fun N =>
      MeasureTheory.integral_finsetSum _ fun t _ =>
        ((hxF t).integrable_bilin (hxF t) Q).add ((huF t).integrable_bilin (huF t) R)
    have hT : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
      simp_rw [hsw]; exact hcost.cesaro
    exact ⟨hna, (EReal.tendsto_coe.2 hT).limsup_eq, hT⟩
  obtain ⟨u₀, hu₀⟩ := exists_feedback_input A B 0 x₀ w (fun _ => K)
  obtain ⟨hna₀, havg₀, -⟩ := hfb u₀ hu₀
  exact ⟨hlow, hfb, le_antisymm (sInf_le ⟨u₀, hna₀, havg₀.symm⟩)
    (le_sInf fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu)⟩

/-- `l23:pro:ordering` For every instance of l23:def:problem, `J_pre ≤ J⋆ ≤ J_ol ≤ J_nc`.
DECISION: `J_pre`, `J⋆`, `J_ol` are the `lqsMinCost` over prescient, nonanticipative and
open-loop inputs (§23.5); `J_nc` is the cost of the zero input. -/
private theorem lqs_information_ordering [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsPrescientInput N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ≤
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) := by
  have hbdd : ∀ C : (ℕ → Ω → Fin m → ℝ) → Prop,
      BddBelow {J | ∃ u, C u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    fun C => ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  have hol0 : IsOpenLoopInput N x₀ (fun _ _ => (0 : Fin m → ℝ)) := fun t _ =>
    ⟨hasFiniteSecondMoments_const 0, fun _ => 0, measurable_const, fun _ => rfl⟩
  have hol : ∀ u : ℕ → Ω → Fin m → ℝ, IsOpenLoopInput N x₀ u → IsNonanticipativeInput 0 N x₀ w u :=
    fun u hu t _ ht => by
      obtain ⟨hF, ψ, hψ, hu⟩ := hu t ht
      exact ⟨hF, fun v : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) => ψ v.1,
        hψ.comp measurable_fst, hu⟩
  have hna : ∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      IsPrescientInput N x₀ w u :=
    fun u hu t ht => by
      obtain ⟨hF, ψ, hψ, hu⟩ := hu t (Nat.zero_le t) ht
      refine ⟨hF, fun v : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
        ψ (v.1, fun i => v.2 ⟨i, by omega⟩), hψ.comp
        (measurable_fst.prodMk (Measurable.of_eval fun i =>
          (measurable_pi_apply _).comp measurable_snd)), fun ω => ?_⟩
      rw [hu ω]; simp only [zero_add]
  refine ⟨csInf_le_csInf (hbdd _) ⟨_, _, hol _ hol0, rfl⟩ ?_,
    csInf_le_csInf (hbdd _) ⟨_, _, hol0, rfl⟩ ?_, csInf_le (hbdd _) ⟨_, hol0, rfl⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hna u hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hol u hu, rfl⟩

/-- `l23:pro:openloop` With `P_t`, `K_t` of l20:thm:riccati and `E_t = ∑_{j<t} AʲW(Aᵀ)ʲ` (the
covariance of the noise part `e(t)`, §23.5):
`J_ol = Tr(XP_0) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, attained by the certainty-equivalent
open-loop input `u(t) = K_t x̄(t)` (the deterministic LQR input from `x(0)`, noise set to its
mean); and `J_nc = Tr(XP_0^nc) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)` with `P_N^nc = Q_f`,
`P_t^nc = Q + AᵀP_{t+1}^ncA`.
DECISION: `x̄` is the noiseless trajectory `stochTraj A B 0 x₀ 0 u` (pathwise in `x(0)`); "attained
by" is: every input with `u(t) = K_t x̄(t)` along its own noiseless states is open-loop and has
expected cost `J_ol`; `P^nc` is `riccatiSeq` with `B = 0` (its recursion stated). -/
private theorem lqs_openloop_cost [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let Pnc := riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
      (fun _ => R) Qf N
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) = trace (X * P 0) + noise ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise) ∧
    Pnc N = Qf ∧ (∀ t < N, Pnc t = Q + Aᵀ * Pnc (t + 1) * A) ∧
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) =
      trace (X * Pnc 0) + noise := by
  intro P K E Pnc X noise
  have hx₀ : HasFiniteSecondMoments x₀ := _hsys.2.2.1
  have hnoise : (∑ t ∈ Finset.Ico 0 N, trace (Q * E t)) + trace (Qf * E N) = noise := by
    simp only [noise]
    congr 1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; simp [E]
  have key : ∀ u, IsOpenLoopInput N x₀ u → stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      (∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
        (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) u j ω) (fun j => u j ω)) + noise :=
    fun u hu => by rw [lqs_openloop_decomp A B _hQ _hQf _hsys hu, hnoise]
  have hxbF : ∀ u, IsOpenLoopInput N x₀ u →
      ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ (fun _ _ => 0) u t) :=
    fun u hu => stochTraj_hasFiniteSecondMoments A B hx₀
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ hj => (hu j hj).1
  have hP0s : (P 0)ᵀ = P 0 := lqr_transpose_of_psd
    (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf 0 (Nat.zero_le N))
  have hX : ∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) = trace (X * P 0) := by
    rw [(expectation_quadratic_trace x₀ hx₀ _ hP0s).1, trace_mul_comm]
  -- lower bound for every open-loop input
  have hlow : ∀ u, IsOpenLoopInput N x₀ u →
      trace (X * P 0) + noise ≤ stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u := by
    intro u hu
    rw [key u hu, ← hX]
    refine add_le_add_left (MeasureTheory.integral_mono (hx₀.integrable_bilin hx₀ _)
      (integrable_lqrCost (hxbF u hu) fun j hj => (hu j hj).1) fun ω => ?_) _
    obtain ⟨h1, h2⟩ := noiseless_cost_riccati A B _hQ _hQf _hR N x₀ u ω
    rw [h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => h2 j (Finset.mem_Ico.1 hj).2)
  -- the feedback input attains it
  have hfb : ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise := by
    intro u hu
    have hna := feedback_isNonanticipative A B (N := N) (w := fun _ _ => 0) (G := K) hx₀
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ _ ω => hu j ω
    have hol : IsOpenLoopInput N x₀ u := fun t ht => by
      obtain ⟨hF, ψ, hψ, h⟩ := hna t (Nat.zero_le t) ht
      exact ⟨hF, fun z => ψ (z, fun _ => 0), hψ.comp (measurable_id.prodMk measurable_const),
        fun ω => h ω⟩
    refine ⟨hol, ?_⟩
    rw [key u hol, ← hX]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    obtain ⟨h1, -⟩ := noiseless_cost_riccati A B _hQ _hQf _hR N x₀ u ω
    simp only at h1 ⊢
    rw [h1, Finset.sum_eq_zero fun j _ => by rw [hu j ω]; simp [K, P], add_zero]
  have hbdd : BddBelow
      {J | ∃ u, IsOpenLoopInput N x₀ u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  obtain ⟨u₀, hu₀⟩ := exists_feedback_input A B 0 x₀ (fun _ _ => 0) K
  obtain ⟨hol₀, hc₀⟩ := hfb u₀ hu₀
  refine ⟨le_antisymm (csInf_le hbdd ⟨u₀, hol₀, hc₀.symm⟩)
    (le_csInf ⟨_, u₀, hol₀, rfl⟩ fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu), hfb,
    riccatiSeq_self _ _ _ _ _ _, fun t ht => ?_, ?_⟩
  · simp only [Pnc]; rw [riccatiSeq_of_lt _ _ _ _ _ _ ht]; simp [riccatiStep]
  · have hol0 : IsOpenLoopInput N x₀ (fun _ _ => (0 : Fin m → ℝ)) := fun t _ =>
      ⟨hasFiniteSecondMoments_const 0, fun _ => 0, measurable_const, fun _ => rfl⟩
    have hPnc0s : (Pnc 0)ᵀ = Pnc 0 := lqr_transpose_of_psd
      (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf 0 (Nat.zero_le N))
    rw [key _ hol0, ← trace_mul_comm, ← (expectation_quadratic_trace x₀ hx₀ _ hPnc0s).1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h := lqrCost_noisy_riccati A 0 _hQ _hQf _hR (Nat.zero_le N)
      (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) (fun _ _ => (0 : Fin m → ℝ)) j ω)
      (fun _ => (0 : Fin m → ℝ)) (fun _ => 0) (fun j hj _ => by
        simp only [stochTraj_succ A B _ _ _ hj ω, mulVec_zero])
    simp only at h ⊢
    rw [h]
    simp [lqrGain, stochTraj, Pnc]

end S39

/-! ## From `LinearSystemsBook/Ch23.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l23:def:randomvector` A random vector in `ℝⁿ` has finite second moments if
`E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`; then its mean, covariance and second-moment matrix are
`μ = E[x]`, `Σ = E[(x - μ)(x - μ)ᵀ]`, `M = E[xxᵀ]`, entry by entry.
DECISION: a random vector is a measurable `x : Ω → ℝⁿ`; "finite second moments" is the
`HasFiniteSecondMoments` (each component in `L²`), stated equivalent to integrability of `‖x‖₂²`
with `E‖x‖₂² = ∑ᵢ E[xᵢ²]`; `μ`, `Σ`, `M` are the `meanVec`, `covMat`, `secondMomentMat`,
stated as their entrywise unfoldings. -/
private theorem randomvector_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : Measurable x) :
    (HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω)) ∧
    (HasFiniteSecondMoments x → ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2) ∧
    (∀ i, meanVec x i = ∫ ω, x ω i) ∧
    (∀ i j, covMat x i j = ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) ∧
    (∀ i j, secondMomentMat x i j = ∫ ω, x ω i * x ω j) :=
  LinearSystems.hasFiniteSecondMoments_spec x _hx

/-- `l23:pro:covariance` For a random vector with finite second moments, mean `μ`, covariance `Σ`
and second-moment matrix `M`: (i) `M = Σ + μμᵀ`, so `M = Σ` when `μ = 0`; (ii) `Σ`, `M` are
symmetric and positive semidefinite, and `vᵀΣv = var(vᵀx)` for every `v`; (iii) `Σ = 0` iff
`x = μ` with probability one. -/
private theorem covariance [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) :
    let μ := meanVec x
    let S := covMat x
    let M := secondMomentMat x
    M = S + vecMulVec μ μ ∧ (μ = 0 → M = S) ∧
    Sᵀ = S ∧ Mᵀ = M ∧ S.PosSemidef ∧ M.PosSemidef ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume) ∧
    (S = 0 ↔ ∀ᵐ ω, x ω = μ) :=
  LinearSystems.covMat_eq_secondMoment_sub x _hx

/-- `l23:pro:affine` If `x` has finite second moments, mean `μ` and covariance `Σ`, and
`y = Fx + c` with deterministic `F ∈ ℝ^{p×n}`, `c ∈ ℝᵖ`, then `y` has finite second moments, mean
`Fμ + c` and covariance `FΣFᵀ`. -/
private theorem affine [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ} (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    let y : Ω → Fin p → ℝ := fun ω => F *ᵥ x ω + c
    HasFiniteSecondMoments y ∧ meanVec y = F *ᵥ meanVec x + c ∧
      covMat y = F * covMat x * Fᵀ :=
  LinearSystems.meanVec_covMat_affine x _hx F c

/-- `l23:pro:trace` For `x` with finite second moments, mean `μ`, covariance `Σ`, second-moment
matrix `M`, and `P = Pᵀ`: `E[xᵀPx] = Tr(PM) = Tr(PΣ) + μᵀPμ`; in particular `E[xᵀPx] = Tr(PΣ)` when
`μ = 0`. -/
private theorem trace_quadratic [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) ∧
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) ∧
    (meanVec x = 0 → ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x)) :=
  LinearSystems.expectation_quadratic_trace x _hx P _hP

/-- `l23:pro:sum` If `x, y ∈ ℝⁿ` (finite second moments) are uncorrelated, `x + y` has mean
`μ_x + μ_y` and covariance `Σ_x + Σ_y`; in particular when `x`, `y` are independent. -/
private theorem sum_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y) :
    (crossCovMat x y = 0 →
      meanVec (x + y) = meanVec x + meanVec y ∧ covMat (x + y) = covMat x + covMat y) ∧
    (IndepFun x y → crossCovMat x y = 0) :=
  LinearSystems.covMat_add_of_uncorrelated x y _hx _hy

/-- `l23:pro:substitution` Let `x ∈ ℝⁿ`, `w ∈ ℝᵖ` be independent and `g : ℝⁿ × ℝᵖ → ℝ` with
`E|g(x, w)| < ∞`, and `h(z) = E[g(z, w)]`. Then `E[g(x, w)] = E[h(x)]`.
DECISION: `x`, `w` measurable (random vectors) and `g` Borel measurable, so that `g(x, w)` is a
random variable; `E|g(x, w)| < ∞` is integrability. -/
private theorem substitution [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ} (x : Ω → Fin n → ℝ)
    (w : Ω → Fin p → ℝ) (_hx : Measurable x) (_hw : Measurable w) (_hind : IndepFun x w)
    (g : (Fin n → ℝ) × (Fin p → ℝ) → ℝ) (_hg : Measurable g)
    (_hint : Integrable (fun ω => g (x ω, w ω))) :
    let h : (Fin n → ℝ) → ℝ := fun z => ∫ ω, g (z, w ω)
    ∫ ω, g (x ω, w ω) = ∫ ω, h (x ω) :=
  LinearSystems.expectation_substitution_indep x w _hx _hw _hind g _hg _hint

/-- `l23:def:system` A linear stochastic system on `{0, …, N}`: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`t = 0, …, N-1`, with (i) noise `w(0), …, w(N-1)` of mean zero and covariance `W = Wᵀ ≥ 0`;
(ii) `x(0)` of mean `μ₀`, covariance `Σ₀` and second-moment matrix `X = Σ₀ + μ₀μ₀ᵀ`; (iii)
`x(0), w(0), …, w(N-1)` independent. An input sequence makes `x(1), …, x(N)` random vectors.
DECISION: the `IsLinStochSystem` (noise and initial state have finite second moments) and
`stochTraj` (stated: its recursion); "random vectors" for inputs with finite second moments is:
the states have finite second moments. -/
private theorem system_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    (IsLinStochSystem N W μ₀ S₀ x₀ w ↔ W.PosSemidef ∧
      (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
      HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
      iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochTraj A B 0 x₀ w u 0 = x₀ ∧
      ∀ t ω, stochTraj A B 0 x₀ w u (t + 1) ω =
        A *ᵥ stochTraj A B 0 x₀ w u t ω + B *ᵥ u t ω + w t ω) ∧
    (IsLinStochSystem N W μ₀ S₀ x₀ w →
      Wᵀ = W ∧ secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ ∧
      ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t < N, HasFiniteSecondMoments (u t)) →
        ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t)) :=
  LinearSystems.isLinStochSystem_spec A B N W μ₀ S₀ x₀ w

/-- `l23:pro:propagation` For a deterministic input `u(0), …, u(N-1)`, with `μ(t)`, `Σ(t)` the mean
and covariance of `x(t)`: `x(t)` is independent of `w(t), …, w(N-1)`, and for `t < N`,
`μ(t+1) = Aμ(t) + Bu(t)`, `Σ(t+1) = AΣ(t)Aᵀ + W`; consequently
`μ(t) = Aᵗμ₀ + ∑_{j<t} A^{t-1-j}Bu(j)` and `Σ(t) = AᵗΣ₀(Aᵀ)ᵗ + ∑_{j<t} AʲW(Aᵀ)ʲ`.
DECISION: "independent of `w(t), …, w(N-1)`" is independence of `x(t)` and the vector
`(w(t), …, w(N-1))`, for `t ≤ N`; the closed forms for `t ≤ N`. -/
private theorem propagation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Fin m → ℝ) :
    let x := stochTraj A B 0 x₀ w (fun t _ => u t)
    (∀ t ≤ N, IndepFun (x t) (fun ω (k : Fin (N - t)) => w (t + k) ω)) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    ∀ t ≤ N, meanVec (x t) = (A ^ t) *ᵥ μ₀ + ∑ j ∈ Finset.range t, (A ^ (t - 1 - j) * B) *ᵥ u j ∧
      covMat (x t) = A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j :=
  LinearSystems.stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w _hsys u

/-- `l23:pro:steady` If `A` is Schur, the Stein equation `Σ = AΣAᵀ + W` has exactly one solution,
`Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`, symmetric and positive semidefinite, and for every `Σ₀` the covariances
of l23:pro:propagation (any deterministic input) satisfy `Σ(t) → Σ_ss`.
DECISION: `W = Wᵀ ≥ 0` (the noise covariance); the series is summable with sum `Σ_ss`; the
covariances are those of every system on the infinite horizon (`∀ N, IsLinStochSystem N …`) with
initial covariance `Σ₀`, under every deterministic input. -/
private theorem steady [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (_hA : IsSchur A) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : W.PosSemidef) :
    let Sss := ∑' j : ℕ, A ^ j * W * Aᵀ ^ j
    Summable (fun j : ℕ => A ^ j * W * Aᵀ ^ j) ∧ Sss = A * Sss * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = Sss) ∧ Sss.PosSemidef ∧
    ∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ), (∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) →
      ∀ u : ℕ → Fin m → ℝ,
        Tendsto (fun t => covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t)) atTop (𝓝 Sss) :=
  LinearSystems.stochSystem_steady_covariance A B _hA W _hW

/-- `l23:pro:feedback` Under `u(t) = Kx(t)`, `A_K = A + BK`, the closed-loop mean, covariance and
second-moment matrix satisfy `μ(t+1) = A_Kμ(t)`, `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`,
`M(t+1) = A_KM(t)A_Kᵀ + W`, and for `Q ≥ 0`, `R > 0` the expected stage cost is
`E[xᵀQx + uᵀRu] = Tr((Q + KᵀRK)M(t))`.
DECISION: `u` is the input process with `u(t) = Kx(t)` along its own states (`stochTraj`); the
recursions for `t < N`, the stage cost for `t ≤ N`; the Schur part is `feedback_steady`. -/
private theorem feedback [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (K : Matrix (Fin m) (Fin n) ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    (∀ t < N, meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) ∧
      covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W ∧
      secondMomentMat (x (t + 1)) = AK * secondMomentMat (x t) * AKᵀ + W) ∧
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      ∀ t ≤ N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) :=
  LinearSystems.stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w _hsys K u _hu

/-- `l23:pro:feedback` (part: steady) If `A_K` is Schur, then `M(t) → Σ_ss^K`, the unique solution
of `Σ = A_KΣA_Kᵀ + W`, and the expected stage cost converges to `Tr((Q + KᵀRK)Σ_ss^K)`.
DECISION: on the infinite horizon (`∀ N, IsLinStochSystem N …`). -/
private theorem feedback_steady [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (_hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = AK * SK * AKᵀ + W ∧
      (∀ S, S = AK * S * AKᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (x t)) atTop (𝓝 SK) ∧
      Tendsto (fun t => ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
        (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) :=
  LinearSystems.stochSystem_feedback_steady A B W μ₀ S₀ x₀ w _hsys K _hK u _hu Q R _hQ _hR

/-- `l23:def:policy` Information patterns: (i) state feedback `u(t) = π_t(x(t))`; (ii)
nonanticipative `u(t) = ψ_t(x(0), w(0), …, w(t-1))`, equivalently a function of
`x(0), …, x(t)`; (iii) open-loop `u(t) = ψ_t(x(0))`; (iv) prescient, a function of
`x(0), w(0), …, w(N-1)`; each `u(t)` must have finite second moments.
DECISION: the `IsStateFeedbackInput`, `IsNonanticipativeInput`, `IsOpenLoopInput`,
`IsPrescientInput` (measurable laws), stated as unfoldings; the equivalence in (ii) is stated for
the system's states; the names (policy, control law) are not formalized. -/
private theorem policy_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Ω → Fin m → ℝ) :
    (IsStateFeedbackInput A B 0 N x₀ w u ↔ ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      (∀ t, Measurable (π t)) ∧ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
        ∀ ω, u t ω = π t (stochTraj A B 0 x₀ w u t ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) ∧
    (IsOpenLoopInput N x₀ u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)) ∧
    (IsPrescientInput N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)) :=
  LinearSystems.stochPolicy_spec A B N W μ₀ S₀ x₀ w _hsys u

/-- `l23:def:problem` For weights `Q, Q_f ≥ 0`, `R > 0`, the expected cost of an input is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)]`; the LQ stochastic control problem is to
minimize `J` over nonanticipative inputs, equivalently state-feedback policies; `J⋆` is the
minimum value.
DECISION: `J` is the `stochCost` (stated: its unfolding), `J⋆` the `lqsMinCost`
over `IsNonanticipativeInput 0 N x₀ w`; "equivalently the state-feedback policy" is stated: the
infimum over state-feedback inputs is the same. -/
private theorem problem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      sInf {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) :=
  LinearSystems.lqsProblem_spec A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:def:value` `V_t(z)`, the least expected cost-to-go from the deterministic `x(t) = z` over
nonanticipative inputs from time `t` on, `u(j) = ψ_j(w(t), …, w(j-1))`; in particular
`V_N(z) = zᵀQ_f z`.
DECISION: the `lqsValue` (stated: its unfolding). -/
private theorem value_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (w : ℕ → Ω → Fin n → ℝ) :
    (∀ t z, lqsValue A B Q R Qf N w t z =
      sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
        J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}) ∧
    ∀ z, lqsValue A B Q R Qf N w N z = z ⬝ᵥ (Qf *ᵥ z) :=
  LinearSystems.lqsValue_spec A B Q Qf R _hQ _hQf _hR N w

/-- `l23:thm:bellman` For `t = N-1, …, 0` and every `z`,
`V_t(z) = zᵀQz + inf_v (vᵀRv + E[V_{t+1}(Az + Bv + w(t))])`, the expectation over `w(t)` alone;
the infimum is attained, and the state-feedback policy whose law `π_t(z)` is the minimizer attains
`V_t(z)` from every `(t, z)`.
DECISION: under the system's noise hypotheses; the infimum is `⨅ v`; "the minimizer" is a
measurable selection `π` of minimizers (stated to exist); "attains from every `(t, z)`" is: every
input that follows `π` along its own states from `(t, z)` is nonanticipative and has cost
`V_t(z)`. -/
private theorem bellman [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let V := lqsValue A B Q R Qf N w
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v =>
      v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) + ⨅ v, G t z v) ∧
    (∀ t < N, ∀ z, ∃ v, G t z v = ⨅ v', G t z v') ∧
    ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
      (∀ t < N, ∀ z, G t z (π t z) = ⨅ v, G t z v) ∧
      ∀ t ≤ N, ∀ z (u : ℕ → Ω → Fin m → ℝ),
        (∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t (fun _ => z) w u j ω)) →
        IsNonanticipativeInput t N (fun _ => z) w u ∧
          stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = V t z :=
  LinearSystems.lqsValue_bellman A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:pro:onestep` For `P = Pᵀ`, `c ∈ ℝ`, and `w` of mean zero and covariance `W`:
`E[(y + w)ᵀP(y + w) + c] = yᵀPy + Tr(WP) + c` for every `y`.
DECISION: `w` has finite second moments. -/
private theorem onestep [IsProbabilityMeasure (volume : Measure Ω)] (w : Ω → Fin n → ℝ)
    (_hw : HasFiniteSecondMoments w) (_hμ : meanVec w = 0) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : covMat w = W) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) (c : ℝ) :
    ∀ y : Fin n → ℝ, ∫ ω, ((y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c) =
      y ⬝ᵥ (P *ᵥ y) + trace (W * P) + c :=
  LinearSystems.expectation_quadratic_onestep w _hw _hμ W _hW P _hP c

/-- `l23:lem:square` For `P' = P'ᵀ ≥ 0`, `S = R + BᵀP'B` (so `S > 0`), `K = -S⁻¹BᵀP'A` and
`P = Q + AᵀP'A - AᵀP'BS⁻¹BᵀP'A`: for all `z`, `v`,
`zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv) = zᵀPz + (v - Kz)ᵀS(v - Kz)`; so the left side is minimized
uniquely at `v = Kz`, with minimum `zᵀPz`, and `P = Pᵀ ≥ 0`.
DECISION: the chapter's weights `Q ≥ 0`, `R > 0`; `K` and `P` are also stated to be the approved
`lqrGain A B R P'` and `riccatiStep A B Q R P'`. -/
private theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (_hP' : P'.PosSemidef) :
    let S := R + Bᵀ * P' * B
    let K := -(S⁻¹ * Bᵀ * P' * A)
    let P := Q + Aᵀ * P' * A - Aᵀ * P' * B * S⁻¹ * Bᵀ * P' * A
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    S.PosDef ∧
    (∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z))) ∧
    (∀ z, L z (K *ᵥ z) = z ⬝ᵥ (P *ᵥ z)) ∧ (∀ z v, v ≠ K *ᵥ z → z ⬝ᵥ (P *ᵥ z) < L z v) ∧
    P.PosSemidef ∧ K = lqrGain A B R P' ∧ P = riccatiStep A B Q R P' :=
  LinearSystems.riccatiStep_completion_of_squares A B Q R _hQ _hR P' _hP'

/-- `l23:lem:noisysquare` With `P_t`, `K_t` of l20:thm:riccati (`P_N = Q_f`),
`S_t = R + BᵀP_{t+1}B`, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})` (the sum of `Tr(WP_j)`,
`j = t+1, …, N`): for every nonanticipative input from time `t` and deterministic `x(t) = z`,
`E[∑_{j=t}^{N-1} (xᵀQx + uᵀRu) + x(N)ᵀQ_f x(N)]`
`= zᵀP_tz + c_t + E[∑_{j=t}^{N-1} (u - K_jx)ᵀS_j(u - K_jx)]`.
The same holds from a random `x(t)` independent of `w(t), …, w(N-1)`, with `E[x(t)ᵀP_tx(t)]`.
DECISION: under the system's noise hypotheses and the chapter's weights; `P_t` is the approved
`riccatiSeq`, `K_t` the approved `lqrGain A B R P_{t+1}`; the random `x(t)` has finite second
moments and the inputs are nonanticipative from `(t, x(t))`. -/
private theorem noisysquare [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    c N = 0 ∧ (∀ t < N, c t = c (t + 1) + trace (W * P (t + 1))) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsNonanticipativeInput t N (fun _ => z) w u →
      let x := stochTraj A B t (fun _ => z) w u
      stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))) ∧
    ∀ t ≤ N, ∀ (ξ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      IsNonanticipativeInput t N ξ w u →
      let x := stochTraj A B t ξ w u
      stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) :=
  LinearSystems.lqs_noisy_completion_of_squares A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:thm:solution` With `P_N = Q_f`, `S_t`, `K_t`, `P_t` the Riccati recursion and gains of
l20:thm:riccati, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})`: (i) `V_t(z) = zᵀP_tz + c_t`,
`t = 0, …, N`; (ii) `u(t) = K_tx(t)` is optimal from every state at every time, and any optimal
nonanticipative input has `u(t) = K_tx(t)` with probability one for each `t`; (iii)
`J⋆ = E[x(0)ᵀP_0x(0)] + c_0 = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t)`, `X = E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`.
DECISION: `P_t`, `K_t` as in `noisysquare`; "optimal from every state at every time" is: from
every `(t, z)` (value `V_t(z)`) and from `x(0)` (value `J⋆`), every input following `K_t x(t)`
along its own states is nonanticipative and attains the optimum; "any optimal input" is one from
`x(0)` attaining `J⋆`; certainty equivalence (the gains do not involve `W`, `μ₀`, `Σ₀`) is the
form of `K_t`. -/
private theorem solution [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w)
    (∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      IsNonanticipativeInput t N (fun _ => z) w u ∧
        stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u =
          lqsValue A B Q R Qf N w t z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      IsNonanticipativeInput 0 N x₀ w u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω) ∧
    Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 ∧
    (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) ∧
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ :=
  LinearSystems.lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:def:average` On the infinite horizon, with `Q ≥ 0`, `R > 0`, the average cost of a
nonanticipative input is `J_av = limsup_N (1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]`; the
average-cost problem is to minimize it over such inputs.
DECISION: the `avgCost` (`EReal`; stated: its unfolding); the infinite horizon is
`∀ N, IsLinStochSystem N …` and nonanticipative is `∀ N, IsNonanticipativeInput 0 N x₀ w u`; the
problem is a name. -/
private theorem average_spec (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    avgCost Q R x u = limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
      (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop :=
  LinearSystems.avgCost_spec Q R x u

/-- `l23:lem:dualtrace` For Schur `F`, symmetric `W`, `Q̃`, and `Σ`, `P` the (unique) solutions of
`Σ = FΣFᵀ + W` and `P = FᵀPF + Q̃`: `Tr(Q̃Σ) = Tr(WP)`. -/
private theorem dualtrace (F : Matrix (Fin n) (Fin n) ℝ) (_hF : IsSchur F) (W Qt : Matrix (Fin n)
    (Fin n) ℝ)
    (_hW : Wᵀ = W) (_hQt : Qtᵀ = Qt) (S P : Matrix (Fin n) (Fin n) ℝ) (_hS : S = F * S * Fᵀ + W)
    (_hP : P = Fᵀ * P * F + Qt) :
    trace (Qt * S) = trace (W * P) :=
  LinearSystems.stein_dual_trace F _hF W Qt _hW _hQt S P _hS _hP

/-- `l23:thm:average` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
stabilizing DARE solution of l21:thm:stability, `K = -(R + BᵀPB)⁻¹BᵀPA`. (i) Every nonanticipative
input has `J_av ≥ Tr(WP)`; (ii) `u = Kx` has `J_av = Tr(WP)` and its running average converges;
(iii) the optimal average cost is `Tr(WP)`, independent of the distribution of `x(0)`, and the
optimal policy depends on neither `X` nor `W`.
DECISION: "the stabilizing DARE solution" is written out from approved pieces (`Pᵀ = P`,
`R + BᵀPB > 0`, `P = riccatiStep A B Q R P`, `A + B·lqrGain A B R P` Schur), not the Ch. 21
definitions; `K = lqrGain A B R P`; stabilizable / detectable are the approved discrete-time
notions; the system is on the infinite horizon; (iii) is the infimum of `avgCost` over
nonanticipative inputs; "independent of `x(0)`" and "depends on neither `X` nor `W`" are the form
of the statement (the value and `K` do not involve them). -/
private theorem average [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (_hR : R.PosDef)
    (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B) (_hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hPsym : Pᵀ = P) (_hPd : (R + Bᵀ * P * B).PosDef)
    (_hP : P = riccatiStep A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let K := lqrGain A B R P
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P)))) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) :=
  LinearSystems.lqs_average_cost_optimal A B Q R C _hR _hQC _hAB _hAC P _hPsym _hPd _hP _hPs W μ₀ S₀
    x₀ w _hsys

/-- `l23:pro:ordering` For every instance of l23:def:problem, `J_pre ≤ J⋆ ≤ J_ol ≤ J_nc`.
DECISION: `J_pre`, `J⋆`, `J_ol` are the `lqsMinCost` over prescient, nonanticipative and
open-loop inputs (§23.5); `J_nc` is the cost of the zero input. -/
private theorem ordering [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsPrescientInput N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ≤
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) :=
  LinearSystems.lqs_information_ordering A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:pro:openloop` With `P_t`, `K_t` of l20:thm:riccati and `E_t = ∑_{j<t} AʲW(Aᵀ)ʲ` (the
covariance of the noise part `e(t)`, §23.5):
`J_ol = Tr(XP_0) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, attained by the certainty-equivalent
open-loop input `u(t) = K_t x̄(t)` (the deterministic LQR input from `x(0)`, noise set to its
mean); and `J_nc = Tr(XP_0^nc) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)` with `P_N^nc = Q_f`,
`P_t^nc = Q + AᵀP_{t+1}^ncA`.
DECISION: `x̄` is the noiseless trajectory `stochTraj A B 0 x₀ 0 u` (pathwise in `x(0)`); "attained
by" is: every input with `u(t) = K_t x̄(t)` along its own noiseless states is open-loop and has
expected cost `J_ol`; `P^nc` is `riccatiSeq` with `B = 0` (its recursion stated). -/
private theorem openloop [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let Pnc := riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
      (fun _ => R) Qf N
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) = trace (X * P 0) + noise ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise) ∧
    Pnc N = Qf ∧ (∀ t < N, Pnc t = Q + Aᵀ * Pnc (t + 1) * A) ∧
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) =
      trace (X * Pnc 0) + noise :=
  LinearSystems.lqs_openloop_cost A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

end SChap

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 23 results, one theorem per part (random vectors)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it.

* Definition 23.1 (George's `hasFiniteSecondMoments_spec`, wrapped by `randomvector_spec`): the
  entrywise formulas for `μ`, `Σ`, `M` hold by definition (`meanVec`, `covMat`,
  `secondMomentMat`, each `rfl`), so only the two moment parts get a theorem.
* Proposition 23.1 (`covMat_eq_secondMoment_sub`, wrapped by `covariance`): one theorem per
  part. The two symmetry parts need no hypothesis at all and are stated without George's
  finite-second-moments hypothesis (their proofs are his).
* Proposition 23.2 (`meanVec_covMat_affine`, wrapped by `affine`) and Proposition 23.3
  (`expectation_quadratic_trace`, wrapped by `trace_quadratic`): one theorem per part.
  `E[xᵀPx] = Tr(PM)` holds for every `P`, so that part drops George's `P = Pᵀ` (his proof).
* Definition 23.2 (George's `independent_spec`): the two product rules are Mathlib's
  `indepFun_iff_measure_inter_preimage_eq_mul` and `iIndepFun_iff_measure_inter_preimage_eq_mul`
  (with no measurability hypotheses), the cross-covariance formula is the definition
  `crossCovMat` (`rfl`), so only the uncorrelatedness criterion gets a theorem; it drops
  George's measurability hypotheses, which it never uses (his proof).
* Proposition 23.4 (`covMat_add_of_uncorrelated`, wrapped by `sum_uncorrelated`): the mean of
  a sum needs no uncorrelatedness and is stated without it (his proof).
* Proposition 23.5 (`expectation_substitution_indep`, wrapped by `substitution`) has a single
  conclusion and is tagged itself.

Conventions: `Ω` carries the probability measure `volume`; a random vector is a function
`x : Ω → ℝⁿ`, and expectations are Bochner integrals over `Ω`. -/

/-! ### Random vectors (Definition 23.1) -/

-- Finite second moments: E[xᵀx] < ∞
/-- A measurable random vector `x` has finite second moments (`HasFiniteSecondMoments`, every
component square integrable) if and only if `xᵀx = ‖x‖₂²` is integrable, `E[‖x‖₂²] < ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "thm:hasFiniteSecondMoments-iff-integrable-dotProduct-self"
  (title := "Finite second moments")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$ be
    measurable. Then $x$ has finite second moments (\cref{def:hasFiniteSecondMoments}) if and
    only if $x^{\mathsf{T}} x = \lVert x\rVert_2^2$ is integrable, that is,
    \[
    \mathbb{E}\bigl[\lVert x\rVert_2^2\bigr] < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)
  (proof := /-- Since $x^{\mathsf{T}} x = \sum_i x_i^2$ and each $x_i$ is measurable, a
    measurable $x_i$ lies in $L^2$ exactly when $x_i^2$ is integrable. If every $x_i^2$ is
    integrable, so is the finite sum. Conversely $0 \le x_i^2 \le \sum_j x_j^2$, so each $x_i^2$
    is dominated by the integrable $x^{\mathsf{T}} x$. -/)]
theorem hasFiniteSecondMoments_iff_integrable_dotProduct_self
    [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ) (hx : Measurable x) :
    HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω) :=
  (hasFiniteSecondMoments_spec x hx).1

-- E[‖x‖₂²] = ∑ᵢ E[xᵢ²]
/-- For a measurable random vector `x` with finite second moments,
`E[xᵀx] = E[‖x‖₂²] = ∑ᵢ E[xᵢ²]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.1. -/
@[blueprint "thm:integral-dotProduct-self-eq-sum-integral-sq"
  (title := "The second moment of the norm")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$ be
    measurable with finite second moments (\cref{def:hasFiniteSecondMoments}). Then
    \[
    \mathbb{E}\bigl[\lVert x\rVert_2^2\bigr] = \mathbb{E}[x^{\mathsf{T}} x] =
    \sum_{i} \mathbb{E}[x_i^2] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.1.
  -/)
  (proof := /-- $x^{\mathsf{T}} x = \sum_i x_i^2$ and each $x_i^2$ is integrable, so
    linearity of the expectation over the finite sum gives the identity. -/)]
theorem integral_dotProduct_self_eq_sum_integral_sq [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : Measurable x) (h : HasFiniteSecondMoments x) :
    ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2 :=
  (hasFiniteSecondMoments_spec x hx).2.1 h

/-! ### Covariance matrices (Proposition 23.1) -/

-- M = Σ + μμᵀ
/-- For a random vector `x` with finite second moments, mean `μ` (`meanVec`), covariance `Σ`
(`covMat`) and second-moment matrix `M` (`secondMomentMat`): `M = Σ + μμᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:secondMomentMat-eq-covMat-add-vecMulVec"
  (title := "Second moments are covariance plus the mean outer product")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with mean $\mu$
    (\cref{def:meanVec}), covariance $\Sigma$ (\cref{def:covMat}) and second-moment matrix $M$
    (\cref{def:secondMomentMat}). Then
    \[
    M = \Sigma + \mu\mu^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- Entry by entry, expanding the product and using linearity of the expectation
    (each $x_ix_j$ and each $x_i$ is integrable),
    \[
    \Sigma_{ij} = \mathbb{E}[(x_i - \mu_i)(x_j - \mu_j)] = \mathbb{E}[x_ix_j] - \mu_i\mu_j -
    \mu_j\mu_i + \mu_i\mu_j = M_{ij} - \mu_i\mu_j .
    \] -/)]
theorem secondMomentMat_eq_covMat_add_vecMulVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) :
    secondMomentMat x = covMat x + vecMulVec (meanVec x) (meanVec x) :=
  (covMat_eq_secondMoment_sub x hx).1

-- M = Σ when μ = 0
/-- For a random vector `x` with finite second moments and mean `μ = 0`, the second-moment
matrix equals the covariance, `M = Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:secondMomentMat-eq-covMat-of-meanVec-eq-zero"
  (title := "Zero mean: second moments equal the covariance")
  (latexEnv := "corollary")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with mean $\mu = 0$
    (\cref{def:meanVec}), covariance $\Sigma$ (\cref{def:covMat}) and second-moment matrix $M$
    (\cref{def:secondMomentMat}). Then $M = \Sigma$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- By \cref{thm:secondMomentMat-eq-covMat-add-vecMulVec},
    $M = \Sigma + \mu\mu^{\mathsf{T}} = \Sigma$. -/)]
theorem secondMomentMat_eq_covMat_of_meanVec_eq_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (h : meanVec x = 0) :
    secondMomentMat x = covMat x :=
  (covMat_eq_secondMoment_sub x hx).2.1 h

-- The covariance is symmetric
/-- The covariance matrix is symmetric: `Σᵀ = Σ`. No integrability is needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:transpose-covMat"
  (title := "The covariance is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a measure space and let $x : \Omega \to \mathbb{R}^n$ be any
    function, with covariance $\Sigma$ (\cref{def:covMat}). Then $\Sigma^{\mathsf{T}} = \Sigma$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- $\Sigma_{ji} = \mathbb{E}[(x_j - \mu_j)(x_i - \mu_i)] = \mathbb{E}[(x_i -
    \mu_i)(x_j - \mu_j)] = \Sigma_{ij}$, the integrands being equal. -/)]
theorem transpose_covMat (x : Ω → Fin n → ℝ) : (covMat x)ᵀ = covMat x := by
  ext i j; simp only [covMat, transpose_apply, of_apply]; simp_rw [mul_comm]

-- The second-moment matrix is symmetric
/-- The second-moment matrix is symmetric: `Mᵀ = M`. No integrability is needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:transpose-secondMomentMat"
  (title := "The second-moment matrix is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a measure space and let $x : \Omega \to \mathbb{R}^n$ be any
    function, with second-moment matrix $M$ (\cref{def:secondMomentMat}). Then
    $M^{\mathsf{T}} = M$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- $M_{ji} = \mathbb{E}[x_jx_i] = \mathbb{E}[x_ix_j] = M_{ij}$, the integrands
    being equal. -/)]
theorem transpose_secondMomentMat (x : Ω → Fin n → ℝ) :
    (secondMomentMat x)ᵀ = secondMomentMat x := by
  ext i j; simp only [secondMomentMat, transpose_apply, of_apply]; simp_rw [mul_comm]

-- The covariance is positive semidefinite
/-- For a random vector `x` with finite second moments, the covariance `Σ` is positive
semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:posSemidef-covMat"
  (title := "The covariance is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with covariance $\Sigma$
    (\cref{def:covMat}). Then $\Sigma = \Sigma^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- $\Sigma$ is symmetric (\cref{thm:transpose-covMat}). For $v \in \mathbb{R}^n$,
    pulling the deterministic $v$ inside the expectation,
    $v^{\mathsf{T}}\Sigma v = \mathbb{E}\bigl[\bigl(v^{\mathsf{T}}(x - \mu)\bigr)^2\bigr] \ge 0$.
    -/)]
theorem posSemidef_covMat [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (hx : HasFiniteSecondMoments x) : (covMat x).PosSemidef :=
  (covMat_eq_secondMoment_sub x hx).2.2.2.2.1

-- The second-moment matrix is positive semidefinite
/-- For a random vector `x` with finite second moments, the second-moment matrix `M` is
positive semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:posSemidef-secondMomentMat"
  (title := "The second-moment matrix is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with second-moment matrix
    $M$ (\cref{def:secondMomentMat}). Then $M = M^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- By \cref{thm:secondMomentMat-eq-covMat-add-vecMulVec},
    $M = \Sigma + \mu\mu^{\mathsf{T}}$, a sum of the positive semidefinite $\Sigma$
    (\cref{thm:posSemidef-covMat}) and the positive semidefinite outer product
    $\mu\mu^{\mathsf{T}}$. -/)]
theorem posSemidef_secondMomentMat [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) : (secondMomentMat x).PosSemidef :=
  (covMat_eq_secondMoment_sub x hx).2.2.2.2.2.1

-- vᵀΣv = var(vᵀx)
/-- For a random vector `x` with finite second moments and covariance `Σ`, and every
deterministic `v`, `vᵀΣv = var(vᵀx)` (Mathlib's `variance`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:dotProduct-covMat-mulVec-eq-variance"
  (title := "Quadratic forms of the covariance are variances")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with covariance $\Sigma$
    (\cref{def:covMat}). Then for every $v \in \mathbb{R}^n$,
    \[
    v^{\mathsf{T}}\Sigma v = \operatorname{var}(v^{\mathsf{T}} x) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- The scalar random variable $v^{\mathsf{T}} x$ has mean $v^{\mathsf{T}}\mu$ by
    linearity, so $\operatorname{var}(v^{\mathsf{T}} x) =
    \mathbb{E}\bigl[\bigl(v^{\mathsf{T}}(x - \mu)\bigr)^2\bigr]$. Expanding the square as
    $\sum_{i,j} v_i(x_i - \mu_i)(x_j - \mu_j)v_j$ and using linearity of the expectation gives
    $\sum_{i,j} v_i\Sigma_{ij}v_j = v^{\mathsf{T}}\Sigma v$. -/)]
theorem dotProduct_covMat_mulVec_eq_variance [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    v ⬝ᵥ (covMat x *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume :=
  (covMat_eq_secondMoment_sub x hx).2.2.2.2.2.2.1 v

-- Σ = 0 iff x = μ almost surely
/-- For a random vector `x` with finite second moments, mean `μ` and covariance `Σ`: `Σ = 0` if
and only if `x = μ` with probability one.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.1. -/
@[blueprint "thm:covMat-eq-zero-iff-ae-eq-meanVec"
  (title := "Zero covariance means almost surely constant")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$
    have finite second moments (\cref{def:hasFiniteSecondMoments}), with mean $\mu$
    (\cref{def:meanVec}) and covariance $\Sigma$ (\cref{def:covMat}). Then $\Sigma = 0$ if and
    only if $x = \mu$ with probability one.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.1.
  -/)
  (proof := /-- If $x = \mu$ with probability one, every entry
    $(x_i - \mu_i)(x_j - \mu_j)$ vanishes with probability one, so $\Sigma = 0$. Conversely, if
    $\Sigma = 0$ then $\mathbb{E}[(x_i - \mu_i)^2] = \Sigma_{ii} = 0$; a nonnegative integrable
    function with integral zero vanishes almost everywhere, so $x_i = \mu_i$ with probability
    one for each $i$, and the finitely many events intersect to an event of probability one.
    -/)]
theorem covMat_eq_zero_iff_ae_eq_meanVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) :
    covMat x = 0 ↔ ∀ᵐ ω, x ω = meanVec x :=
  (covMat_eq_secondMoment_sub x hx).2.2.2.2.2.2.2

/-! ### Affine transformations (Proposition 23.2) -/

-- Fx + c has finite second moments
/-- If `x` has finite second moments, so does `y = Fx + c` for every deterministic `F` and `c`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.2. -/
@[blueprint "thm:hasFiniteSecondMoments-mulVec-add"
  (title := "Affine images have finite second moments")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}), and let
    $F \in \mathbb{R}^{p\times n}$ and $c \in \mathbb{R}^p$. Then $y = Fx + c$ has finite second
    moments.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.2.
  -/)
  (proof := /-- Each component $y_i = \sum_k F_{ik}x_k + c_i$ is a finite linear combination of
    square-integrable random variables plus a constant, hence square integrable. -/)]
theorem hasFiniteSecondMoments_mulVec_add [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) :
    HasFiniteSecondMoments (fun ω => F *ᵥ x ω + c) :=
  (meanVec_covMat_affine x hx F c).1

-- The mean of Fx + c is Fμ + c
/-- If `x` has finite second moments and mean `μ`, then `y = Fx + c` has mean `Fμ + c`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.2. -/
@[blueprint "thm:meanVec-mulVec-add"
  (title := "The mean of an affine image")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}) and mean $\mu$
    (\cref{def:meanVec}), and let $F \in \mathbb{R}^{p\times n}$ and $c \in \mathbb{R}^p$. Then
    $y = Fx + c$ has mean
    \[
    \mathbb{E}[y] = F\mu + c .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.2.
  -/)
  (proof := /-- Entry by entry, $\mathbb{E}[y_i] = \sum_k F_{ik}\mathbb{E}[x_k] + c_i$ by
    linearity of the expectation, each $x_k$ being integrable. -/)]
theorem meanVec_mulVec_add [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) :
    meanVec (fun ω => F *ᵥ x ω + c) = F *ᵥ meanVec x + c :=
  (meanVec_covMat_affine x hx F c).2.1

-- The covariance of Fx + c is FΣFᵀ
/-- If `x` has finite second moments and covariance `Σ`, then `y = Fx + c` has covariance
`FΣFᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.2. -/
@[blueprint "thm:covMat-mulVec-add"
  (title := "The covariance of an affine image")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}) and covariance $\Sigma$
    (\cref{def:covMat}), and let $F \in \mathbb{R}^{p\times n}$ and $c \in \mathbb{R}^p$. Then
    $y = Fx + c$ has covariance $F\Sigma F^{\mathsf{T}}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.2.
  -/)
  (proof := /-- By \cref{thm:meanVec-mulVec-add}, $y - \mathbb{E}[y] = F(x - \mu)$, so
    $(y - \mathbb{E}[y])_i(y - \mathbb{E}[y])_j = \sum_{k,l} F_{ik}(x_k - \mu_k)(x_l -
    \mu_l)F_{jl}$. Taking expectations term by term, the deterministic factors come out and the
    $(i, j)$ entry is $\sum_{k,l} F_{ik}\Sigma_{kl}F_{jl} = (F\Sigma F^{\mathsf{T}})_{ij}$. -/)]
theorem covMat_mulVec_add [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) :
    covMat (fun ω => F *ᵥ x ω + c) = F * covMat x * Fᵀ :=
  (meanVec_covMat_affine x hx F c).2.2

/-! ### Expectation of a quadratic form (Proposition 23.3) -/

-- E[xᵀPx] = Tr(PM)
/-- For a random vector `x` with finite second moments and second-moment matrix `M`, and every
deterministic `P`, `E[xᵀPx] = Tr(PM)`. The symmetry `P = Pᵀ` is not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.3. -/
@[blueprint "thm:integral-dotProduct-mulVec-eq-trace-mul-secondMomentMat"
  (title := "Expectation of a quadratic form")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}) and second-moment matrix $M$
    (\cref{def:secondMomentMat}), and let $P \in \mathbb{R}^{n\times n}$. Then
    \[
    \mathbb{E}[x^{\mathsf{T}} Px] = \operatorname{tr}(PM) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.3.
  -/)
  (proof := /-- $x^{\mathsf{T}} Px = \sum_{i,j} x_iP_{ij}x_j$, and each $x_ix_j$ is integrable,
    so by linearity of the expectation
    $\mathbb{E}[x^{\mathsf{T}} Px] = \sum_{i,j} P_{ij}M_{ji} = \operatorname{tr}(PM)$. -/)]
theorem integral_dotProduct_mulVec_eq_trace_mul_secondMomentMat
    [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) := by
  have hI : ∀ i j, Integrable fun ω => x ω i * (P i j * x ω j) := fun i j =>
    by simpa [mul_left_comm] using ((hx i).integrable_mul (hx j)).const_mul (P i j)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring

-- Tr(PM) = Tr(PΣ) + μᵀPμ
/-- For a random vector `x` with finite second moments, mean `μ`, covariance `Σ` and
second-moment matrix `M`, and `P = Pᵀ`: `Tr(PM) = Tr(PΣ) + μᵀPμ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.3. -/
@[blueprint "thm:trace-mul-secondMomentMat"
  (title := "The trace of the second-moment matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}), with mean $\mu$
    (\cref{def:meanVec}), covariance $\Sigma$ (\cref{def:covMat}) and second-moment matrix $M$
    (\cref{def:secondMomentMat}), and let $P = P^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. Then
    \[
    \operatorname{tr}(PM) = \operatorname{tr}(P\Sigma) + \mu^{\mathsf{T}} P\mu .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.3.
  -/)
  (proof := /-- By \cref{thm:secondMomentMat-eq-covMat-add-vecMulVec},
    $M = \Sigma + \mu\mu^{\mathsf{T}}$, so $\operatorname{tr}(PM) = \operatorname{tr}(P\Sigma) +
    \operatorname{tr}(P\mu\mu^{\mathsf{T}})$, and
    $\operatorname{tr}(P\mu\mu^{\mathsf{T}}) = \sum_{i,j} P_{ij}\mu_j\mu_i =
    \mu^{\mathsf{T}} P\mu$ (using $P_{ij} = P_{ji}$ to match the order of the sum). -/)]
theorem trace_mul_secondMomentMat [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) :
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) :=
  (expectation_quadratic_trace x hx P hP).2.1

-- Zero mean: E[xᵀPx] = Tr(PΣ)
/-- For a random vector `x` with finite second moments, mean `μ = 0` and covariance `Σ`, and
`P = Pᵀ`: `E[xᵀPx] = Tr(PΣ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.3. -/
@[blueprint "thm:integral-dotProduct-mulVec-eq-trace-mul-covMat"
  (title := "Expectation of a quadratic form: zero mean")
  (latexEnv := "corollary")
  (statement := /-- Let $\Omega$ be a probability space, let $x : \Omega \to \mathbb{R}^n$ have
    finite second moments (\cref{def:hasFiniteSecondMoments}), with mean $\mu = 0$
    (\cref{def:meanVec}) and covariance $\Sigma$ (\cref{def:covMat}), and let
    $P = P^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. Then
    \[
    \mathbb{E}[x^{\mathsf{T}} Px] = \operatorname{tr}(P\Sigma) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.3.
  -/)
  (proof := /-- Combine \cref{thm:integral-dotProduct-mulVec-eq-trace-mul-secondMomentMat} and
    \cref{thm:trace-mul-secondMomentMat} with $\mu = 0$. -/)]
theorem integral_dotProduct_mulVec_eq_trace_mul_covMat
    [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (h : meanVec x = 0) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x) :=
  (expectation_quadratic_trace x hx P hP).2.2 h

/-! ### Uncorrelated random vectors (Definition 23.2) -/

-- Uncorrelated iff E[xyᵀ] = μ_xμ_yᵀ
/-- For random vectors `x`, `y` with finite second moments, the cross-covariance
`E[(x - μ_x)(y - μ_y)ᵀ]` (`crossCovMat`) vanishes, i.e. `x` and `y` are uncorrelated, if and only
if `E[xyᵀ] = μ_xμ_yᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.2. -/
@[blueprint "thm:crossCovMat-eq-zero-iff"
  (title := "Uncorrelated random vectors")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x : \Omega \to \mathbb{R}^n$ and
    $y : \Omega \to \mathbb{R}^p$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}), with means $\mu_x$, $\mu_y$ (\cref{def:meanVec}). Then
    the cross-covariance (\cref{def:crossCovMat}) vanishes,
    $\mathbb{E}[(x - \mu_x)(y - \mu_y)^{\mathsf{T}}] = 0$, if and only if
    \[
    \mathbb{E}[xy^{\mathsf{T}}] = \mu_x\mu_y^{\mathsf{T}} ,
    \]
    the expectation taken entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.2.
  -/)
  (proof := /-- Entry by entry, expanding the product and using linearity of the expectation,
    $\mathbb{E}[(x_i - \mu_{x,i})(y_j - \mu_{y,j})] = \mathbb{E}[x_iy_j] -
    \mu_{x,i}\mu_{y,j}$. -/)]
theorem crossCovMat_eq_zero_iff [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) :
    crossCovMat x y = 0 ↔
      Matrix.of (fun i j => ∫ ω, x ω i * y ω j) = vecMulVec (meanVec x) (meanVec y) := by
  have hc : ∀ i j, crossCovMat x y i j =
      (∫ ω, x ω i * y ω j) - meanVec x i * meanVec y j := fun i j => by
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = _
    rw [integral_centered_mul (hx i) (hy j)]; simp only [meanVec]; ring
  constructor
  · intro h; ext i j
    have := hc i j; rw [h] at this
    change (0 : ℝ) = _ at this
    change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j; linarith
  · intro h; ext i j
    have := congrFun (congrFun h i) j
    change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j at this
    change crossCovMat x y i j = 0
    rw [hc, this]; simp

/-! ### Sums of uncorrelated random vectors (Proposition 23.4) -/

-- The mean of a sum
/-- For random vectors `x`, `y` with finite second moments, `x + y` has mean `μ_x + μ_y`.
Uncorrelatedness is not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.4. -/
@[blueprint "thm:meanVec-add"
  (title := "The mean of a sum")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let
    $x, y : \Omega \to \mathbb{R}^n$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}), with means $\mu_x$, $\mu_y$ (\cref{def:meanVec}). Then
    $x + y$ has mean $\mu_x + \mu_y$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.4.
  -/)
  (proof := /-- Linearity of the expectation, entry by entry; each $x_i$, $y_i$ is integrable.
    -/)]
theorem meanVec_add [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω → Fin n → ℝ)
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    meanVec (x + y) = meanVec x + meanVec y := by
  funext i
  simp only [meanVec, Pi.add_apply]
  exact MeasureTheory.integral_add (hx.integrable i) (hy.integrable i)

-- Uncorrelated vectors: covariances add
/-- If `x`, `y` have finite second moments and are uncorrelated (`crossCovMat x y = 0`), then
`x + y` has covariance `Σ_x + Σ_y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.4. -/
@[blueprint "thm:covMat-add-of-crossCovMat-eq-zero"
  (title := "Sums of uncorrelated vectors")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let
    $x, y : \Omega \to \mathbb{R}^n$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}), with covariances $\Sigma_x$, $\Sigma_y$
    (\cref{def:covMat}), and be uncorrelated: their cross-covariance (\cref{def:crossCovMat})
    is $0$. Then $x + y$ has covariance $\Sigma_x + \Sigma_y$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.4.
  -/)
  (proof := /-- By \cref{thm:meanVec-add}, $x + y$ has mean $\mu_x + \mu_y$. Writing
    $\tilde x = x - \mu_x$ and $\tilde y = y - \mu_y$,
    \[
    \mathbb{E}[(\tilde x + \tilde y)(\tilde x + \tilde y)^{\mathsf{T}}]
    = \mathbb{E}[\tilde x\tilde x^{\mathsf{T}}] + \mathbb{E}[\tilde x\tilde y^{\mathsf{T}}]
    + \mathbb{E}[\tilde y\tilde x^{\mathsf{T}}] + \mathbb{E}[\tilde y\tilde y^{\mathsf{T}}]
    = \Sigma_x + 0 + 0 + \Sigma_y ,
    \]
    the two cross terms being the cross-covariance and its transpose. -/)]
theorem covMat_add_of_crossCovMat_eq_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : Ω → Fin n → ℝ) (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y)
    (h : crossCovMat x y = 0) :
    covMat (x + y) = covMat x + covMat y :=
  ((covMat_add_of_uncorrelated x y hx hy).1 h).2

-- Independent vectors are uncorrelated
/-- Independent random vectors `x`, `y` with finite second moments are uncorrelated: their
cross-covariance `crossCovMat x y` is `0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.4. -/
@[blueprint "thm:crossCovMat-eq-zero-of-indepFun"
  (title := "Independent vectors are uncorrelated")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let
    $x : \Omega \to \mathbb{R}^n$, $y : \Omega \to \mathbb{R}^m$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}) and be independent. Then $x$ and $y$ are uncorrelated:
    their cross-covariance (\cref{def:crossCovMat}) is $0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.4.
  -/)
  (proof := /-- For each $i$, $j$ the centered components $x_i - \mu_{x,i}$ and
    $y_j - \mu_{y,j}$ are measurable functions of $x$ and of $y$, hence independent, so the
    expectation of their product is the product of their expectations, $0 \cdot 0 = 0$. -/)]
theorem crossCovMat_eq_zero_of_indepFun [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hind : IndepFun x y) : crossCovMat x y = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  simp only [crossCovMat, of_apply]
  have hij : IndepFun (fun ω => x ω i - meanVec x i) (fun ω => y ω j - meanVec y j) :=
    hind.comp (φ := fun v : Fin n → ℝ => v i - meanVec x i)
      (ψ := fun v : Fin m → ℝ => v j - meanVec y j)
      (by fun_prop) (by fun_prop)
  rw [hij.integral_fun_mul_eq_mul_integral ((hx i).sub (memLp_const _)).aestronglyMeasurable
    ((hy j).sub (memLp_const _)).aestronglyMeasurable]
  rw [integral_sub ((hx i).integrable one_le_two) (integrable_const _)]
  simp [meanVec]

end PartsA

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
open ProbabilityTheory

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 23 results, one theorem per part (linear stochastic systems, propagation of
the mean and covariance, the steady-state covariance, a linear feedback under noise)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Proposition 23.6 (`stochSystem_mean_cov_propagation`, wrapped by
`propagation`), Proposition 23.7 (`stochSystem_steady_covariance`, wrapped by `steady`; its
four statements about the Stein equation are proved from George's helper `stein_series`) and
Proposition 23.8 (`stochSystem_feedback_covariance` and `stochSystem_feedback_steady`, wrapped
by `feedback` and `feedback_steady`).

Of Definition 23.3 (`isLinStochSystem_spec`, wrapped by `system_spec`): the characterization of
`IsLinStochSystem` is its definition, `x(0) = x₀` is the definition of `stochTraj`, the
symmetry `Wᵀ = W` of a positive semidefinite `W` is `lqr_transpose_of_psd` (Mathlib:
`Matrix.PosSemidef.isHermitian`), and `X = Σ₀ + μ₀μ₀ᵀ` is the chapter 23 identity
`M = Σ + μμᵀ` (from `covMat_eq_secondMoment_sub`) at `x(0)`: none of these gets a theorem
here. The recursion `x(t+1) = Ax(t) + Bu(t) + w(t)` and the finite second moments of the states
are George's helpers `stochTraj_succ` and `stochTraj_hasFiniteSecondMoments`, which state them
for any start time and carry their own blueprint nodes.

Of Proposition 23.6, `μ(0) = μ₀` and `Σ(0) = Σ₀` are fields of `IsLinStochSystem` (and
`x(0) = x₀` by definition of `stochTraj`): no theorem. Of the steady part of Proposition 23.8,
existence and uniqueness of the solution `Σ_ss^K` of `Σ = A_KΣA_Kᵀ + W` are the Stein results of
Proposition 23.7 below at `A_K = A + BK`: no theorem.

Conventions: `Ω` carries a probability measure (`volume`); random vectors are maps
`Ω → ℝⁿ`; the system is `IsLinStochSystem N W μ₀ S₀ x₀ w` on the horizon `{0, …, N}` (on the
infinite horizon: for every `N`); the states are `stochTraj A B 0 x₀ w u`, a deterministic input
`u : ℕ → ℝᵐ` entering as `fun t _ => u t`. -/

/-! ### Propagation of the mean and covariance (Proposition 23.6) -/

-- The state is independent of the future noise
/-- For a linear stochastic system `x(t+1) = Ax(t) + Bu(t) + w(t)` on `{0, …, N}`
(`IsLinStochSystem`) driven by a deterministic input `u`, each state `x(t)`, `t ≤ N`
(`stochTraj`), is independent of the future noise `(w(t), …, w(N-1))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.6. -/
@[blueprint "thm:indepFun-stochTraj-futureNoise"
  (title := "The state is independent of the future noise")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $N \in \mathbb{N}$, $W \in \mathbb{R}^{n\times n}$,
    $\mu_0 \in \mathbb{R}^n$ and $\Sigma_0 \in \mathbb{R}^{n\times n}$, and let the initial
    state $x(0) : \Omega \to \mathbb{R}^n$ and the noise $w(0), w(1), \ldots : \Omega \to
    \mathbb{R}^n$ form a linear stochastic system on $\{0, \dots, N\}$ with noise covariance
    $W$, initial mean $\mu_0$ and initial covariance $\Sigma_0$
    (\cref{def:isLinStochSystem}). Let $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic
    input and $x(t)$ the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$
    (\cref{def:stochTraj}). Then for every $t \le N$, the random vector $x(t)$ is independent
    of the random vector $(w(t), \dots, w(N-1))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.6.
  -/)
  (proof := /-- By induction on $t$, $x(t) = \varphi_t(x(0), w(0), \dots, w(t-1))$ for a
    measurable $\varphi_t$: $x(0)$ is itself, and
    $x(t+1) = Ax(t) + Bu(t) + w(t)$. Since $x(0), w(0), \dots, w(N-1)$ are independent, the
    past $(x(0), w(0), \dots, w(t-1))$ is independent of the future $(w(t), \dots, w(N-1))$, and
    composing with $\varphi_t$ preserves independence. -/)]
theorem indepFun_stochTraj_futureNoise [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Fin m → ℝ) (t : ℕ) (ht : t ≤ N) :
    IndepFun (stochTraj A B 0 x₀ w (fun t _ => u t) t)
      (fun ω (k : Fin (N - t)) => w (t + k) ω) :=
  (stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w hsys u).1 t ht

-- One step of the mean
/-- For a linear stochastic system on `{0, …, N}` driven by a deterministic input `u`, the means
`μ(t)` (`meanVec`) of the states (`stochTraj`) satisfy `μ(t+1) = Aμ(t) + Bu(t)` for `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.6. -/
@[blueprint "thm:meanVec-stochTraj-succ"
  (title := "One step of the mean")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and $\mu(t)$ the mean
    of $x(t)$ (\cref{def:meanVec}). Then for every $t < N$,
    \[
    \mu(t+1) = A\mu(t) + Bu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.6.
  -/)
  (proof := /-- $x(t)$ has finite second moments and is a measurable function of
    $x(0), w(0), \dots, w(t-1)$, hence independent of $w(t)$. The affine image $Ax(t) + Bu(t)$
    has mean $A\mu(t) + Bu(t)$, and $w(t)$ has mean $0$; the mean of the sum
    $x(t+1) = (Ax(t) + Bu(t)) + w(t)$ is the sum of the means. -/)]
theorem meanVec_stochTraj_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Fin m → ℝ) (t : ℕ) (ht : t < N) :
    meanVec (stochTraj A B 0 x₀ w (fun t _ => u t) (t + 1)) =
      A *ᵥ meanVec (stochTraj A B 0 x₀ w (fun t _ => u t) t) + B *ᵥ u t :=
  ((stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w hsys u).2.2.2.1 t ht).1

-- One step of the covariance
/-- For a linear stochastic system on `{0, …, N}` with noise covariance `W`, driven by a
deterministic input `u`, the covariances `Σ(t)` (`covMat`) of the states (`stochTraj`) satisfy
`Σ(t+1) = AΣ(t)Aᵀ + W` for `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.6. -/
@[blueprint "thm:covMat-stochTraj-succ"
  (title := "One step of the covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and $\Sigma(t)$ the
    covariance of $x(t)$ (\cref{def:covMat}). Then for every $t < N$,
    \[
    \Sigma(t+1) = A\Sigma(t)A^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.6.
  -/)
  (proof := /-- $x(t)$ is a measurable function of $x(0), w(0), \dots, w(t-1)$, hence
    independent of $w(t)$, so $Ax(t) + Bu(t)$ and $w(t)$ are uncorrelated. The first has
    covariance $A\Sigma(t)A^{\mathsf{T}}$ (the deterministic shift $Bu(t)$ does not change it),
    the second has covariance $W$, and the covariance of a sum of uncorrelated random vectors
    is the sum of the covariances. -/)]
theorem covMat_stochTraj_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Fin m → ℝ) (t : ℕ) (ht : t < N) :
    covMat (stochTraj A B 0 x₀ w (fun t _ => u t) (t + 1)) =
      A * covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t) * Aᵀ + W :=
  ((stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w hsys u).2.2.2.1 t ht).2

-- The mean in closed form
/-- For a linear stochastic system on `{0, …, N}` with initial mean `μ₀`, driven by a
deterministic input `u`, the mean of the state `x(t)`, `t ≤ N`, is
`μ(t) = Aᵗμ₀ + ∑_{j<t} A^{t-1-j}Bu(j)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.6. -/
@[blueprint "thm:meanVec-stochTraj-eq-sum"
  (title := "The mean in closed form")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and $\mu(t)$ the mean
    of $x(t)$ (\cref{def:meanVec}). Then for every $t \le N$,
    \[
    \mu(t) = A^t\mu_0 + \sum_{j=0}^{t-1}A^{t-1-j}Bu(j) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.6.
  -/)
  (proof := /-- Induction on $t$. At $t = 0$, $\mu(0) = \mu_0$ by the definition of the
    system. The step is $\mu(t+1) = A\mu(t) + Bu(t)$
    (\cref{thm:meanVec-stochTraj-succ}): multiplying the closed form for $\mu(t)$ by $A$ raises
    every power by one, and $Bu(t)$ is the new term $j = t$. -/)]
theorem meanVec_stochTraj_eq_sum [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Fin m → ℝ) (t : ℕ) (ht : t ≤ N) :
    meanVec (stochTraj A B 0 x₀ w (fun t _ => u t) t) =
      (A ^ t) *ᵥ μ₀ + ∑ j ∈ Finset.range t, (A ^ (t - 1 - j) * B) *ᵥ u j :=
  ((stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w hsys u).2.2.2.2 t ht).1

-- The covariance in closed form
/-- For a linear stochastic system on `{0, …, N}` with noise covariance `W` and initial
covariance `Σ₀`, driven by a deterministic input `u`, the covariance of the state `x(t)`,
`t ≤ N`, is `Σ(t) = AᵗΣ₀(Aᵀ)ᵗ + ∑_{j<t} AʲW(Aᵀ)ʲ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.6. -/
@[blueprint "thm:covMat-stochTraj-eq-sum"
  (title := "The covariance in closed form")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and $\Sigma(t)$ the
    covariance of $x(t)$ (\cref{def:covMat}). Then for every $t \le N$,
    \[
    \Sigma(t) = A^t\Sigma_0(A^{\mathsf{T}})^t + \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.6.
  -/)
  (proof := /-- Induction on $t$. At $t = 0$, $\Sigma(0) = \Sigma_0$ by the definition of the
    system. The step is $\Sigma(t+1) = A\Sigma(t)A^{\mathsf{T}} + W$
    (\cref{thm:covMat-stochTraj-succ}): conjugating the closed form for $\Sigma(t)$ by $A$
    raises every power by one, and $W$ is the new term $j = 0$. -/)]
theorem covMat_stochTraj_eq_sum [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Fin m → ℝ) (t : ℕ) (ht : t ≤ N) :
    covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t) =
      A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j :=
  ((stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w hsys u).2.2.2.2 t ht).2

/-! ### The steady-state covariance (Proposition 23.7)

The first four statements concern only `A` and `W`: George's bundle carries a probability space
and the input matrix `B`, which they never use, so they are dropped here. -/

-- The steady-state covariance series converges
/-- For `A` Schur and `W ≥ 0`, the series `∑_{j≥0} AʲW(Aᵀ)ʲ` converges.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.7. -/
@[blueprint "thm:summable-pow-mul-mul-transpose-pow"
  (title := "The steady-state covariance series converges")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur
    (\cref{def:stability-isSchur}) and let $W = W^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$. Then the series
    \[
    \sum_{j=0}^\infty A^jW(A^{\mathsf{T}})^j
    \]
    converges.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.7.
  -/)
  (proof := /-- Since $A$ is Schur, $\left\lVert A^j\right\rVert_{2} \le \beta\rho^j$ for some
    $\beta$ and $\rho \in (0, 1)$. Each entry of $A^jW(A^{\mathsf{T}})^j$ is then bounded by a
    constant times $(\rho^2)^j$, so every entry series is dominated by a convergent geometric
    series. -/)]
theorem summable_pow_mul_mul_transpose_pow {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    Summable (fun j : ℕ => A ^ j * W * Aᵀ ^ j) :=
  (stein_series hA hW).1.summable

-- The steady-state covariance solves the Stein equation
/-- For `A` Schur and `W ≥ 0`, `Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ` solves the Stein equation
`Σ_ss = AΣ_ssAᵀ + W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.7. -/
@[blueprint "thm:tsum-pow-mul-mul-transpose-pow-eq"
  (title := "The steady-state covariance solves the Stein equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur
    (\cref{def:stability-isSchur}) and let $W = W^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$. Then
    $\Sigma_{\rm ss} = \sum_{j=0}^\infty A^jW(A^{\mathsf{T}})^j$ satisfies
    \[
    \Sigma_{\rm ss} = A\Sigma_{\rm ss}A^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.7.
  -/)
  (proof := /-- The series converges (\cref{thm:summable-pow-mul-mul-transpose-pow}).
    Multiplying it on the left by $A$ and on the right by $A^{\mathsf{T}}$ shifts the index by
    one, so $A\Sigma_{\rm ss}A^{\mathsf{T}} = \sum_{j\ge1}A^jW(A^{\mathsf{T}})^j =
    \Sigma_{\rm ss} - W$. -/)]
theorem tsum_pow_mul_mul_transpose_pow_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    ∑' j : ℕ, A ^ j * W * Aᵀ ^ j = A * (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) * Aᵀ + W :=
  (stein_series hA hW).2.1

-- The Stein equation has only the steady-state covariance as solution
/-- For `A` Schur and `W ≥ 0`, every solution `Σ` of the Stein equation `Σ = AΣAᵀ + W` is
`Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`. No symmetry of `Σ` is assumed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.7. -/
@[blueprint "thm:eq-tsum-pow-mul-mul-transpose-pow-of-eq"
  (title := "Uniqueness of the steady-state covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur
    (\cref{def:stability-isSchur}) and let $W = W^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$. If $\Sigma \in \mathbb{R}^{n\times n}$ satisfies
    $\Sigma = A\Sigma A^{\mathsf{T}} + W$, then
    \[
    \Sigma = \sum_{j=0}^\infty A^jW(A^{\mathsf{T}})^j .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.7.
  -/)
  (proof := /-- The series $\Sigma_{\rm ss}$ solves the equation
    (\cref{thm:tsum-pow-mul-mul-transpose-pow-eq}). The difference $D = \Sigma - \Sigma_{\rm ss}$
    satisfies $D = ADA^{\mathsf{T}}$, hence $D = A^tD(A^{\mathsf{T}})^t$ for every $t$. Since
    $A$ is Schur, $A^tD(A^{\mathsf{T}})^t \to 0$, so $D = 0$. -/)]
theorem eq_tsum_pow_mul_mul_transpose_pow_of_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchur A) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S = A * S * Aᵀ + W) :
    S = ∑' j : ℕ, A ^ j * W * Aᵀ ^ j :=
  (stein_series hA hW).2.2.1 S hS

-- The steady-state covariance is positive semidefinite
/-- For `A` Schur and `W ≥ 0`, `Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ` is symmetric and positive
semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.7. -/
@[blueprint "thm:posSemidef-tsum-pow-mul-mul-transpose-pow"
  (title := "The steady-state covariance is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur
    (\cref{def:stability-isSchur}) and let $W = W^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$. Then
    \[
    \Sigma_{\rm ss} = \sum_{j=0}^\infty A^jW(A^{\mathsf{T}})^j
    \]
    satisfies $\Sigma_{\rm ss} = \Sigma_{\rm ss}^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.7.
  -/)
  (proof := /-- Every term $A^jW(A^{\mathsf{T}})^j = (A^j)W(A^j)^{\mathsf{T}}$ is a congruence
    of $W$, hence symmetric and positive semidefinite. The series converges
    (\cref{thm:summable-pow-mul-mul-transpose-pow}); transposition and the maps
    $Y \mapsto v^{\mathsf{T}} Yv$ are continuous and linear, so the sum is symmetric and
    $v^{\mathsf{T}}\Sigma_{\rm ss}v = \sum_j v^{\mathsf{T}} A^jW(A^{\mathsf{T}})^jv \ge 0$. -/)]
theorem posSemidef_tsum_pow_mul_mul_transpose_pow {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSchur A) {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    (∑' j : ℕ, A ^ j * W * Aᵀ ^ j).PosSemidef :=
  (stein_series hA hW).2.2.2

-- The covariance converges to the steady-state covariance
/-- Let `A` be Schur and `W ≥ 0`. For a linear stochastic system on every horizon
(`∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w`) driven by a deterministic input `u`, the covariances
`Σ(t)` of the states converge to `Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`, whatever `Σ₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.7. -/
@[blueprint "thm:tendsto-covMat-stochTraj-of-isSchur"
  (title := "The covariance converges to the steady-state covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, let $A \in \mathbb{R}^{n\times n}$ be
    Schur (\cref{def:stability-isSchur}), $B \in \mathbb{R}^{n\times m}$, and
    $W = W^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Let $x(0)$ and
    $w(0), w(1), \ldots$ form, for every $N$, a linear stochastic system on
    $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and initial covariance
    $\Sigma_0$ (\cref{def:isLinStochSystem}). Let $u : \mathbb{N} \to \mathbb{R}^m$ be a
    deterministic input, $x(t)$ the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$
    (\cref{def:stochTraj}), and $\Sigma(t)$ the covariance of $x(t)$ (\cref{def:covMat}). Then
    \[
    \Sigma(t) \to \sum_{j=0}^\infty A^jW(A^{\mathsf{T}})^j \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.7.
  -/)
  (proof := /-- By the closed form (\cref{thm:covMat-stochTraj-eq-sum}),
    $\Sigma(t) = A^t\Sigma_0(A^{\mathsf{T}})^t + \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j$. Since
    $A$ is Schur, $A^t\Sigma_0(A^{\mathsf{T}})^t \to 0$, and the partial sums converge to the
    series (\cref{thm:summable-pow-mul-mul-transpose-pow}). -/)]
theorem tendsto_covMat_stochTraj_of_isSchur [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsSchur A)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosSemidef) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Fin m → ℝ) :
    Tendsto (fun t => covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t)) atTop
      (𝓝 (∑' j : ℕ, A ^ j * W * Aᵀ ^ j)) :=
  (stochSystem_steady_covariance A B hA W hW).2.2.2.2 μ₀ S₀ x₀ w hsys u

/-! ### A linear feedback under noise (Proposition 23.8) -/

-- One step of the closed-loop mean
/-- For a linear stochastic system on `{0, …, N}` under the state feedback `u(t) = Kx(t)`
(`u` the input process, `x` its states, `stochTraj`), the means satisfy
`μ(t+1) = A_Kμ(t)`, `A_K = A + BK`, for `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:meanVec-stochTraj-succ-of-feedback"
  (title := "One step of the closed-loop mean")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$, and let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an
    input with $u(t) = Kx(t)$ for every $t$, where $x(t)$ are the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}). With $\mu(t)$ the mean
    of $x(t)$ (\cref{def:meanVec}), for every $t < N$,
    \[
    \mu(t+1) = (A + BK)\mu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- The closed loop is $x(t+1) = (A + BK)x(t) + w(t)$. The input $u(t) = Kx(t)$
    is nonanticipative, so $x(t)$ has finite second moments and is a measurable function of
    $x(0), w(0), \dots, w(t-1)$. The mean of $(A + BK)x(t)$ is $(A + BK)\mu(t)$ and $w(t)$ has
    mean $0$. -/)]
theorem meanVec_stochTraj_succ_of_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (t : ℕ) (ht : t < N) :
    meanVec (stochTraj A B 0 x₀ w u (t + 1)) =
      (A + B * K) *ᵥ meanVec (stochTraj A B 0 x₀ w u t) :=
  ((stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w hsys K u hu).1 t ht).1

-- One step of the closed-loop covariance
/-- For a linear stochastic system on `{0, …, N}` with noise covariance `W` under the state
feedback `u(t) = Kx(t)`, the covariances satisfy `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`, `A_K = A + BK`,
for `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:covMat-stochTraj-succ-of-feedback"
  (title := "One step of the closed-loop covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$, and let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an
    input with $u(t) = Kx(t)$ for every $t$, where $x(t)$ are the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}). With $\Sigma(t)$ the
    covariance of $x(t)$ (\cref{def:covMat}) and $A_K = A + BK$, for every $t < N$,
    \[
    \Sigma(t+1) = A_K\Sigma(t)A_K^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- The closed loop is $x(t+1) = A_Kx(t) + w(t)$, and $x(t)$ is a measurable
    function of $x(0), w(0), \dots, w(t-1)$, hence independent of, and so uncorrelated with,
    $w(t)$. The covariance of $A_Kx(t)$ is $A_K\Sigma(t)A_K^{\mathsf{T}}$, that of $w(t)$ is
    $W$, and covariances of uncorrelated random vectors add. -/)]
theorem covMat_stochTraj_succ_of_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (t : ℕ) (ht : t < N) :
    covMat (stochTraj A B 0 x₀ w u (t + 1)) =
      (A + B * K) * covMat (stochTraj A B 0 x₀ w u t) * (A + B * K)ᵀ + W :=
  ((stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w hsys K u hu).1 t ht).2.1

-- One step of the closed-loop second-moment matrix
/-- For a linear stochastic system on `{0, …, N}` with noise covariance `W` under the state
feedback `u(t) = Kx(t)`, the second-moment matrices `M(t) = E[x(t)x(t)ᵀ]`
(`secondMomentMat`) satisfy `M(t+1) = A_KM(t)A_Kᵀ + W`, `A_K = A + BK`, for `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:secondMomentMat-stochTraj-succ-of-feedback"
  (title := "One step of the closed-loop second-moment matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$, and let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an
    input with $u(t) = Kx(t)$ for every $t$, where $x(t)$ are the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}). With
    $M(t) = \mathbb{E}[x(t)x(t)^{\mathsf{T}}]$ (\cref{def:secondMomentMat}) and $A_K = A + BK$,
    for every $t < N$,
    \[
    M(t+1) = A_KM(t)A_K^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- Write $M(t) = \Sigma(t) + \mu(t)\mu(t)^{\mathsf{T}}$. By
    \cref{thm:meanVec-stochTraj-succ-of-feedback} and
    \cref{thm:covMat-stochTraj-succ-of-feedback},
    $M(t+1) = A_K\Sigma(t)A_K^{\mathsf{T}} + W + (A_K\mu(t))(A_K\mu(t))^{\mathsf{T}} =
    A_K\bigl(\Sigma(t) + \mu(t)\mu(t)^{\mathsf{T}}\bigr)A_K^{\mathsf{T}} + W$. -/)]
theorem secondMomentMat_stochTraj_succ_of_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (t : ℕ) (ht : t < N) :
    secondMomentMat (stochTraj A B 0 x₀ w u (t + 1)) =
      (A + B * K) * secondMomentMat (stochTraj A B 0 x₀ w u t) * (A + B * K)ᵀ + W :=
  ((stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w hsys K u hu).1 t ht).2.2

-- The expected closed-loop stage cost
/-- For a linear stochastic system on `{0, …, N}` under the state feedback `u(t) = Kx(t)`, and
`Q ≥ 0`, `R > 0`, the expected stage cost at `t ≤ N` is
`E[x(t)ᵀQx(t) + u(t)ᵀRu(t)] = Tr((Q + KᵀRK)M(t))`, `M(t) = E[x(t)x(t)ᵀ]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:integral-stageCost-stochTraj-of-feedback"
  (title := "The expected closed-loop stage cost")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form a linear
    stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and
    initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$, and let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an
    input with $u(t) = Kx(t)$ for every $t$, where $x(t)$ are the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}). Let
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. With $M(t) = \mathbb{E}[x(t)x(t)^{\mathsf{T}}]$
    (\cref{def:secondMomentMat}), for every $t \le N$,
    \[
    \mathbb{E}\bigl[x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr] =
    \operatorname{tr}\bigl((Q + K^{\mathsf{T}} RK)M(t)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- Pointwise, $x^{\mathsf{T}} Qx + (Kx)^{\mathsf{T}} R(Kx) =
    x^{\mathsf{T}}(Q + K^{\mathsf{T}} RK)x$, and $Q + K^{\mathsf{T}} RK$ is symmetric. The state
    $x(t)$ has finite second moments, and for a symmetric $P$,
    $\mathbb{E}[x^{\mathsf{T}} Px] = \operatorname{tr}(PM)$ with $M$ the second-moment matrix of
    $x$. -/)]
theorem integral_stageCost_stochTraj_of_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef) (t : ℕ) (ht : t ≤ N) :
    ∫ ω, (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
        u t ω ⬝ᵥ (R *ᵥ u t ω)) =
      trace ((Q + Kᵀ * R * K) * secondMomentMat (stochTraj A B 0 x₀ w u t)) :=
  (stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w hsys K u hu).2 Q R hQ hR t ht

-- The closed-loop second-moment matrix converges
/-- Let `A_K = A + BK` be Schur. For a linear stochastic system on every horizon under the state
feedback `u(t) = Kx(t)`, the second-moment matrices `M(t)` converge to the solution `Σ_ss^K` of
`Σ = A_KΣA_Kᵀ + W`. (That solution exists and is unique: `tsum_pow_mul_mul_transpose_pow_eq`,
`eq_tsum_pow_mul_mul_transpose_pow_of_eq` at `A_K`.) George's bundle also carries `Q ≥ 0` and
`R > 0`, which this part does not use; they are dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:tendsto-secondMomentMat-stochTraj-of-feedback"
  (title := "The closed-loop second-moment matrix converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form, for every
    $N$, a linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial
    mean $\mu_0$ and initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$ with $A_K = A + BK$ Schur (\cref{def:stability-isSchur}), and
    let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an input with $u(t) = Kx(t)$ for every
    $t$, where $x(t)$ are the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$
    (\cref{def:stochTraj}). If $\Sigma^K_{\rm ss} \in \mathbb{R}^{n\times n}$ satisfies
    $\Sigma^K_{\rm ss} = A_K\Sigma^K_{\rm ss}A_K^{\mathsf{T}} + W$, then the second-moment
    matrices $M(t) = \mathbb{E}[x(t)x(t)^{\mathsf{T}}]$ (\cref{def:secondMomentMat}) satisfy
    \[
    M(t) \to \Sigma^K_{\rm ss} \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- By \cref{thm:secondMomentMat-stochTraj-succ-of-feedback} on every horizon,
    $M(t+1) = A_KM(t)A_K^{\mathsf{T}} + W$ for all $t$, so
    $M(t) = A_K^tM(0)(A_K^{\mathsf{T}})^t + \sum_{j=0}^{t-1}A_K^jW(A_K^{\mathsf{T}})^j$. As $A_K$
    is Schur, the first term tends to $0$ and the sum to
    $\sum_{j\ge0}A_K^jW(A_K^{\mathsf{T}})^j$, which is the unique solution of the Stein
    equation (\cref{thm:eq-tsum-pow-mul-mul-transpose-pow-of-eq}), hence equals
    $\Sigma^K_{\rm ss}$. -/)]
theorem tendsto_secondMomentMat_stochTraj_of_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (SK : Matrix (Fin n) (Fin n) ℝ)
    (hSK : SK = (A + B * K) * SK * (A + B * K)ᵀ + W) :
    Tendsto (fun t => secondMomentMat (stochTraj A B 0 x₀ w u t)) atTop (𝓝 SK) := by
  obtain ⟨SK', -, huniq, hM, -⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w hsys K hK u hu
    0 1 PosSemidef.zero PosDef.one
  rw [huniq SK hSK]
  exact hM

-- The expected closed-loop stage cost converges
/-- Let `A_K = A + BK` be Schur, `Q ≥ 0` and `R > 0`. For a linear stochastic system on every
horizon under the state feedback `u(t) = Kx(t)`, the expected stage cost
`E[x(t)ᵀQx(t) + u(t)ᵀRu(t)]` converges to `Tr((Q + KᵀRK)Σ_ss^K)`, where `Σ_ss^K` solves
`Σ = A_KΣA_Kᵀ + W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.8. -/
@[blueprint "thm:tendsto-integral-stageCost-stochTraj-of-feedback"
  (title := "The expected closed-loop stage cost converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$ and $w(0), w(1), \ldots$ form, for every
    $N$, a linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$, initial
    mean $\mu_0$ and initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $K \in \mathbb{R}^{m\times n}$ with $A_K = A + BK$ Schur (\cref{def:stability-isSchur}), and
    let $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ be an input with $u(t) = Kx(t)$ for every
    $t$, where $x(t)$ are the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$
    (\cref{def:stochTraj}). Let $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. If
    $\Sigma^K_{\rm ss} \in \mathbb{R}^{n\times n}$ satisfies
    $\Sigma^K_{\rm ss} = A_K\Sigma^K_{\rm ss}A_K^{\mathsf{T}} + W$, then
    \[
    \mathbb{E}\bigl[x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr] \to
    \operatorname{tr}\bigl((Q + K^{\mathsf{T}} RK)\Sigma^K_{\rm ss}\bigr) \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.8.
  -/)
  (proof := /-- By \cref{thm:integral-stageCost-stochTraj-of-feedback} on every horizon, the
    expected stage cost at $t$ is $\operatorname{tr}\bigl((Q + K^{\mathsf{T}} RK)M(t)\bigr)$. By
    \cref{thm:tendsto-secondMomentMat-stochTraj-of-feedback}, $M(t) \to \Sigma^K_{\rm ss}$, and
    $M \mapsto \operatorname{tr}\bigl((Q + K^{\mathsf{T}} RK)M\bigr)$ is continuous. -/)]
theorem tendsto_integral_stageCost_stochTraj_of_feedback
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (SK : Matrix (Fin n) (Fin n) ℝ) (hSK : SK = (A + B * K) * SK * (A + B * K)ᵀ + W) :
    Tendsto (fun t => ∫ ω, (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
        u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) := by
  obtain ⟨SK', -, huniq, -, hc⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w hsys K hK u hu
    Q R hQ hR
  rw [huniq SK hSK]
  exact hc

end PartsB

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 23 results, one theorem per part (information patterns, the LQ stochastic
control problem, the value function, stochastic dynamic programming, completing the square)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 23.4 (`stochPolicy_spec`, wrapped by `policy_spec`), Definition 23.5
(`lqsProblem_spec`, wrapped by `problem_spec`), Definition 23.6 (`lqsValue_spec`, wrapped by
`value_spec`), Theorem 23.1 (`lqsValue_bellman`, wrapped by `bellman`), Lemma 23.1
(`riccatiStep_completion_of_squares`, wrapped by `square`) and Lemma 23.2
(`lqs_noisy_completion_of_squares`, wrapped by `noisysquare`).

Parts with no theorem here:
* Definition 23.4: the characterizations of `IsStateFeedbackInput`, `IsNonanticipativeInput`
  (the noise form), `IsOpenLoopInput` and `IsPrescientInput` are their definitions (`Iff.rfl`).
  Only the state-history form of a nonanticipative input gets a theorem; it needs neither the
  probability measure nor the system hypotheses, which are dropped (George's proof).
* Definition 23.5: the formula for the expected cost is the definition of `stochCost` and
  `lqrCost` (with `Finset.range_eq_Ico`), and `J⋆` as an infimum is the definition of
  `lqsMinCost` (`rfl`).
* Definition 23.6: `V_t(z)` as an infimum is the definition of `lqsValue` (`rfl`).
* Lemma 23.1: the completion-of-squares identity is chapter 20's `lqr_step_identity` (which
  needs only `Rᵀ = R`, `P'ᵀ = P'` and `S` invertible), and `K = lqrGain A B R P'`,
  `P = riccatiStep A B Q R P'` hold by definition (`rfl`); the parts below are stated with
  `lqrGain` and `riccatiStep`. That `S > 0` uses neither `A` nor `Q`, which are dropped
  (George's proof).
* Lemma 23.2: `c_N = 0` and `c_t = c_{t+1} + tr(WP_{t+1})` for the closed form
  `c_t = ∑_{j=t+1}^N tr(WP_j)` are Mathlib's `Finset.Ioc_self` and `Finset.sum_Ioc_consecutive`
  (with `Nat.Ioc_succ_singleton`); the statements below use the closed form. The random-start
  version is George's helper `lqs_cost_decomp`, which carries its own blueprint node.
* Proposition 23.9 (`expectation_quadratic_onestep`, wrapped by `onestep`) has a single
  conclusion and is tagged itself.

Conventions: `Ω` carries a probability measure (`volume`); random vectors are maps `Ω → ℝⁿ`;
the system is `IsLinStochSystem N W μ₀ S₀ x₀ w` on the horizon `{0, …, N}`, its states from
`(t, ξ)` are `stochTraj A B t ξ w u`, and a deterministic start `z` is `ξ = fun _ => z`; the
weights are `Q, Q_f ≥ 0`, `R > 0` (`PosSemidef`, `PosDef`, which include symmetry); the
Riccati matrices are `P_t = riccatiSeq … Qf N t` for the constant data, the gains
`K_t = lqrGain A B R P_{t+1}`. -/

/-! ### Information patterns (Definition 23.4) -/

-- Nonanticipative inputs are the inputs that depend on the state history
/-- An input sequence is nonanticipative from `x(0)` (`IsNonanticipativeInput 0 N x₀ w u`:
`u(t) = ψ_t(x(0), w(0), …, w(t-1))`) if and only if, for every `t < N`, `u(t)` has finite
second moments and `u(t) = ψ_t(x(0), …, x(t))` for a measurable `ψ_t`, where `x(t)` are the
states of `x(t+1) = Ax(t) + Bu(t) + w(t)` from `x(0)` (`stochTraj`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.4. -/
@[blueprint "thm:isNonanticipativeInput-zero-iff-stateHistory"
  (title := "Nonanticipative inputs depend on the state history")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a measure space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$ and $N \in \mathbb{N}$, and let
    $x(0) : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$. Let $x(t)$ be the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}). Then $u$ is
    nonanticipative from $x(0)$ on $\{0, \dots, N-1\}$ (\cref{def:isNonanticipativeInput})
    if and only if for every $t < N$, $u(t)$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}) and there is a measurable
    $\psi_t : (\mathbb{R}^n)^{t+1} \to \mathbb{R}^m$ with
    \[
    u(t) = \psi_t\bigl(x(0), x(1), \dots, x(t)\bigr) \quad \text{on } \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.4.
  -/)
  (proof := /-- Both directions by strong induction on $t$; the finite second moments are
    common to both sides. If $u(j) = \psi_j(x(0), w(0), \dots, w(j-1))$ for all $j$, then by
    induction each $u(j)$, $j < t$, is a measurable function $g_j$ of $x(0), \dots, x(j)$, so
    \[
    w(j) = x(j+1) - Ax(j) - Bg_j\bigl(x(0), \dots, x(j)\bigr), \qquad j < t,
    \]
    and substituting into $\psi_t$ writes $u(t)$ as a measurable function of
    $x(0), \dots, x(t)$. Conversely, if $u(j) = \psi_j(x(0), \dots, x(j))$ for all $j$, then by
    induction each $x(j)$, $j \le t$, is a measurable function of $x(0), w(0), \dots, w(j-1)$
    (the recursion $x(j+1) = Ax(j) + Bu(j) + w(j)$ with $u(j)$ already of that form), and
    composing with $\psi_t$ writes $u(t)$ as a measurable function of
    $x(0), w(0), \dots, w(t-1)$. -/)]
theorem isNonanticipativeInput_zero_iff_stateHistory (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) :
    IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ ∈ {ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ | Measurable ψ},
        ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω) :=
  ⟨fun h t ht => ⟨(h t (Nat.zero_le t) ht).1,
    stateHist_of_nonanticipative A B (fun s _ hs => (h s (Nat.zero_le s) hs).2) t ht⟩,
    fun h t _ ht => ⟨(h t ht).1, nonanticipative_of_stateHist A B (fun s hs => (h s hs).2) t
      (Nat.zero_le t) ht⟩⟩

/-! ### The LQ stochastic control problem (Definition 23.5) -/

-- Minimizing over nonanticipative inputs or over state-feedback policies gives the same J⋆
/-- For a linear stochastic system and weights `Q, Q_f ≥ 0`, `R > 0`, the least expected cost
from `x(0)` over the nonanticipative inputs (`J⋆`, `lqsMinCost` over
`IsNonanticipativeInput 0 N x₀ w`) equals the least expected cost over the state-feedback
policies (`lqsMinCost` over `IsStateFeedbackInput A B 0 N x₀ w`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.5. -/
@[blueprint "thm:lqsMinCost-nonanticipative-eq-stateFeedback"
  (title := "State feedback is as good as nonanticipative inputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $x(0)$ and
    $w(0), w(1), \ldots$ form a linear stochastic system on $\{0, \dots, N\}$ with noise
    covariance $W$, initial mean $\mu_0$ and initial covariance $\Sigma_0$
    (\cref{def:isLinStochSystem}). Then the least expected cost (\cref{def:lqsMinCost}) over
    the nonanticipative inputs (\cref{def:isNonanticipativeInput}) equals the least expected
    cost over the state-feedback policies (\cref{def:isStateFeedbackInput}):
    \[
    J^\star = \inf_{u \text{ nonanticipative}} J(u) = \inf_{u \text{ state feedback}} J(u) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.5.
  -/)
  (proof := /-- A state-feedback input $u(t) = \pi_t(x(t))$ with measurable $\pi_t$ and finite
    second moments is nonanticipative: by induction $x(t)$, hence $u(t)$, is a measurable
    function of $x(0), w(0), \dots, w(t-1)$. So the infimum over state-feedback policies is at
    least $J^\star$. Conversely, by Theorem~23.2 the linear state feedback
    $u(t) = K_tx(t)$, with $K_t$ the gains of the Riccati recursion (\cref{def:lqrGain}),
    is nonanticipative and attains $J^\star$; it is a state-feedback policy, so the infimum
    over state-feedback policies is at most $J^\star$. The costs are nonnegative, so both
    infima are over sets bounded below. -/)]
theorem lqsMinCost_nonanticipative_eq_stateFeedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) :=
  (lqsProblem_spec A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2

/-! ### The value function (Definition 23.6) -/

-- The terminal value V_N(z) = zᵀQ_f z
/-- At the end of the horizon the value function (`lqsValue`) is the terminal cost:
`V_N(z) = zᵀQ_f z` for every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 23.6. -/
@[blueprint "thm:lqsValue-self"
  (title := "The terminal value function")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, $N \in \mathbb{N}$ and
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$, and let $V_t$ be the value function
    (\cref{def:lqsValue}). Then for every $z \in \mathbb{R}^n$,
    \[
    V_N(z) = z^{\mathsf{T}} Q_f z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~23.6.
  -/)
  (proof := /-- From $(N, z)$ the horizon is empty: every input is nonanticipative from time
    $N$ (there is no time $j$ with $N \le j < N$), the state at time $N$ is $z$, and the
    expected cost-to-go (\cref{def:stochCost}) is the expectation of the constant
    $z^{\mathsf{T}} Q_f z$. So the infimum is over the single value $z^{\mathsf{T}} Q_f z$. -/)]
theorem lqsValue_self [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (w : ℕ → Ω → Fin n → ℝ) (z : Fin n → ℝ) :
    lqsValue A B Q R Qf N w N z = z ⬝ᵥ (Qf *ᵥ z) :=
  (lqsValue_spec A B Q Qf R hQ hQf hR N w).2 z

/-! ### Stochastic dynamic programming (Theorem 23.1) -/

-- The stochastic Bellman equation
/-- The stochastic Bellman equation: for every `t < N` and every state `z`,
`V_t(z) = zᵀQz + inf_v (vᵀRv + E[V_{t+1}(Az + Bv + w(t))])`, the expectation over `w(t)` alone
and the infimum over all `v ∈ ℝᵐ` (`V = lqsValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.1. -/
@[blueprint "thm:lqsValue-eq-add-iInf"
  (title := "Stochastic dynamic programming principle")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, let $x(0)$ and $w(0), w(1), \ldots$ form a
    linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$
    (\cref{def:isLinStochSystem}), and let $V_t$ be the value function (\cref{def:lqsValue}).
    Then for every $t < N$ and every $z \in \mathbb{R}^n$,
    \[
    V_t(z) = z^{\mathsf{T}} Qz + \inf_{v \in \mathbb{R}^m}\Bigl(v^{\mathsf{T}} Rv +
    \mathbb{E}\bigl[V_{t+1}(Az + Bv + w(t))\bigr]\Bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.1.
  -/)
  (proof := /-- Let $P_s$ be the backward Riccati recursion (\cref{def:riccatiSeq}),
    $K_t$ the gain (\cref{def:lqrGain}), $S_t = R + B^{\mathsf{T}} P_{t+1}B > 0$ and
    $c_s = \sum_{j=s+1}^{N} \operatorname{tr}(WP_j)$. By Theorem~23.2,
    $V_s(y) = y^{\mathsf{T}} P_s y + c_s$ for $s \le N$. Since $w(t)$ has mean zero and
    covariance $W$, \cref{thm:expectation-quadratic-onestep} gives
    \[
    \mathbb{E}\bigl[V_{t+1}(Az + Bv + w(t))\bigr] = (Az + Bv)^{\mathsf{T}} P_{t+1}(Az + Bv)
    + \operatorname{tr}(WP_{t+1}) + c_{t+1} ,
    \]
    and completing the square (Lemma~23.1, with $P' = P_{t+1}$) turns
    $v^{\mathsf{T}} Rv$ plus this into
    $z^{\mathsf{T}} P_tz - z^{\mathsf{T}} Qz + (v - K_tz)^{\mathsf{T}} S_t(v - K_tz) + c_t$.
    The square is nonnegative and vanishes at $v = K_tz$, so the infimum over $v$ is
    $z^{\mathsf{T}} P_tz + c_t - z^{\mathsf{T}} Qz = V_t(z) - z^{\mathsf{T}} Qz$. -/)]
theorem lqsValue_eq_add_iInf [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (t : ℕ) (ht : t < N)
    (z : Fin n → ℝ) :
    let V := lqsValue A B Q R Qf N w
    V t z = z ⬝ᵥ (Q *ᵥ z) +
      ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)) :=
  (lqsValue_bellman A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).1 t ht z

-- The infimum in the Bellman equation is attained
/-- The infimum in the stochastic Bellman equation is attained: for every `t < N` and every
state `z` some `v` minimizes `vᵀRv + E[V_{t+1}(Az + Bv + w(t))]` (`V = lqsValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.1. -/
@[blueprint "thm:exists-eq-iInf-add-integral-lqsValue"
  (title := "The Bellman infimum is attained")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-add-iInf}: let $\Omega$ be a
    probability space, $Q, Q_f \ge 0$, $R > 0$, let $x(0)$ and $w(0), w(1), \ldots$ form a
    linear stochastic system on $\{0, \dots, N\}$ (\cref{def:isLinStochSystem}), and let $V_t$
    be the value function (\cref{def:lqsValue}). Then for every $t < N$ and every
    $z \in \mathbb{R}^n$ there is $v \in \mathbb{R}^m$ with
    \[
    v^{\mathsf{T}} Rv + \mathbb{E}\bigl[V_{t+1}(Az + Bv + w(t))\bigr] =
    \inf_{v' \in \mathbb{R}^m}\Bigl(v'^{\mathsf{T}} Rv' +
    \mathbb{E}\bigl[V_{t+1}(Az + Bv' + w(t))\bigr]\Bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.1.
  -/)
  (proof := /-- By the proof of \cref{thm:lqsValue-eq-add-iInf}, the expression equals
    $z^{\mathsf{T}} P_tz - z^{\mathsf{T}} Qz + c_t + (v - K_tz)^{\mathsf{T}} S_t(v - K_tz)$
    with $S_t > 0$; it is smallest at $v = K_tz$ (\cref{def:lqrGain}). -/)]
theorem exists_eq_iInf_add_integral_lqsValue [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (t : ℕ) (ht : t < N)
    (z : Fin n → ℝ) :
    let V := lqsValue A B Q R Qf N w
    let G : (Fin m → ℝ) → ℝ := fun v => v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    ∃ v, G v = ⨅ v', G v' :=
  (lqsValue_bellman A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.1 t ht z

-- The minimizing state-feedback policy attains the value from every (t, z)
/-- There is a state-feedback policy with measurable control laws `π_t` such that `π_t(z)`
minimizes `vᵀRv + E[V_{t+1}(Az + Bv + w(t))]` for every `t < N` and `z`, and which attains the
value from every `(t, z)`, `t ≤ N`: every input `u` that follows `u(j) = π_j(x(j))` along its
own states from `x(t) = z` is nonanticipative from `(t, z)` (`IsNonanticipativeInput`) and has
expected cost-to-go (`stochCost`) `V_t(z)` (`V = lqsValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.1. -/
@[blueprint "thm:exists-measurable-policy-attains-lqsValue"
  (title := "The minimizing policy is optimal")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-add-iInf}: let $\Omega$ be a
    probability space, $Q, Q_f \ge 0$, $R > 0$, let $x(0)$ and $w(0), w(1), \ldots$ form a
    linear stochastic system on $\{0, \dots, N\}$ (\cref{def:isLinStochSystem}), let $V_t$ be
    the value function (\cref{def:lqsValue}), and write
    $G_t(z, v) = v^{\mathsf{T}} Rv + \mathbb{E}[V_{t+1}(Az + Bv + w(t))]$. There are measurable
    control laws $\pi_t : \mathbb{R}^n \to \mathbb{R}^m$, $t \in \mathbb{N}$, such that
    \[
    G_t\bigl(z, \pi_t(z)\bigr) = \inf_{v \in \mathbb{R}^m} G_t(z, v) \qquad
    (t < N,\ z \in \mathbb{R}^n),
    \]
    and such that for every $t \le N$, every $z \in \mathbb{R}^n$ and every input
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ with $u(j) = \pi_j(x(j))$ on $\Omega$ for
    $t \le j < N$, where $x(j)$ are the states from $x(t) = z$ (\cref{def:stochTraj}), the
    input $u$ is nonanticipative from $(t, z)$ (\cref{def:isNonanticipativeInput}) and its
    expected cost-to-go (\cref{def:stochCost}) is $V_t(z)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.1.
  -/)
  (proof := /-- Take the linear laws $\pi_t(z) = K_tz$ with $K_t$ the gains of the Riccati
    recursion (\cref{def:lqrGain}); they are continuous, hence measurable. By the proof of
    \cref{thm:lqsValue-eq-add-iInf}, $K_tz$ minimizes $G_t(z, \cdot)$. An input following
    $u(j) = K_jx(j)$ from $(t, z)$ has states $x(j+1) = (A + BK_j)x(j) + w(j)$, so by induction
    $x(j)$ and $u(j)$ are measurable functions of $w(t), \dots, w(j-1)$ with finite second
    moments: the input is nonanticipative (\cref{thm:feedback-isNonanticipative}). By the
    completion of squares with noise (\cref{thm:stochCost-eq-riccatiSeq-add-integral}) its
    cost-to-go is
    $z^{\mathsf{T}} P_tz + c_t$, all squares vanishing, and this is $V_t(z)$ by
    Theorem~23.2. -/)]
theorem exists_measurable_policy_attains_lqsValue [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let V := lqsValue A B Q R Qf N w
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v =>
      v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    ∃ π ∈ {π : ℕ → (Fin n → ℝ) → Fin m → ℝ | ∀ t, Measurable (π t)} ∩
        {π | ∀ t < N, ∀ z, G t z (π t z) = ⨅ v, G t z v},
      ∀ t ≤ N, ∀ z (u : ℕ → Ω → Fin m → ℝ),
        (∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t (fun _ => z) w u j ω)) →
        IsNonanticipativeInput t N (fun _ => z) w u ∧
          stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = V t z := by
  intro V G
  obtain ⟨π, hπ, hmin, hatt⟩ := (lqsValue_bellman A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2
  exact ⟨π, Set.mem_inter hπ hmin, hatt⟩

/-! ### Completing the square (Lemma 23.1) -/

-- S = R + BᵀP'B > 0
/-- For `R > 0` and `P' ≥ 0`, the matrix `S = R + BᵀP'B` is positive definite (so `S⁻¹`, the
gain `K = lqrGain A B R P'` and the Riccati step are well defined).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.1. -/
@[blueprint "thm:posDef-add-transpose-mul-mul"
  (title := "The matrix of the completed square is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $B \in \mathbb{R}^{n\times m}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $P' = P'^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Then
    \[
    S = R + B^{\mathsf{T}} P'B > 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.1.
  -/)
  (proof := /-- $B^{\mathsf{T}} P'B \ge 0$, since
    $v^{\mathsf{T}} B^{\mathsf{T}} P'Bv = (Bv)^{\mathsf{T}} P'(Bv) \ge 0$; a positive definite
    matrix plus a positive semidefinite one is positive definite. -/)]
theorem posDef_add_transpose_mul_mul (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosDef)
    (hP' : P'.PosSemidef) :
    (R + Bᵀ * P' * B).PosDef :=
  hR.add_posSemidef (lqr_psd_conj hP' B)

-- The minimum value zᵀPz, attained at v = Kz
/-- With `P' ≥ 0`, `Q ≥ 0`, `R > 0`, `K = lqrGain A B R P'` and `P = riccatiStep A B Q R P'`,
the one-step cost `zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv)` at `v = Kz` is `zᵀPz`, for every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.1. -/
@[blueprint "thm:quadratic-lqrGain-eq-riccatiStep"
  (title := "The minimum of the completed square")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $P' = P'^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, and let
    $K = -(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}} P'A$ (\cref{def:lqrGain}) and
    $P = Q + A^{\mathsf{T}} P'A - A^{\mathsf{T}} P'B(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}}
    P'A$ (\cref{def:riccatiStep}). Then for every $z \in \mathbb{R}^n$,
    \[
    z^{\mathsf{T}} Qz + (Kz)^{\mathsf{T}} R(Kz) + (Az + BKz)^{\mathsf{T}} P'(Az + BKz) =
    z^{\mathsf{T}} Pz .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.1.
  -/)
  (proof := /-- $S = R + B^{\mathsf{T}} P'B > 0$ (\cref{thm:posDef-add-transpose-mul-mul}) is
    invertible, so completing the square gives, for all $z$ and $v$,
    \[
    z^{\mathsf{T}} Qz + v^{\mathsf{T}} Rv + (Az + Bv)^{\mathsf{T}} P'(Az + Bv) =
    z^{\mathsf{T}} Pz + (v - Kz)^{\mathsf{T}} S(v - Kz) ,
    \]
    using $SK = -B^{\mathsf{T}} P'A$. At $v = Kz$ the square vanishes. -/)]
theorem quadratic_lqrGain_eq_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : P'.PosSemidef)
    (z : Fin n → ℝ) :
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    L z (lqrGain A B R P' *ᵥ z) = z ⬝ᵥ (riccatiStep A B Q R P' *ᵥ z) :=
  (riccatiStep_completion_of_squares A B Q R hQ hR P' hP').2.2.1 z

-- The minimum is strict: v = Kz is the unique minimizer
/-- With `P' ≥ 0`, `Q ≥ 0`, `R > 0`, `K = lqrGain A B R P'` and `P = riccatiStep A B Q R P'`,
every `v ≠ Kz` gives a strictly larger one-step cost:
`zᵀPz < zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv)`. So `v = Kz` is the unique minimizer.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.1. -/
@[blueprint "thm:riccatiStep-lt-of-ne-lqrGain"
  (title := "The completed square has a unique minimizer")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:quadratic-lqrGain-eq-riccatiStep}: let
    $Q, P' \ge 0$, $R > 0$, $K = -(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}} P'A$
    (\cref{def:lqrGain}) and
    $P = Q + A^{\mathsf{T}} P'A - A^{\mathsf{T}} P'B(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}}
    P'A$ (\cref{def:riccatiStep}). Then for all $z \in \mathbb{R}^n$ and
    $v \in \mathbb{R}^m$ with $v \ne Kz$,
    \[
    z^{\mathsf{T}} Pz < z^{\mathsf{T}} Qz + v^{\mathsf{T}} Rv + (Az + Bv)^{\mathsf{T}} P'(Az + Bv) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.1.
  -/)
  (proof := /-- By the completed square (proof of
    \cref{thm:quadratic-lqrGain-eq-riccatiStep}) the right side is
    $z^{\mathsf{T}} Pz + (v - Kz)^{\mathsf{T}} S(v - Kz)$ with
    $S = R + B^{\mathsf{T}} P'B > 0$ (\cref{thm:posDef-add-transpose-mul-mul}), and
    $(v - Kz)^{\mathsf{T}} S(v - Kz) > 0$ for $v - Kz \ne 0$. -/)]
theorem riccatiStep_lt_of_ne_lqrGain (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : P'.PosSemidef)
    (z : Fin n → ℝ) (v : Fin m → ℝ) (hv : v ≠ lqrGain A B R P' *ᵥ z) :
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    z ⬝ᵥ (riccatiStep A B Q R P' *ᵥ z) < L z v :=
  (riccatiStep_completion_of_squares A B Q R hQ hR P' hP').2.2.2.1 z v hv

-- P ≥ 0
/-- For `Q ≥ 0`, `R > 0` and `P' ≥ 0`, one Riccati step
`P = Q + AᵀP'A - AᵀP'B(R + BᵀP'B)⁻¹BᵀP'A` (`riccatiStep`) is positive semidefinite (in
particular symmetric).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.1. -/
@[blueprint "thm:riccatiStep-posSemidef"
  (title := "A Riccati step preserves positive semidefiniteness")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $P' = P'^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Then the Riccati step
    (\cref{def:riccatiStep})
    \[
    P = Q + A^{\mathsf{T}} P'A - A^{\mathsf{T}} P'B(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}} P'A
    \]
    satisfies $P = P^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.1.
  -/)
  (proof := /-- $S = R + B^{\mathsf{T}} P'B > 0$ (\cref{thm:posDef-add-transpose-mul-mul}) is
    invertible, and with $K$ the gain of \cref{def:lqrGain} the step can be written
    \[
    P = Q + K^{\mathsf{T}} RK + (A + BK)^{\mathsf{T}} P'(A + BK) ,
    \]
    a sum of three positive semidefinite matrices. -/)]
theorem riccatiStep_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : P'.PosSemidef) :
    (riccatiStep A B Q R P').PosSemidef :=
  (riccatiStep_completion_of_squares A B Q R hQ hR P' hP').2.2.2.2.1

/-! ### Completing the square with noise (Lemma 23.2) -/

-- The expected cost-to-go from a deterministic state, completed
/-- Completing the square with noise, from a deterministic state: for `t ≤ N`, a state `z` and
every input `u` nonanticipative from `(t, z)` (`IsNonanticipativeInput t N (fun _ => z) w u`),
with states `x(j)` from `x(t) = z` (`stochTraj`), the expected cost-to-go (`stochCost`) is
`zᵀP_tz + ∑_{j=t+1}^N tr(WP_j) + E[∑_{j=t}^{N-1} (u(j) - K_jx(j))ᵀS_j(u(j) - K_jx(j))]`, with
`P_t` the Riccati recursion (`riccatiSeq`), `K_j = lqrGain A B R P_{j+1}` and
`S_j = R + BᵀP_{j+1}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 23.2. -/
@[blueprint "thm:stochCost-eq-riccatiSeq-add-integral"
  (title := "Completing the square with noise")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $x(0)$ and $w(0), w(1), \ldots$
    form a linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$
    (\cref{def:isLinStochSystem}). Let $P_t$ be the backward Riccati recursion of the constant
    data with $P_N = Q_f$ (\cref{def:riccatiSeq}), $K_t = -S_t^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}) and $S_t = R + B^{\mathsf{T}} P_{t+1}B$. Let $t \le N$,
    $z \in \mathbb{R}^n$, let $u$ be nonanticipative from the deterministic state $x(t) = z$
    (\cref{def:isNonanticipativeInput}), and let $x(j)$ be the states from $x(t) = z$
    (\cref{def:stochTraj}). Then the expected cost-to-go (\cref{def:stochCost}) is
    \[
    \begin{aligned}
    &\mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) + u(j)^{\mathsf{T}}
    Ru(j)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)\Bigr]\\
    &\qquad = z^{\mathsf{T}} P_tz + \sum_{j=t+1}^{N}\operatorname{tr}(WP_j) +
    \mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(u(j) - K_jx(j)\bigr)^{\mathsf{T}} S_j\bigl(u(j) -
    K_jx(j)\bigr)\Bigr] .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~23.2.
  -/)
  (proof := /-- The deterministic start $z$ has finite second moments and is independent of
    $w(t), \dots, w(N-1)$, so this is the random-start version
    (\cref{thm:lqs-cost-decomp}) with $\mathbb{E}[z^{\mathsf{T}} P_tz] = z^{\mathsf{T}} P_tz$. -/)]
theorem stochCost_eq_riccatiSeq_add_integral [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (t : ℕ) (ht : t ≤ N)
    (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (hu : IsNonanticipativeInput t N (fun _ => z) w u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j => lqrGain A B R (P (j + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun j => R + Bᵀ * P (j + 1) * B
    let x := stochTraj A B t (fun _ => z) w u
    stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + (∑ j ∈ Finset.Ioc t N, trace (W * P j)) +
      ∫ ω, ∑ j ∈ Finset.Ico t N, (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) :=
  (lqs_noisy_completion_of_squares A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2.1 t ht z u hu

end PartsC

end PartsC

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
open ProbabilityTheory

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 23 results, one theorem per part (the solution of the LQ stochastic
control problem, the average-cost problem, information patterns)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it.

* Theorem 23.2 (`lqs_riccati_solution`, wrapped by `solution`): one theorem per part, except:
  that the feedback `u(t) = K_t x(t)` is nonanticipative (from `(t, z)` and from `x(0)`) is
  George's helper `feedback_isNonanticipative`, which states it for any gains and is tagged
  itself; `X = Σ₀ + μ₀μ₀ᵀ` is the chapter 23 identity `M = Σ + μμᵀ`
  (`secondMomentMat_eq_covMat_add_vecMulVec`) at `x(0)`. The two formulas for `J⋆` are stated as
  `J⋆ = E[x(0)ᵀP₀x(0)] + c₀` and `J⋆ = Tr(XP₀) + ∑_{t=1}^N Tr(WP_t)` (George's second part,
  `E[x(0)ᵀP₀x(0)] + c₀ = Tr(XP₀) + ∑_{t=1}^N Tr(WP_t)`, composed with the first).
* Definition 23.7 (`avgCost_spec`, wrapped by `average_spec`) is the definition of `avgCost`
  (`rfl`): no theorem; the definition is tagged.
* Lemma 23.3 (`stein_dual_trace`, wrapped by `dualtrace`) has a single conclusion and is tagged
  itself.
* Theorem 23.3 (`lqs_average_cost_optimal`, wrapped by `average`): one theorem per part. The
  four conditions on `P` (`Pᵀ = P`, `R + BᵀPB > 0`, `P = riccatiStep A B Q R P`,
  `A + B·lqrGain A B R P` Schur) are exactly chapter 21's `IsStabilizingDARESolution A B Q R P`
  and are stated as that one hypothesis. That `u = Kx` is nonanticipative on every horizon is
  `feedback_isNonanticipative` (with constant gains): no theorem.
* Proposition 23.10 (`lqs_information_ordering`, wrapped by `ordering`): one theorem per
  inequality.
* Proposition 23.11 (`lqs_openloop_cost`, wrapped by `openloop`): one theorem per part.
  `P_N^nc = Q_f` is chapter 20's `riccatiSeq_self`: no theorem. The recursion
  `P_t^nc = Q + AᵀP_{t+1}^ncA` needs none of George's hypotheses and is stated without them (his
  proof).

Conventions: `Ω` carries a probability measure (`volume`); the system is
`IsLinStochSystem N W μ₀ S₀ x₀ w` on the horizon `{0, …, N}` (on the infinite horizon: for every
`N`), its states under an input `u` are `stochTraj A B 0 x₀ w u`; `P_t` is chapter 20's
`riccatiSeq` of the constant data and `K_t = lqrGain A B R P_{t+1}`. -/

/-! ### The solution of the LQ stochastic control problem (Theorem 23.2) -/

-- The value functions: V_t(z) = zᵀP_tz + c_t
/-- For the LQ stochastic control problem on the horizon `{0, …, N}` (`IsLinStochSystem`, with
`Q, Q_f ≥ 0` and `R > 0`), the value function (`lqsValue`) is `V_t(z) = zᵀP_tz + c_t` for every
`t ≤ N` and `z`, where `P_t` is the backward Riccati recursion of the deterministic problem
(`riccatiSeq`, `P_N = Q_f`) and `c_t = ∑_{j=t+1}^N Tr(WP_j)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:lqsValue-eq-riccatiSeq"
  (title := "LQ stochastic control: the value functions")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let the initial state $x(0)$ and the
    noise $w$ form a linear stochastic system on $\{0, \dots, N\}$ with noise covariance $W$,
    initial mean $\mu_0$ and initial covariance $\Sigma_0$ (\cref{def:isLinStochSystem}). Let
    $P_0, \dots, P_N$ be the backward Riccati recursion of the constant data $A, B, Q, R$ with
    $P_N = Q_f$ (\cref{def:riccatiSeq}) and $c_t = \sum_{j=t+1}^{N}\operatorname{tr}(WP_j)$.
    Then for every $t \le N$ and every $z \in \mathbb{R}^n$ the value function
    (\cref{def:lqsValue}) is
    \[
    V_t(z) = z^{\mathsf{T}} P_tz + c_t .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- By Lemma~23.2 the expected cost-to-go of every nonanticipative input from
    $x(t) = z$ is $z^{\mathsf{T}} P_tz + c_t$ plus the expectation of the nonnegative terms
    $(u(j) - K_jx(j))^{\mathsf{T}} S_j(u(j) - K_jx(j))$, $S_j = R + B^{\mathsf{T}} P_{j+1}B$, so
    $V_t(z) \ge z^{\mathsf{T}} P_tz + c_t$. The feedback $u(j) = K_jx(j)$ is nonanticipative
    (\cref{thm:feedback-isNonanticipative}) and makes these terms zero, so the bound is
    attained. -/)]
theorem lqsValue_eq_riccatiSeq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (t : ℕ) (ht : t ≤ N) (z : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let c : ℕ → ℝ := fun s => ∑ j ∈ Finset.Ioc s N, trace (W * P j)
    lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t :=
  (lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).1 t ht z

-- The Riccati feedback attains the value from every state at every time
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, from every time `t ≤ N`
and state `x(t) = z`, an input that follows `u(j) = K_jx(j)` along its own states for
`t ≤ j < N` (`stochTraj` from `(t, z)`), with `K_j = -(R + BᵀP_{j+1}B)⁻¹BᵀP_{j+1}A`
(`lqrGain`), has expected cost-to-go (`stochCost`) equal to the value `V_t(z)` (`lqsValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:stochCost-riccatiFeedback-eq-lqsValue"
  (title := "LQ stochastic control: the Riccati feedback is optimal from every state")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $K_j = -\bigl(R + B^{\mathsf{T}} P_{j+1}B\bigr)^{-1}B^{\mathsf{T}} P_{j+1}A$
    (\cref{def:lqrGain}). Let $t \le N$, $z \in \mathbb{R}^n$, and let $u$ be an input with
    $u(j) = K_jx(j)$ for $t \le j < N$ and every outcome, where $x$ is the state of the system
    driven by $u$ from $x(t) = z$ (\cref{def:stochTraj}). Then its expected cost-to-go
    (\cref{def:stochCost}) is the value (\cref{def:lqsValue}):
    \[
    \mathbb{E}\Bigl[\sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) + u(j)^{\mathsf{T}} Ru(j)\bigr)
    + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] = V_t(z) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- By Lemma~23.2 the expected cost-to-go of $u$ is
    $z^{\mathsf{T}} P_tz + c_t$ plus the expectation of the terms
    $(u(j) - K_jx(j))^{\mathsf{T}} S_j(u(j) - K_jx(j))$, which vanish here; this is $V_t(z)$ by
    \cref{thm:lqsValue-eq-riccatiSeq}. -/)]
theorem stochCost_riccatiFeedback_eq_lqsValue [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (t : ℕ) (ht : t ≤ N) (z : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun s => lqrGain A B R (P (s + 1))
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = lqsValue A B Q R Qf N w t z := by
  intro _ _ u hu
  exact ((lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.1 t ht z u hu).2

-- The Riccati feedback attains J⋆ from x(0)
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, an input that follows
`u(t) = K_tx(t)` along its own states from `x(0)` for `t < N` has expected cost (`stochCost`)
equal to the optimal cost `J⋆` over nonanticipative inputs (`lqsMinCost` over
`IsNonanticipativeInput`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:stochCost-riccatiFeedback-eq-lqsMinCost"
  (title := "LQ stochastic control: the Riccati feedback attains the optimal cost")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}), and let $J^\star$ be the minimum expected cost from $x(0)$ over
    nonanticipative inputs (\cref{def:lqsMinCost}, \cref{def:isNonanticipativeInput}). Let $u$
    be an input with $u(t) = K_tx(t)$ for $t < N$ and every outcome, where $x$ is the state of
    the system driven by $u$ (\cref{def:stochTraj}). Then its expected cost
    (\cref{def:stochCost}) is
    \[
    \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] = J^\star .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- Lemma~23.2 at $t = 0$, with the random start $x(0)$, which is independent of the
    noise: every nonanticipative input costs at least $\mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] +
    c_0$, and $u$, which is nonanticipative (\cref{thm:feedback-isNonanticipative}), makes the
    nonnegative remainder zero and so costs exactly that. -/)]
theorem stochCost_riccatiFeedback_eq_lqsMinCost [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun s => lqrGain A B R (P (s + 1))
    ∀ u : ℕ → Ω → Fin m → ℝ, (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) := by
  intro _ _ u hu
  exact ((lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2.1 u hu).2

-- Every optimal input is the Riccati feedback almost surely
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, every nonanticipative
input whose expected cost equals the optimal cost `J⋆` satisfies `u(t) = K_tx(t)` with
probability one, for each `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:ae-eq-riccatiFeedback-of-stochCost-eq-lqsMinCost"
  (title := "LQ stochastic control: optimal inputs are the Riccati feedback")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}), and let $J^\star$ be the minimum expected cost from $x(0)$ over
    nonanticipative inputs (\cref{def:lqsMinCost}). Let $u$ be a nonanticipative input
    (\cref{def:isNonanticipativeInput}) whose expected cost (\cref{def:stochCost}) equals
    $J^\star$, and let $x$ be the state of the system driven by $u$ (\cref{def:stochTraj}). Then
    for every $t < N$,
    \[
    u(t) = K_tx(t) \quad\text{with probability one.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- By Lemma~23.2 at $t = 0$ the cost of $u$ is $J^\star$ plus the expectation of
    the sum of the nonnegative terms
    $(u(j) - K_jx(j))^{\mathsf{T}} S_j(u(j) - K_jx(j))$, $S_j = R + B^{\mathsf{T}} P_{j+1}B$.
    That expectation is zero, so each term is zero with probability one, and since $S_j > 0$
    this means $u(j) = K_jx(j)$ with probability one. -/)]
theorem ae_eq_riccatiFeedback_of_stochCost_eq_lqsMinCost
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsNonanticipativeInput 0 N x₀ w u)
    (hopt : stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w))
    (t : ℕ) (ht : t < N) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun s => lqrGain A B R (P (s + 1))
    ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω :=
  (lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2.2.1 u hu hopt t ht

-- The optimal cost: J⋆ = E[x(0)ᵀP₀x(0)] + c₀
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
nonanticipative inputs is `J⋆ = E[x(0)ᵀP₀x(0)] + c₀`, with `c₀ = ∑_{j=1}^N Tr(WP_j)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:lqsMinCost-eq-integral-add"
  (title := "LQ stochastic control: the optimal cost")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J^\star$ be the
    minimum expected cost from $x(0)$ over nonanticipative inputs (\cref{def:lqsMinCost},
    \cref{def:isNonanticipativeInput}) and $c_0 = \sum_{j=1}^{N}\operatorname{tr}(WP_j)$. Then
    \[
    J^\star = \mathbb{E}\bigl[x(0)^{\mathsf{T}} P_0x(0)\bigr] + c_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- Lemma~23.2 at $t = 0$ with the random start $x(0)$, which is independent of the
    noise: every nonanticipative input costs at least $\mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] +
    c_0$, and the feedback $u(t) = K_tx(t)$ attains it
    (\cref{thm:stochCost-riccatiFeedback-eq-lqsMinCost}). -/)]
theorem lqsMinCost_eq_integral_add [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let c : ℕ → ℝ := fun s => ∑ j ∈ Finset.Ioc s N, trace (W * P j)
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 :=
  (lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2.2.2.1

-- The optimal cost: J⋆ = Tr(XP₀) + ∑_{t=1}^N Tr(WP_t)
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
nonanticipative inputs is `J⋆ = Tr(XP₀) + ∑_{t=1}^N Tr(WP_t)`, where `X = E[x(0)x(0)ᵀ]` is the
second-moment matrix of the initial state (`secondMomentMat`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.2. -/
@[blueprint "thm:lqsMinCost-eq-trace-secondMomentMat"
  (title := "LQ stochastic control: the optimal cost in trace form")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J^\star$ be the
    minimum expected cost from $x(0)$ over nonanticipative inputs (\cref{def:lqsMinCost},
    \cref{def:isNonanticipativeInput}) and $X = \mathbb{E}[x(0)x(0)^{\mathsf{T}}]$ the
    second-moment matrix of $x(0)$ (\cref{def:secondMomentMat}). Then
    \[
    J^\star = \operatorname{tr}(XP_0) + \sum_{t=1}^{N}\operatorname{tr}(WP_t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.2.
  -/)
  (proof := /-- By \cref{thm:lqsMinCost-eq-integral-add},
    $J^\star = \mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] + c_0$. Since $P_0$ is symmetric and $x(0)$
    has finite second moments, $\mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] = \operatorname{tr}(P_0X)
    = \operatorname{tr}(XP_0)$ (\cref{thm:integral-dotProduct-mulVec-eq-trace-mul-secondMomentMat}),
    and $c_0 = \sum_{t=1}^{N}\operatorname{tr}(WP_t)$. -/)]
theorem lqsMinCost_eq_trace_secondMomentMat [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) := by
  intro _
  have h := lqs_riccati_solution A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys
  exact h.2.2.2.2.1.trans h.2.2.2.2.2.1

/-! ### The average-cost problem (Theorem 23.3) -/

-- Every nonanticipative input has J_av ≥ Tr(WP)
/-- On the infinite horizon, with `(A, B)` stabilizable, `(A, C)` detectable, `Q = CᵀC`,
`R > 0` and `P` a stabilizing solution of the DARE (`IsStabilizingDARESolution`), every input
that is nonanticipative on every horizon has average cost (`avgCost`) `J_av ≥ Tr(WP)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.3. -/
@[blueprint "thm:trace-le-avgCost"
  (title := "Average cost: the lower bound")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}), and let
    $P$ be a stabilizing solution of the DARE (\cref{def:isStabilizingDARESolution}). Let the
    initial state $x(0)$ and the noise $w$ form, for every $N$, a linear stochastic system on
    $\{0, \dots, N\}$ with noise covariance $W$, initial mean $\mu_0$ and initial covariance
    $\Sigma_0$ (\cref{def:isLinStochSystem}). Then every input $u$ that is nonanticipative on
    every horizon $N$ (\cref{def:isNonanticipativeInput}) has average cost
    (\cref{def:avgCost})
    \[
    J_{\rm av} \ge \operatorname{tr}(WP) ,
    \]
    where $x$ is the state of the system driven by $u$ (\cref{def:stochTraj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.3.
  -/)
  (proof := /-- Fix $N \ge 1$ and consider the $N$-step problem with $Q_f = 0$; its Riccati
    matrices are the iterates $P^{(N-t)}$ of the DARE from zero. Lemma~23.2 at $t = 0$, with the
    nonnegative term dropped, gives
    \[
    \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}}
    Ru(t)\bigr)\Bigr] \ge \operatorname{tr}\bigl(XP^{(N)}\bigr) +
    \sum_{j=0}^{N-1}\operatorname{tr}\bigl(WP^{(j)}\bigr) .
    \]
    Divide by $N$. The first term is nonnegative, and $\operatorname{tr}(WP^{(j)}) \to
    \operatorname{tr}(WP)$ because $P^{(j)} \to P$; the averages of a convergent sequence
    converge to the same limit. Hence the $\limsup$ of the running averages is at least
    $\operatorname{tr}(WP)$. -/)]
theorem trace_le_avgCost [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Ω → Fin m → ℝ) (hu : ∀ N, IsNonanticipativeInput 0 N x₀ w u) :
    ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u :=
  (lqs_average_cost_optimal A B Q R C hR hQC hAB hAC P hP.1.1 hP.1.2.1 hP.1.2.2 hP.2 W μ₀ S₀
    x₀ w hsys).1 u hu

-- The feedback u = Kx has J_av = Tr(WP)
/-- On the infinite horizon, in the setting of `trace_le_avgCost`, an input that follows the
constant feedback `u(t) = Kx(t)` along its own states, `K = -(R + BᵀPB)⁻¹BᵀPA` (`lqrGain`),
has average cost `J_av = Tr(WP)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.3. -/
@[blueprint "thm:avgCost-riccatiFeedback-eq-trace"
  (title := "Average cost of the stationary Riccati feedback")
  (statement := /-- In the setting of \cref{thm:trace-le-avgCost}, let
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}), and let
    $u$ be an input with $u(t) = Kx(t)$ for every $t \in \mathbb{N}$ and every outcome, where
    $x$ is the state of the system driven by $u$ (\cref{def:stochTraj}). Then its average cost
    (\cref{def:avgCost}) is
    \[
    J_{\rm av} = \operatorname{tr}(WP) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.3.
  -/)
  (proof := /-- The closed loop $A_K = A + BK$ is Schur, so by Proposition~23.8
    (\cref{thm:tendsto-integral-stageCost-stochTraj-of-feedback}) the expected stage cost
    converges to $\operatorname{tr}((Q + K^{\mathsf{T}} RK)\Sigma_{\rm ss}^K)$, with
    $\Sigma_{\rm ss}^K = A_K\Sigma_{\rm ss}^KA_K^{\mathsf{T}} + W$. Rewritten with the gain, the
    DARE is the Stein equation $P = A_K^{\mathsf{T}} PA_K + Q + K^{\mathsf{T}} RK$, so the dual
    trace identity (\cref{thm:stein-dual-trace}) with $F = A_K$ and
    $\tilde Q = Q + K^{\mathsf{T}} RK$ gives $\operatorname{tr}((Q + K^{\mathsf{T}}
    RK)\Sigma_{\rm ss}^K) = \operatorname{tr}(WP)$. The running averages of a convergent
    sequence converge to its limit, so $J_{\rm av} = \operatorname{tr}(WP)$. -/)]
theorem avgCost_riccatiFeedback_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = lqrGain A B R P *ᵥ stochTraj A B 0 x₀ w u t ω) :
    avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) :=
  ((lqs_average_cost_optimal A B Q R C hR hQC hAB hAC P hP.1.1 hP.1.2.1 hP.1.2.2 hP.2 W μ₀ S₀
    x₀ w hsys).2.1 u hu).2.1

-- The running average of the feedback u = Kx converges to Tr(WP)
/-- On the infinite horizon, in the setting of `trace_le_avgCost`, for an input that follows
the constant feedback `u(t) = Kx(t)` along its own states the running average
`(1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]` converges to `Tr(WP)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.3. -/
@[blueprint "thm:tendsto-avgStageCost-riccatiFeedback"
  (title := "The running average of the stationary Riccati feedback converges")
  (statement := /-- In the setting of \cref{thm:trace-le-avgCost}, let
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}), and let
    $u$ be an input with $u(t) = Kx(t)$ for every $t \in \mathbb{N}$ and every outcome, where
    $x$ is the state of the system driven by $u$ (\cref{def:stochTraj}). Then
    \[
    \frac1N\,\mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) +
    u(t)^{\mathsf{T}} Ru(t)\bigr)\Bigr] \longrightarrow \operatorname{tr}(WP)
    \qquad (N \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.3.
  -/)
  (proof := /-- As in \cref{thm:avgCost-riccatiFeedback-eq-trace}, the expected stage cost
    converges to $\operatorname{tr}((Q + K^{\mathsf{T}} RK)\Sigma_{\rm ss}^K) =
    \operatorname{tr}(WP)$, and the running averages of a convergent sequence converge to the
    same limit. -/)]
theorem tendsto_avgStageCost_riccatiFeedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = lqrGain A B R P *ᵥ stochTraj A B 0 x₀ w u t ω) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
      (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
        u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) :=
  ((lqs_average_cost_optimal A B Q R C hR hQC hAB hAC P hP.1.1 hP.1.2.1 hP.1.2.2 hP.2 W μ₀ S₀
    x₀ w hsys).2.1 u hu).2.2

-- The optimal average cost is Tr(WP)
/-- On the infinite horizon, in the setting of `trace_le_avgCost`, the optimal average cost,
the infimum of `J_av` over the inputs that are nonanticipative on every horizon, is `Tr(WP)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 23.3. -/
@[blueprint "thm:sInf-avgCost-eq-trace"
  (title := "The optimal average cost")
  (statement := /-- In the setting of \cref{thm:trace-le-avgCost}, the optimal average cost,
    the infimum in $[-\infty, \infty]$ of $J_{\rm av}$ (\cref{def:avgCost}) over the inputs $u$
    that are nonanticipative on every horizon $N$ (\cref{def:isNonanticipativeInput}), with $x$
    the state of the system driven by $u$ (\cref{def:stochTraj}), is
    \[
    J_{\rm av}^\star = \operatorname{tr}(WP) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~23.3.
  -/)
  (proof := /-- Every such input has $J_{\rm av} \ge \operatorname{tr}(WP)$
    (\cref{thm:trace-le-avgCost}). An input following $u(t) = Kx(t)$ exists, is nonanticipative
    on every horizon (\cref{thm:feedback-isNonanticipative}) and has
    $J_{\rm av} = \operatorname{tr}(WP)$ (\cref{thm:avgCost-riccatiFeedback-eq-trace}), so the
    infimum is attained. -/)]
theorem sInf_avgCost_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) :=
  (lqs_average_cost_optimal A B Q R C hR hQC hAB hAC P hP.1.1 hP.1.2.1 hP.1.2.2 hP.2 W μ₀ S₀
    x₀ w hsys).2.2

/-! ### Information patterns (Propositions 23.10 and 23.11) -/

-- J_pre ≤ J⋆
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
prescient inputs is at most the optimal cost over nonanticipative inputs: `J_pre ≤ J⋆`
(`lqsMinCost` over `IsPrescientInput` and `IsNonanticipativeInput`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.10. -/
@[blueprint "thm:lqsMinCost-prescient-le-nonanticipative"
  (title := "Prescience does not cost more")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J_{\rm pre}$ and
    $J^\star$ be the minimum expected costs from $x(0)$ (\cref{def:lqsMinCost}) over prescient
    inputs (\cref{def:isPrescientInput}) and over nonanticipative inputs
    (\cref{def:isNonanticipativeInput}). Then
    \[
    J_{\rm pre} \le J^\star .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.10.
  -/)
  (proof := /-- Every nonanticipative input is prescient, and the zero input is
    nonanticipative, so the infimum is taken over a larger nonempty class; both sets of costs
    are bounded below by $0$. -/)]
theorem lqsMinCost_prescient_le_nonanticipative [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsPrescientInput N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) :=
  (lqs_information_ordering A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).1

-- J⋆ ≤ J_ol
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
nonanticipative inputs is at most the optimal cost over open-loop inputs: `J⋆ ≤ J_ol`
(`lqsMinCost` over `IsNonanticipativeInput` and `IsOpenLoopInput`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.10. -/
@[blueprint "thm:lqsMinCost-nonanticipative-le-openLoop"
  (title := "Feedback does not cost more than open loop")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J^\star$ and
    $J_{\rm ol}$ be the minimum expected costs from $x(0)$ (\cref{def:lqsMinCost}) over
    nonanticipative inputs (\cref{def:isNonanticipativeInput}) and over open-loop inputs
    (\cref{def:isOpenLoopInput}). Then
    \[
    J^\star \le J_{\rm ol} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.10.
  -/)
  (proof := /-- Every open-loop input is nonanticipative, and the zero input is open-loop, so
    the infimum is taken over a larger nonempty class; both sets of costs are bounded below by
    $0$. -/)]
theorem lqsMinCost_nonanticipative_le_openLoop [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) :=
  (lqs_information_ordering A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.1

-- J_ol ≤ J_nc
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
open-loop inputs is at most the expected cost `J_nc` of the zero input: `J_ol ≤ J_nc`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.10. -/
@[blueprint "thm:lqsMinCost-openLoop-le-stochCost-zeroInput"
  (title := "Open-loop control does not cost more than no control")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J_{\rm ol}$ be the
    minimum expected cost from $x(0)$ over open-loop inputs (\cref{def:lqsMinCost},
    \cref{def:isOpenLoopInput}) and $J_{\rm nc}$ the expected cost (\cref{def:stochCost}) of the
    zero input $u = 0$, with $x$ the state of the system driven by it (\cref{def:stochTraj}).
    Then
    \[
    J_{\rm ol} \le J_{\rm nc} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.10.
  -/)
  (proof := /-- The zero input is open-loop, and the set of open-loop costs is bounded below by
    $0$, so its infimum is at most the cost of the zero input. -/)]
theorem lqsMinCost_openLoop_le_stochCost_zeroInput [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ≤
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) :=
  (lqs_information_ordering A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2

-- The optimal open-loop cost J_ol
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the optimal cost over
open-loop inputs is `J_ol = Tr(XP₀) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, where `P_t` is the
Riccati recursion (`riccatiSeq`), `X = E[x(0)x(0)ᵀ]` (`secondMomentMat`) and
`E_t = ∑_{j<t} AʲW(Aᵀ)ʲ` is the covariance of the noise response.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.11. -/
@[blueprint "thm:lqsMinCost-openLoop-eq-trace"
  (title := "The optimal open-loop cost")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let $J_{\rm ol}$ be the
    minimum expected cost from $x(0)$ over open-loop inputs (\cref{def:lqsMinCost},
    \cref{def:isOpenLoopInput}), $X = \mathbb{E}[x(0)x(0)^{\mathsf{T}}]$
    (\cref{def:secondMomentMat}) and
    $E_t = \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j$. Then
    \[
    J_{\rm ol} = \operatorname{tr}(XP_0) + \sum_{t=1}^{N-1}\operatorname{tr}(QE_t) +
    \operatorname{tr}(Q_fE_N) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.11.
  -/)
  (proof := /-- For an open-loop input, $x(t) = \bar x(t) + e(t)$, where the noiseless state
    $\bar x(t)$ and $u(t)$ are functions of $x(0)$ and the noise response $e(t)$, of mean zero and
    covariance $E_t$, is a function of the noise, independent of $x(0)$. Expanding the quadratic
    forms, the cross terms have zero expectation and $\mathbb{E}[e(t)^{\mathsf{T}} Qe(t)] =
    \operatorname{tr}(QE_t)$ (Proposition~23.3), so the expected cost is the expected
    deterministic LQR cost of $u$ from $x(0)$ plus
    $\sum_{t=1}^{N-1}\operatorname{tr}(QE_t) + \operatorname{tr}(Q_fE_N)$ ($E_0 = 0$). For each
    value of $x(0)$ the deterministic cost is at least $x(0)^{\mathsf{T}} P_0x(0)$, with
    equality for the LQR input $u(t) = K_t\bar x(t)$
    (\cref{thm:stochCost-certaintyEquivalent-eq-trace}); and
    $\mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] = \operatorname{tr}(XP_0)$. -/)]
theorem lqsMinCost_openLoop_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) = trace (X * P 0) + noise :=
  (lqs_openloop_cost A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).1

-- The certainty-equivalent input is open-loop
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, an input that follows
the certainty-equivalent law `u(t) = K_t x̄(t)` along its own noiseless states `x̄`
(`stochTraj` with the noise set to `0`), with `K_t` the LQR gains (`lqrGain`), is open-loop
(`IsOpenLoopInput`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.11. -/
@[blueprint "thm:isOpenLoopInput-of-certaintyEquivalent"
  (title := "The certainty-equivalent input is open-loop")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}), and let $u$ be an input with $u(t) = K_t\bar x(t)$ for every
    $t \in \mathbb{N}$ and every outcome, where $\bar x$ is the state driven by $u$ from $x(0)$
    with the noise set to zero (\cref{def:stochTraj}). Then $u$ is an open-loop input
    (\cref{def:isOpenLoopInput}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.11.
  -/)
  (proof := /-- With the noise set to zero, $u$ is a linear state feedback of the noiseless
    system, hence nonanticipative for it (\cref{thm:feedback-isNonanticipative}): $u(t)$ is a
    measurable function of $x(0)$ (and of the zero noise), with finite second moments. -/)]
theorem isOpenLoopInput_of_certaintyEquivalent [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) → IsOpenLoopInput N x₀ u := by
  intro _ _ u hu
  exact ((lqs_openloop_cost A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.1 u hu).1

-- The certainty-equivalent input attains J_ol
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, an input that follows
the certainty-equivalent law `u(t) = K_t x̄(t)` along its own noiseless states has expected cost
`Tr(XP₀) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, the optimal open-loop cost.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.11. -/
@[blueprint "thm:stochCost-certaintyEquivalent-eq-trace"
  (title := "The certainty-equivalent input attains the open-loop optimum")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}), $X = \mathbb{E}[x(0)x(0)^{\mathsf{T}}]$ (\cref{def:secondMomentMat}) and
    $E_t = \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j$. Let $u$ be an input with
    $u(t) = K_t\bar x(t)$ for every $t \in \mathbb{N}$ and every outcome, where $\bar x$ is the
    state driven by $u$ from $x(0)$ with the noise set to zero (\cref{def:stochTraj}), and let
    $x$ be the state driven by $u$ and the noise $w$. Then its expected cost
    (\cref{def:stochCost}) is
    \[
    \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] = \operatorname{tr}(XP_0) +
    \sum_{t=1}^{N-1}\operatorname{tr}(QE_t) + \operatorname{tr}(Q_fE_N) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.11.
  -/)
  (proof := /-- $u$ is open-loop (\cref{thm:isOpenLoopInput-of-certaintyEquivalent}), so, as in
    \cref{thm:lqsMinCost-openLoop-eq-trace}, its cost is the expected deterministic LQR cost of
    $u$ from $x(0)$ plus $\sum_{t=1}^{N-1}\operatorname{tr}(QE_t) + \operatorname{tr}(Q_fE_N)$.
    For each value of $x(0)$, $u$ is the LQR input from that value, whose cost is
    $x(0)^{\mathsf{T}} P_0x(0)$ (Theorem~20.2); and
    $\mathbb{E}[x(0)^{\mathsf{T}} P_0x(0)] = \operatorname{tr}(XP_0)$. -/)]
theorem stochCost_certaintyEquivalent_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise := by
  intro _ _ _ _ _ u hu
  exact ((lqs_openloop_cost A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.1 u hu).2

-- The no-control Riccati recursion: P_t^nc = Q + AᵀP_{t+1}^ncA
/-- With `B = 0` the backward Riccati recursion (`riccatiSeq`) is the Lyapunov recursion
`P_t^nc = Q + AᵀP_{t+1}^ncA` for `t < N`. No hypothesis on the data is needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.11. -/
@[blueprint "thm:riccatiSeq-zeroInput-of-lt"
  (title := "The Riccati recursion without control")
  (latexEnv := "lemma")
  (statement := /-- Let $A, Q, Q_f \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and
    $N \in \mathbb{N}$, and let $P_0^{\rm nc}, \dots, P_N^{\rm nc}$ be the backward Riccati
    recursion of the constant data $A$, $B = 0 \in \mathbb{R}^{n\times m}$, $Q$, $R$ with
    $P_N^{\rm nc} = Q_f$ (\cref{def:riccatiSeq}). Then for every $t < N$,
    \[
    P_t^{\rm nc} = Q + A^{\mathsf{T}} P_{t+1}^{\rm nc}A .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.11.
  -/)
  (proof := /-- One Riccati step (\cref{def:riccatiStep}) with $B = 0$:
    the correction term $A^{\mathsf{T}} PB(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$
    vanishes. -/)]
theorem riccatiSeq_zeroInput_of_lt (A Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (N t : ℕ) (ht : t < N) :
    riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q) (fun _ => R)
        Qf N t =
      Q + Aᵀ * riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
        (fun _ => R) Qf N (t + 1) * A := by
  rw [riccatiSeq_of_lt _ _ _ _ _ _ ht]; simp [riccatiStep]

-- The no-control cost J_nc
/-- For the LQ stochastic control problem on the horizon `{0, …, N}`, the expected cost of the
zero input is `J_nc = Tr(XP₀^nc) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, where `P^nc` is the
Riccati recursion with `B = 0` (`riccatiSeq`; `P_N^nc = Q_f`, `P_t^nc = Q + AᵀP_{t+1}^ncA`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 23.11. -/
@[blueprint "thm:stochCost-zeroInput-eq-trace"
  (title := "The no-control cost")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqsValue-eq-riccatiSeq}, let
    $X = \mathbb{E}[x(0)x(0)^{\mathsf{T}}]$ (\cref{def:secondMomentMat}),
    $E_t = \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j$, and $P_0^{\rm nc}, \dots, P_N^{\rm nc}$ the
    backward Riccati recursion of the constant data $A$, $0 \in \mathbb{R}^{n\times m}$, $Q$, $R$
    with $P_N^{\rm nc} = Q_f$ (\cref{def:riccatiSeq}), that is,
    $P_t^{\rm nc} = Q + A^{\mathsf{T}} P_{t+1}^{\rm nc}A$
    (\cref{thm:riccatiSeq-zeroInput-of-lt}). Let $J_{\rm nc}$ be the expected cost
    (\cref{def:stochCost}) of the zero input $u = 0$, with $x$ the state of the system driven by
    it (\cref{def:stochTraj}). Then
    \[
    J_{\rm nc} = \operatorname{tr}\bigl(XP_0^{\rm nc}\bigr) +
    \sum_{t=1}^{N-1}\operatorname{tr}(QE_t) + \operatorname{tr}(Q_fE_N) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~23.11.
  -/)
  (proof := /-- The zero input is open-loop, so, as in \cref{thm:lqsMinCost-openLoop-eq-trace},
    its cost is the expected noiseless cost
    $\mathbb{E}\bigl[\sum_{t=0}^{N-1}x(0)^{\mathsf{T}}(A^{\mathsf{T}})^tQA^tx(0) +
    x(0)^{\mathsf{T}}(A^{\mathsf{T}})^NQ_fA^Nx(0)\bigr]$ plus
    $\sum_{t=1}^{N-1}\operatorname{tr}(QE_t) + \operatorname{tr}(Q_fE_N)$. The matrix in the
    noiseless cost is what the recursion unrolls to, $P_0^{\rm nc}$, and
    $\mathbb{E}[x(0)^{\mathsf{T}} P_0^{\rm nc}x(0)] = \operatorname{tr}(XP_0^{\rm nc})$. -/)]
theorem stochCost_zeroInput_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let Pnc := riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
      (fun _ => R) Qf N
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) =
      trace (X * Pnc 0) + noise :=
  (lqs_openloop_cost A B Q Qf R hQ hQf hR N W μ₀ S₀ x₀ w hsys).2.2.2.2

end PartsD

end PartsD

end LinearSystems
