/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LTISolutions
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Architect

/-!
# Solutions of continuous-time and discrete-time LTV systems

Chapter 8 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: the
discrete-time state transition matrix and the response of a discrete-time LTV system; systems
whose `A(t)` commutes with its integral; the Peano–Baker series; fundamental matrices, Jacobi's
formula and Liouville's formula; the state transition matrix `Φ(t, τ) = X(t)X(τ)⁻¹`, its
properties, and the zero-input, forced and output responses; time-varying changes of variables
and Lyapunov transformations; periodic systems, Floquet multipliers, the matrix logarithm and
Floquet's theorem.

George Pappas's statements and proofs, copied from LinearSystems. Solutions here are George's
classical solutions (`IsLTVSolutionOn`), for `A` piecewise continuous on an interval, and his
state transition matrix `stm` is his Peano–Baker series with entrywise integrals; ControlLib's
`stateTransitionMatrix` (the same series) and Carathéodory trajectories assume continuous `A`.
See the book-port technical-debt notes.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

@[expose] public section

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## From `Foundations/Matrix.lean` -/

/-- Helper (no book label, l08:lem:jacobi): `det` is differentiable (a polynomial in the
entries). -/
theorem differentiableAt_det (M : Matrix (Fin n) (Fin n) ℝ) :
    DifferentiableAt ℝ (fun N : Matrix (Fin n) (Fin n) ℝ => N.det) M := by
  have he : ∀ a b : Fin n, DifferentiableAt ℝ (fun N : Matrix (Fin n) (Fin n) ℝ => N a b) M :=
    fun a b => (LinearMap.toContinuousLinearMap
      ({ toFun := fun N : Matrix (Fin n) (Fin n) ℝ => N a b, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).differentiableAt
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (he (σ i) i).hasFDerivAt).differentiableAt

/-- Helper (no book label, l08:lem:jacobi): `d/dr det(1 + rA)` at `r = 0` is `tr A`. -/
theorem hasDerivAt_det_one_add (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun r : ℝ => (1 + r • A).det) A.trace 0 := by
  set Q := (det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have hf : (fun r : ℝ => (1 + r • A).det) = fun r => 1 + A.trace * r + Q.eval r * r ^ 2 :=
    funext fun r => det_one_add_smul r A
  rw [hf]
  have := (((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1).add
    ((Q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
  convert this using 1
  · funext r; simp
  · simp

/-- Jacobi's formula: if `X` has derivative `AX(t)` at `t` within a set `S`, then `det X` has
derivative `tr A · det X(t)` at `t` within `S`. Here `A` is a constant matrix, standing for the
value `A(t)` of the coefficient at the time `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 8.1. -/
@[blueprint "thm:hasDerivWithinAt-det"
  (title := "Jacobi's formula")
  (latexEnv := "lemma")
  (statement := /-- Let $S \subseteq \mathbb{R}$, $t \in \mathbb{R}$ and
    $A \in \mathbb{R}^{n\times n}$, and let $X : \mathbb{R} \to \mathbb{R}^{n\times n}$ have
    derivative $\dot X(t) = AX(t)$ at $t$ within $S$. Then $s \mapsto \det X(s)$ has derivative
    \[
    \frac{d}{dt}\det X(t) = \operatorname{tr} A\,\det X(t)
    \]
    at $t$ within $S$. Taking $A = A(t)$ gives the formula for a solution of $\dot X = A(t)X$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~8.1.
  -/)
  (proof := /-- The determinant is a polynomial in the entries, hence differentiable at $X(t)$;
    let $L$ be its derivative there. The function $s \mapsto (I + (s - t)A)X(t)$ has value $X(t)$
    and derivative $AX(t)$ at $t$, the same as $X$, so by the chain rule both
    $s \mapsto \det X(s)$ (within $S$) and $s \mapsto \det\bigl((I + (s - t)A)X(t)\bigr)$ have
    derivative $L(AX(t))$ at $t$. The second function equals
    $\det(I + (s - t)A)\det X(t)$, and $\det(I + rA) = 1 + r\operatorname{tr} A + O(r^2)$
    (the coefficient of $r$ in the characteristic polynomial), so its derivative at $t$ is
    $\operatorname{tr} A\,\det X(t)$. Hence $L(AX(t)) = \operatorname{tr} A\,\det X(t)$. -/)]
theorem hasDerivWithinAt_det (S : Set ℝ) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : HasDerivWithinAt X (A * X t) S t) :
    HasDerivWithinAt (fun s => (X s).det) (A.trace * (X t).det) S t := by
  have hL := (differentiableAt_det (X t)).hasFDerivAt
  have hY := ((((hasDerivAt_id t).sub_const t).smul_const A).const_add 1).mul_const (X t)
  have h1 := hL.comp_hasDerivAt_of_eq t hY (by simp)
  have h2 : HasDerivAt (fun s => ((1 + (s - t) • A) * X t).det) (A.trace * (X t).det) t := by
    simp_rw [det_mul]
    have hc := hasDerivAt_det_one_add A
    rw [← sub_self t] at hc
    have := (HasDerivAt.comp (h₂ := fun r : ℝ => (1 + r • A).det) (h := fun s : ℝ => s - t) t hc
      ((hasDerivAt_id t).sub_const t)).mul_const (X t).det
    simpa [Function.comp_def] using this
  have heq := h1.unique h2
  rw [one_smul] at heq
  have h3 := hL.comp_hasDerivWithinAt t hX
  rw [heq] at h3
  exact h3

/-! ## From `Foundations/Integrals.lean` -/

/-- Dictionary entry `IsPiecewiseContinuousOn` (book l08 §8.2 opening ("the coefficient matrices
… are assumed piecewise continuous on the interval of interest"), l08:thm:peanobaker,
l08:def:periodic; module `Foundations/Integrals`, next to the approved `IsPiecewiseContinuous`,
which it generalizes from `[t₀, ∞)` and `ℝ^ι`-valued inputs to any set `I` and any topological
codomain, so it covers matrix functions `A(·)`): `f` is piecewise continuous on `I` (an interval in
use): in every bounded window `[a, b]` there is a finite set `S` such that `f` is continuous within
`I` at every point of `I ∩ [a, b]` outside `S`, and at each point of `S` in `I ∩ [a, b]` it has
finite one-sided limits within `I` (vacuous on a side where `I` has no points). Values outside `I`
play no role. On a compact interval this is the usual notion; on a non-compact one it is local (e.g.
`1/t` on `(0, ∞)`). Such an `f` is bounded and interval-integrable on every compact subinterval of
`I`. -/
@[blueprint "def:isPiecewiseContinuousOn"
  (title := "Piecewise-continuous function on a set")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and let $f : \mathbb{R} \to E$ take values in a
    topological space $E$ (for example $\mathbb{R}^m$ or $\mathbb{R}^{n\times n}$). The function
    $f$ is \emph{piecewise continuous on $I$} if for all $a, b \in \mathbb{R}$ there is a finite
    set $S \subset \mathbb{R}$ such that
    \begin{itemize}
    \item the restriction of $f$ to $I$ is continuous at every
      $t \in (I \cap [a, b]) \setminus S$, and
    \item at every $s \in S \cap I \cap [a, b]$ the one-sided limits of $f$ within $I$,
      $\lim_{\tau \to s^-,\, \tau \in I} f(\tau)$ and $\lim_{\tau \to s^+,\, \tau \in I} f(\tau)$,
      exist (a one-sided condition is vacuous when $s$ is not a limit of points of $I$ on that
      side).
    \end{itemize}
    That is, $f$ is continuous on $I$ except at finitely many points in every bounded interval,
    at each of which it has one-sided limits within $I$; the values of $f$ outside $I$ play no
    role. This generalizes \cref{def:isPiecewiseContinuous} (inputs piecewise continuous on
    $[t_0, \infty)$) to any set $I$ in place of $[t_0, \infty)$ and any space of values.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~8.2 (standing assumption on the coefficient matrices) and Theorem~8.3.
  -/)]
def IsPiecewiseContinuousOn {E : Type*} [TopologicalSpace E] (I : Set ℝ) (f : ℝ → E) : Prop :=
  ∀ a b : ℝ, ∃ S : Finset ℝ,
    (∀ t ∈ I ∩ Set.Icc a b, t ∉ S → ContinuousWithinAt f I t) ∧
    ∀ s ∈ S, s ∈ I ∩ Set.Icc a b →
      (∃ l, Tendsto f (𝓝[I ∩ Set.Iio s] s) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[I ∩ Set.Ioi s] s) (𝓝 r)

open Set in
/-- Library lemma (used from l08 on): a piecewise continuous function is bounded on
`[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.exists_bound {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn I f) {a b : ℝ} (hab : Set.Icc a b ⊆ I) :
    ∃ C, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine isCompact_Icc.induction_on (p := fun U => ∃ C, ∀ x ∈ U, |f x| ≤ C)
    ⟨0, by simp⟩ (fun U V hUV ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hUV hx)⟩)
    (fun U V ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun x hx => hx.elim
      (fun h => (hC x h).trans (le_max_left _ _)) (fun h => (hD x h).trans (le_max_right _ _))⟩)
    fun x hx => ?_
  have hxI : x ∈ I ∩ Set.Icc a b := ⟨hab hx, hx⟩
  by_cases hxS : x ∈ S
  · obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl x hxS hxI
    have h1 : ∀ᶠ y in 𝓝[I ∩ Iio x] x, |f y| < |l| + 1 := by
      filter_upwards [hl'.eventually (Metric.ball_mem_nhds l one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) l
      rw [Real.dist_eq] at hy; linarith
    have h2 : ∀ᶠ y in 𝓝[I ∩ Ioi x] x, |f y| < |r| + 1 := by
      filter_upwards [hr'.eventually (Metric.ball_mem_nhds r one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) r
      rw [Real.dist_eq] at hy; linarith
    rw [eventually_nhdsWithin_iff] at h1 h2
    have h := h1.and h2
    set M := max (max (|l| + 1) (|r| + 1)) |f x|
    refine ⟨{y | y ∈ Set.Icc a b ∧ |f y| ≤ M}, ?_, ⟨M, fun y hy => hy.2⟩⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [h] with y hy12 hy
    obtain ⟨hy1, hy2⟩ := hy12
    refine ⟨hy, ?_⟩
    rcases lt_trichotomy y x with hyx | rfl | hyx
    · exact (hy1 ⟨hab hy, hyx⟩).le.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact le_max_right _ _
    · exact (hy2 ⟨hab hy, hyx⟩).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hcx : ContinuousWithinAt f (Set.Icc a b) x := (hc x hxI hxS).mono hab
    have h1 : ∀ᶠ y in 𝓝[Set.Icc a b] x, |f y| < |f x| + 1 := by
      filter_upwards [hcx.eventually (Metric.ball_mem_nhds (f x) one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) (f x)
      rw [Real.dist_eq] at hy; linarith
    exact ⟨{y | |f y| < |f x| + 1}, h1, ⟨|f x| + 1, fun y hy => le_of_lt hy⟩⟩

open Set in
/-- Library lemma (used from l08 on): a piecewise continuous real function is interval integrable
on every `[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn I f) {a b : ℝ} (hab : Set.uIcc a b ⊆ I) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff']
  obtain ⟨C, hC⟩ := hf.exists_bound (a := min a b) (b := max a b) hab
  obtain ⟨S, hc, -⟩ := hf (min a b) (max a b)
  have hS : volume (↑S : Set ℝ) = 0 := S.finite_toSet.measure_zero _
  refine IntegrableOn.congr_set_ae ?_ (sdiff_null_ae_eq_self (s := uIcc a b) hS).symm
  refine ⟨?_, .restrict_of_bounded (C := C) ?_ ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (f := f) (fun x hx => ?_)
      (measurableSet_uIcc.diff S.finite_toSet.measurableSet)
    exact (hc x ⟨hab hx.1, hx.1⟩ hx.2).mono (sdiff_subset.trans hab)
  · exact (measure_mono sdiff_subset).trans_lt measure_Icc_lt_top
  · exact ae_restrict_of_forall_mem (measurableSet_uIcc.diff S.finite_toSet.measurableSet)
      fun x hx => by simpa [Real.norm_eq_abs] using hC x hx.1

/-- Library lemma (used from l08 on): composing with a continuous map preserves piecewise
continuity. -/
theorem IsPiecewiseContinuousOn.comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) {g : E → F} (hg : Continuous g) :
    IsPiecewiseContinuousOn I (g ∘ f) := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨S, fun t ht hS => hg.continuousAt.comp_continuousWithinAt (hc t ht hS),
    fun s hs hsI => ?_⟩
  obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl s hs hsI
  exact ⟨⟨g l, hg.continuousAt.tendsto.comp hl'⟩, ⟨g r, hg.continuousAt.tendsto.comp hr'⟩⟩

/-- The integral `∫_a^b M(s) ds` of a matrix function `M : ℝ → ℝ^{k×l}`, taken entrywise: its
`(i, j)` entry is the oriented integral `∫_a^b M(s)ᵢⱼ ds` (so `∫_b^a = -∫_a^b`). An entry that is
not integrable on `[a, b]` contributes `0`; every use assumes `M` piecewise continuous on an
interval containing `a` and `b`, so the integrals are genuine.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.2. -/
@[blueprint "def:matIntegral"
  (title := "Integral of a matrix function")
  (statement := /-- Let $M : \mathbb{R} \to \mathbb{R}^{k\times l}$ and $a, b \in \mathbb{R}$.
    The integral of $M$ from $a$ to $b$ is the matrix $\int_a^bM(s)\,ds \in \mathbb{R}^{k\times l}$
    with entries
    \[
    \Bigl(\int_a^bM(s)\,ds\Bigr)_{ij} = \int_a^bM(s)_{ij}\,ds ,
    \]
    the oriented integral ($\int_b^a = -\int_a^b$). An entry that is not integrable on the
    interval between $a$ and $b$ is given the value $0$; every result assumes $M$ piecewise
    continuous (\cref{def:isPiecewiseContinuousOn}) on an interval containing $a$ and $b$, so
    every entry is integrable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.2 (the integral $\int_{t_0}^tA(s)\,ds$).
  -/)]
noncomputable def matIntegral {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ) (a b : ℝ) :
    Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun i j => ∫ s in a..b, M s i j

open Set in
/-- Helper (no book label, l08:pro:commutingcases): if `A(t)` commutes with every `A(s)`, `s`
between `t₀` and `t`, and the entries are interval integrable, then `A(t)` commutes with
`∫_{t₀}^t A`. -/
theorem commute_matIntegral_of_commute {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t : ℝ}
    (hint : ∀ i j, IntervalIntegrable (fun s => A s i j) volume t₀ t)
    (hc : ∀ s ∈ uIcc t₀ t, A t * A s = A s * A t) :
    Commute (A t) (matIntegral A t₀ t) := by
  ext i j
  simp only [matIntegral, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (hint k j).const_mul _,
    ← intervalIntegral.integral_finsetSum fun k _ => (hint i k).mul_const _]
  refine integral_congr fun s hs => ?_
  have := congrFun (congrFun (hc s hs) i) j
  simpa only [Matrix.mul_apply] using this

/-! ## From `Foundations/MatrixFunction.lean` -/

/-- Helper (no book label, l08:lem:log): sums `∑ aⱼ Xᶠ⁽ʲ⁾` of powers of one matrix
commute. -/
theorem commute_sum_smul_pow (X : Matrix (Fin n) (Fin n) ℂ) (s s' : Finset ℕ) (a b : ℕ → ℝ)
    (f g : ℕ → ℕ) :
    Commute (∑ j ∈ s, a j • X ^ f j) (∑ j ∈ s', b j • X ^ g j) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((Commute.pow_pow_self X _ _).smul_left _).smul_right _

/-- Helper (no book label, l08:lem:log): the finite logarithm series of a unipotent
matrix, `exp(∑_{j<K} (-1)ʲ/(j+1) X^{j+1}) = I + X` when `X^K = 0`. Proof: `Q(t) = (I + tX)⁻¹ =
∑ (-tX)ʲ` and `L(t) = ∑ (-1)ʲ t^{j+1}/(j+1) X^{j+1}` give `(Q e^L)' = 0`. -/
theorem exp_log_one_add_of_pow_eq_zero (X : Matrix (Fin n) (Fin n) ℂ) {K : ℕ} (hK : 0 < K)
    (hX : X ^ K = 0) :
    NormedSpace.exp (∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1)) • X ^ (j + 1)) = 1 + X := by
  set L : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1) * t ^ (j + 1)) • X ^ (j + 1) with hLdef
  set Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ∑ j ∈ Finset.range K, ((-t) ^ j) • X ^ j with hQdef
  set E : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => NormedSpace.exp (L t) with hEdef
  -- `Q t = (1 + tX)⁻¹`
  have hQ1 : ∀ t : ℝ, Q t * (1 + t • X) = 1 := by
    intro t
    have h := geom_sum_mul_neg ((-t) • X) K
    have e1 : 1 - (-t) • X = 1 + t • X := by rw [neg_smul, sub_neg_eq_add]
    have e2 : ((-t) • X) ^ K = 0 := by rw [smul_pow, hX, smul_zero]
    rw [e1, e2, sub_zero] at h
    simp only [smul_pow] at h
    exact h
  have hQ1' : ∀ t : ℝ, (1 + t • X) * Q t = 1 := by
    intro t
    have h := mul_neg_geom_sum ((-t) • X) K
    have e1 : 1 - (-t) • X = 1 + t • X := by rw [neg_smul, sub_neg_eq_add]
    have e2 : ((-t) • X) ^ K = 0 := by rw [smul_pow, hX, smul_zero]
    rw [e1, e2, sub_zero] at h
    simp only [smul_pow] at h
    exact h
  have hQd : ∀ t, DifferentiableAt ℝ Q t := fun t => by
    simp only [hQdef]; fun_prop
  -- `Q' = -Q X Q`
  have hQ' : ∀ t, HasDerivAt Q (-(Q t * X * Q t)) t := by
    intro t
    have hd := (hQd t).hasDerivAt
    have hp := hd.mul (((hasDerivAt_id' t).smul_const X).const_add 1)
    have hc : HasDerivAt (fun s => Q s * (1 + s • X)) 0 t := by
      simp only [hQ1]; exact hasDerivAt_const _ _
    have e := hp.unique hc
    simp only [one_smul] at e
    have e' : deriv Q t * (1 + t • X) = -(Q t * X) := eq_neg_of_add_eq_zero_left e
    have : deriv Q t = -(Q t * X * Q t) := by
      calc deriv Q t = deriv Q t * ((1 + t • X) * Q t) := by rw [hQ1', Matrix.mul_one]
        _ = (deriv Q t * (1 + t • X)) * Q t := by rw [Matrix.mul_assoc]
        _ = -(Q t * X * Q t) := by rw [e', neg_mul]
    rw [← this]; exact hd
  -- `L' = X Q`
  have hL' : ∀ t, HasDerivAt L (X * Q t) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.range K) fun j _ =>
      ((hasDerivAt_pow (j + 1) t).const_mul ((-1 : ℝ) ^ j / (j + 1))).smul_const (X ^ (j + 1))
    refine h.congr_deriv ?_
    rw [hQdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, ← pow_succ', neg_pow]
    congr 1
    push_cast
    field_simp
    ring
  have hcomm : ∀ s t, Commute (L s - L t) (L t) := fun s t =>
    (commute_sum_smul_pow X _ _ _ _ _ _).sub_left (commute_sum_smul_pow X _ _ _ _ _ _)
  -- `E' = X Q E`
  have hE' : ∀ t, HasDerivAt E (X * Q t * E t) t := by
    intro t
    have hfun : E = fun s => NormedSpace.exp (L s - L t) * E t := by
      funext s
      rw [hEdef, ← Matrix.exp_add_of_commute _ _ (hcomm s t), sub_add_cancel]
    have h0 : HasFDerivAt NormedSpace.exp (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] _) (L t - L t) := by
      rw [sub_self]; exact hasFDerivAt_exp_zero
    have h1 := h0.comp_hasDerivAt t ((hL' t).sub_const (L t))
    have h2 := h1.mul_const (E t)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => congrFun hfun s)
  -- `h = Q E` is constant
  have hh : ∀ t, HasDerivAt (fun s => Q s * E s) 0 t := by
    intro t
    have h := (hQ' t).mul (hE' t)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_assoc, neg_mul]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 1 0
  have hQ0 : Q 0 = 1 := by
    simp only [hQdef, neg_zero]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, zero_smul])
      (fun h => absurd (Finset.mem_range.2 hK) h)]
    simp
  have hE0 : E 0 = 1 := by
    simp [hEdef, hLdef]
  simp only [hQ0, hE0, Matrix.mul_one] at hconst
  have hL1 : L 1 = ∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1)) • X ^ (j + 1) := by
    simp [hLdef]
  rw [← hL1]
  change E 1 = 1 + X
  calc E 1 = (1 + (1 : ℝ) • X) * (Q 1 * E 1) := by rw [← Matrix.mul_assoc, hQ1', Matrix.one_mul]
    _ = 1 + X := by rw [hconst, Matrix.mul_one, one_smul]

/-- Helper (no book label, l08:lem:log): `exp(cI) = e^c I` for complex `c`. -/
theorem exp_smul_one_complex (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.exp c • 1 := by
  have hf : Continuous (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [Algebra.algebraMap_eq_smul_one']; fun_prop
  have h := NormedSpace.map_exp (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) hf c
  simp only [Algebra.algebraMap_eq_smul_one] at h
  refine h.symm.trans ?_
  rw [← Complex.exp_eq_exp_ℂ]

/-- Helper (no book label, l08:lem:log): a Jordan block `J_k(μ)`, `μ ≠ 0`, has a
logarithm `(log μ)I + ∑ (-1)ʲ/(j+1) (N/μ)^{j+1}` (`N = J_k(0)`). -/
theorem exists_exp_eq_jordanBlock (k : ℕ) (μ : ℂ) (hμ : μ ≠ 0) :
    ∃ Λ : Matrix (Fin k) (Fin k) ℂ, NormedSpace.exp Λ = jordanBlock k μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, Subsingleton.elim _ _⟩
  set N := jordanBlock k (0 : ℂ)
  have hN : N ^ k = 0 := jordanBlock_zero_pow_eq_zero k k le_rfl
  have hX : (μ⁻¹ • N) ^ k = 0 := by rw [smul_pow, hN, smul_zero]
  refine ⟨Complex.log μ • (1 : Matrix (Fin k) (Fin k) ℂ) +
    ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ j / (j + 1)) • (μ⁻¹ • N) ^ (j + 1), ?_⟩
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), exp_smul_one_complex,
    exp_log_one_add_of_pow_eq_zero _ hk hX, Complex.exp_log hμ, smul_one_mul, smul_add, smul_smul,
    mul_inv_cancel₀ hμ, one_smul, jordanBlock_eq_smul_one_add]

/-- Every invertible complex matrix has a logarithm: if `det M` is invertible, there is a complex
matrix `Λ` with `e^Λ = M`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 8.3. -/
@[blueprint "thm:exists-exp-eq-of-isUnit-det"
  (title := "Matrix logarithm")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{C}^{n\times n}$ with $\det M$ invertible, that is
    $\det M \ne 0$. Then $M$ has a logarithm: there is $\Lambda \in \mathbb{C}^{n\times n}$ with
    \[
    e^{\Lambda} = M .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~8.3.
  -/)
  (proof := /-- Write $M = VJV^{-1}$ in Jordan form, with blocks $J_k(\mu)$; every $\mu \ne 0$
    because $M$ is invertible. It suffices to find a logarithm of each block, since
    $e^{V\operatorname{Diag}(\Lambda_1, \dots, \Lambda_p)V^{-1}} =
    V\operatorname{Diag}(e^{\Lambda_1}, \dots, e^{\Lambda_p})V^{-1}$. For a single block
    $J_k(\mu) = \mu(I + N/\mu)$ with $N = J_k(0)$ nilpotent, $N^k = 0$, put
    \[
    \Lambda = (\log\mu)I + \sum_{j=0}^{k-1}\frac{(-1)^{j}}{j+1}\Bigl(\frac{N}{\mu}\Bigr)^{j+1} ,
    \]
    where $\log\mu$ is any complex logarithm of $\mu$. The two summands commute, so
    $e^{\Lambda} = e^{\log\mu}\,e^{\log(I + N/\mu)}$, where the finite sum is the terminating
    series of $\log(I + N/\mu)$. The identity $e^{\log(1 + z)} = 1 + z$ of formal power series
    gives $e^{\log(I + N/\mu)} = I + N/\mu$, hence $e^{\Lambda} = \mu(I + N/\mu) = J_k(\mu)$. -/)]
theorem exists_exp_eq_of_isUnit_det (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp Λ = M := by
  obtain ⟨s, lam, hlam, hσ⟩ := exists_injective_range_eq_spectrum M
  obtain ⟨q, ev, k, h, P, hP, hA⟩ := exists_eq_mul_jordanMatrix_mul_inv M lam hlam hσ
  have hne : ∀ b, lam (ev b) ≠ 0 := by
    intro b h0
    have hmem : lam (ev b) ∈ spectrum ℂ M := hσ ▸ Set.mem_range_self _
    rw [h0, spectrum.zero_mem_iff] at hmem
    exact hmem ((Matrix.isUnit_iff_isUnit_det M).2 hM)
  choose Λb hΛb using fun b => exists_exp_eq_jordanBlock (k b) (lam (ev b)) (hne b)
  set e := finSigmaFinEquiv.trans (finCongr h)
  have hre : NormedSpace.exp (Matrix.reindex e e (Matrix.blockDiagonal' Λb)) =
      Matrix.reindex e e (NormedSpace.exp (Matrix.blockDiagonal' Λb)) := by
    have hc : Continuous fun x : Matrix (Σ b, Fin (k b)) (Σ b, Fin (k b)) ℂ =>
        Matrix.reindex e e x := continuous_id.matrix_reindex e e
    exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom hc _).symm
  refine ⟨P * Matrix.reindex e e (Matrix.blockDiagonal' Λb) * P⁻¹, ?_⟩
  have hb : NormedSpace.exp Λb = fun b => jordanBlock (k b) (lam (ev b)) := by
    funext b; rw [← hΛb b]; exact congrFun (Pi.exp_def Λb) b
  rw [Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det P).2 hP), hre,
    Matrix.exp_blockDiagonal', hb]
  rw [hA]
  rfl

/-! ## From `Model/LTV.lean` -/

/-- The discrete-time state transition matrix of a sequence `A : ℤ → ℝ^{n×n}`: for integers
`t > τ`, `Φ_d(t, τ) = A(t-1)A(t-2)⋯A(τ)`, the ordered product of `A(τ), …, A(t-1)` with the latest
factor on the left, and `Φ_d(τ, τ) = I`. For `t < τ`, where the book gives no definition, the
value is `I` and is never used: every statement assumes `τ ≤ t`, and the inverse
`Φ(s, t) = Φ_d(t, s)⁻¹` is written out where it is needed (`dtSTM_extended_mul`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.1. -/
@[blueprint "def:dtSTM"
  (title := "Discrete-time state transition matrix")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$. For integers
    $t \ge \tau$ the \emph{state transition matrix} of the sequence $A(\cdot)$ is
    \[
    \Phi_d(t, \tau) =
    \begin{cases}
    A(t-1)A(t-2)\cdots A(\tau), & t > \tau,\\
    I, & t = \tau ,
    \end{cases}
    \]
    the product of the $t - \tau$ matrices $A(\tau), \dots, A(t-1)$, latest on the left. (For
    $t < \tau$ the value is set to $I$; it is never used.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.1.
  -/)]
def dtSTM (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.range (t - τ).toNat).map fun k => A (τ + k)).reverse.prod

/-- Dictionary entry `IsLTVSolutionOn` (book l08:thm:peanobaker (proof: "which is what a
solution of an equation with piecewise continuous coefficients means"), l08:thm:zi; module
`Model/LTV`): `x` solves `ẋ = A(t)x` on the set `I` (an interval in use): `x` is continuous on `I`
and has derivative `A(t)x(t)` within `I` (one-sided at an endpoint) at every point of `I` outside a
set `S` with finitely many points in every bounded interval (the jumps of `A`). At points of `S`
only continuity is required; the book's one-sided derivatives there follow from the integral form.
This is the classical solution notion for time-varying systems, not ControlLib's Carathéodory
`ContinuousLTV.IsTrajectoryOn`. -/
@[blueprint "def:isLTVSolutionOn"
  (title := "Solution of $\\dot x = A(t)x$ on a set")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and $A : \mathbb{R} \to \mathbb{R}^{n\times n}$.
    A function $x : \mathbb{R} \to \mathbb{R}^n$ is a \emph{solution of $\dot x = A(t)x$ on
    $I$} if
    \begin{itemize}
    \item $x$ is continuous on $I$, and
    \item there is a set $S \subseteq \mathbb{R}$ with finitely many points in every bounded
      interval such that at every $t \in I \setminus S$ the restriction of $x$ to $I$ is
      differentiable with
      \[
      \dot x(t) = A(t)x(t)
      \]
      (a one-sided derivative at an endpoint of $I$).
    \end{itemize}
    At the points of $S$ (in use, the jumps of $A$) only continuity of $x$ is required; the
    values of $x$ outside $I$ play no role. This is the classical solution notion for
    time-varying systems, distinct from ControlLib's trajectories
    \cref{def:continuousLTV-isTrajectoryOn} (Carath\'eodory solutions).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3 (proof) and Theorem~8.5.
  -/)]
def IsLTVSolutionOn (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x I ∧ ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
    ∀ t ∈ I, t ∉ S → HasDerivWithinAt x (A t *ᵥ x t) I t

/-- Dictionary entry `IsLTVForcedSolutionOn` (book l08:thm:forced, l08:pro:cob; module
`Model/LTV`): `x` solves `ẋ = A(t)x + B(t)u(t)` on `I`, in the sense of `IsLTVSolutionOn`:
continuous on `I`, with derivative `A(t)x(t) + B(t)u(t)` within `I` off a set with finitely many
points in every bounded interval (the jumps of `A`, `B`, `u`). This is the classical solution
notion for time-varying systems, not ControlLib's Carathéodory `ContinuousLTV.IsTrajectoryOn`. -/
@[blueprint "def:isLTVForcedSolutionOn"
  (title := "Solution of $\\dot x = A(t)x + B(t)u$ on a set")
  (statement := /-- Let $I \subseteq \mathbb{R}$, $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ (the columns indexed by a finite set) and
    $u : \mathbb{R} \to \mathbb{R}^m$. A function $x : \mathbb{R} \to \mathbb{R}^n$ is a
    \emph{solution of $\dot x = A(t)x + B(t)u$ on $I$} if
    \begin{itemize}
    \item $x$ is continuous on $I$, and
    \item there is a set $S \subseteq \mathbb{R}$ with finitely many points in every bounded
      interval such that at every $t \in I \setminus S$ the restriction of $x$ to $I$ is
      differentiable with
      \[
      \dot x(t) = A(t)x(t) + B(t)u(t)
      \]
      (a one-sided derivative at an endpoint of $I$).
    \end{itemize}
    At the points of $S$ (in use, the jumps of $A$, $B$, $u$) only continuity of $x$ is
    required; the values of $x$ outside $I$ play no role. This is the classical solution notion
    for time-varying systems, distinct from ControlLib's trajectories
    \cref{def:continuousLTV-isTrajectoryOn} (Carath\'eodory solutions).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.7 and Proposition~8.5.
  -/)]
def IsLTVForcedSolutionOn {ι : Type*} [Fintype ι] (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x I ∧ ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
    ∀ t ∈ I, t ∉ S → HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) I t

/-- The matrix function `X` solves `Ẋ = A(t)X` on `I`: every column of `X` solves `ẋ = A(t)x` on
`I` in the sense of `IsLTVSolutionOn`. Columnwise, so no matrix norm is involved.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3 and Definition 8.2. -/
@[blueprint "def:isLTVMatSolutionOn"
  (title := "Solution of Ẋ = A(t)X on an interval")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and $A : \mathbb{R} \to \mathbb{R}^{n\times n}$.
    A matrix function $X : \mathbb{R} \to \mathbb{R}^{n\times n}$ \emph{solves
    $\dot X = A(t)X$ on $I$} if every column $x_j(t)$ of $X(t)$ solves $\dot x = A(t)x$ on $I$
    (\cref{def:isLTVSolutionOn}). Equivalently, $X$ is continuous on $I$ and has derivative
    $A(t)X(t)$ within $I$ at every point of $I$ outside a set with finitely many points in every
    bounded interval.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3 and Definition~8.2.
  -/)]
def IsLTVMatSolutionOn (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, IsLTVSolutionOn I A (fun t i => X t i j)

/-- `X` is a fundamental matrix of `ẋ = A(t)x` on `I`: it solves `Ẋ = A(t)X` on `I`
(`IsLTVMatSolutionOn`) and `X(t₀)` is invertible (`det X(t₀)` is a unit) at some `t₀ ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.2. -/
@[blueprint "def:isFundamentalMatrix"
  (title := "Fundamental matrix")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and $A : \mathbb{R} \to \mathbb{R}^{n\times n}$.
    A matrix function $X : \mathbb{R} \to \mathbb{R}^{n\times n}$ is a \emph{fundamental
    matrix} of $\dot x = A(t)x$ on $I$ if
    \begin{itemize}
    \item $X$ solves $\dot X = A(t)X$ on $I$ (\cref{def:isLTVMatSolutionOn}), and
    \item $X$ is invertible at one time: $\det X(t_0) \ne 0$ for some $t_0 \in I$.
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.2.
  -/)]
def IsFundamentalMatrix (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, IsUnit (X t₀).det

/-- The `k`-th term `Π_k(t)` of the Peano–Baker series of `A` from `τ`: `Π_0(t) = I` and
`Π_{k+1}(t) = ∫_τ^t A(s)Π_k(s) ds`, the integral taken entrywise (`matIntegral`) and oriented, so
also for `t < τ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3. -/
@[blueprint "def:matPeanoBakerTerm"
  (title := "Terms of the Peano–Baker series")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $\tau \in \mathbb{R}$. The
    terms $\Pi_k(t)$ of the Peano--Baker series of $A$ from $\tau$ are
    \[
    \Pi_0(t) = I, \qquad \Pi_{k+1}(t) = \int_\tau^t A(s)\Pi_k(s)\,ds ,
    \]
    with the entrywise integral (\cref{def:matIntegral}), oriented when $t < \tau$. Thus
    $\Pi_k(t)$ is the iterated integral
    $\int_\tau^t A(s_1)\int_\tau^{s_1} A(s_2) \cdots \int_\tau^{s_{k-1}} A(s_k)\,ds_k \cdots ds_1$.
    These are the terms of ControlLib's \cref{def:peanoBakerTerm} (there with Bochner integrals
    and the arguments in a different order).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3.
  -/)]
noncomputable def matPeanoBakerTerm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => matIntegral (fun s => A s * matPeanoBakerTerm A τ k s) τ t

/-- The Peano–Baker series `Π(t, τ) = ∑_k Π_k(t)` of `A` from `τ` (terms `matPeanoBakerTerm`). It
is `0` where the series is not summable; for `A` piecewise continuous on `[τ, t₁]` the partial
sums converge uniformly on `[τ, t₁]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3. -/
@[blueprint "def:peanoBaker"
  (title := "Peano–Baker series")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $t, \tau \in \mathbb{R}$.
    The \emph{Peano--Baker series} of $A$ is
    \[
    \Pi(t, \tau) = \sum_{k=0}^\infty \Pi_k(t)
    = I + \int_\tau^t A(s_1)\,ds_1
    + \int_\tau^t A(s_1)\int_\tau^{s_1} A(s_2)\,ds_2\,ds_1 + \cdots ,
    \]
    with the terms $\Pi_k$ of \cref{def:matPeanoBakerTerm} (from $\tau$); it is taken to be $0$
    where the series does not converge. For $A$ piecewise continuous on $[\tau, t_1]$ the partial
    sums converge uniformly on $[\tau, t_1]$
    (\cref{thm:tendstoUniformlyOn-sum-matPeanoBakerTerm}).
    This is the same Peano--Baker series as ControlLib's \cref{def:stateTransitionMatrix}, here
    with entrywise integrals and for piecewise-continuous $A$ on an interval.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3.
  -/)]
noncomputable def peanoBaker (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' k, matPeanoBakerTerm A τ k t

/-- The state transition matrix `Φ(t, τ)` of `ẋ = A(t)x`, defined as the Peano–Baker series
`Π(t, τ)` (`peanoBaker`). The book defines `Φ(t, τ) = X(t)X(τ)⁻¹` for any fundamental matrix `X`;
that is the theorem `stm_eq_mul_inv_of_isFundamentalMatrix`. Meaningful when `A` is piecewise
continuous on an interval containing `t` and `τ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.3 and Proposition 8.4. -/
@[blueprint "def:stm"
  (title := "State transition matrix of ẋ = A(t)x")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$. The \emph{state transition
    matrix} of $\dot x = A(t)x$ is
    \[
    \Phi(t, \tau) = \Pi(t, \tau) \qquad (t, \tau \in \mathbb{R}) ,
    \]
    the Peano--Baker series of \cref{def:peanoBaker}. The book defines
    $\Phi(t, \tau) = X(t)X(\tau)^{-1}$ for any fundamental matrix $X$
    (\cref{def:isFundamentalMatrix}); for $A$ piecewise continuous on an interval this agrees with
    the series for all $t, \tau$ in the interval
    (\cref{thm:stm-eq-mul-inv-of-isFundamentalMatrix}). This is the same Peano--Baker series as
    ControlLib's \cref{def:stateTransitionMatrix}, here with entrywise integrals and for
    piecewise-continuous $A$ on an interval.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.3 and Proposition~8.4.
  -/)]
noncomputable def stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  peanoBaker A t τ

/-- Dictionary entry `IsLyapunovTransformation` (book l08:def:lyapunov, l08:cor:reducible;
module `Model/LTV`): `P` is a Lyapunov transformation on `I`: `P(t)` is invertible for every
`t ∈ I`, differentiable in the book's convention (§8.6: continuous on `I`, with a derivative `P'(t)`
within `I` except on a set with finitely many points in every bounded interval), and `P`, `P⁻¹` and
`Ṗ` are bounded on `I`. Real or complex entries (`𝕂`; l08:cor:reducible needs complex `Q⁻¹`).
DECISION: "bounded" is an entrywise bound `‖·‖ ≤ c` (all matrix norms are equivalent, and this
avoids Mathlib's sup norm on vectors); `Ṗ` is bounded where it exists. -/
@[blueprint "def:isLyapunovTransformation"
  (title := "Lyapunov transformation")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let
    $I \subseteq \mathbb{R}$, and let $P : \mathbb{R} \to \mathbb{K}^{n\times n}$. Then $P$ is a
    \emph{Lyapunov transformation on $I$} if
    \begin{itemize}
    \item $P$ is continuous on $I$, and $P(t)$ is invertible ($\det P(t) \ne 0$) for every
      $t \in I$, and
    \item there are a set $S \subseteq \mathbb{R}$ with finitely many points in every bounded
      interval, a function $P' : \mathbb{R} \to \mathbb{K}^{n\times n}$ and a constant
      $c \in \mathbb{R}$ such that for every $t \in I$ and all indices $i, j$
      \[
      \lvert P(t)_{ij}\rvert \le c, \qquad \lvert (P(t)^{-1})_{ij}\rvert \le c,
      \]
      and, if moreover $t \notin S$, the restriction of $P_{ij}$ to $I$ is differentiable at $t$
      with $\dot P_{ij}(t) = P'(t)_{ij}$ and $\lvert P'(t)_{ij}\rvert \le c$.
    \end{itemize}
    That is, $P$ is differentiable on $I$ in the sense of Section~8.6 (continuous, with a
    derivative off finitely many points in every bounded interval), and $P$, $P^{-1}$ and
    $\dot P$ are bounded on $I$, entry by entry.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.4.
  -/)]
def IsLyapunovTransformation {𝕂 : Type*} [RCLike 𝕂] (I : Set ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) 𝕂) : Prop :=
  ContinuousOn P I ∧ (∀ t ∈ I, IsUnit (P t).det) ∧
    ∃ (S : Set ℝ) (P' : ℝ → Matrix (Fin n) (Fin n) 𝕂) (c : ℝ),
      (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
      ∀ t ∈ I, (∀ i j, ‖P t i j‖ ≤ c ∧ ‖(P t)⁻¹ i j‖ ≤ c) ∧
        (t ∉ S → ∀ i j, HasDerivWithinAt (fun s => P s i j) (P' t i j) I t ∧ ‖P' t i j‖ ≤ c)

/-- Dictionary entry `IsPeriodicLTV` (book l08:def:periodic; module `Model/LTV`): `ẋ = A(t)x` is
`T`-periodic: `T > 0`, `A` is piecewise continuous on `ℝ` (`IsPiecewiseContinuousOn Set.univ`),
and `A(t + T) = A(t)` for all real `t`. -/
@[blueprint "def:isPeriodicLTV"
  (title := "Periodic system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$. The
    system $\dot x = A(t)x$ is \emph{$T$-periodic} if
    \begin{itemize}
    \item $T > 0$,
    \item $A$ is piecewise continuous on $\mathbb{R}$ (\cref{def:isPiecewiseContinuousOn}), and
    \item $A(t + T) = A(t)$ for all $t \in \mathbb{R}$.
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.5.
  -/)]
def IsPeriodicLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : Prop :=
  0 < T ∧ IsPiecewiseContinuousOn Set.univ A ∧ ∀ t, A (t + T) = A t

/-- Dictionary entry `monodromy` (book l08:def:periodic; module `Model/LTV`): the monodromy
matrix `M = Φ(T, 0)` of a `T`-periodic system. The Floquet multipliers are the eigenvalues of `M`
read over `ℂ`, `σ(M) = spectrum ℂ (complexify M)` (with multiplicity through the characteristic
polynomial), and a Floquet exponent of a multiplier `μ` is any `ρ ∈ ℂ` with `e^{ρT} = μ`; neither
has a definition of its own. -/
@[blueprint "def:monodromy"
  (title := "Monodromy matrix")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and $T \in \mathbb{R}$, and let
    $\Phi$ be the state transition matrix of $\dot x = A(t)x$ (\cref{def:stm}). The
    \emph{monodromy matrix} is
    \[
    M = \Phi(T, 0) \in \mathbb{R}^{n\times n} .
    \]
    When the system is $T$-periodic (\cref{def:isPeriodicLTV}), the eigenvalues
    $\mu_1, \dots, \mu_n \in \mathbb{C}$ of $M$, viewed as a complex matrix
    (\cref{def:matrix-complexify}), are the \emph{Floquet multipliers}, and any
    $\rho \in \mathbb{C}$ with $e^{\rho T} = \mu$ is a \emph{Floquet exponent} of the multiplier
    $\mu$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.5.
  -/)]
noncomputable def monodromy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  stm A T 0

/-- Helper (no book label, l08:pro:dtstm): induction over integers `t ≥ s`. -/
theorem int_induction_from {s : ℤ} {P : ℤ → Prop} (h0 : P s)
    (h1 : ∀ t, s ≤ t → P t → P (t + 1)) : ∀ t, s ≤ t → P t := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
  clear ht
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := h1 (s + k) (by omega) ih
    rwa [Nat.cast_succ, ← add_assoc]

/-- Helper (no book label, l08:def:dtstm): `dtSTM` as a product over `List.range` in `ℕ`. -/
theorem dtSTM_eq_map (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) :
    dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (τ + k)).reverse.prod := by
  simp [dtSTM, ← List.map_eq_flatMap, List.map_map, Function.comp_def]

/-- The discrete-time state transition matrix satisfies `Φ_d(τ, τ) = I` for every integer `τ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.1 and Proposition 8.1. -/
@[blueprint "thm:dtSTM-self"
  (title := "The discrete-time transition matrix at equal times")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$. For every
    integer $\tau$, $\Phi_d(\tau, \tau) = I$ (\cref{def:dtSTM}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.1 and Proposition~8.1(i).
  -/)
  (proof := /-- $\Phi_d(\tau, \tau)$ is the empty product, $I$. -/)]
theorem dtSTM_self (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (τ : ℤ) : dtSTM A τ τ = 1 := by
  simp [dtSTM_eq_map]

/-- For integers `τ ≤ t`, `Φ_d(t+1, τ) = A(t)Φ_d(t, τ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:dtSTM-succ"
  (title := "One step of the discrete-time transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $\tau \le t$ be integers. Then (\cref{def:dtSTM})
    \[
    \Phi_d(t+1, \tau) = A(t)\Phi_d(t, \tau) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1(iii).
  -/)
  (proof := /-- $\Phi_d(t+1, \tau)$ is the product of $A(\tau), \dots, A(t)$, latest on the left;
    splitting off the last factor $A(t)$ leaves the product of $A(\tau), \dots, A(t-1)$, which is
    $\Phi_d(t, \tau)$. -/)]
theorem dtSTM_succ (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {t τ : ℤ} (h : τ ≤ t) :
    dtSTM A (t + 1) τ = A t * dtSTM A t τ := by
  have hN : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  have hk : τ + ((t - τ).toNat : ℤ) = t := by omega
  rw [dtSTM_eq_map, dtSTM_eq_map, hN, List.range_succ, List.map_append, List.reverse_append,
    List.prod_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, hk]

/-- For integers `τ ≤ t`, `Φ_d(t, τ) = ∏_{k=0}^{t-τ-1} A(t-1-k) = A(t-1)A(t-2)⋯A(τ)`, the factors
multiplied in the order `k = 0, 1, …` (left to right).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.1. -/
@[blueprint "thm:dtSTM-eq-prod-of-le"
  (title := "The discrete-time transition matrix as an ordered product")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $\tau \le t$ be integers. Then (\cref{def:dtSTM})
    \[
    \Phi_d(t, \tau) = A(t-1)A(t-2)\cdots A(\tau) ,
    \]
    the ordered product of $A(t-1-k)$ over $k = 0, 1, \dots, t-\tau-1$, read left to right (the
    empty product $I$ when $t = \tau$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.1.
  -/)
  (proof := /-- Induction on $t \ge \tau$. For $t = \tau$ both sides are $I$
    (\cref{thm:dtSTM-self}). By \cref{thm:dtSTM-succ},
    $\Phi_d(t+1, \tau) = A(t)\Phi_d(t, \tau)$, which puts the new factor $A(t)$, the $k = 0$
    factor at time $t+1$, on the left of the product for $t$. -/)]
theorem dtSTM_eq_prod_of_le (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (τ : ℤ) :
    ∀ t, τ ≤ t →
      dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (t - 1 - k)).prod := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  have hN : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  rw [dtSTM_succ A ht, ih, hN, List.range_succ_eq_map]
  simp only [List.map_cons, List.prod_cons, List.map_map]
  congr 1
  · simp
  · refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]; congr 1; push_cast; ring

/-- For integers `r ≤ s ≤ t`, `Φ_d(t, s)Φ_d(s, r) = Φ_d(t, r)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:dtSTM-mul"
  (title := "Composition rule for the discrete-time transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $r \le s \le t$ be integers. Then (\cref{def:dtSTM})
    \[
    \Phi_d(t, s)\Phi_d(s, r) = \Phi_d(t, r) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1(ii).
  -/)
  (proof := /-- Induction on $t \ge s$. For $t = s$, $\Phi_d(s, s) = I$
    (\cref{thm:dtSTM-self}). The step multiplies both sides on the left by $A(t)$ and uses
    \cref{thm:dtSTM-succ} twice, once from $s$ and once from $r$. -/)]
theorem dtSTM_mul (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {s r : ℤ} (hrs : r ≤ s) :
    ∀ t, s ≤ t → dtSTM A t s * dtSTM A s r = dtSTM A t r := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  rw [dtSTM_succ A ht, dtSTM_succ A (hrs.trans ht), Matrix.mul_assoc, ih]

/-- For integers `s ≤ t`, `det Φ_d(t, s) = ∏_{τ=s}^{t-1} det A(τ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:dtSTM-det"
  (title := "Determinant of the discrete-time transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $s \le t$ be integers. Then (\cref{def:dtSTM})
    \[
    \det\Phi_d(t, s) = \prod_{\tau = s}^{t-1}\det A(\tau)
    = \det A(t-1)\det A(t-2)\cdots\det A(s) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1(iv).
  -/)
  (proof := /-- Induction on $t \ge s$: $\det\Phi_d(s, s) = \det I = 1$, the empty product, and
    by \cref{thm:dtSTM-succ} and multiplicativity of the determinant,
    $\det\Phi_d(t+1, s) = \det A(t)\det\Phi_d(t, s)$. -/)]
theorem dtSTM_det (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (s : ℤ) :
    ∀ t, s ≤ t → (dtSTM A t s).det = ∏ τ ∈ Finset.Ico s t, (A τ).det := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  rw [dtSTM_succ A ht, det_mul, ih, ← Order.succ_eq_add_one,
    ← Finset.insert_Ico_right_eq_Ico_succ ht, Finset.prod_insert (by simp)]

/-- For integers `s ≤ t`, `Φ_d(t, s)⁻¹ = A(s)⁻¹A(s+1)⁻¹⋯A(t-1)⁻¹`. Here `M⁻¹` is Mathlib's matrix
inverse (the zero matrix when `M` is singular), for which `(MN)⁻¹ = N⁻¹M⁻¹` always holds; when
every `A(τ)`, `s ≤ τ ≤ t-1`, is invertible, both sides are genuine inverses.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:dtSTM-inv"
  (title := "Inverse of the discrete-time transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $s \le t$ be integers. Then (\cref{def:dtSTM})
    \[
    \Phi_d(t, s)^{-1} = A(s)^{-1}A(s+1)^{-1}\cdots A(t-1)^{-1} .
    \]
    Here $M^{-1}$ is the inverse of $M$ when $M$ is invertible and the zero matrix otherwise; in
    particular, when $A(\tau)$ is invertible for every $s \le \tau \le t-1$, so is
    $\Phi_d(t, s)$ (\cref{thm:isUnit-det-dtSTM-iff}) and both sides are genuine inverses.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1(v).
  -/)
  (proof := /-- Induction on $t \ge s$, starting from $I^{-1} = I$. By \cref{thm:dtSTM-succ},
    $\Phi_d(t+1, s)^{-1} = \bigl(A(t)\Phi_d(t, s)\bigr)^{-1} = \Phi_d(t, s)^{-1}A(t)^{-1}$:
    the rule $(MN)^{-1} = N^{-1}M^{-1}$ holds for all square $M, N$ with this convention (if
    either is singular, so is $MN$, and both sides are $0$). -/)]
theorem dtSTM_inv (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (s : ℤ) :
    ∀ t, s ≤ t →
      (dtSTM A t s)⁻¹ = ((List.range (t - s).toNat).map fun k : ℕ => (A (s + k))⁻¹).prod := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  have hN : (t + 1 - s).toNat = (t - s).toNat + 1 := by omega
  have hk : s + ((t - s).toNat : ℤ) = t := by omega
  rw [dtSTM_succ A ht, Matrix.mul_inv_rev, ih, hN, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, Matrix.mul_one, hk]

/-- Helper (no book label, l08:pro:dtstm): `Φ(a, b)` is invertible when every `A(τ)`,
`b ≤ τ < a`, is. -/
theorem isUnit_det_dtSTM (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {a b : ℤ} (hba : b ≤ a)
    (h : ∀ τ, b ≤ τ → τ < a → IsUnit (A τ).det) : IsUnit (dtSTM A a b).det := by
  rw [dtSTM_det A b a hba, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro τ hτ
  rw [Finset.mem_Ico] at hτ
  exact (h τ hτ.1 hτ.2).ne_zero

/-- `l08:def:dtstm` For integers `t ≥ τ` the state transition matrix of `A(·)` is
`Φ(t, τ) = A(t-1)A(t-2)⋯A(τ)` for `t > τ` and `Φ(τ, τ) = I`.
DECISION: integer times (`ℤ`, the standing assumption `l08:standing:26`); `dtSTM` is
the ordered product; the statement writes it as the list `[A(t-1), …, A(τ)]` multiplied left to
right. -/
private theorem dtSTM_eq_prod (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    (∀ τ, dtSTM A τ τ = 1) ∧
    ∀ t τ : ℤ, τ < t →
      dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (t - 1 - k)).prod :=
  ⟨dtSTM_self A, fun t τ h => dtSTM_eq_prod_of_le A τ t h.le⟩

/-- `l08:thm:dtresponse`; `l08:thm:response` (part: discrete time) For every `t ≥ t₀`,
`x(t) = Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} Φ(t, τ+1)B(τ)u(τ)`
and `y(t) = C(t)Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} C(t)Φ(t, τ+1)B(τ)u(τ) + D(t)u(t)` (empty sum zero).
The system is linear (`l06:def:linear`), and its response map decomposes into the zero-input part
`x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state part linear in `u`.
DECISION: `x` is any solution from `t₀` (`x(t+1) = A(t)x(t) + B(t)u(t)` for `t ≥ t₀`), `y` any
signal with `y = Cx + Du` for `t ≥ t₀`; the response map `S t₀ x₀ u t` is the output formula;
"linear" is the approved `IsLinearResponse ⊤ t₀ (S t₀)` (all inputs: sums are finite). -/
private theorem dtLTV_response (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    let S : ℤ → (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun t₀ x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    (∀ (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (y : ℤ → Fin p → ℝ),
      (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (∀ t, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) →
      ∀ t, t₀ ≤ t →
        x t = dtSTM A t t₀ *ᵥ x t₀ +
          (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) ∧
        y t = S t₀ (x t₀) u t) ∧
    (∀ t₀, IsLinearResponse ⊤ t₀ (S t₀)) ∧
    (∀ t₀ x₀ t, S t₀ x₀ 0 t = C t *ᵥ (dtSTM A t t₀ *ᵥ x₀)) ∧
    (∀ t₀ x₀ u t, S t₀ x₀ u t = S t₀ x₀ 0 t + S t₀ 0 u t) ∧
    ∀ t₀ (α₁ α₂ : ℝ) (u₁ u₂ : ℤ → Fin m → ℝ) t,
      S t₀ 0 (α₁ • u₁ + α₂ • u₂) t = α₁ • S t₀ 0 u₁ t + α₂ • S t₀ 0 u₂ t := by
  intro S
  refine ⟨fun t₀ u x y hx hy => ?_, fun t₀ α₁ α₂ x₁ x₂ u₁ _ u₂ _ t _ => ?_, fun t₀ x₀ t => ?_,
    fun t₀ x₀ u t => ?_, fun t₀ α₁ α₂ u₁ u₂ t => ?_⟩
  · have hxt : ∀ t, t₀ ≤ t → x t = dtSTM A t t₀ *ᵥ x t₀ +
        (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) := by
      refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
      have hsum : ∑ τ ∈ Finset.Ico t₀ (t + 1), dtSTM A (t + 1) (τ + 1) *ᵥ (B τ *ᵥ u τ) =
          A t *ᵥ (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) + B t *ᵥ u t := by
        have hI : Finset.Ico t₀ (t + 1) = insert t (Finset.Ico t₀ t) := by
          rw [← Order.succ_eq_add_one, Finset.insert_Ico_right_eq_Ico_succ ht]
        rw [hI, Finset.sum_insert (by simp), dtSTM_self, one_mulVec, mulVec_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [Finset.mem_Ico] at hτ
        rw [dtSTM_succ A (by omega), ← mulVec_mulVec]
      rw [hx t ht, ih, hsum, dtSTM_succ A ht, mulVec_add, ← mulVec_mulVec]
      abel
    exact fun t ht => ⟨hxt t ht, by
      rw [hy t ht, hxt t ht]
      simp only [S, mulVec_add, mulVec_sum]⟩
  · simp only [S, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    module
  · simp [S]
  · simp only [S, Pi.zero_apply, mulVec_zero, Finset.sum_const_zero, add_zero, zero_add]
    abel
  · simp only [S, mulVec_zero, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, zero_add]
    module

/-- `l08:pro:dtstm` For all integers `t ≥ s ≥ r`: (i) `Φ(t, t) = I`; (ii)
`Φ(t, s)Φ(s, r) = Φ(t, r)`;
(iii) `Φ(t+1, s) = A(t)Φ(t, s)`; (iv) `det Φ(t, s) = det A(t-1)⋯det A(s)`; (v) `Φ(t, s)` is
invertible iff every `A(τ)`, `s ≤ τ ≤ t-1`, is; then `Φ(t, s)⁻¹ = A(s)⁻¹A(s+1)⁻¹⋯A(t-1)⁻¹`, and
with `Φ(s, t) := Φ(t, s)⁻¹` the composition rule (ii) holds for all triples of times at which the
matrices are defined.
DECISION: the extended `Φ` of (v) is the local `Φe a b` (`dtSTM A a b` for `b ≤ a`, else
`(dtSTM A b a)⁻¹`), "defined" is `Def a b` (`b ≤ a`, or every `A(τ)`, `a ≤ τ < b`, invertible),
so no junk inverse enters the extended rule. -/
private theorem dtSTM_props (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    let Def : ℤ → ℤ → Prop := fun a b => b ≤ a ∨ ∀ τ, a ≤ τ → τ < b → IsUnit (A τ).det
    let Φe : ℤ → ℤ → Matrix (Fin n) (Fin n) ℝ := fun a b =>
      if b ≤ a then dtSTM A a b else (dtSTM A b a)⁻¹
    (∀ t s r : ℤ, r ≤ s → s ≤ t →
      dtSTM A t t = 1 ∧ dtSTM A t s * dtSTM A s r = dtSTM A t r ∧
      dtSTM A (t + 1) s = A t * dtSTM A t s ∧
      (dtSTM A t s).det = (∏ τ ∈ Finset.Ico s t, (A τ).det) ∧
      (IsUnit (dtSTM A t s).det ↔ ∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) ∧
      ((∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) →
        (dtSTM A t s)⁻¹ = ((List.range (t - s).toNat).map fun k : ℕ => (A (s + k))⁻¹).prod)) ∧
    ∀ t s r : ℤ, Def t s → Def s r → Def t r → Φe t s * Φe s r = Φe t r := by
  intro Def Φe
  refine ⟨fun t s r hrs hst => ⟨dtSTM_self A t, dtSTM_mul A hrs t hst, dtSTM_succ A hst,
    dtSTM_det A s t hst, ⟨fun hu τ h1 h2 => ?_, isUnit_det_dtSTM A hst⟩,
    fun _ => dtSTM_inv A s t hst⟩, fun t s r hts hsr _ => ?_⟩
  · rw [dtSTM_det A s t hst, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
    exact isUnit_iff_ne_zero.2 (hu τ (Finset.mem_Ico.2 ⟨h1, h2⟩))
  simp only [Φe]
  by_cases hst : s ≤ t <;> by_cases hrs : r ≤ s <;> by_cases hrt : r ≤ t <;>
    simp only [hst, hrs, hrt, ite_true, ite_false]
  · exact dtSTM_mul A hrs t hst
  · omega
  · -- s < r ≤ t
    have hu := isUnit_det_dtSTM A (le_of_not_ge hrs) (hsr.resolve_left hrs)
    rw [← dtSTM_mul A (le_of_not_ge hrs) t hrt, Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.mul_one]
  · -- s ≤ t < r
    have hu := isUnit_det_dtSTM A hst fun τ h1 h2 => hsr.resolve_left hrs τ h1 (by omega)
    rw [← dtSTM_mul A hst r (by omega), Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.one_mul]
  · -- r ≤ t < s
    have hu := isUnit_det_dtSTM A (le_of_not_ge hst) (hts.resolve_left hst)
    rw [← dtSTM_mul A hrt s (le_of_not_ge hst), ← Matrix.mul_assoc, nonsing_inv_mul _ hu,
      Matrix.one_mul]
  · -- t < r ≤ s
    have hu := isUnit_det_dtSTM A hrs fun τ h1 h2 => hts.resolve_left hst τ (by omega) h2
    rw [← dtSTM_mul A (by omega) s hrs, Matrix.mul_inv_rev, Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one]
  · omega
  · -- t < s < r
    rw [← Matrix.mul_inv_rev, dtSTM_mul A (le_of_not_ge hst) r (le_of_not_ge hrs)]

section PeanoBakerHelpers
open Set

/-- Helper (no book label, l08:thm:peanobaker): entries of `Π_{k+1}(t) = ∫_τ^t A(s)Π_k(s) ds`. -/
theorem peanoBakerTerm_succ_apply (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) (t : ℝ)
    (i j : Fin n) :
    matPeanoBakerTerm A τ (k + 1) t i j = ∫ s in τ..t, ∑ l, A s i l * matPeanoBakerTerm A τ k s l j
        := by
  simp [matPeanoBakerTerm, matIntegral, Matrix.mul_apply]

/-- Helper (no book label, l08:thm:peanobaker): `∫_{t₀}^t (s - t₀)^k / k! ds = (t - t₀)^{k+1} /
(k+1)!`. -/
theorem integral_pow_sub_div (t₀ t : ℝ) (k : ℕ) :
    ∫ s in t₀..t, (s - t₀) ^ k / k.factorial = (t - t₀) ^ (k + 1) / (k + 1).factorial := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun s => s ^ k),
    integral_pow, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
  push_cast
  field_simp

/-- Helper (no book label, l08:thm:peanobaker): each `Π_k` is entrywise continuous on `[t₀, t₁]`,
with `|Π_k(t)_{ij}| ≤ (nM)^k (t - t₀)^k / k!` when `|A(s)_{ij}| ≤ M` there. -/
theorem peanoBakerTerm_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ} (h01 : t₀ ≤ t₁)
    (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) (k : ℕ) :
    (∀ i j, ContinuousOn (fun t => matPeanoBakerTerm A t₀ k t i j) (Icc t₀ t₁)) ∧
    ∀ t ∈ Icc t₀ t₁, ∀ i j,
      |matPeanoBakerTerm A t₀ k t i j| ≤ (n * M) ^ k * ((t - t₀) ^ k / k.factorial) := by
  induction k with
  | zero =>
    refine ⟨fun i j => continuousOn_const, fun t _ i j => ?_⟩
    simp only [matPeanoBakerTerm, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨hc, hb⟩ := ih
    have hg : ∀ i j, IntegrableOn (fun s => ∑ l, A s i l * matPeanoBakerTerm A t₀ k s l j)
        (Icc t₀ t₁) := fun i j =>
      integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn (hc l j) isCompact_Icc
    refine ⟨fun i j => ?_, fun t ht i j => ?_⟩
    · have := continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
        (by rw [uIcc_of_le h01]; exact hg i j)
      rw [uIcc_of_le h01] at this
      simpa only [peanoBakerTerm_succ_apply] using this
    · rw [peanoBakerTerm_succ_apply, ← Real.norm_eq_abs, ← integral_pow_sub_div,
        ← intervalIntegral.integral_const_mul]
      refine norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_)
        ((by fun_prop : Continuous fun s : ℝ => (n * M) ^ (k + 1) *
          ((s - t₀) ^ k / k.factorial)).intervalIntegrable _ _)
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc ‖∑ l, A s i l * matPeanoBakerTerm A t₀ k s l j‖
          ≤ ∑ l : Fin n, M * ((n * M) ^ k * ((s - t₀) ^ k / k.factorial)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (hAb s hs' i l) (hb s hs' l j) (abs_nonneg _) hM
        _ = (n * M) ^ (k + 1) * ((s - t₀) ^ k / k.factorial) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Helper (no book label, l08:thm:peanobaker): entrywise bound `C` gives `‖X‖ ≤ nC` (`linftyOp`
norm). -/
theorem norm_le_of_abs_entry_le (X : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, |X i j| ≤ C) : ‖X‖ ≤ n * C := by
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin n)).sup fun i => ∑ j, ‖X i j‖₊) ≤ (n * C).toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j, (‖X i j‖₊ : ℝ) ≤ ∑ _j : Fin n, C :=
          Finset.sum_le_sum fun j _ => by rw [coe_nnNorm, Real.norm_eq_abs]; exact h i j
      _ = n * C := by simp
  have h2 := NNReal.coe_le_coe.mpr this
  rwa [Real.coe_toNNReal _ (by positivity)] at h2

/-- Helper (no book label, l08:thm:peanobaker): the Weierstrass bound `‖Π_k(t)‖ ≤ n (nM(t₁ - t₀))^k
/ k!`. -/
theorem peanoBaker_summable_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) :
    ∀ k, ∀ t ∈ Icc t₀ t₁, ‖matPeanoBakerTerm A t₀ k t‖ ≤
      n * ((n * M * (t₁ - t₀)) ^ k / k.factorial) := by
  intro k t ht
  have hb := (peanoBakerTerm_bound A h01 hM hAb hAi k).2 t ht
  refine (norm_le_of_abs_entry_le _ (by positivity) fun i j => (hb i j).trans ?_).trans le_rfl
  rw [mul_pow (n * M : ℝ), mul_div_assoc]
  have : 0 ≤ t - t₀ := by linarith [ht.1]
  gcongr
  linarith [ht.2]

/-- Helper (no book label, l08:thm:peanobaker): the Peano–Baker series converges, uniformly on `[t₀,
t₁]`. -/
theorem peanoBaker_tendstoUniformlyOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) :
    (∀ t ∈ Icc t₀ t₁, HasSum (fun k => matPeanoBakerTerm A t₀ k t) (peanoBaker A t t₀)) ∧
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, matPeanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Icc t₀ t₁) := by
  have hu : Summable fun k : ℕ => (n : ℝ) * ((n * M * (t₁ - t₀)) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hb := peanoBaker_summable_bound A h01 hM hAb hAi
  exact ⟨fun t ht => (hu.of_norm_bounded fun k => hb k t ht).hasSum,
    tendstoUniformlyOn_tsum_nat hu fun k t ht => hb k t ht⟩

/-- Helper (no book label, l08:thm:peanobaker): the entries of `Π(·, t₀)` are continuous on `[t₀,
t₁]`. -/
theorem peanoBaker_continuousOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) (i j : Fin n) :
    ContinuousOn (fun t => peanoBaker A t t₀ i j) (Icc t₀ t₁) := by
  have hU := (peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi).2
  have hC : ContinuousOn (fun t => peanoBaker A t t₀) (Icc t₀ t₁) := by
    refine hU.continuousOn (Frequently.of_forall fun N => ?_)
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (peanoBakerTerm_bound A h01 hM hAb hAi k).1 i j
  exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hC)

/-- Helper (no book label, l08:thm:peanobaker): the integral equation `Π(t, t₀) = I + ∫_{t₀}^t
A(s)Π(s, t₀) ds`. -/
theorem peanoBaker_integral_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (i j : Fin n) :
    peanoBaker A t t₀ i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j + ∫ s in t₀..t, ∑ l, A s i l * peanoBaker A s t₀ l j := by
  have hS := (peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi).1
  have hent : ∀ s ∈ Icc t₀ t₁, ∀ a b,
      HasSum (fun k => matPeanoBakerTerm A t₀ k s a b) (peanoBaker A s t₀ a b) := fun s hs a b =>
    Pi.hasSum.1 (Pi.hasSum.1 (hS s hs) a) b
  have h1 := (hasSum_nat_add_iff' 1).2 (hent t ht i j)
  simp only [Finset.range_one, Finset.sum_singleton, peanoBakerTerm_succ_apply] at h1
  have hIoc : uIoc t₀ t ⊆ Icc t₀ t₁ := by
    rw [uIoc_of_le ht.1]; exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hb : ∀ k, ∀ s ∈ Icc t₀ t₁, ∀ a b,
      |matPeanoBakerTerm A t₀ k s a b| ≤ (n * M * (t₁ - t₀)) ^ k / k.factorial := by
    intro k s hs a b
    refine ((peanoBakerTerm_bound A h01 hM hAb hAi k).2 s hs a b).trans ?_
    rw [mul_pow (n * M : ℝ), mul_div_assoc]
    have : 0 ≤ s - t₀ := by linarith [hs.1]
    gcongr
    linarith [hs.2]
  have h2 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := t₀)
    (b := t) (F := fun k s => ∑ l, A s i l * matPeanoBakerTerm A t₀ k s l j)
    (f := fun s => ∑ l, A s i l * peanoBaker A s t₀ l j)
    (fun k _ => n * M * ((n * M * (t₁ - t₀)) ^ k / k.factorial))
    (fun k => ?_) (fun k => ae_of_all _ fun s hs => ?_)
    (ae_of_all _ fun _ _ => (Real.summable_pow_div_factorial _).mul_left _)
    intervalIntegrable_const
    (ae_of_all _ fun s hs => hasSum_sum fun l _ => (hent s (hIoc hs) l j).mul_left _)
  · have e := h1.unique h2
    simp only [matPeanoBakerTerm] at e
    rw [← e]; ring
  · exact (integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn
      ((peanoBakerTerm_bound A h01 hM hAb hAi k).1 l j) isCompact_Icc).aestronglyMeasurable.mono_set
      hIoc
  · calc ‖∑ l, A s i l * matPeanoBakerTerm A t₀ k s l j‖
        ≤ ∑ _l : Fin n, M * ((n * M * (t₁ - t₀)) ^ k / k.factorial) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hAb s (hIoc hs) i l) (hb k s (hIoc hs) l j) (abs_nonneg _) hM
      _ = _ := by simp; ring

/-- Helper (no book label, l08:thm:peanobaker): `Π(t₀, t₀) = I`. -/
theorem peanoBaker_self (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) : peanoBaker A t₀ t₀ = 1 := by
  unfold peanoBaker
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    ext i j
    simp [matPeanoBakerTerm, matIntegral]

/-- Helper (no book label, l08:thm:peanobaker): where `A` is continuous within `[t₀, t₁]`, `Π(·,
t₀)` has derivative `A(t)Π(t, t₀)` (entrywise) within `[t₀, t₁]`. -/
theorem peanoBaker_hasDerivWithinAt (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hAt : ContinuousWithinAt A (Icc t₀ t₁) t) (i m : Fin n) :
    HasDerivWithinAt (fun u => peanoBaker A u t₀ i m)
      (∑ l, A t i l * peanoBaker A t t₀ l m) (Icc t₀ t₁) t := by
  have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
  have hfi : IntegrableOn (fun s => ∑ l, A s i l * peanoBaker A s t₀ l m) (Icc t₀ t₁) :=
    integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn
      (peanoBaker_continuousOn A h01 hM hAb hAi l m) isCompact_Icc
  have hcw : ContinuousWithinAt (fun s => ∑ l, A s i l * peanoBaker A s t₀ l m)
      (Icc t₀ t₁) t := by
    refine tendsto_finsetSum _ fun l _ => ?_
    have hA' : ContinuousWithinAt (fun s => A s i l) (Icc t₀ t₁) t :=
      ContinuousAt.comp_continuousWithinAt (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i l)
        (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X i l).continuousAt hAt
    exact hA'.mul (peanoBaker_continuousOn A h01 hM hAb hAi l m t ht)
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := t₀) (s := Icc t₀ t₁)
    (t := Icc t₀ t₁)
    ((hfi.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable)
    ⟨Icc t₀ t₁, self_mem_nhdsWithin, hfi.aestronglyMeasurable⟩ hcw
  exact (h.const_add ((1 : Matrix (Fin n) (Fin n) ℝ) i m)).congr
    (fun u hu => peanoBaker_integral_eq A h01 hM hAb hAi hu i m)
    (peanoBaker_integral_eq A h01 hM hAb hAi ht i m)

end PeanoBakerHelpers

section StmHelpers
open Set

/-- Helper (no book label, l08 state transition matrix): time reflection: the backward Peano–Baker
terms of `A` from `τ` are the forward terms of `v ↦ -A(2τ - v)` at `2τ - t`. -/
theorem peanoBakerTerm_reflect (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    matPeanoBakerTerm A τ k t = matPeanoBakerTerm (fun v => -A (2 * τ - v)) τ k (2 * τ - t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    ext i j
    rw [peanoBakerTerm_succ_apply, peanoBakerTerm_succ_apply]
    have h : ∀ v, ∑ l, (-A (2 * τ - v)) i l *
        matPeanoBakerTerm (fun v => -A (2 * τ - v)) τ k v l j =
        -((fun s => ∑ l, A s i l * matPeanoBakerTerm A τ k s l j) (2 * τ - v)) := by
      intro v
      simp only [ih (2 * τ - v), sub_sub_cancel, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    simp_rw [h]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
      (fun s => ∑ l, A s i l * matPeanoBakerTerm A τ k s l j) (2 * τ),
      sub_sub_cancel, show 2 * τ - τ = τ by ring, intervalIntegral.integral_symm]

/-- Helper (no book label, l08 state transition matrix): time reflection for the Peano–Baker series.
-/
theorem peanoBaker_reflect (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ t : ℝ) :
    peanoBaker A t τ = peanoBaker (fun v => -A (2 * τ - v)) (2 * τ - t) τ := by
  simp only [peanoBaker, peanoBakerTerm_reflect A τ _ t]

/-- Helper (no book label, l08 state transition matrix): on a compact `[a, b] ∋ τ` where `A` is
bounded and integrable, the series converges, is continuous, and has derivative `A(t)Π(t, τ)` at
continuity points of `A` (both directions of `t`). -/
theorem peanoBaker_local (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {a b τ M : ℝ} (hτ : τ ∈ Icc a b)
    (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc a b, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc a b)) :
    (∀ t ∈ Icc a b, HasSum (fun k => matPeanoBakerTerm A τ k t) (peanoBaker A t τ)) ∧
    (∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b)) ∧
    ∀ t ∈ Icc a b, ContinuousWithinAt A (Icc a b) t → ∀ i m,
      HasDerivWithinAt (fun u => peanoBaker A u τ i m)
        (∑ l, A t i l * peanoBaker A t τ l m) (Icc a b) t := by
  -- forward data on `[τ, b]`
  have hfs : Icc τ b ⊆ Icc a b := Icc_subset_Icc hτ.1 le_rfl
  have hAbF : ∀ s ∈ Icc τ b, ∀ i j, |A s i j| ≤ M := fun s hs => hAb s (hfs hs)
  have hAiF : ∀ i j, IntegrableOn (fun s => A s i j) (Icc τ b) := fun i j => (hAi i j).mono_set hfs
  -- backward data: `A'(v) = -A(2τ - v)` on `[τ, 2τ - a]`
  set A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun v => -A (2 * τ - v) with hA'
  have hbs : Icc a τ ⊆ Icc a b := Icc_subset_Icc le_rfl hτ.2
  have hmap : ∀ v ∈ Icc τ (2 * τ - a), 2 * τ - v ∈ Icc a τ := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hmap' : ∀ t ∈ Icc a τ, 2 * τ - t ∈ Icc τ (2 * τ - a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hτa : τ ≤ 2 * τ - a := by linarith [hτ.1]
  have hAbB : ∀ v ∈ Icc τ (2 * τ - a), ∀ i j, |A' v i j| ≤ M := fun v hv i j => by
    simpa [hA'] using hAb _ (hbs (hmap v hv)) i j
  have hAiB : ∀ i j, IntegrableOn (fun v => A' v i j) (Icc τ (2 * τ - a)) := fun i j => by
    have h1 : IntervalIntegrable (fun s => A s i j) volume a τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 ((hAi i j).mono_set hbs)
    have h2 := (h1.comp_sub_left (2 * τ)).neg.symm
    rw [show 2 * τ - τ = τ by ring] at h2
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hτa).1 ?_
    convert h2 using 1
    funext v; simp [hA']
  have hrefl : ∀ t, peanoBaker A t τ = peanoBaker A' (2 * τ - t) τ := peanoBaker_reflect A τ
  have hreflk : ∀ t, (fun k => matPeanoBakerTerm A τ k t) =
      fun k => matPeanoBakerTerm A' τ k (2 * τ - t) := fun t => funext fun k =>
    peanoBakerTerm_reflect A τ k t
  obtain ⟨hsF, -⟩ := peanoBaker_tendstoUniformlyOn A hτ.2 hM hAbF hAiF
  obtain ⟨hsB, -⟩ := peanoBaker_tendstoUniformlyOn A' hτa hM hAbB hAiB
  have hcB : ∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a τ) := fun i j => by
    simp_rw [hrefl]
    exact (peanoBaker_continuousOn A' hτa hM hAbB hAiB i j).comp (by fun_prop) hmap'
  have hcont : ∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b) := fun i j => by
    rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
    exact (hcB i j).union_of_isClosed (peanoBaker_continuousOn A hτ.2 hM hAbF hAiF i j)
      isClosed_Icc isClosed_Icc
  refine ⟨fun t ht => ?_, hcont, fun t ht hAt i m => ?_⟩
  · rcases le_total τ t with h | h
    · exact hsF t ⟨h, ht.2⟩
    · rw [hreflk, hrefl]; exact hsB _ (hmap' t ⟨ht.1, h⟩)
  · rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases h : t ≤ τ
      · -- backward: chain rule through `u ↦ 2τ - u`
        have hv := hmap' t ⟨ht.1, h⟩
        have hAt' : ContinuousWithinAt A' (Icc τ (2 * τ - a)) (2 * τ - t) := by
          have h1 : ContinuousWithinAt A (Icc a τ) (2 * τ - (2 * τ - t)) := by
            rw [sub_sub_cancel]; exact hAt.mono hbs
          exact (h1.comp (f := fun v => 2 * τ - v) (by fun_prop) hmap).neg
        have hd := peanoBaker_hasDerivWithinAt A' hτa hM hAbB hAiB hv hAt' i m
        have hc := hd.scomp t ((hasDerivWithinAt_id t _).const_sub (2 * τ)) hmap'
        simp_rw [hrefl]
        convert hc using 1
        · rfl
        simp only [hA', sub_sub_cancel, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
          smul_eq_mul, neg_neg, one_mul]
      · exact HasFDerivWithinAt.of_notMem_closure (by
          rw [closure_Icc]; exact fun hx => h hx.2)
    · by_cases h : τ ≤ t
      · exact peanoBaker_hasDerivWithinAt A hτ.2 hM hAbF hAiF ⟨h, ht.2⟩ (hAt.mono hfs) i m
      · exact HasFDerivWithinAt.of_notMem_closure (by
          rw [closure_Icc]; exact fun hx => h hx.1)

/-- Helper (no book label, l08 state transition matrix): a set with finite trace on every compact
interval is countable. -/
theorem countable_of_locallyFinite {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite) :
    S.Countable := by
  have : S = ⋃ k : ℕ, S ∩ Icc (-(k : ℝ)) k := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  rw [this]
  exact countable_iUnion fun k => (hS _ _).countable

/-- Helper (no book label, l08 state transition matrix): on an interval, a continuous function with
zero derivative off a locally finite set is constant. -/
theorem eq_of_hasDerivWithinAt_zero {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hd : ∀ t ∈ I, t ∉ S → HasDerivWithinAt f 0 I t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have h := integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => (0 : ℝ)) hst
    (countable_of_locallyFinite hS) (hf.mono hsub) (fun x hx => ?_) intervalIntegrable_const
  · simp at h; linarith
  · exact (hd x (hsub (Ioo_subset_Icc_self hx.1)) hx.2).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hx.1.1 hx.1.2) hsub)

/-- Helper (no book label, l08 state transition matrix): every point of an interval `I` has a
compact neighbourhood `[a, b] ⊆ I` within `I`. -/
theorem exists_Icc_mem_nhdsWithin_real {I : Set ℝ} {t : ℝ} (ht : t ∈ I) :
    ∃ a b, a ∈ I ∧ b ∈ I ∧ a ≤ t ∧ t ≤ b ∧ Icc a b ∈ 𝓝[I] t := by
  by_cases hl : ∃ a ∈ I, a < t
  · obtain ⟨a, ha, hat⟩ := hl
    by_cases hr : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := hr
      exact ⟨a, b, ha, hb, hat.le, htb.le, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
    · push Not at hr
      refine ⟨a, t, ha, ht, hat.le, le_rfl, ?_⟩
      exact nhdsWithin_mono _ (fun x hx => hr x hx) (Icc_mem_nhdsLE hat)
  · push Not at hl
    by_cases hr : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := hr
      refine ⟨t, b, ht, hb, le_rfl, htb.le, ?_⟩
      exact nhdsWithin_mono _ (fun x hx => hl x hx) (Icc_mem_nhdsGE htb)
    · push Not at hr
      refine ⟨t, t, ht, ht, le_rfl, le_rfl, mem_of_superset self_mem_nhdsWithin fun x hx => ?_⟩
      exact ⟨hl x hx, hr x hx⟩

/-- Helper (no book label, l08 state transition matrix): a piecewise continuous matrix function is
entrywise bounded and integrable on every compact `[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.matrix_local {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {a b : ℝ} (hab : Icc a b ⊆ I) (hle : a ≤ b) :
    ∃ M, 0 ≤ M ∧ (∀ s ∈ Icc a b, ∀ i j, |A s i j| ≤ M) ∧
      ∀ i j, IntegrableOn (fun s => A s i j) (Icc a b) := by
  have hent : ∀ i j, IsPiecewiseContinuousOn I (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  choose C hC using fun p : Fin n × Fin n => (hent p.1 p.2).exists_bound hab
  refine ⟨∑ p, max 0 (C p), Finset.sum_nonneg fun p _ => le_max_left _ _, fun s hs i j =>
    (hC (i, j) s hs).trans ((le_max_right 0 (C (i, j))).trans
      (Finset.single_le_sum (f := fun p => max 0 (C p)) (fun p _ => le_max_left _ _)
        (Finset.mem_univ (i, j)))), fun i j => ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
    ((hent i j).intervalIntegrable (by rwa [uIcc_of_le hle]))

/-- Helper (no book label, l08 state transition matrix): a compact `[a, b] ⊆ I` containing `t` and
`τ`, a neighbourhood of `t` within `I`. -/
theorem exists_Icc_nhdsWithin_two {I : Set ℝ} (hI : I.OrdConnected) {t τ : ℝ} (ht : t ∈ I)
    (hτ : τ ∈ I) : ∃ a b, Icc a b ⊆ I ∧ a ≤ b ∧ t ∈ Icc a b ∧ τ ∈ Icc a b ∧ Icc a b ∈ 𝓝[I] t := by
  obtain ⟨a, b, ha, hb, hat, htb, hN⟩ := exists_Icc_mem_nhdsWithin_real ht
  refine ⟨min a τ, max b τ, hI.out (by rcases min_choice a τ with h | h <;> rw [h] <;> assumption)
    (by rcases max_choice b τ with h | h <;> rw [h] <;> assumption),
    (min_le_left _ _).trans (hat.trans (htb.trans (le_max_left _ _))),
    ⟨(min_le_left _ _).trans hat, htb.trans (le_max_left _ _)⟩,
    ⟨min_le_right _ _, le_max_right _ _⟩,
    mem_of_superset hN (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))⟩

/-- Helper (no book label, l08 state transition matrix): on an interval `I` with `A` piecewise
continuous: the Peano–Baker series converges at every `t ∈ I`, `Φ(·, τ)` is entrywise continuous on
`I`, with derivative `A(t)Φ(t, τ)` within `I` where `A` is continuous within `I`. -/
theorem stm_global {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    (∀ t ∈ I, HasSum (fun k => matPeanoBakerTerm A τ k t) (stm A t τ)) ∧
    (∀ i j, ContinuousOn (fun t => stm A t τ i j) I) ∧
    ∀ t ∈ I, ContinuousWithinAt A I t → ∀ i m,
      HasDerivWithinAt (fun u => stm A u τ i m) (∑ l, A t i l * stm A t τ l m) I t := by
  have loc : ∀ t ∈ I, ∃ a b, Icc a b ⊆ I ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[I] t ∧
      (∀ t ∈ Icc a b, HasSum (fun k => matPeanoBakerTerm A τ k t) (peanoBaker A t τ)) ∧
      (∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b)) ∧
      ∀ t ∈ Icc a b, ContinuousWithinAt A (Icc a b) t → ∀ i m,
        HasDerivWithinAt (fun u => peanoBaker A u τ i m)
          (∑ l, A t i l * peanoBaker A t τ l m) (Icc a b) t := fun t ht => by
    obtain ⟨a, b, hab, hle, hta, hτa, hN⟩ := exists_Icc_nhdsWithin_two hI ht hτ
    obtain ⟨M, hM, hAb, hAi⟩ := hA.matrix_local hab hle
    exact ⟨a, b, hab, hta, hN, peanoBaker_local A hτa hM hAb hAi⟩
  refine ⟨fun t ht => ?_, fun i j t ht => ?_, fun t ht hAt i m => ?_⟩
  · obtain ⟨a, b, -, hta, -, hs, -⟩ := loc t ht
    exact hs t hta
  · obtain ⟨a, b, -, hta, hN, -, hc, -⟩ := loc t ht
    exact ((hc i j) t hta).mono_of_mem_nhdsWithin hN
  · obtain ⟨a, b, hab, hta, hN, -, -, hd⟩ := loc t ht
    exact (hd t hta (hAt.mono hab) i m).mono_of_mem_nhdsWithin hN

/-- Helper (no book label, l08 state transition matrix): the discontinuities of a piecewise
continuous function form a locally finite set. -/
theorem IsPiecewiseContinuousOn.discont_finite {I : Set ℝ} {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) :
    ∀ a b, ({t | t ∈ I ∧ ¬ContinuousWithinAt f I t} ∩ Icc a b).Finite := fun a b => by
  obtain ⟨S, hc, -⟩ := hf a b
  refine S.finite_toSet.subset fun t ⟨⟨htI, hnc⟩, hab⟩ => ?_
  by_contra hS
  exact hnc (hc t ⟨htI, hab⟩ hS)

/-- Helper (no book label, l08 state transition matrix): the columns of `Φ(·, τ)` solve `ẋ = A(t)x`
on `I`. -/
theorem stm_col_solution {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) (j : Fin n) :
    IsLTVSolutionOn I A (fun t i => stm A t τ i j) := by
  obtain ⟨-, hc, hd⟩ := stm_global hI hA hτ
  refine ⟨continuousOn_pi.2 fun i => hc i j, {t | t ∈ I ∧ ¬ContinuousWithinAt A I t},
    hA.discont_finite, fun t ht htS => hasDerivWithinAt_pi.2 fun i => ?_⟩
  have hAt : ContinuousWithinAt A I t := by by_contra h; exact htS ⟨ht, h⟩
  simpa [Matrix.mulVec, dotProduct] using hd t ht hAt i j

/-- Helper (no book label, l08 state transition matrix): for the adjoint `Ψ(t) = Φ_{-Aᵀ}(t, τ)ᵀ` and
any solution `x`, `Ψ(t)x(t) = x(τ)`. -/
theorem adjoint_mulVec_const {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) :
    ∀ t ∈ I, (stm (fun s => -(A s)ᵀ) t τ)ᵀ *ᵥ x t = x τ := by
  set As : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => -(A s)ᵀ with hAs
  have hAs' : IsPiecewiseContinuousOn I As :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ) (by fun_prop)
  obtain ⟨-, hcP, hdP⟩ := stm_global hI hAs' hτ
  obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
  have hS : ∀ a b, (({t | t ∈ I ∧ ¬ContinuousWithinAt A I t} ∪ Sx) ∩ Icc a b).Finite :=
    fun a b => by rw [union_inter_distrib_right]; exact (hA.discont_finite a b).union (hSx a b)
  intro t ht
  funext i
  have key := eq_of_hasDerivWithinAt_zero hI (f := fun u => ∑ k, stm As u τ k i * x u k)
    (continuousOn_finsetSum _ fun k _ => (hcP k i).mul
      ((continuous_apply k).comp_continuousOn hxc)) hS ?_ hτ ht
  · simpa [Matrix.mulVec, dotProduct, peanoBaker_self, stm, Matrix.one_apply] using key
  intro u hu huS
  have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS (Or.inl ⟨hu, h⟩)
  have hAsu : ContinuousWithinAt As I u :=
    (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ).continuousAt
      |>.comp_continuousWithinAt hAu
  have hxu := hasDerivWithinAt_pi.1 (hxd u hu fun h => huS (Or.inr h))
  have h := HasDerivWithinAt.sum (u := Finset.univ) fun k _ => (hdP u hu hAsu k i).mul (hxu k)
  convert h using 1
  · funext v; simp
  · simp only [hAs, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring

/-- Helper (no book label, l08 state transition matrix): a matrix derivative (`linftyOp` norm) from
entrywise derivatives. -/
theorem hasDerivWithinAt_matrix_of_entries {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => f u i j) (f' i j) s t) :
    HasDerivWithinAt f f' s t := by
  have hf : f = fun u => ∑ i, ∑ j, (f u i j) • Matrix.single i j (1 : ℝ) := by
    funext u; conv_lhs => rw [Matrix.matrix_eq_sum_single (f u)]
    simp [Matrix.smul_single]
  have hf' : f' = ∑ i, ∑ j, (f' i j) • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single f']
    simp [Matrix.smul_single]
  rw [hf, hf']
  exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (h i j).smul_const _

/-- Helper (no book label, l08 state transition matrix): `X(t)c` solves `ẋ = A(t)x` when `X` solves
`Ẋ = A(t)X`. -/
private theorem IsLTVMatSolutionOn.mulVec {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsLTVMatSolutionOn I A X) (c : Fin n → ℝ) :
    IsLTVSolutionOn I A (fun t => X t *ᵥ c) := by
  choose hc S hS hd using hX
  refine ⟨continuousOn_pi.2 fun i => ?_, ⋃ j, S j, fun a b => ?_, fun t ht htS => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuous_apply i).comp_continuousOn (hc k)).mul continuousOn_const
  · rw [iUnion_inter]; exact finite_iUnion fun j => hS j a b
  · rw [mem_iUnion, not_exists] at htS
    refine hasDerivWithinAt_pi.2 fun i => ?_
    have h := HasDerivWithinAt.sum (u := Finset.univ) fun k _ =>
      (hasDerivWithinAt_pi.1 (hd k t ht (htS k)) i).mul_const (c k)
    convert h using 1
    · funext u; simp [Matrix.mulVec, dotProduct]
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

/-- Helper (no book label, l08 state transition matrix): `X(t)C` solves `Ẋ = A(t)X` when `X` does.
-/
theorem IsLTVMatSolutionOn.mul {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsLTVMatSolutionOn I A X) (C : Matrix (Fin n) (Fin n) ℝ) :
    IsLTVMatSolutionOn I A (fun t => X t * C) := fun j => by
  have h := hX.mulVec (fun k => C k j)
  have e : (fun t i => (X t * C) i j) = fun t => X t *ᵥ fun k => C k j := by
    funext t i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]; exact h

/-- Let `A(·)` be piecewise continuous on an interval `I` and `τ ∈ I`. The matrix function
`t ↦ Φ(t, τ)` solves `Ẋ = A(t)X` on `I` (`IsLTVMatSolutionOn`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:stm-isLTVMatSolutionOn"
  (title := "The state transition matrix solves the matrix equation")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For every $\tau \in I$, the matrix function $t \mapsto \Phi(t, \tau)$ is a
    solution of
    \[
    \frac{\partial}{\partial t}\Phi(t, \tau) = A(t)\Phi(t, \tau)
    \]
    on $I$ (\cref{def:isLTVMatSolutionOn}): each of its columns solves $\dot x = A(t)x$ on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(iv).
  -/)
  (proof := /-- $\Phi(t, \tau)$ is the Peano--Baker series $\sum_k \Pi_k(t)$, $\Pi_0 = I$,
    $\Pi_{k+1}(t) = \int_\tau^t A(\sigma)\Pi_k(\sigma)\,d\sigma$. On every compact subinterval of
    $I$ containing $\tau$, $A$ is bounded by some $M$, the terms are bounded by
    $M^k\lvert t - \tau\rvert^k/k!$, and the series converges uniformly, so
    $\Phi(t, \tau) = I + \int_\tau^t A(\sigma)\Phi(\sigma, \tau)\,d\sigma$. Hence each column is
    continuous on $I$, and by the fundamental theorem of calculus it has derivative
    $A(t)\Phi(t, \tau)$ at every point where $A$ is continuous within $I$; the discontinuities
    of $A$ are finitely many in every bounded interval. -/)]
theorem stm_isLTVMatSolutionOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    IsLTVMatSolutionOn I A (fun t => stm A t τ) := fun j => stm_col_solution hI hA hτ j

/-- Helper (no book label, l08 state transition matrix): `Φ(τ, τ) = I`. -/
theorem stm_self (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : stm A τ τ = 1 :=
  peanoBaker_self A τ

/-- Helper (no book label, l08 state transition matrix): `Ψ(t)Φ(t, τ) = I = Φ(t, τ)Ψ(t)` for the
adjoint `Ψ`. -/
theorem adjoint_mul_stm {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) {t : ℝ} (ht : t ∈ I) :
    (stm (fun s => -(A s)ᵀ) t τ)ᵀ * stm A t τ = 1 ∧
      stm A t τ * (stm (fun s => -(A s)ᵀ) t τ)ᵀ = 1 := by
  have h1 : (stm (fun s => -(A s)ᵀ) t τ)ᵀ * stm A t τ = 1 := by
    ext i j
    have := congrFun (adjoint_mulVec_const hI hA hτ (stm_col_solution hI hA hτ j) t ht) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, stm_self] using this
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

/-- Helper (no book label, l08 state transition matrix): every solution satisfies `x(t) = Φ(t,
τ)x(τ)` (uniqueness). -/
theorem ltvSolution_eq_stm_mulVec {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) {t : ℝ} (ht : t ∈ I) :
    x t = stm A t τ *ᵥ x τ := by
  rw [← adjoint_mulVec_const hI hA hτ hx t ht, Matrix.mulVec_mulVec,
    (adjoint_mul_stm hI hA hτ ht).2, Matrix.one_mulVec]

/-- Helper (no book label, l08 state transition matrix): every matrix solution satisfies `Y(t) =
Φ(t, τ)Y(τ)`. -/
theorem ltvMatSolution_eq_stm_mul {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} (hY : IsLTVMatSolutionOn I A Y) {t : ℝ} (ht : t ∈ I) :
    Y t = stm A t τ * Y τ := by
  ext i j
  have := congrFun (ltvSolution_eq_stm_mulVec hI hA hτ (hY j) ht) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- Let `A(·)` be piecewise continuous on an interval `I`. For all `t, s, r ∈ I`,
`Φ(t, s)Φ(s, r) = Φ(t, r)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:stm-mul-stm"
  (title := "Composition rule for the state transition matrix")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For all $t, s, r \in I$,
    \[
    \Phi(t, s)\Phi(s, r) = \Phi(t, r) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(ii).
  -/)
  (proof := /-- Fix $s, r \in I$. Both $t \mapsto \Phi(t, s)\Phi(s, r)$ and
    $t \mapsto \Phi(t, r)$ solve $\dot X = A(t)X$ on $I$ (\cref{thm:stm-isLTVMatSolutionOn};
    right multiplication by the constant matrix $\Phi(s, r)$ preserves solutions), and they agree
    at $t = s$, where $\Phi(s, s) = I$. Applied column by column,
    \cref{thm:eq-stm-mulVec-of-isLTVSolutionOn} shows that they agree on all of $I$. -/)]
theorem stm_mul_stm {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s r : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hr : r ∈ I) :
    stm A t s * stm A s r = stm A t r :=
  (ltvMatSolution_eq_stm_mul hI hA hs (stm_isLTVMatSolutionOn hI hA hr) ht).symm

/-- Helper (no book label, l08 state transition matrix): `Φ(t, s) = Φ_{-Aᵀ}(s, t)ᵀ`. -/
theorem stm_eq_adjoint {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    stm A t s = (stm (fun σ => -(A σ)ᵀ) s t)ᵀ := by
  have h1 : stm A t s * stm A s t = 1 := by rw [stm_mul_stm hI hA ht hs ht, stm_self]
  have h2 := (adjoint_mul_stm hI hA ht hs).2
  calc stm A t s = stm A t s * (stm A s t * (stm (fun σ => -(A σ)ᵀ) s t)ᵀ) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Helper (no book label, l08 state transition matrix): `u ↦ ∫_s^u g` is continuous on `I`, with
derivative `g(t)` within `I` where `g` is continuous within `I`, for piecewise continuous `g`. -/
theorem integral_pwc_local {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : IsPiecewiseContinuousOn I g) {s : ℝ} (hs : s ∈ I) :
    ContinuousOn (fun u => ∫ σ in s..u, g σ) I ∧
      ∀ t ∈ I, ContinuousWithinAt g I t →
        HasDerivWithinAt (fun u => ∫ σ in s..u, g σ) (g t) I t := by
  have loc : ∀ t ∈ I, ∃ a b, Icc a b ⊆ I ∧ a ≤ b ∧ t ∈ Icc a b ∧ s ∈ Icc a b ∧
      Icc a b ∈ 𝓝[I] t ∧ IntegrableOn g (Icc a b) := fun t ht => by
    obtain ⟨a, b, hab, hle, hta, hsa, hN⟩ := exists_Icc_nhdsWithin_two hI ht hs
    exact ⟨a, b, hab, hle, hta, hsa, hN, (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
      (hg.intervalIntegrable (by rwa [uIcc_of_le hle]))⟩
  refine ⟨fun t ht => ?_, fun t ht hgt => ?_⟩
  · obtain ⟨a, b, hab, hle, hta, hsa, hN, hi⟩ := loc t ht
    have hc := continuousOn_primitive_interval' (a := s) (b₁ := a) (b₂ := b)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hi) (by rwa [uIcc_of_le hle])
    rw [uIcc_of_le hle] at hc
    exact (hc t hta).mono_of_mem_nhdsWithin hN
  · obtain ⟨a, b, hab, hle, hta, hsa, hN, hi⟩ := loc t ht
    have : Fact (t ∈ Icc a b) := ⟨hta⟩
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hsa hta
    have h := intervalIntegral.integral_hasDerivWithinAt_right (a := s) (s := Icc a b)
      (t := Icc a b) ((hi.mono_set hsub).intervalIntegrable)
      ⟨Icc a b, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩ (hgt.mono hab)
    exact h.mono_of_mem_nhdsWithin hN

/-- Let `A(·)` be piecewise continuous on an interval `I`. For all `t, s ∈ I`,
`det Φ(t, s) = exp(∫_s^t tr A(σ) dσ)` (Liouville's formula for the state transition matrix).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:det-stm-eq-exp"
  (title := "Determinant of the state transition matrix")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For all $t, s \in I$,
    \[
    \det \Phi(t, s) = \exp\Bigl(\int_s^t \operatorname{tr} A(\sigma)\,d\sigma\Bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(vi).
  -/)
  (proof := /-- Fix $s$. By Jacobi's formula and \cref{thm:stm-hasDerivWithinAt-matrix},
    wherever $A$ is continuous within $I$,
    $\frac{d}{dt}\det \Phi(t, s) = \operatorname{tr}\bigl(\operatorname{adj}\Phi(t, s)\,
    A(t)\Phi(t, s)\bigr) = \operatorname{tr} A(t)\,\det \Phi(t, s)$. The function
    $g(t) = \det \Phi(t, s)\exp\bigl(-\int_s^t \operatorname{tr} A(\sigma)\,d\sigma\bigr)$ is
    continuous on $I$ ($\operatorname{tr} A$ is piecewise continuous, so its integral is
    continuous) and has derivative $0$ off the discontinuities of $A$, finitely many in every
    bounded interval. So $g$ is constant on $I$, equal to $g(s) = \det I = 1$. -/)]
theorem det_stm_eq_exp {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    (stm A t s).det = Real.exp (∫ σ in s..t, (A σ).trace) := by
  have htr : IsPiecewiseContinuousOn I fun σ => (A σ).trace :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X.trace) (by fun_prop)
  obtain ⟨hIc, hId⟩ := integral_pwc_local hI htr hs
  obtain ⟨-, hc, hd⟩ := stm_global hI hA hs
  have hdetc : ContinuousOn (fun u => (stm A u s).det) I := by
    simp only [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun i _ =>
      hc (σ i) i).const_smul _
  have key := eq_of_hasDerivWithinAt_zero hI
    (f := fun u => (stm A u s).det * Real.exp (-∫ σ in s..u, (A σ).trace))
    (hdetc.mul (hIc.neg.rexp)) (hA.discont_finite) ?_ hs ht
  · simp only [stm_self, Matrix.det_one, intervalIntegral.integral_same, neg_zero,
      Real.exp_zero, mul_one] at key
    have hE : Real.exp (-∫ σ in s..t, (A σ).trace) * Real.exp (∫ σ in s..t, (A σ).trace) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (stm A t s).det = (stm A t s).det * Real.exp (-∫ σ in s..t, (A σ).trace) *
          Real.exp (∫ σ in s..t, (A σ).trace) := by rw [mul_assoc, hE, mul_one]
      _ = _ := by rw [key, one_mul]
  intro u hu huS
  have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS ⟨hu, h⟩
  have hX : HasDerivWithinAt (fun v => stm A v s) (A u * stm A u s) I u :=
    hasDerivWithinAt_matrix_of_entries fun i m => by
      simpa [Matrix.mul_apply] using hd u hu hAu i m
  have h1 := hasDerivWithinAt_det I u (A u) (fun v => stm A v s) hX
  have h2 := ((hId u hu ((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
    X.trace).continuousAt.comp_continuousWithinAt hAu)).neg).exp
  convert h1.mul h2 using 1
  ring

/-- Helper (no book label, l08 state transition matrix): `s ↦ Φ(t, s)` is continuous on `I`, with
derivative `-Φ(t, s)A(s)` within `I` where `A` is continuous within `I`. -/
theorem stm_snd {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun s' => stm A t s') I ∧
      ∀ s ∈ I, ContinuousWithinAt A I s →
        HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s := by
  set As : ℝ → Matrix (Fin n) (Fin n) ℝ := fun σ => -(A σ)ᵀ with hAsd
  have hAs' : IsPiecewiseContinuousOn I As :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ) (by fun_prop)
  obtain ⟨-, hc, hd⟩ := stm_global hI hAs' ht
  have hEq : EqOn (fun s' => stm A t s') (fun s' => (stm As s' t)ᵀ) I := fun s' hs' =>
    stm_eq_adjoint hI hA ht hs'
  refine ⟨ContinuousOn.congr (continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => hc k i) hEq,
    fun s hs hAs => ?_⟩
  have hAsc : ContinuousWithinAt As I s :=
    (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ).continuousAt
      |>.comp_continuousWithinAt hAs
  refine HasDerivWithinAt.congr_of_mem (hasDerivWithinAt_matrix_of_entries fun i k => ?_) hEq hs
  have := hd s hs hAsc k i
  rw [stm_eq_adjoint hI hA ht hs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
  convert this using 1
  rw [hAsd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul, mul_comm]

/-- Helper (no book label, l08 state transition matrix): for a fundamental matrix `X`: `X(τ)`
invertible and `Φ(t, τ) = X(t)X(τ)⁻¹`. -/
theorem stm_eq_fundamental {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsFundamentalMatrix I A X) {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) :
    IsUnit (X τ).det ∧ stm A t τ = X t * (X τ)⁻¹ := by
  obtain ⟨hXs, t₀, ht₀, hu⟩ := hX
  have e : ∀ {u}, u ∈ I → X u = stm A u τ * X τ := fun hu' =>
    ltvMatSolution_eq_stm_mul hI hA hτ hXs hu'
  have hτu : IsUnit (X τ).det := by
    rw [e ht₀, Matrix.det_mul] at hu; exact isUnit_of_mul_isUnit_right hu
  refine ⟨hτu, ?_⟩
  rw [e ht, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hτu, Matrix.mul_one]

/-- Helper (no book label, l08 state transition matrix): entrywise derivatives from a matrix
derivative. -/
theorem hasDerivWithinAt_entries_of_matrix {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t)
    (i j : Fin n) : HasDerivWithinAt (fun u => f u i j) (f' i j) s t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

/-- Helper (no book label, l08 state transition matrix): a matrix function continuous on `I` with
derivative `A(t)X(t)` off a locally finite set solves `Ẋ = A(t)X`. -/
theorem isLTVMatSolutionOn_of_hasDerivWithinAt {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : ContinuousOn X I) {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hd : ∀ t ∈ I, t ∉ S → HasDerivWithinAt X (A t * X t) I t) : IsLTVMatSolutionOn I A X :=
  fun j => ⟨continuousOn_pi.2 fun i =>
      (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j).comp_continuousOn hc,
    S, hS, fun t ht htS => hasDerivWithinAt_pi.2 fun i => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        hasDerivWithinAt_entries_of_matrix (hd t ht htS) i j⟩

end StmHelpers

section ForcedHelpers
open Set

/-- Helper (no book label, l08:thm:forced): piecewise continuity passes to subsets. -/
theorem IsPiecewiseContinuousOn.mono {E : Type*} [TopologicalSpace E] {I J : Set ℝ}
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) (hJ : J ⊆ I) :
    IsPiecewiseContinuousOn J f := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨S, fun t ht hS => (hc t ⟨hJ ht.1, ht.2⟩ hS).mono hJ, fun s hs hsJ => ?_⟩
  obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl s hs ⟨hJ hsJ.1, hsJ.2⟩
  exact ⟨⟨l, hl'.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hJ))⟩,
    ⟨r, hr'.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hJ))⟩⟩

/-- Helper (no book label, l08:thm:forced): continuous functions are piecewise continuous. -/
theorem isPiecewiseContinuousOn_of_continuousOn {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {f : ℝ → E} (hf : ContinuousOn f I) : IsPiecewiseContinuousOn I f := fun a b =>
  ⟨∅, fun t ht _ => hf t ht.1, by simp⟩

/-- Helper (no book label, l08:thm:forced): one-sided limits exist at every point of a
piecewise-continuity window. -/
theorem pwc_onesided {E : Type*} [TopologicalSpace E] {I : Set ℝ} {f : ℝ → E} {S : Finset ℝ}
    {a b s : ℝ} (hc : ∀ t ∈ I ∩ Icc a b, t ∉ S → ContinuousWithinAt f I t)
    (hl : ∀ s ∈ S, s ∈ I ∩ Icc a b → (∃ l, Tendsto f (𝓝[I ∩ Iio s] s) (𝓝 l)) ∧
      ∃ r, Tendsto f (𝓝[I ∩ Ioi s] s) (𝓝 r)) (hsI : s ∈ I ∩ Icc a b) :
    (∃ l, Tendsto f (𝓝[I ∩ Iio s] s) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[I ∩ Ioi s] s) (𝓝 r) := by
  classical
  by_cases h : s ∈ S
  · exact hl s h hsI
  · have := hc s hsI h
    exact ⟨⟨f s, this.mono_left (nhdsWithin_mono _ inter_subset_left)⟩,
      ⟨f s, this.mono_left (nhdsWithin_mono _ inter_subset_left)⟩⟩

/-- Helper (no book label, l08:thm:forced): the pair of two piecewise continuous functions is
piecewise continuous. -/
theorem IsPiecewiseContinuousOn.prodMk {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ → E} {g : ℝ → F} (hf : IsPiecewiseContinuousOn I f)
    (hg : IsPiecewiseContinuousOn I g) : IsPiecewiseContinuousOn I (fun t => (f t, g t)) :=
  fun a b => by
  classical
  obtain ⟨Sf, hcf, hlf⟩ := hf a b
  obtain ⟨Sg, hcg, hlg⟩ := hg a b
  refine ⟨Sf ∪ Sg, fun t ht hS => ?_, fun s _ hsI => ?_⟩
  · rw [Finset.mem_union, not_or] at hS
    exact (hcf t ht hS.1).prodMk (hcg t ht hS.2)
  · obtain ⟨⟨l₁, h₁⟩, ⟨r₁, h₁'⟩⟩ := pwc_onesided hcf hlf hsI
    obtain ⟨⟨l₂, h₂⟩, ⟨r₂, h₂'⟩⟩ := pwc_onesided hcg hlg hsI
    exact ⟨⟨(l₁, l₂), h₁.prodMk_nhds h₂⟩, ⟨(r₁, r₂), h₁'.prodMk_nhds h₂'⟩⟩

/-- Helper (no book label, l08:thm:forced): components of a vector interval integral. -/
theorem intervalIntegral_eval {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : ∀ i, IntervalIntegrable (fun τ => f τ i) volume a b) (i : Fin n) :
    (∫ τ in a..b, f τ) i = ∫ τ in a..b, f τ i := by
  simp only [intervalIntegral, Pi.sub_apply]
  rw [eval_integral (fun j => (hf j).1), eval_integral (fun j => (hf j).2)]

/-- Helper (no book label, l08:thm:forced): `τ ↦ (M(τ)B(τ)u(τ))_i` is piecewise continuous
(continuous `M`). -/
theorem pwc_mulVec_mulVec {I : Set ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ} (hM : ContinuousOn M I)
    (hB : IsPiecewiseContinuousOn I B) (hu : IsPiecewiseContinuousOn I u) (i : Fin n) :
    IsPiecewiseContinuousOn I (fun τ => (M τ *ᵥ (B τ *ᵥ u τ)) i) :=
  ((isPiecewiseContinuousOn_of_continuousOn hM).prodMk (hB.prodMk hu)).comp
    (g := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) =>
      (p.1 *ᵥ (p.2.1 *ᵥ p.2.2)) i) (by fun_prop)

/-- Helper (no book label, l08:thm:forced): continuity of `τ ↦ (M(τ)B(τ)u(τ))_i` within `I`. -/
theorem continuousWithinAt_mulVec_mulVec {I : Set ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ} (hM : ContinuousWithinAt M I t)
    (hB : ContinuousWithinAt B I t) (hu : ContinuousWithinAt u I t) (i : Fin n) :
    ContinuousWithinAt (fun τ => (M τ *ᵥ (B τ *ᵥ u τ)) i) I t := by
  have hφ : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ×
      (Fin m → ℝ) => (p.1 *ᵥ (p.2.1 *ᵥ p.2.2)) i := by fun_prop
  have hp : ContinuousWithinAt (fun τ => (M τ, (B τ, u τ))) I t := hM.prodMk (hB.prodMk hu)
  exact hφ.continuousAt.comp_continuousWithinAt (f := fun τ => (M τ, (B τ, u τ))) hp

/-- Helper (no book label, l08:thm:forced): a vector function with interval integrable components is
interval integrable. -/
theorem intervalIntegrable_of_components {k : ℕ} {f : ℝ → Fin k → ℝ} {a b : ℝ}
    (h : ∀ i, IntervalIntegrable (fun τ => f τ i) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

/-- Helper (no book label, l08:thm:forced): a constant matrix commutes with interval integration. -/
theorem rectMulVec_intervalIntegral {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : ℝ → Fin l → ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ τ in a..b, M *ᵥ f τ = M *ᵥ ∫ τ in a..b, f τ := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).intervalIntegral_comp_comm hf
  simpa using this

/-- Helper (no book label, l08:thm:forced): a continuous function of `(M(τ), B(τ), u(τ))` is
piecewise continuous. -/
theorem pwc_comp_triple {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ}
    (hM : ContinuousOn M I) (hB : IsPiecewiseContinuousOn I B) (hu : IsPiecewiseContinuousOn I u)
    {φ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) → E}
    (hφ : Continuous φ) : IsPiecewiseContinuousOn I (fun τ => φ (M τ, (B τ, u τ))) :=
  ((isPiecewiseContinuousOn_of_continuousOn hM).prodMk (hB.prodMk hu)).comp hφ

/-- Helper (no book label, l08:thm:commuting): `d/dt X(t)^{j+1} = (j+1) X'(t) X(t)^j` when `X'(t)`
commutes with `X(t)`. -/
theorem hasDerivWithinAt_pow_of_commute {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt X X' s t)
    (hc : Commute X' (X t)) :
    ∀ j : ℕ, HasDerivWithinAt (fun u => X u ^ (j + 1)) (((j : ℝ) + 1) • (X' * X t ^ j)) s t := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e : (fun u => X u ^ (j + 1 + 1)) = fun u => X u ^ (j + 1) * X u :=
      funext fun u => pow_succ _ _
    rw [e]
    refine (ih.mul h).congr_deriv ?_
    have hcj : X t ^ (j + 1) * X' = X' * X t ^ (j + 1) := ((hc.pow_right (j + 1)).eq).symm
    have alg : ∀ (c : ℝ) (Y Z : Matrix (Fin n) (Fin n) ℝ), Y ^ (j + 1) * Z = Z * Y ^ (j + 1) →
        (c + 1) • (Z * Y ^ j) * Y + Y ^ (j + 1) * Z = ((c + 1) + 1) • (Z * Y ^ (j + 1)) := by
      intro c Y Z hYZ
      rw [smul_mul_assoc, Matrix.mul_assoc, ← pow_succ, hYZ, add_smul (c + 1) 1, one_smul]
    push_cast
    exact alg _ _ _ hcj

/-- Helper (no book label, l08:thm:commuting): solutions on `I` depend only on the values on `I`. -/
theorem IsLTVSolutionOn.congr {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x y : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) (h : EqOn y x I) :
    IsLTVSolutionOn I A y := by
  obtain ⟨hc, S, hS, hd⟩ := hx
  refine ⟨hc.congr h, S, hS, fun t ht htS => ?_⟩
  rw [h ht]
  exact (hd t ht htS).congr_of_mem h ht

/-- Helper (no book label, l08:thm:commuting): if `A(t)` commutes with `M(t) = ∫_{t₀}^t A`, then
`Π_k(t) = M(t)^k / k!`. -/
theorem peanoBakerTerm_eq_pow_of_commute {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hcomm : ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t)) :
    ∀ k, ∀ t ∈ I, matPeanoBakerTerm A t₀ k t = ((k.factorial : ℝ)⁻¹) • matIntegral A t₀ t ^ k := by
  set M := fun t => matIntegral A t₀ t with hM
  have hent : ∀ i j, IsPiecewiseContinuousOn I (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  have hMe := fun i j => integral_pwc_local hI (hent i j) ht₀
  have hMc : ContinuousOn M I := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    simpa [hM, matIntegral] using (hMe i j).1
  have hMd : ∀ t ∈ I, ContinuousWithinAt A I t → HasDerivWithinAt M (A t) I t :=
    fun t ht hAt => hasDerivWithinAt_matrix_of_entries fun i j => by
      simpa [hM, matIntegral] using (hMe i j).2 t ht
        ((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X i j).continuousAt
          |>.comp_continuousWithinAt hAt)
  intro k
  induction k with
  | zero => intro t _; simp [matPeanoBakerTerm]
  | succ k ih =>
    intro t ht
    set c : ℝ := (k.factorial : ℝ)⁻¹
    have hg : ∀ i j, IsPiecewiseContinuousOn I (fun s => (A s * (c • M s ^ k)) i j) := fun i j =>
      (hA.prodMk (isPiecewiseContinuousOn_of_continuousOn hMc)).comp
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          (q.1 * (c • q.2 ^ k)) i j) (by fun_prop)
    ext i j
    have hcongr : (∫ s in t₀..t, (A s * matPeanoBakerTerm A t₀ k s) i j) =
        ∫ s in t₀..t, (A s * (c • M s ^ k)) i j :=
      intervalIntegral.integral_congr fun s hs => by
        simp only [ih s (hI.uIcc_subset ht₀ ht hs), hM, c]
    have hstep : matPeanoBakerTerm A t₀ (k + 1) t i j =
        ∫ s in t₀..t, (A s * matPeanoBakerTerm A t₀ k s) i j := by
      simp [matPeanoBakerTerm, matIntegral]
    rw [hstep, hcongr]
    obtain ⟨hIc, hId⟩ := integral_pwc_local hI (hg i j) ht₀
    have key := eq_of_hasDerivWithinAt_zero hI
      (f := fun u => (((k + 1).factorial : ℝ)⁻¹ • M u ^ (k + 1)) i j -
        ∫ s in t₀..u, (A s * (c • M s ^ k)) i j)
      (((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
        ((((k + 1).factorial : ℝ)⁻¹ • X ^ (k + 1)) i j)).comp_continuousOn hMc).sub hIc)
      hA.discont_finite ?_ ht₀ ht
    · have hM0 : M t₀ = 0 := by ext; simp [hM, matIntegral]
      simp only [hM0, zero_pow (Nat.succ_ne_zero _), smul_zero, Matrix.zero_apply,
        intervalIntegral.integral_same, sub_zero] at key
      linarith
    · intro u hu huS
      have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS ⟨hu, h⟩
      have hp := hasDerivWithinAt_pow_of_commute (hMd u hu hAu) (hcomm u hu) k
      have h1 := hasDerivWithinAt_entries_of_matrix (hp.const_smul (((k + 1).factorial : ℝ)⁻¹)) i j
      have hgc : ContinuousWithinAt (fun s => (A s * (c • M s ^ k)) i j) I u :=
        (by fun_prop : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          (q.1 * (c • q.2 ^ k)) i j).continuousAt.comp_continuousWithinAt
          (f := fun s => (A s, M s)) (hAu.prodMk (hMc u hu))
      refine (h1.sub (hId u hu hgc)).congr_deriv ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, c, Finset.mul_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp

/-- Helper (no book label, l08:thm:cobstm): `t ↦ P(t)⁻¹` is continuous on `I` when `P` is continuous
and invertible there. -/
theorem continuousOn_matrix_inv {I : Set ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPc : ContinuousOn P I) (hPinv : ∀ t ∈ I, IsUnit (P t).det) :
    ContinuousOn (fun t => (P t)⁻¹) I := by
  have e : (fun t => (P t)⁻¹) = fun t => ((P t).det)⁻¹ • (P t).adjugate := by
    funext t; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun t ht => (hPinv t ht).ne_zero) ?_
  · exact (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.det).comp_continuousOn
      hPc
  · exact (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.adjugate).comp_continuousOn hPc

/-- Let `A(·)` be piecewise continuous on an interval `I` and `τ, t ∈ I`. If `A` is continuous
within `I` at `t`, then `u ↦ Φ(u, τ)` has derivative `A(t)Φ(t, τ)` at `t` within `I`, as a matrix
function.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:stm-hasDerivWithinAt-matrix"
  (title := "Derivative of the state transition matrix in its first argument")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). Let $\tau, t \in I$, and suppose the restriction of $A$ to $I$ is
    continuous at $t$. Then the restriction of $u \mapsto \Phi(u, \tau)$ to $I$ is
    differentiable at $t$ (one-sided if $t$ is an endpoint of $I$), with
    \[
    \frac{\partial}{\partial t}\Phi(t, \tau) = A(t)\Phi(t, \tau) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(iv).
  -/)
  (proof := /-- As in \cref{thm:stm-isLTVMatSolutionOn},
    $\Phi(u, \tau) = I + \int_\tau^u A(\sigma)\Phi(\sigma, \tau)\,d\sigma$ for $u \in I$. The
    integrand is continuous within $I$ at $\sigma = t$, because $A$ is and
    $\sigma \mapsto \Phi(\sigma, \tau)$ is continuous, so by the fundamental theorem of calculus
    every entry has the stated derivative at $t$ within $I$; a matrix function whose entries
    are differentiable is differentiable, with the matrix of entry derivatives. -/)]
theorem stm_hasDerivWithinAt_matrix {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {t : ℝ} (ht : t ∈ I) (hAt : ContinuousWithinAt A I t) :
    HasDerivWithinAt (fun u => stm A u τ) (A t * stm A t τ) I t :=
  hasDerivWithinAt_matrix_of_entries fun i m => by
    simpa [Matrix.mul_apply] using (stm_global hI hA hτ).2.2 t ht hAt i m

/-- Helper (no book label, l08:thm:cobstm): `t ↦ Φ(t, τ)` is continuous on `I`. -/
theorem stm_continuousOn_fst {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    ContinuousOn (fun u => stm A u τ) I :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (stm_global hI hA hτ).2.1 i j

/-- Helper (no book label, l08:pro:cob): `d/dt P(t)⁻¹ = -P(t)⁻¹ P'(t) P(t)⁻¹` at a time where `P(t)`
is invertible. -/
theorem hasDerivWithinAt_matrix_inv {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (hP : HasDerivWithinAt P P' s t)
    (h : IsUnit (P t).det) :
    HasDerivWithinAt (fun u => (P u)⁻¹) (-((P t)⁻¹ * P' * (P t)⁻¹)) s t := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at h1
  have hd := h1.comp_hasDerivWithinAt t hP
  have e : (fun u => (P u)⁻¹) = Ring.inverse ∘ P :=
    funext fun u => Matrix.nonsing_inv_eq_ringInverse _
  rw [e]
  refine hd.congr_deriv ?_
  have hi : (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (P t)⁻¹ := by
    rw [← Ring.inverse_unit, hU, Matrix.nonsing_inv_eq_ringInverse]
  simp [hi]

/-- Helper (no book label, l08:pro:cob): product rule for `M(t) *ᵥ v(t)`. -/
theorem hasDerivWithinAt_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M M' s t)
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun u => M u *ᵥ v u) (M' *ᵥ v t + M t *ᵥ v') s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivWithinAt_entries_of_matrix hM i j).mul (hasDerivWithinAt_pi.1 hv j)
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact this

/-- Helper (no book label, l08:pro:cob): `t ↦ Q(t) *ᵥ z(t)` is continuous on `I` when `Q` and `z`
are. -/
theorem continuousOn_sq_mulVec {I : Set ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hQ : ContinuousOn Q I) (hz : ContinuousOn z I) : ContinuousOn (fun t => Q t *ᵥ z t) I :=
  continuousOn_pi.2 fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_pi.1 (continuousOn_pi.1 hQ i)) j).mul (continuousOn_pi.1 hz j)

/-- Helper (no book label, l08:thm:cobstm): the proof of `stm_change_of_variables`, placed
here so that `ltv_change_of_variables` (stated earlier) can use it. -/
private theorem stm_change_of_variables_aux (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t)
    (hP'pc : IsPiecewiseContinuousOn I P') :
    ∀ t ∈ I, ∀ t₀ ∈ I,
      stm (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) t t₀ = P t * stm A t t₀ * (P t₀)⁻¹ := by
  intro t ht t₀ ht₀
  have hPi := continuousOn_matrix_inv hPc hPinv
  have hAh : IsPiecewiseContinuousOn I (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) :=
    (hP'pc.prodMk ((isPiecewiseContinuousOn_of_continuousOn hPi).prodMk
      ((isPiecewiseContinuousOn_of_continuousOn hPc).prodMk hA))).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          q.1 * q.2.1 + q.2.2.1 * q.2.2.2 * q.2.1) (by fun_prop)
  have hS : ∀ a b, ((E ∪ {t | t ∈ I ∧ ¬ContinuousWithinAt A I t}) ∩ Set.Icc a b).Finite :=
    fun a b => by rw [Set.union_inter_distrib_right]; exact (hE a b).union (hA.discont_finite a b)
  have hX : IsLTVMatSolutionOn I (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹)
      (fun u => P u * stm A u t₀) := by
    refine isLTVMatSolutionOn_of_hasDerivWithinAt (hPc.mul (stm_continuousOn_fst hI hA ht₀)) hS
      fun s hs hsS => ?_
    rw [Set.mem_union, not_or] at hsS
    have hAs : ContinuousWithinAt A I s := by by_contra h; exact hsS.2 ⟨hs, h⟩
    refine ((hP' s hs hsS.1).mul (stm_hasDerivWithinAt_matrix hI hA ht₀ hs hAs)).congr_deriv ?_
    have alg : ∀ (Q Q' R F M : Matrix (Fin n) (Fin n) ℝ), R * Q = 1 →
        Q' * M + Q * (F * M) = (Q' * R + Q * F * R) * (Q * M) := by
      intro Q Q' R F M h
      rw [Matrix.add_mul, Matrix.mul_assoc Q', ← Matrix.mul_assoc R, h, Matrix.one_mul,
        Matrix.mul_assoc (Q * F), ← Matrix.mul_assoc R, h, Matrix.one_mul, Matrix.mul_assoc]
    exact alg _ _ _ _ _ (Matrix.nonsing_inv_mul _ (hPinv s hs))
  have key := ltvMatSolution_eq_stm_mul hI hAh ht₀ hX ht
  rw [stm_self, Matrix.mul_one] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hPinv t₀ ht₀), Matrix.mul_one]

/-- Helper (no book label, l08:lem:shift): `Φ(t + T, τ + T) = Φ(t, τ)` when `A` is `T`-periodic. -/
private theorem stm_shift_of_periodic {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hA : IsPiecewiseContinuousOn Set.univ A) (hper : ∀ t, A (t + T) = A t) (t τ : ℝ) :
    stm A (t + T) (τ + T) = stm A t τ := by
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have hcont : ∀ s, ContinuousWithinAt A Set.univ s → ContinuousWithinAt A Set.univ (s + T) :=
    fun s hs => by
      have e : A = fun r => A (r - T) := funext fun r => by rw [← hper (r - T), sub_add_cancel]
      rw [continuousWithinAt_univ] at hs ⊢
      rw [e]
      have hs' : ContinuousAt A (s + T - T) := by rwa [add_sub_cancel_right]
      exact hs'.comp (f := fun r : ℝ => r - T) (continuous_sub_right T).continuousAt
  have hY : IsLTVMatSolutionOn Set.univ A (fun s => stm A (s + T) (τ + T)) := by
    refine isLTVMatSolutionOn_of_hasDerivWithinAt ?_ hA.discont_finite fun s _ hsS => ?_
    · exact ((stm_continuousOn_fst hI hA (Set.mem_univ (τ + T))).comp_continuous
        (f := fun s : ℝ => s + T) (by fun_prop) fun _ => Set.mem_univ _).continuousOn
    · have hAs : ContinuousWithinAt A Set.univ s := by
        by_contra h; exact hsS ⟨Set.mem_univ _, h⟩
      have hd := stm_hasDerivWithinAt_matrix hI hA (Set.mem_univ (τ + T)) (Set.mem_univ (s + T))
        (hcont s hAs)
      have := (hasDerivWithinAt_univ.1 hd).comp_add_const s T
      rw [hper] at this
      exact hasDerivWithinAt_univ.2 this
  have key := ltvMatSolution_eq_stm_mul hI hA (Set.mem_univ τ) hY (Set.mem_univ t)
  rw [key, stm_self, Matrix.mul_one]

/-- Helper (no book label, l08:thm:floquet): complexification commutes with `mulVec`. -/
theorem complexify_mulVec_ofReal {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ) :
    complexify M *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, complexify]

/-- Helper (no book label, l08:thm:floquet): `exp(-X) exp(X) = 1 = exp(X) exp(-X)` for complex
matrices. -/
theorem exp_neg_mul_exp_cmatrix (X : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 ∧
      NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  have h1 := NormedSpace.exp_add_of_commute (Commute.refl X).neg_left
  have h2 := NormedSpace.exp_add_of_commute (Commute.refl X).neg_right
  rw [neg_add_cancel, NormedSpace.exp_zero] at h1
  rw [add_neg_cancel, NormedSpace.exp_zero] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- Helper (no book label, l08:thm:floquet): complexification preserves invertibility. -/
theorem isUnit_det_toℂ {M : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit M.det) : IsUnit (complexify
    M).det := by
  have h1 : ((M.det : ℝ) : ℂ) = (complexify M).det := Complex.ofRealHom.map_det M
  rw [← h1]
  exact (Complex.ofReal_ne_zero.2 h.ne_zero).isUnit

/-- Helper (no book label, l08:cor:reducible): entry bound for a product of complex matrices. -/
theorem norm_mul_apply_le {X Y : Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin n) :
    ‖(X * Y) i j‖ ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, X i l * Y l j‖ ≤ ∑ l : Fin n, ‖X i l * Y l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, a * b := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hX i l) (hY l j) (norm_nonneg _) ((norm_nonneg _).trans (hX i l))
    _ = n * (a * b) := by simp

/-- Helper (no book label, l08:cor:reducible): `d/dt exp(tR) = R exp(tR)` for a complex matrix `R`
and real `t`. -/
theorem hasDerivAt_exp_ofReal_smul (R : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • R))
      (R * NormedSpace.exp ((t : ℂ) • R)) t := by
  have e : ∀ s : ℝ, (s : ℂ) • R = s • R := fun s => by ext i j; simp [Complex.real_smul]
  simp only [e]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) R t

/-- Helper (no book label, l08:cor:reducible): a continuous matrix function has bounded entries on
`[a, b]`. -/
theorem exists_entry_bound_of_continuousOn {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ c, ∀ t ∈ Icc a b, ∀ i j, ‖f t i j‖ ≤ c := by
  have h := fun i j => isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf))
  choose C hC using h
  refine ⟨∑ i, ∑ j, max (C i j) 0, fun t ht i j => ?_⟩
  refine (hC i j t ht).trans ((le_max_left _ 0).trans ?_)
  refine (Finset.single_le_sum (f := fun j => max (C i j) 0) (fun _ _ => le_max_right _ _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, max (C i j) 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)

set_option linter.flexible false in
/-- Helper (no book label, l08:thm:response): for `A(t) = [0 1; 0 1/t]` and `1 ≤ τ, t`, `Φ(t, τ) =
[1, (t² - τ²)/(2τ); 0, t/τ]`. -/
theorem stm_example_tri {τ t : ℝ} (hτ : 1 ≤ τ) (ht : 1 ≤ t) :
    stm (fun t => !![0, 1; 0, 1 / t]) t τ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] := by
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
  have hI : (Set.Ici (1 : ℝ)).OrdConnected := Set.ordConnected_Ici
  have hAc : ContinuousOn A (Set.Ici 1) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun s hs => by
        simp only [Set.mem_Ici] at hs
        exact (show (0 : ℝ) < s by linarith).ne'
    fin_cases i <;> fin_cases j <;> simp [A] <;> first | exact continuousOn_const | exact hinv
  have hA := isPiecewiseContinuousOn_of_continuousOn hAc
  set Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ]
  have hτ0 : τ ≠ 0 := by linarith
  have hX : IsLTVMatSolutionOn (Set.Ici 1) A Ψ := by
    intro j
    refine ⟨?_, ∅, fun a b => by simp, fun s hs _ => hasDerivWithinAt_pi.2 fun i => ?_⟩
    · refine continuousOn_pi.2 fun i => ?_
      fin_cases i <;> fin_cases j <;> simp [Ψ] <;> fun_prop
    · have hs0 : s ≠ 0 := by simp only [Set.mem_Ici] at hs; linarith
      fin_cases i <;> fin_cases j
      · simpa [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 1) (1 : ℝ)
      · have h := (((hasDerivAt_pow 2 s).sub_const (τ ^ 2)).div_const (2 * τ)).hasDerivWithinAt
          (s := Set.Ici 1)
        convert h using 1
        · simp [Ψ]
        · simp [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp
      · simpa [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 1) (0 : ℝ)
      · have h := ((hasDerivAt_id s).div_const τ).hasDerivWithinAt (s := Set.Ici 1)
        convert h using 1
        · funext r; simp [Ψ]
        · simp [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp
  have key := ltvMatSolution_eq_stm_mul hI hA (Set.mem_Ici.2 hτ) hX (Set.mem_Ici.2 ht)
  have h1 : Ψ τ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, hτ0]
  rw [h1, Matrix.mul_one] at key
  exact key.symm

end ForcedHelpers

/-- `l08:thm:commuting` If `A(t)` commutes with `∫_{t₀}^t A(s) ds` for all `t ≥ t₀`, then the
unique solution of `ẋ = A(t)x`, `x(t₀) = x₀`, is `x(t) = e^{∫_{t₀}^t A(s) ds} x₀`, `t ≥ t₀`, and
`Φ(t, t₀) = e^{∫_{t₀}^t A(s) ds}`.
DECISION: `A` piecewise continuous on `[t₀, ∞)` (§8.2 standing assumption); solutions and
uniqueness on `[t₀, ∞)` (`IsLTVSolutionOn`); "the unique solution" is: the formula is a solution
with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`. -/
private theorem stm_eq_exp_of_commute (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn (Set.Ici t₀) A (fun t => NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
      NormedSpace.exp (matIntegral A t₀ t₀) *ᵥ x₀ = x₀) ∧
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
    ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) := by
  have hI : (Set.Ici t₀).OrdConnected := Set.ordConnected_Ici
  have ht₀ : t₀ ∈ Set.Ici t₀ := Set.mem_Ici.2 le_rfl
  have hstm : ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) := by
    intro t ht
    have hs := (stm_global hI hA ht₀).1 t ht
    have e : (fun k => matPeanoBakerTerm A t₀ k t) =
        fun k => ((k.factorial : ℝ)⁻¹) • matIntegral A t₀ t ^ k :=
      funext fun k => peanoBakerTerm_eq_pow_of_commute hI hA ht₀ (fun s hs => hcomm s hs) k t ht
    rw [e] at hs
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hs.tsum_eq.symm
  have hM0 : matIntegral A t₀ t₀ = 0 := by ext; simp [matIntegral]
  refine ⟨⟨((stm_isLTVMatSolutionOn hI hA ht₀).mulVec x₀).congr fun t ht => by
      simp only [hstm t ht], by rw [hM0, NormedSpace.exp_zero, Matrix.one_mulVec]⟩,
    fun x hx hx0 t ht => ?_, hstm⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, hx0, hstm t ht]

/-- `l08:pro:commutingcases` (part: (i)–(v)) Each of the following implies that `A(t)` commutes
with `∫_{t₀}^t A(s) ds` for all `t`: (i) `A(t) = a(t)I`; (ii) `A(t) = A` constant;
(iii) `A(t) = f(t)A`; (iv) `A(t) = f₁(t)A₁ + f₂(t)A₂` with `A₁A₂ = A₂A₁`, and more generally
`A(t) = ∑ᵢ fᵢ(t)Aᵢ` with pairwise commuting `Aᵢ`; (v) `A(t)A(s) = A(s)A(t)` for all `t, s`.
DECISION: on an interval `I ∋ t₀`, all scalar functions and `A` piecewise continuous on `I`
(§8.2 standing assumption, so the integrals are genuine); "for all `t`" is `t ∈ I`, and in (v)
"for all `t, s`" is `t, s ∈ I`. -/
private theorem commute_matIntegral_cases (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    :
    (∀ a : ℝ → ℝ, IsPiecewiseContinuousOn I a → ∀ t ∈ I,
      Commute (a t • (1 : Matrix (Fin n) (Fin n) ℝ))
        (matIntegral (fun s => a s • (1 : Matrix (Fin n) (Fin n) ℝ)) t₀ t)) ∧
    (∀ A₀ : Matrix (Fin n) (Fin n) ℝ, ∀ t ∈ I, Commute A₀ (matIntegral (fun _ => A₀) t₀ t)) ∧
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t)) ∧
    (∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      Commute (f₁ t • A₁ + f₂ t • A₂) (matIntegral (fun s => f₁ s • A₁ + f₂ s • A₂) t₀ t)) ∧
    (∀ (k : ℕ) (f : Fin k → ℝ → ℝ) (Ai : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Ai i * Ai j = Ai j * Ai i) → (∀ i, IsPiecewiseContinuousOn I (f i)) → ∀ t ∈ I,
      Commute (∑ i, f i t • Ai i) (matIntegral (fun s => ∑ i, f i s • Ai i) t₀ t)) ∧
    ∀ A : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn I A →
      (∀ t ∈ I, ∀ s ∈ I, A t * A s = A s * A t) → ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t) := by
  have hii : ∀ f : ℝ → ℝ, IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      IntervalIntegrable f volume t₀ t := fun f hf t ht =>
    hf.intervalIntegrable (hI.uIcc_subset ht₀ ht)
  have key : ∀ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ I, ∀ i j, IntervalIntegrable (fun s => M s i j) volume t₀ t) →
      (∀ t ∈ I, ∀ s ∈ I, Commute (M t) (M s)) → ∀ t ∈ I, Commute (M t) (matIntegral M t₀ t) :=
    fun M hM hc t ht => commute_matIntegral_of_commute (hM t ht)
      fun s hs => (hc t ht s (hI.uIcc_subset ht₀ ht hs)).eq
  have hsm : ∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f →
      ∀ t ∈ I, Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t) := fun f A₀ hf =>
    key _ (fun t ht i j => by
        simpa only [Matrix.smul_apply, smul_eq_mul] using (hii f hf t ht).mul_const (A₀ i j))
      fun t _ s _ => ((Commute.refl A₀).smul_left _).smul_right _
  refine ⟨fun a ha => hsm a 1 ha, fun A₀ t ht => ?_, hsm, ?_, ?_, ?_⟩
  · exact commute_matIntegral_of_commute (A := fun _ => A₀) (t := t)
      (fun _ _ => intervalIntegrable_const) fun _ _ => rfl
  · intro f₁ f₂ A₁ A₂ h h₁ h₂
    refine key _ (fun t ht i j => ?_) fun t _ s _ => ?_
    · simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        ((hii f₁ h₁ t ht).mul_const (A₁ i j)).add ((hii f₂ h₂ t ht).mul_const (A₂ i j))
    · have hc : Commute A₁ A₂ := h
      apply Commute.add_left <;> apply Commute.add_right <;> apply Commute.smul_left <;>
        apply Commute.smul_right
      exacts [Commute.refl _, hc, hc.symm, Commute.refl _]
  · intro k f Ai h hf
    refine key _ (fun t ht i j => ?_) fun t _ s _ => ?_
    · have := IntervalIntegrable.sum Finset.univ fun l _ =>
        (hii (f l) (hf l) t ht).mul_const (Ai l i j)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      convert this using 1
      funext s; simp
    · exact Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun m _ =>
        (Commute.smul_left (h l m) _).smul_right _
  · intro A hA hc
    exact key A (fun t ht i j => hii (fun s => A s i j)
      (hA.comp (g := fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (by fun_prop)) t ht) hc

/-- `l08:pro:commutingcases` (part: formulas) In case (iii), `Φ(t, t₀) = e^{F(t)A}` with
`F(t) = ∫_{t₀}^t f(s) ds`; in case (iv), `Φ(t, t₀) = e^{F₁(t)A₁}e^{F₂(t)A₂}`,
`Fᵢ(t) = ∫_{t₀}^t fᵢ(s) ds`.
DECISION: as part (i)–(v); the formulas are stated for every `t ∈ I` (the book does not restrict
to `t ≥ t₀` here). -/
private theorem stm_eq_exp_of_smul (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      stm (fun s => f s • A₀) t t₀ = NormedSpace.exp ((∫ s in t₀..t, f s) • A₀)) ∧
    ∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      stm (fun s => f₁ s • A₁ + f₂ s • A₂) t t₀ =
        NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
          NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂) := by
  have key : ∀ (A X : ℝ → Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I A →
      IsLTVMatSolutionOn I A X → X t₀ = 1 → ∀ t ∈ I, stm A t t₀ = X t := fun A X hA hX h1 t ht => by
    rw [ltvMatSolution_eq_stm_mul hI hA ht₀ hX ht, h1, Matrix.mul_one]
  refine ⟨fun f A₀ hf t ht => key (fun s => f s • A₀)
    (fun t => NormedSpace.exp ((∫ s in t₀..t, f s) • A₀))
    (hf.comp (g := fun r : ℝ => r • A₀) (by fun_prop)) ?_ (by simp) t ht,
    fun f₁ f₂ A₁ A₂ h hf₁ hf₂ t ht => key (fun s => f₁ s • A₁ + f₂ s • A₂)
    (fun t => NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
      NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂))
    ((hf₁.prodMk hf₂).comp (g := fun r : ℝ × ℝ => r.1 • A₁ + r.2 • A₂) (by fun_prop)) ?_
    (by simp) t ht⟩
  · obtain ⟨hgc, hgd⟩ := integral_pwc_local hI hf ht₀
    refine isLTVMatSolutionOn_of_hasDerivWithinAt
      ((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₀)).comp_continuousOn hgc)
      hf.discont_finite fun t ht htS => ?_
    have hft : ContinuousWithinAt f I t := by by_contra hc; exact htS ⟨ht, hc⟩
    have := (hasDerivAt_exp_smul_const' A₀ (∫ s in t₀..t, f s)).scomp_hasDerivWithinAt t
      (hgd t ht hft)
    refine this.congr_deriv ?_
    rw [smul_mul_assoc]; rfl
  · obtain ⟨hgc₁, hgd₁⟩ := integral_pwc_local hI hf₁ ht₀
    obtain ⟨hgc₂, hgd₂⟩ := integral_pwc_local hI hf₂ ht₀
    have hS : ∀ a b, (({t | t ∈ I ∧ ¬ContinuousWithinAt f₁ I t} ∪
        {t | t ∈ I ∧ ¬ContinuousWithinAt f₂ I t}) ∩ Set.Icc a b).Finite := fun a b => by
      rw [Set.union_inter_distrib_right]
      exact (hf₁.discont_finite a b).union (hf₂.discont_finite a b)
    refine isLTVMatSolutionOn_of_hasDerivWithinAt
      ((((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₁)).comp_continuousOn
        hgc₁)).mul
        ((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₂)).comp_continuousOn
        hgc₂)) hS fun t ht htS => ?_
    rw [Set.mem_union, not_or] at htS
    have h₁ : ContinuousWithinAt f₁ I t := by by_contra hc; exact htS.1 ⟨ht, hc⟩
    have h₂ : ContinuousWithinAt f₂ I t := by by_contra hc; exact htS.2 ⟨ht, hc⟩
    have d₁ := (hasDerivAt_exp_smul_const' A₁ (∫ s in t₀..t, f₁ s)).scomp_hasDerivWithinAt t
      (hgd₁ t ht h₁)
    have d₂ := (hasDerivAt_exp_smul_const' A₂ (∫ s in t₀..t, f₂ s)).scomp_hasDerivWithinAt t
      (hgd₂ t ht h₂)
    have := d₁.mul d₂
    refine this.congr_deriv ?_
    have hc : Commute (NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁)) A₂ :=
      ((Commute.smul_left h _).exp_left)
    simp only [Function.comp_apply, add_mul, smul_mul_assoc, mul_smul_comm]
    have alg : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ), X * A₂ = A₂ * X →
        f₁ t • (A₁ * X * Y) + f₂ t • (X * (A₂ * Y)) =
          f₁ t • (A₁ * (X * Y)) + f₂ t • (A₂ * (X * Y)) := fun X Y hXY => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hXY, Matrix.mul_assoc]
    exact alg _ _ hc.eq

/-- `l08:thm:peanobaker` Let `A : [t₀, t₁] → ℝ^{n×n}` be piecewise continuous. For every `X₀` the
problem `Ẋ = A(t)X`, `X(t₀) = X₀` has a solution on `[t₀, t₁]`, namely `X(t) = Π(t, t₀)X₀`, where
`Π(t, t₀) = I + ∫_{t₀}^t A(s₁)ds₁ + ∫_{t₀}^t A(s₁)∫_{t₀}^{s₁} A(s₂)ds₂ds₁ + ⋯` is the Peano–Baker
series, which converges uniformly on `[t₀, t₁]`.
DECISION: the terms are `matPeanoBakerTerm A t₀ k` (`Π₀ = I`, `Π_{k+1}(t) = ∫_{t₀}^t A(s)Π_k(s) ds`,
the first two stated) and `Π = peanoBaker`; "converges" is `HasSum` at every
`t ∈ [t₀, t₁]` (so the `tsum` is not a junk value) and uniform convergence of the partial sums;
"solution" is `IsLTVMatSolutionOn` (the book's meaning for piecewise continuous `A`). The
backward use stated in the proof is covered by `stm_well_defined`. -/
private theorem peanoBaker_converges (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    (IsLTVMatSolutionOn (Set.Icc t₀ t₁) A (fun t => peanoBaker A t t₀ * X₀) ∧
      peanoBaker A t₀ t₀ * X₀ = X₀) ∧
    (∀ t, matPeanoBakerTerm A t₀ 0 t = 1 ∧ matPeanoBakerTerm A t₀ 1 t = matIntegral A t₀ t) ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasSum (fun k => matPeanoBakerTerm A t₀ k t) (peanoBaker A t t₀)) ∧
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, matPeanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Set.Icc t₀ t₁) := by
  have hinit : peanoBaker A t₀ t₀ * X₀ = X₀ := by rw [peanoBaker_self, one_mul]
  have hterms : ∀ t, matPeanoBakerTerm A t₀ 0 t = 1 ∧ matPeanoBakerTerm A t₀ 1 t = matIntegral A t₀
      t :=
    fun t => ⟨rfl, by simp [matPeanoBakerTerm]⟩
  rcases le_or_gt t₀ t₁ with h01 | h10
  swap
  · rw [Set.Icc_eq_empty (not_le.2 h10)]
    exact ⟨⟨fun j => ⟨continuousOn_empty _, ∅, by simp, by simp⟩, hinit⟩, hterms,
      fun t ht => ht.elim, tendstoUniformlyOn_empty⟩
  have hent : ∀ i j, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  choose C hC using fun p : Fin n × Fin n => (hent p.1 p.2).exists_bound (a := t₀) (b := t₁)
    subset_rfl
  set M := ∑ p, max 0 (C p)
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ => le_max_left _ _
  have hAb : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, |A s i j| ≤ M := fun s hs i j =>
    (hC (i, j) s hs).trans ((le_max_right 0 (C (i, j))).trans
      (Finset.single_le_sum (f := fun p => max 0 (C p)) (fun p _ => le_max_left _ _)
        (Finset.mem_univ (i, j))))
  have hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Set.Icc t₀ t₁) := fun i j =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01).1
      ((hent i j).intervalIntegrable (by rw [Set.uIcc_of_le h01]))
  obtain ⟨hsum, hunif⟩ := peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi
  refine ⟨⟨fun j => ?_, hinit⟩, hterms, hsum, hunif⟩
  obtain ⟨S, hc, -⟩ := hA t₀ t₁
  refine ⟨continuousOn_pi.2 fun i => ?_, ↑S, fun a b => S.finite_toSet.inter_of_left _,
    fun t ht htS => hasDerivWithinAt_pi.2 fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun m _ =>
      (peanoBaker_continuousOn A h01 hM hAb hAi i m).mul continuousOn_const
  · simp only [Matrix.mul_apply]
    have hAt := hc t ⟨ht, ht⟩ htS
    have := HasDerivWithinAt.sum (u := Finset.univ) fun m _ =>
      (peanoBaker_hasDerivWithinAt A h01 hM hAb hAi ht hAt i m).mul_const (X₀ m j)
    convert this using 1
    · funext u; simp
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- `l08:def:fundamental` A fundamental matrix of `ẋ = A(t)x` is a matrix function `X(t)` with
`Ẋ = A(t)X` that is invertible at one time `t₀`; equivalently, its columns are solutions of
`ẋ = A(t)x` whose initial values `x₁(t₀), …, xₙ(t₀)` are linearly independent.
DECISION: on an interval `I`; `IsFundamentalMatrix I A X`; "at one time" is `∃ t₀ ∈ I`. -/
private theorem isFundamentalMatrix_iff (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsFundamentalMatrix I A X ↔ IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, (X t₀).det ≠ 0) ∧
    (IsFundamentalMatrix I A X ↔
      (∀ j, IsLTVSolutionOn I A (fun t i => X t i j)) ∧
        ∃ t₀ ∈ I, LinearIndependent ℝ (fun j i => X t₀ i j)) := by
  have hli : ∀ t₀, LinearIndependent ℝ (fun j i => X t₀ i j) ↔ (X t₀).det ≠ 0 := fun t₀ => by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_col_iff_isUnit
  refine ⟨?_, ?_⟩
  · simp only [IsFundamentalMatrix, isUnit_iff_ne_zero]
  · simp only [IsFundamentalMatrix, IsLTVMatSolutionOn, isUnit_iff_ne_zero, hli]

/-- `l08:thm:liouville` If `Ẋ = A(t)X` on an interval containing `t₀`, then
`det X(t) = det X(t₀) exp(∫_{t₀}^t tr A(s) ds)`. In particular, if `det X(t₀) ≠ 0` then
`det X(t) ≠ 0` for every `t` in the interval: a fundamental matrix is invertible at all times.
DECISION: `A` piecewise continuous on the interval `I` (standing assumption; the integral is
genuine); `IsLTVMatSolutionOn I A X`. -/
private theorem det_ltvMatSolution_eq (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n)
    (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsLTVMatSolutionOn I A X) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, (X t).det = (X t₀).det * Real.exp (∫ s in t₀..t, (A s).trace)) ∧
    ((X t₀).det ≠ 0 → ∀ t ∈ I, (X t).det ≠ 0) ∧
    (IsFundamentalMatrix I A X → ∀ t ∈ I, IsUnit (X t).det) := by
  have e : ∀ {s u}, s ∈ I → u ∈ I → (X u).det = (X s).det * Real.exp (∫ σ in s..u, (A σ).trace) :=
    fun hs hu => by
      rw [ltvMatSolution_eq_stm_mul hI hA hs hX hu, Matrix.det_mul, det_stm_eq_exp hI hA hu hs,
        mul_comm]
  refine ⟨fun t ht => e ht₀ ht, fun h0 t ht => ?_, fun hF t ht => ?_⟩
  · rw [e ht₀ ht]; exact mul_ne_zero h0 (Real.exp_pos _).ne'
  · obtain ⟨-, t₁, ht₁, hu⟩ := hF
    rw [e ht₁ ht]
    exact hu.mul (isUnit_iff_ne_zero.2 (Real.exp_pos _).ne')

/-- `l08:pro:fmalgebra` (part: (i)) Let `X` be a fundamental matrix. For every constant invertible
`C`, `X(t)C` is a fundamental matrix, and every fundamental matrix `X̃` is of this form:
`X̃(t) = X(t)C` with `C = X(t₀)⁻¹X̃(t₀)`.
DECISION: on an interval `I` with `A` piecewise continuous; the formula holds for every `t₀ ∈ I`
(the definition's "one time" is existential, and both are invertible everywhere by
`l08:thm:liouville`). -/
private theorem isFundamentalMatrix_mul (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n)
    (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    (∀ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C.det → IsFundamentalMatrix I A (fun t => X t * C)) ∧
    ∀ Xt : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A Xt →
      ∀ t₀ ∈ I, ∀ t ∈ I, Xt t = X t * ((X t₀)⁻¹ * Xt t₀) := by
  refine ⟨fun C hC => ?_, fun Xt hXt t₀ ht₀ t ht => ?_⟩
  · obtain ⟨hXs, t₀, ht₀, hu⟩ := hX
    exact ⟨hXs.mul C, t₀, ht₀, by rw [Matrix.det_mul]; exact hu.mul hC⟩
  · rw [ltvMatSolution_eq_stm_mul hI hA ht₀ hXt.1 ht, (stm_eq_fundamental hI hA hX ht ht₀).2,
      Matrix.mul_assoc]

/-- `l08:pro:fmalgebra` (part: (ii)) Every solution of `ẋ = A(t)x` is `x(t) = X(t)c` for a constant
`c ∈ ℝⁿ`, and conversely.
DECISION: solutions on the interval `I` (`IsLTVSolutionOn`). -/
private theorem ltvSolution_eq_fundamental_mulVec (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → ∃ c : Fin n → ℝ, ∀ t ∈ I, x t = X t *ᵥ c) ∧
    ∀ c : Fin n → ℝ, IsLTVSolutionOn I A (fun t => X t *ᵥ c) := by
  refine ⟨fun x hx => ?_, fun c => hX.1.mulVec c⟩
  obtain ⟨-, t₀, ht₀, -⟩ := id hX
  refine ⟨(X t₀)⁻¹ *ᵥ x t₀, fun t ht => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, (stm_eq_fundamental hI hA hX ht ht₀).2,
    Matrix.mulVec_mulVec]

/-- `l08:pro:fmalgebra` (part: (iii)) `X(t)⁻¹` is differentiable and `d/dt X(t)⁻¹ = -X(t)⁻¹A(t)`.
DECISION: "differentiable" in the book's convention for piecewise continuous `A`: `X⁻¹` is
continuous on `I`, with derivative `-X(t)⁻¹A(t)` (within `I`) at every `t` where `A` is continuous
within `I`. -/
private theorem hasDerivWithinAt_fundamental_inv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    ContinuousOn (fun t => (X t)⁻¹) I ∧
    ∀ t ∈ I, ContinuousWithinAt A I t →
      HasDerivWithinAt (fun s => (X s)⁻¹) (-((X t)⁻¹ * A t)) I t := by
  obtain ⟨-, t₀, ht₀, -⟩ := id hX
  have hinv : Set.EqOn (fun s => (X s)⁻¹) (fun s => (X t₀)⁻¹ * stm A t₀ s) I := fun s hs => by
    obtain ⟨hsu, hst⟩ := stm_eq_fundamental hI hA hX ht₀ hs
    obtain ⟨ht₀u, -⟩ := stm_eq_fundamental hI hA hX hs ht₀
    have h1 : stm A t₀ s * X s = X t₀ := by
      rw [hst, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
    calc (X s)⁻¹ = (X t₀)⁻¹ * X t₀ * (X s)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ht₀u, Matrix.one_mul]
      _ = (X t₀)⁻¹ * stm A t₀ s := by
          rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hsu,
            Matrix.mul_one]
  obtain ⟨hc, hd⟩ := stm_snd hI hA ht₀
  refine ⟨(continuousOn_const.mul hc).congr hinv, fun t ht hAt => ?_⟩
  refine ((hd t ht hAt).const_mul (X t₀)⁻¹).congr_of_mem hinv ht |>.congr_deriv ?_
  have e : (X t)⁻¹ = (X t₀)⁻¹ * stm A t₀ t := hinv ht
  rw [e, Matrix.mul_neg, Matrix.mul_assoc]

/-- `l08:def:stm` For any fundamental matrix `X(t)` of `ẋ = A(t)x`, the state transition matrix is
`Φ(t, τ) = X(t)X(τ)⁻¹`, `t, τ` in the interval.
DECISION: `Φ` is `stm A t τ` (defined as the Peano–Baker series); the book's definition
is stated as a theorem: on an interval `I` with `A` piecewise continuous, a fundamental matrix
exists (`I` nonempty), every fundamental matrix is invertible at `τ` (so `⁻¹` is genuine) and
`stm A t τ = X(t)X(τ)⁻¹` for all `t, τ ∈ I`. -/
private theorem stm_eq_mul_inv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (I.Nonempty → ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X) ∧
    ∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X → ∀ t ∈ I, ∀ τ ∈ I,
      IsUnit (X τ).det ∧ stm A t τ = X t * (X τ)⁻¹ := by
  refine ⟨fun ⟨τ, hτ⟩ => ⟨fun t => stm A t τ, stm_isLTVMatSolutionOn hI hA hτ, τ, hτ, by
    change IsUnit (stm A τ τ).det
    rw [stm_self, Matrix.det_one]; exact isUnit_one⟩, fun X hX t ht τ hτ =>
    stm_eq_fundamental hI hA hX ht hτ⟩

/-- `l08:pro:welldefined` `Φ(t, τ)` does not depend on the fundamental matrix used to compute it.
It is the unique matrix function with `∂Φ(t, τ)/∂t = A(t)Φ(t, τ)`, `Φ(τ, τ) = I`, and
`Φ(t, τ) = Π(t, τ)` (the Peano–Baker series).
DECISION: on an interval `I`; "∂/∂t" in the solution sense (`IsLTVMatSolutionOn`), uniqueness is
equality on `I`; `Φ = Π` is definitional for `stm`, so it is stated with the convergence of the
series for all `t, τ ∈ I` (both orders of `t`, `τ`, the backward use of the proof of
`l08:thm:peanobaker`). -/
private theorem stm_unique (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (∀ X X' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X →
      IsFundamentalMatrix I A X' → ∀ t ∈ I, ∀ τ ∈ I, X t * (X τ)⁻¹ = X' t * (X' τ)⁻¹) ∧
    (∀ τ ∈ I, (IsLTVMatSolutionOn I A (fun t => stm A t τ) ∧ stm A τ τ = 1) ∧
      ∀ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLTVMatSolutionOn I A Y → Y τ = 1 →
        ∀ t ∈ I, Y t = stm A t τ) ∧
    ∀ t ∈ I, ∀ τ ∈ I,
      stm A t τ = peanoBaker A t τ ∧ HasSum (fun k => matPeanoBakerTerm A τ k t) (stm A t τ) := by
  refine ⟨fun X X' hX hX' t ht τ hτ => ?_, fun τ hτ => ⟨⟨stm_isLTVMatSolutionOn hI hA hτ,
    stm_self A τ⟩, fun Y hY hY1 t ht => ?_⟩, fun t ht τ hτ => ⟨rfl, (stm_global hI hA hτ).1 t ht⟩⟩
  · rw [← (stm_eq_fundamental hI hA hX ht hτ).2, ← (stm_eq_fundamental hI hA hX' ht hτ).2]
  · rw [ltvMatSolution_eq_stm_mul hI hA hτ hY ht, hY1, Matrix.mul_one]

/-- `l08:thm:zi` Let `A(·)` be piecewise continuous on an interval containing `t₀`. For every
`x₀`, `ẋ = A(t)x`, `x(t₀) = x₀`, has the unique solution `x(t) = Φ(t, t₀)x₀` on the whole interval.
DECISION: solutions are `IsLTVSolutionOn I A`; "unique" is: the formula is a solution with value
`x₀` at `t₀`, and every solution equals it on `I`. -/
private theorem ltv_zero_input (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn I A (fun t => stm A t t₀ *ᵥ x₀) ∧ stm A t₀ t₀ *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → x t₀ = x₀ → ∀ t ∈ I, x t = stm A t t₀ *ᵥ x₀ := by
  refine ⟨⟨(stm_isLTVMatSolutionOn hI hA ht₀).mulVec x₀, by rw [stm_self, Matrix.one_mulVec]⟩,
    fun x hx hx0 t ht => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, hx0]

/-- `l08:thm:stmprops` For all `t, s, r` in the interval: (i) `Φ(t, t) = I`;
(ii) `Φ(t, s)Φ(s, r) = Φ(t, r)`; (iii) `Φ(t, s)` is invertible with `Φ(t, s)⁻¹ = Φ(s, t)`;
(iv) `∂Φ(t, s)/∂t = A(t)Φ(t, s)`; (v) `∂Φ(t, s)/∂s = -Φ(t, s)A(s)`;
(vi) `det Φ(t, s) = exp(∫_s^t tr A(σ) dσ)`.
DECISION: `A` piecewise continuous on the interval `I`; (iv) and (v) in the book's sense for such
`A`: `t ↦ Φ(t, s)` solves `Ẋ = A(t)X` on `I` and `s ↦ Φ(t, s)` is continuous on `I`, and the
derivatives hold (within `I`) at every point where `A` is continuous within `I` (the book's
one-sided-derivative convention of §8.6);
matrix derivatives in the `linftyOp` norm. -/
private theorem ltv_stm_props (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I,
      stm A t t = 1 ∧ stm A t s * stm A s r = stm A t r ∧
      IsUnit (stm A t s).det ∧ (stm A t s)⁻¹ = stm A s t ∧
      (IsLTVMatSolutionOn I A (fun t' => stm A t' s) ∧
        (ContinuousWithinAt A I t →
          HasDerivWithinAt (fun t' => stm A t' s) (A t * stm A t s) I t)) ∧
      (ContinuousOn (fun s' => stm A t s') I ∧
        (ContinuousWithinAt A I s →
          HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s)) ∧
      (stm A t s).det = Real.exp (∫ σ in s..t, (A σ).trace) := by
  intro t ht s hs r hr
  have hts : stm A t s * stm A s t = 1 := by rw [stm_mul_stm hI hA ht hs ht, stm_self]
  obtain ⟨hc, hd⟩ := stm_snd hI hA ht
  refine ⟨stm_self A t, stm_mul_stm hI hA ht hs hr, IsUnit.of_mul_eq_one (stm A s t).det
    (by rw [← Matrix.det_mul, hts, Matrix.det_one]), Matrix.inv_eq_right_inv hts,
    ⟨stm_isLTVMatSolutionOn hI hA hs, fun hAt => hasDerivWithinAt_matrix_of_entries fun i m => by
      simpa [Matrix.mul_apply] using (stm_global hI hA hs).2.2 t ht hAt i m⟩,
    ⟨hc, fun hAs => hd s hs hAs⟩, det_stm_eq_exp hI hA ht hs⟩

/-- `l08:thm:forced` The unique solution of `ẋ = A(t)x + B(t)u`, `x(t₀) = x₀`, is
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ`, `t ≥ t₀`.
DECISION: `A`, `B`, `u` piecewise continuous on an interval `I ∋ t₀` (§8.5 standing assumption,
so the integrand is integrable); solutions are `IsLTVForcedSolutionOn` on `I ∩ [t₀, ∞)`; "unique"
is: the formula is a solution with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`
in `I`. -/
private theorem ltv_variation_of_constants (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
    (IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x → x t₀ = x₀ →
      ∀ t ∈ I, t₀ ≤ t → x t = xf t := by
  intro xf
  have hsub : ∀ {t}, t ∈ I → Set.uIcc t₀ t ⊆ I := fun ht => hI.uIcc_subset ht₀ ht
  -- integrands
  have hFc : ∀ {t}, t ∈ I → ContinuousOn (fun τ => stm A t τ) I := fun ht => (stm_snd hI hA ht).1
  have hFi : ∀ {t}, t ∈ I → ∀ i, IntervalIntegrable (fun τ => (stm A t τ *ᵥ (B τ *ᵥ u τ)) i)
      volume t₀ t := fun ht i => (pwc_mulVec_mulVec (hFc ht) hB hu i).intervalIntegrable (hsub ht)
  set h : ℝ → Fin n → ℝ := fun τ => stm A t₀ τ *ᵥ (B τ *ᵥ u τ) with hh
  have hhp : ∀ j, IsPiecewiseContinuousOn I (fun τ => h τ j) := fun j =>
    pwc_mulVec_mulVec (hFc ht₀) hB hu j
  -- representation on `I`
  have hrep : ∀ t ∈ I, ∀ i, xf t i = ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j) := by
    intro t ht i
    simp only [xf, Pi.add_apply]
    rw [intervalIntegral_eval (f := fun τ => stm A t τ *ᵥ (B τ *ᵥ u τ)) (hFi ht)]
    rw [intervalIntegral.integral_congr (g := fun τ => ∑ j, stm A t t₀ i j * h τ j)
        (fun τ hτ => ?_),
      intervalIntegral.integral_finsetSum fun j _ =>
        ((hhp j).intervalIntegrable (hsub ht)).const_mul _]
    · simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, mul_add,
        Finset.sum_add_distrib]
    · simp only [hh]
      rw [← stm_mul_stm hI hA ht ht₀ (hsub ht hτ), ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
  -- exceptional set
  set S : Set ℝ := {t | t ∈ I ∧ ¬ContinuousWithinAt A I t} ∪
    {t | t ∈ I ∧ ¬ContinuousWithinAt B I t} ∪ {t | t ∈ I ∧ ¬ContinuousWithinAt u I t} with hS
  have hSf : ∀ a b, (S ∩ Set.Icc a b).Finite := fun a b => by
    simp only [hS, Set.union_inter_distrib_right]
    exact ((hA.discont_finite a b).union (hB.discont_finite a b)).union (hu.discont_finite a b)
  obtain ⟨-, hΦc, hΦd⟩ := stm_global hI hA ht₀
  have hW := fun j => integral_pwc_local hI (hhp j) ht₀
  -- `xf` solves on `I`
  have hcont : ContinuousOn xf I := by
    refine ContinuousOn.congr (f := fun t i => ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j))
      (continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
        (hΦc i j).mul (continuousOn_const.add (hW j).1)) fun t ht => funext (hrep t ht)
  have hderiv : ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt xf (A t *ᵥ xf t + B t *ᵥ u t) I t := by
    intro t ht htS
    simp only [hS, Set.mem_union, Set.mem_ofPred_eq, not_or] at htS
    have hAt : ContinuousWithinAt A I t := by by_contra hc; exact htS.1.1 ⟨ht, hc⟩
    have hBt : ContinuousWithinAt B I t := by by_contra hc; exact htS.1.2 ⟨ht, hc⟩
    have hut : ContinuousWithinAt u I t := by by_contra hc; exact htS.2 ⟨ht, hc⟩
    refine HasDerivWithinAt.congr_of_mem (f := fun t i => ∑ j, stm A t t₀ i j *
      (x₀ j + ∫ τ in t₀..t, h τ j)) (hasDerivWithinAt_pi.2 fun i => ?_)
      (fun s hs => funext (hrep s hs)) ht
    have := HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (hΦd t ht hAt i j).mul (((hW j).2 t ht (continuousWithinAt_mulVec_mulVec
        ((hFc ht₀) t ht) hBt hut j)).const_add (x₀ j))
    convert this using 1
    · funext s; simp
    · have hinv : stm A t t₀ * stm A t₀ t = 1 := by rw [stm_mul_stm hI hA ht ht₀ ht, stm_self]
      have e2 : ∑ j, stm A t t₀ i j * h t j = (B t *ᵥ u t) i := by
        simp only [hh]
        rw [show (∑ j, stm A t t₀ i j * (stm A t₀ t *ᵥ (B t *ᵥ u t)) j) =
          (stm A t t₀ *ᵥ (stm A t₀ t *ᵥ (B t *ᵥ u t))) i by simp [Matrix.mulVec, dotProduct],
          Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      simp only [Pi.add_apply, ← e2, mul_add, Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, hrep t ht, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * x₀ j)),
        Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * ∫ τ in t₀..t, h τ j))]
      have e3 : ∀ x : Fin n, ∑ k, A t i x * (stm A t t₀ x k * (x₀ k + ∫ τ in t₀..t, h τ k)) =
          ∑ k, A t i x * (stm A t t₀ x k * x₀ k) +
            ∑ k, A t i x * (stm A t t₀ x k * ∫ τ in t₀..t, h τ k) := fun x => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [e3]
      rw [Finset.sum_add_distrib]
  set J := I ∩ Set.Ici t₀ with hJ
  have hJI : J ⊆ I := Set.inter_subset_left
  have hsol : IsLTVForcedSolutionOn J A B u xf :=
    ⟨hcont.mono hJI, S, hSf, fun t ht htS => (hderiv t ht.1 htS).mono hJI⟩
  have hx0 : xf t₀ = x₀ := by simp [xf, stm_self]
  refine ⟨⟨hsol, hx0⟩, fun x hx hxt₀ t ht htt => ?_⟩
  -- uniqueness: `x - xf` solves the homogeneous equation on `J`
  have hJc : J.OrdConnected := hI.inter Set.ordConnected_Ici
  have ht₀J : t₀ ∈ J := ⟨ht₀, Set.mem_Ici.2 le_rfl⟩
  obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
  obtain ⟨hfc, Sf, hSf', hfd⟩ := hsol
  have he : IsLTVSolutionOn J A (fun s => x s - xf s) := by
    refine ⟨hxc.sub hfc, Sx ∪ Sf, fun a b => by
      rw [Set.union_inter_distrib_right]; exact (hSx a b).union (hSf' a b), fun s hs hsS => ?_⟩
    rw [Set.mem_union, not_or] at hsS
    have := (hxd s hs hsS.1).sub (hfd s hs hsS.2)
    convert this using 1
    rw [Matrix.mulVec_sub]; abel
  have := ltvSolution_eq_stm_mulVec hJc (hA.mono hJI) ht₀J he ⟨ht, htt⟩
  rw [hxt₀, hx0, sub_self, Matrix.mulVec_zero] at this
  exact sub_eq_zero.1 this

/-- `l08:thm:response` (part: continuous time) For `t ≥ t₀` the output of
`ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is
`y(t) = C(t)Φ(t, t₀)x(t₀) + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ + D(t)u(t)`; the system is linear and
its response map decomposes into the zero-input response `x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state
response linear in `u`.
DECISION: `A`, `B`, `C`, `D`, `u` piecewise continuous on `I ∋ t₀`; `x` any solution on
`I ∩ [t₀, ∞)`, `y` any signal with `y = Cx + Du` there; the response map `S x₀ u t` is the output
formula; "linear" is superposition over piecewise continuous inputs (written out: `Admissible`-type
classes and `IsLinearResponse ⊤` would put non-integrable inputs, with junk integrals, in scope). -/
private theorem ltv_response (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (hB : IsPiecewiseContinuousOn I B) (hC : IsPiecewiseContinuousOn I C)
    (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    (∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsPiecewiseContinuousOn I u → IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x →
      (∀ t ∈ I, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) → ∀ t ∈ I, t₀ ≤ t → y t = S (x t₀) u t) ∧
    (∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : ℝ → Fin m → ℝ),
      IsPiecewiseContinuousOn I u₁ → IsPiecewiseContinuousOn I u₂ → ∀ t ∈ I, t₀ ≤ t →
      S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t) ∧
    (∀ (x₀ : Fin n → ℝ) (t : ℝ), S x₀ 0 t = C t *ᵥ (stm A t t₀ *ᵥ x₀)) ∧
    ∀ (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuousOn I u → ∀ t ∈ I, t₀ ≤ t →
      S x₀ u t = S x₀ 0 t + S 0 u t := by
  -- `hC`, `hD`: approved hypotheses (piecewise continuous `C`, `D`); not needed here.
  have _ := hC
  have _ := hD
  intro S
  have hsub : ∀ {t}, t ∈ I → Set.uIcc t₀ t ⊆ I := fun ht => hI.uIcc_subset ht₀ ht
  have hint : ∀ {t}, t ∈ I → ∀ v : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn I v →
      IntervalIntegrable (fun τ => C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ v τ))) volume t₀ t := by
    intro t ht v hv
    exact intervalIntegrable_of_components fun i =>
      (pwc_comp_triple (stm_snd hI hA ht).1 hB hv
        (φ := fun q => (C t *ᵥ (q.1 *ᵥ (q.2.1 *ᵥ q.2.2))) i)
        (by fun_prop)).intervalIntegrable (hsub ht)
  have hint' : ∀ {t}, t ∈ I → ∀ v : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn I v →
      IntervalIntegrable (fun τ => stm A t τ *ᵥ (B τ *ᵥ v τ)) volume t₀ t := by
    intro t ht v hv
    exact intervalIntegrable_of_components fun i =>
      (pwc_comp_triple (stm_snd hI hA ht).1 hB hv (φ := fun q => (q.1 *ᵥ (q.2.1 *ᵥ q.2.2)) i)
        (by fun_prop)).intervalIntegrable (hsub ht)
  refine ⟨fun u x y hu hx hy t ht htt => ?_, fun α₁ α₂ x₁ x₂ u₁ u₂ hu₁ hu₂ t ht _ => ?_,
    fun x₀ t => by simp [S], fun x₀ u _ t _ _ => by simp [S]; abel⟩
  · have hv := ltv_variation_of_constants I hI A B u hA hB hu t₀ ht₀ (x t₀)
    dsimp only at hv
    rw [hy t ht htt, hv.2 x hx rfl t ht htt]
    simp only [S, Matrix.mulVec_add, rectMulVec_intervalIntegral (C t) (hint' ht u hu)]
  · have hlin : (∫ τ in t₀..t, (α₁ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))) +
        α₂ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ))))) =
        α₁ • (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))) +
          α₂ • ∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ)) := by
      rw [intervalIntegral.integral_add
        (f := fun τ => α₁ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))))
        (g := fun τ => α₂ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ))))
        ((hint ht u₁ hu₁).smul α₁) ((hint ht u₂ hu₂).smul α₂),
        intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    simp only [S, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hlin]
    simp only [smul_add]
    abel

/-- `l08:thm:response` (part: in general neither is time-invariant) Neither the continuous-time
nor the discrete-time LTV system is time-invariant in general: `Φ(t + T, t₀ + T) ≠ Φ(t, t₀)`,
with instances `l08:ex:factorial` and `l08:ex:stmtriangular`.
DECISION: "time-invariant" is the approved `IsTimeInvariantResponse` (`l06:def:ti`) of the
zero-input
response map (`C = I`, `D = 0`, no input, `X₀ = univ`, `U = {0}`), refuted on the two instances;
the continuous-time `A(t) = [0 1; 0 1/t]` is used on `[1, ∞)` only (the refutation is at
`t₀ = 1`, `T = 1`). The discrete-time output formula and
linearity are `dt_response_ltv`. -/
private theorem ltv_response_not_timeInvariant :
    (let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
     let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 0 → ℝ) → ℤ → Fin 1 → ℝ := fun t₀ x₀ _ t =>
       dtSTM A t t₀ *ᵥ x₀
     dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 ∧ ¬ IsTimeInvariantResponse Set.univ {0} S) ∧
    (let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
     let S : ℝ → (Fin 2 → ℝ) → (ℝ → Fin 0 → ℝ) → ℝ → Fin 2 → ℝ := fun t₀ x₀ _ t =>
       stm A t t₀ *ᵥ x₀
     stm A (2 + 1) (1 + 1) ≠ stm A 2 1 ∧ ¬ IsTimeInvariantResponse Set.univ {0} S) := by
  refine ⟨?_, ?_⟩
  · intro A S
    have h31 : dtSTM A 3 1 = !![6] := by
      ext i j; fin_cases i; fin_cases j
      simp [A, dtSTM, List.range_succ]; norm_num
    have h20 : dtSTM A 2 0 = !![2] := by
      ext i j; fin_cases i; fin_cases j
      simp [A, dtSTM, List.range_succ]; norm_num
    have hne : dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 := by
      norm_num only [h31, h20]
      intro h
      have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
      norm_num at this
    refine ⟨hne, fun h => hne ?_⟩
    have := h 0 1 ![1] (Set.mem_univ _) 0 rfl 2 (by norm_num)
    simp only [S] at this
    norm_num only [h31, h20] at this ⊢
    have := congrFun this 0
    simp [Matrix.mulVec, dotProduct] at this
  · intro A S
    have h32 : stm A 3 2 = !![1, 5 / 4; 0, 3 / 2] := by
      rw [stm_example_tri (by norm_num) (by norm_num)]; norm_num
    have h21 : stm A 2 1 = !![1, 3 / 2; 0, 2] := by
      rw [stm_example_tri (by norm_num) (by norm_num)]; norm_num
    have hne : stm A (2 + 1) (1 + 1) ≠ stm A 2 1 := by
      norm_num only [h32, h21]
      intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
      norm_num at this
    refine ⟨hne, fun h => ?_⟩
    have := h 1 1 ![0, 1] (Set.mem_univ _) 0 rfl 2 (by norm_num)
    simp only [S] at this
    norm_num only [h32, h21] at this
    have := congrFun this 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- `l08:pro:cob` Let `P(t)` be differentiable and invertible for every `t`, `z = P(t)x`. If `x`
satisfies `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`, `x(t₀) = x₀`, then `ż = Â(t)z + B̂(t)u`,
`y = Ĉ(t)z + D̂(t)u`, `z(t₀) = P(t₀)x₀`, with `Â = ṖP⁻¹ + PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`.
Conversely, if `z` satisfies the transformed equations then `x = P⁻¹z` satisfies the original
ones, and `𝒮̂(t₀, P(t₀)x₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: on an interval `I` with `A`, `B`, `C`, `D`, `u` piecewise continuous; "differentiable"
in the §8.6 convention: `P` continuous on `I`, with derivative `Ṗ(t) = P'(t)` within `I` off a set
with finitely many points in every bounded interval. DECISION: the added hypothesis `P'`
is piecewise continuous on `I`, so that `Â` is piecewise
continuous and `Φ̂` exists (the book's standing assumption for every coefficient matrix). The
response maps are the output formulas of `l08:thm:response`, compared for `t ≥ t₀` in `I`. -/
private theorem ltv_change_of_variables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u) :
    let Ah : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹
    let Bh : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t => P t * B t
    let Ch : ℝ → Matrix (Fin p) (Fin n) ℝ := fun t => C t * (P t)⁻¹
    let Dh : ℝ → Matrix (Fin p) (Fin m) ℝ := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I A B u x → (∀ t ∈ I, y t = C t *ᵥ x t + D t *ᵥ u t) → x t₀ = x₀ →
      IsLTVForcedSolutionOn I Ah Bh u (fun t => P t *ᵥ x t) ∧
      (∀ t ∈ I, y t = Ch t *ᵥ (P t *ᵥ x t) + Dh t *ᵥ u t) ∧ P t₀ *ᵥ x t₀ = P t₀ *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I Ah Bh u z → (∀ t ∈ I, y t = Ch t *ᵥ z t + Dh t *ᵥ u t) →
      z t₀ = P t₀ *ᵥ x₀ →
      IsLTVForcedSolutionOn I A B u (fun t => (P t)⁻¹ *ᵥ z t) ∧
      (∀ t ∈ I, y t = C t *ᵥ ((P t)⁻¹ *ᵥ z t) + D t *ᵥ u t) ∧ (P t₀)⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ), ∀ t ∈ I, t₀ ≤ t →
      Ch t *ᵥ (stm Ah t t₀ *ᵥ (P t₀ *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) + Dh t *ᵥ u t =
        C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
          D t *ᵥ u t := by
  intro Ah Bh Ch Dh
  -- `hB`, `hC`, `hD`, `hu`: approved hypotheses (piecewise continuous data); not needed here.
  have _ := hB
  have _ := hC
  have _ := hD
  have _ := hu
  have hPi := continuousOn_matrix_inv hPc hPinv
  have hPPi : ∀ t ∈ I, (P t)⁻¹ * P t = 1 := fun t ht => Matrix.nonsing_inv_mul _ (hPinv t ht)
  have hPiP : ∀ t ∈ I, P t * (P t)⁻¹ = 1 := fun t ht => Matrix.mul_nonsing_inv _ (hPinv t ht)
  refine ⟨fun x₀ x y hx hy hx0 => ?_, fun x₀ z y hz hy hz0 => ?_, fun x₀ t ht h0t => ?_⟩
  · obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
    refine ⟨⟨continuousOn_sq_mulVec hPc hxc, Sx ∪ E, fun a b => by
        rw [Set.union_inter_distrib_right]; exact (hSx a b).union (hE a b),
      fun t ht htS => ?_⟩, fun t ht => ?_, by rw [hx0]⟩
    · rw [Set.mem_union, not_or] at htS
      refine (hasDerivWithinAt_mulVec (hP' t ht htS.2) (hxd t ht htS.1)).congr_deriv ?_
      have alg : ∀ (Q Q' R F : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
          (v : Fin n → ℝ) (w : Fin m → ℝ), R * Q = 1 →
          Q' *ᵥ v + Q *ᵥ (F *ᵥ v + G *ᵥ w) = (Q' * R + Q * F * R) *ᵥ (Q *ᵥ v) + (Q * G) *ᵥ w := by
        intro Q Q' R F G v w h
        simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
        simp only [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_one, Matrix.add_mulVec,
          add_assoc]
      exact alg _ _ _ _ _ _ _ (hPPi t ht)
    · have alg : ∀ (Q R : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
          (v : Fin n → ℝ), R * Q = 1 → Cm *ᵥ v = (Cm * R) *ᵥ (Q *ᵥ v) := by
        intro Q R Cm v h
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
      rw [hy t ht]
      exact congrArg (· + D t *ᵥ u t) (alg _ _ _ _ (hPPi t ht))
  · obtain ⟨hzc, Sz, hSz, hzd⟩ := hz
    refine ⟨⟨continuousOn_sq_mulVec hPi hzc, Sz ∪ E, fun a b => by
        rw [Set.union_inter_distrib_right]; exact (hSz a b).union (hE a b),
      fun t ht htS => ?_⟩, fun t ht => ?_, ?_⟩
    · rw [Set.mem_union, not_or] at htS
      refine (hasDerivWithinAt_mulVec (hasDerivWithinAt_matrix_inv (hP' t ht htS.2) (hPinv t ht))
        (hzd t ht htS.1)).congr_deriv ?_
      have alg : ∀ (Q Q' R F : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
          (v : Fin n → ℝ) (w : Fin m → ℝ), R * Q = 1 → Q * R = 1 →
          -(R * Q' * R) *ᵥ v + R *ᵥ ((Q' * R + Q * F * R) *ᵥ v + (Q * G) *ᵥ w) =
            F *ᵥ (R *ᵥ v) + G *ᵥ w := by
        intro Q Q' R F G v w h h'
        simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, h, Matrix.one_mul]
        abel
      exact alg _ _ _ _ _ _ _ (hPPi t ht) (hPiP t ht)
    · rw [hy t ht]
      simp only [Ch, Dh, Matrix.mulVec_mulVec]
    · rw [hz0, Matrix.mulVec_mulVec, hPPi t₀ ht₀, Matrix.one_mulVec]
  · have hcob := stm_change_of_variables_aux I hI A hA P P' hPc hPinv E hE hP' hP'pc
    have alg1 : ∀ (Q R Q₀ R₀ F : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
        (v : Fin n → ℝ), R * Q = 1 → R₀ * Q₀ = 1 →
        (Cm * R) *ᵥ ((Q * F * R₀) *ᵥ (Q₀ *ᵥ v)) = Cm *ᵥ (F *ᵥ v) := by
      intro Q R Q₀ R₀ F Cm v h h₀
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, h₀, Matrix.mul_one]
      rw [← Matrix.mul_assoc R, h, Matrix.one_mul]
    have alg2 : ∀ (Q R Q₀ R₀ F : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
        (G : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ), R * Q = 1 → R₀ * Q₀ = 1 →
        (Cm * R) *ᵥ ((Q * F * R₀) *ᵥ ((Q₀ * G) *ᵥ w)) = Cm *ᵥ (F *ᵥ (G *ᵥ w)) := by
      intro Q R Q₀ R₀ F Cm G w h h₀
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R₀ Q₀ G, h₀, Matrix.one_mul, ← Matrix.mul_assoc R Q, h, Matrix.one_mul]
    have hint : (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) =
        ∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ)) :=
      intervalIntegral.integral_congr fun τ hτ => by
        have hτI := hI.uIcc_subset ht₀ ht hτ
        simp only [Ch, Bh, Ah, hcob t ht τ hτI]
        exact alg2 _ _ _ _ _ _ _ _ (hPPi t ht) (hPPi τ hτI)
    rw [hint]
    simp only [Ch, Ah, Dh, hcob t ht t₀ ht₀]
    rw [alg1 _ _ _ _ _ _ _ (hPPi t ht) (hPPi t₀ ht₀)]

/-- Let `A(·)` be piecewise continuous on an interval `I`, and let `P(t)` be continuous and
invertible on `I`, with derivative `Ṗ = P'` (within `I`) off a set with finitely many points in
every bounded interval, `P'` piecewise continuous on `I`. Then the state transition matrix of
`ż = Â(t)z`, `Â = ṖP⁻¹ + PAP⁻¹`, is `Φ̂(t, t₀) = P(t)Φ(t, t₀)P(t₀)⁻¹` for all `t, t₀ ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.9. -/
@[blueprint "thm:stm-change-of-variables"
  (title := "Transition matrix in new coordinates")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Let $\Phi$ be the state transition matrix of $A$
    and $\hat\Phi$ that of
    \[
    \hat A(t) = P'(t)P(t)^{-1} + P(t)A(t)P(t)^{-1}
    \]
    (\cref{def:stm}). Then for all $t, t_0 \in I$
    \[
    \hat\Phi(t, t_0) = P(t)\Phi(t, t_0)P(t_0)^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.9.
  -/)
  (proof := /-- Fix $t_0 \in I$ and put $Z(t) = P(t)\Phi(t, t_0)P(t_0)^{-1}$. It is continuous
    on $I$, $Z(t_0) = I$, and off the union of $E$ and the discontinuities of $A$ (finitely many
    points in every bounded interval) the product rule gives
    \[
    \dot Z = P'\Phi P(t_0)^{-1} + PA\Phi P(t_0)^{-1} = \bigl(P'P^{-1} + PAP^{-1}\bigr)Z
    = \hat AZ .
    \]
    So $Z$ solves $\dot Z = \hat A(t)Z$ on $I$ (\cref{def:isLTVMatSolutionOn}), and $\hat A$ is
    piecewise continuous on $I$ because $P'$, $P^{-1}$ and $A$ are. The matrix solution of
    $\dot Z = \hat A(t)Z$ with $Z(t_0) = I$ is unique on $I$ and equal to $\hat\Phi(\cdot, t_0)$
    (\cref{thm:eq-stm-mulVec-of-isLTVSolutionOn}, applied to $\hat A$ column by column), so
    $Z(t) = \hat\Phi(t, t_0)$. -/)]
theorem stm_change_of_variables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t)
    (hP'pc : IsPiecewiseContinuousOn I P') :
    ∀ t ∈ I, ∀ t₀ ∈ I,
      stm (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) t t₀ = P t * stm A t t₀ * (P t₀)⁻¹ :=
  stm_change_of_variables_aux I hI A hA P P' hPc hPinv E hE hP' hP'pc

/-- `l08:def:lyapunov` A differentiable matrix function `P(t)` is a Lyapunov transformation on an
interval if `P(t)`, `P(t)⁻¹` and `Ṗ(t)` are all bounded on it.
DECISION: `IsLyapunovTransformation I P` (real or complex
entries; entrywise bounds;
"differentiable" in the §8.6 convention; invertibility on `I` is part of the notion, since
`P(t)⁻¹` must exist). -/
private theorem isLyapunovTransformation_iff (I : Set ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovTransformation I P ↔
      ContinuousOn P I ∧ (∀ t ∈ I, IsUnit (P t).det) ∧
        ∃ (S : Set ℝ) (P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
          (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
          ∀ t ∈ I, (∀ i j, ‖P t i j‖ ≤ c ∧ ‖(P t)⁻¹ i j‖ ≤ c) ∧
            (t ∉ S → ∀ i j,
              HasDerivWithinAt (fun s => P s i j) (P' t i j) I t ∧ ‖P' t i j‖ ≤ c) :=
  Iff.rfl

/-- `l08:def:periodic` `ẋ = A(t)x` is `T`-periodic (`T > 0`) if `A` is piecewise continuous on `ℝ`
and `A(t + T) = A(t)` for all `t`. `M = Φ(T, 0)` is the monodromy matrix, its eigenvalues
`μ₁, …, μₙ ∈ ℂ` the Floquet multipliers, and any `ρ ∈ ℂ` with `e^{ρT} = μ` a Floquet exponent of
the multiplier `μ`.
DECISION: `IsPeriodicLTV A T` and `monodromy A T`; multipliers are
`spectrum ℂ (complexify (monodromy A T))` (with repetition through `charpoly`), exponents are
written
out (`conv-floquet`). -/
private theorem isPeriodicLTV_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    (IsPeriodicLTV A T ↔
      0 < T ∧ IsPiecewiseContinuousOn Set.univ A ∧ ∀ t, A (t + T) = A t) ∧
    monodromy A T = stm A T 0 :=
  ⟨Iff.rfl, rfl⟩

/-- `l08:lem:shift` If `ẋ = A(t)x` is `T`-periodic, `Φ(t + T, τ + T) = Φ(t, τ)` for all `t, τ`,
and `Φ(t + kT, τ) = Φ(t, τ)Φ(τ + T, τ)ᵏ` (`k = 0, 1, 2, …`). In particular `x(kT) = Mᵏx(0)` for
every solution.
DECISION: solutions on `ℝ` (`IsLTVSolutionOn Set.univ`). -/
private theorem stm_periodic_shift (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A
    T) :
    (∀ t τ : ℝ, stm A (t + T) (τ + T) = stm A t τ) ∧
    (∀ (t τ : ℝ) (k : ℕ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x →
      ∀ k : ℕ, x (k * T) = monodromy A T ^ k *ᵥ x 0 := by
  obtain ⟨-, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have hsh := stm_shift_of_periodic hApc hper
  have hpow : ∀ (k : ℕ) (t τ : ℝ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k := by
    intro k
    induction k with
    | zero => intro t τ; simp
    | succ k ih =>
      intro t τ
      have e : t + ((k + 1 : ℕ) : ℝ) * T = (t + T) + k * T := by push_cast; ring
      rw [e, ih, ← stm_mul_stm hI hApc (Set.mem_univ _) (Set.mem_univ (τ + T)) (Set.mem_univ τ),
        hsh, pow_succ', Matrix.mul_assoc]
  refine ⟨hsh, fun t τ k => hpow k t τ, fun x hx k => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hApc (Set.mem_univ 0) hx (Set.mem_univ _)]
  have := hpow k 0 0
  simp only [zero_add] at this
  rw [this, stm_self, Matrix.one_mul, monodromy]

/-- `l08:pro:multipliers` For every `τ`, `Φ(τ + T, τ) = Φ(τ, 0)MΦ(τ, 0)⁻¹` is similar to `M`;
hence its eigenvalues are the Floquet multipliers, whatever `τ` is. Moreover
`μ₁μ₂⋯μₙ = det M = exp(∫₀ᵀ tr A(s) ds) ≠ 0`.
DECISION: "its eigenvalues are the multipliers" with multiplicity (equal characteristic
polynomials) and as sets; the multipliers listed with repetition, `χ_{complexify M} = ∏ (X - μᵢ)`.
-/
private theorem floquet_multipliers (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV
    A T) :
    (∀ τ : ℝ, IsUnit (stm A τ 0).det ∧
      stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ ∧
      (complexify (stm A (τ + T) τ)).charpoly = (complexify (monodromy A T)).charpoly ∧
      spectrum ℂ (complexify (stm A (τ + T) τ)) = spectrum ℂ (complexify (monodromy A T))) ∧
    ∀ mu : Fin n → ℂ,
      (complexify (monodromy A T)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      ∏ i, mu i = ((monodromy A T).det : ℂ) ∧
      (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) ∧ (monodromy A T).det ≠ 0 := by
  obtain ⟨-, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  refine ⟨fun τ => ?_, fun mu hmu => ?_⟩
  · have hdet : IsUnit (stm A τ 0).det := by
      rw [det_stm_eq_exp hI hApc (u _) (u _)]; exact (Real.exp_pos _).ne'.isUnit
    have hinv : (stm A τ 0)⁻¹ = stm A 0 τ :=
      Matrix.inv_eq_left_inv (by rw [stm_mul_stm hI hApc (u _) (u _) (u _), stm_self])
    have hsim : stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ := by
      rw [hinv, monodromy, ← stm_mul_stm hI hApc (u _) (u T) (u τ),
        ← stm_mul_stm hI hApc (u T) (u 0) (u τ), ← Matrix.mul_assoc]
      congr 2
      simpa using stm_shift_of_periodic hApc hper τ 0
    have hcp : (complexify (stm A (τ + T) τ)).charpoly = (complexify (monodromy A T)).charpoly := by
      rw [hsim, hinv, Matrix.mul_assoc, complexify_mul, Matrix.charpoly_mul_comm, complexify_mul,
        Matrix.mul_assoc, ← complexify_mul, ← complexify_mul, stm_mul_stm hI hApc (u _) (u _) (u
            _), stm_self,
        Matrix.mul_one]
    refine ⟨hdet, hsim, hcp, ?_⟩
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hcp]
  · have hdetM : (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) :=
      det_stm_eq_exp hI hApc (u _) (u _)
    refine ⟨?_, hdetM, by rw [hdetM]; exact (Real.exp_pos _).ne'⟩
    have h1 : ((monodromy A T).det : ℂ) = (complexify (monodromy A T)).det :=
      Complex.ofRealHom.map_det (monodromy A T)
    rw [h1, Matrix.det_eq_sign_charpoly_coeff, hmu, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Fintype.card_fin, Finset.card_univ]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `l08:thm:floquet` Let `ẋ = A(t)x` be `T`-periodic with monodromy `M`, and `R ∈ ℂ^{n×n}` with
`e^{RT} = M`. Then `Φ(t, 0) = Q(t)e^{Rt}`, `Q(t) = Φ(t, 0)e^{-Rt}`, where `Q` is `T`-periodic,
continuous, invertible for all `t`, with `Q(0) = I`. The eigenvalues of `R` are Floquet exponents
of the multipliers, and every solution is `x(t) = Q(t)e^{Rt}x(0)`.
DECISION: complex `R` and `Q` (the real `Φ`, `M`, `x` enter through `complexify` and the coercion
`ℝ → ℂ`); `e^{Rt}` is `NormedSpace.exp ((t : ℂ) • R)`; solutions on `ℝ`. -/
private theorem floquet (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A
        T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    (∀ t : ℝ, complexify (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R)) ∧
    (∀ t : ℝ, Q (t + T) = Q t) ∧ Continuous Q ∧ (∀ t : ℝ, IsUnit (Q t).det) ∧ Q 0 = 1 ∧
    (∀ ρ ∈ spectrum ℂ R, Complex.exp (ρ * T) ∈ spectrum ℂ (complexify (monodromy A T))) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) := by
  intro Q
  obtain ⟨hT, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  have hE := fun X => exp_neg_mul_exp_cmatrix (n := n) X
  have hrep : ∀ t : ℝ, complexify (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R) := by
    intro t
    simp only [Q]
    rw [Matrix.mul_assoc, (hE _).1, Matrix.mul_one]
  have hdetΦ : ∀ t, IsUnit (stm A t 0).det := fun t => by
    rw [det_stm_eq_exp hI hApc (u _) (u _)]; exact (Real.exp_pos _).ne'.isUnit
  refine ⟨hrep, fun t => ?_, ?_, fun t => ?_, ?_, fun ρ hρ => ?_, fun x hx t => ?_⟩
  · simp only [Q]
    have h1 : stm A (t + T) 0 = stm A t 0 * monodromy A T := by
      rw [monodromy, ← stm_mul_stm hI hApc (u _) (u T) (u 0)]
      congr 1
      simpa using stm_shift_of_periodic hApc hper t 0
    have h2 : NormedSpace.exp (-(((t + T : ℝ) : ℂ) • R)) =
        NormedSpace.exp (-((T : ℂ) • R)) * NormedSpace.exp (-((t : ℂ) • R)) := by
      have key := NormedSpace.exp_add_of_commute
        (((Commute.refl R).smul_left (T : ℂ)).smul_right (t : ℂ)).neg_left.neg_right
      have e : -(((t + T : ℝ) : ℂ) • R) = -((T : ℂ) • R) + -((t : ℂ) • R) := by
        push_cast; rw [add_smul]; abel
      rw [e]; exact key
    rw [h1, complexify_mul, ← hR, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _),
      (hE _).2, Matrix.one_mul]
  · simp only [Q]
    refine Continuous.mul ?_ (by fun_prop)
    exact (continuousOn_univ.1 (stm_continuousOn_fst hI hApc (u 0))).matrix_map
      Complex.continuous_ofReal
  · simp only [Q]
    rw [Matrix.det_mul]
    exact (isUnit_det_toℂ (hdetΦ t)).mul ((Matrix.isUnit_iff_isUnit_det _).1
      (IsUnit.of_mul_eq_one _ (hE _).2))
  · simp only [Q]
    rw [stm_self, complexify_one]
    simp
  · have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    have hz : (Units.mk0 (T : ℂ) hT0) • ρ ∈ spectrum ℂ ((Units.mk0 (T : ℂ) hT0) • R) :=
      spectrum.smul_mem_smul_iff.2 hρ
    simp only [Units.smul_def, Units.val_mk0] at hz
    have := spectrum.exp_mem_exp (𝕜 := ℂ) _ hz
    rw [← hR, Complex.exp_eq_exp_ℂ, mul_comm, ← smul_eq_mul]
    exact this
  · have h := hrep t
    simp only [Q] at h
    rw [Matrix.mulVec_mulVec, ← h, complexify_mulVec_ofReal,
      ← ltvSolution_eq_stm_mulVec hI hApc (u 0) hx (u t)]

/-- `l08:cor:reducible` With `Q`, `R` as in `l08:thm:floquet`, `z = Q(t)⁻¹x` is a Lyapunov
transformation (complex in general), and in the new coordinates the system is time-invariant:
`ż = Rz`.
DECISION: the transformation is `P = Q⁻¹` (`IsLyapunovTransformation` over `ℂ`, on `ℝ`);
"`ż = Rz`" is: for every solution `x` on `ℝ`, `z = Q⁻¹x` (complexified) has derivative `Rz(t)` at
every `t` (the transformed `Â = R` is constant, so no exceptional points). -/
private theorem floquet_reducible (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A
    T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A
        T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    IsLyapunovTransformation Set.univ (fun t => (Q t)⁻¹) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      HasDerivAt (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ))
        (R *ᵥ ((Q t)⁻¹ *ᵥ fun i => (x t i : ℂ))) t := by
  intro Q
  have hF := floquet A T hA R hR
  simp only at hF
  obtain ⟨-, hQper0, hQc0, hQdet0, -, -, hsol0⟩ := hF
  have hQper : ∀ t, Q (t + T) = Q t := hQper0
  have hQc : Continuous Q := hQc0
  have hQdet : ∀ t, IsUnit (Q t).det := hQdet0
  have hsol : ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) :=
    hsol0
  obtain ⟨hT, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  set E : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => NormedSpace.exp ((s : ℂ) • R) with hEdef
  set Φc : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => complexify (stm A 0 s) with hΦc
  have hPeq : ∀ s, (Q s)⁻¹ = E s * Φc s := fun s => by
    refine Matrix.inv_eq_left_inv ?_
    simp only [Q, E, Φc]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (complexify _), ← complexify_mul,
      stm_mul_stm hI hApc (u _) (u _) (u _), stm_self, complexify_one, Matrix.one_mul]
    exact (exp_neg_mul_exp_cmatrix _).2
  have hEc : Continuous E := by simp only [E]; fun_prop
  have hΦcc : Continuous Φc :=
    (continuousOn_univ.1 (stm_snd hI hApc (u 0)).1).matrix_map Complex.continuous_ofReal
  have hPc : Continuous fun s => (Q s)⁻¹ := by
    simp only [hPeq]; exact hEc.mul hΦcc
  -- the derivative of `P = Q⁻¹`
  set P' : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => R * (Q t)⁻¹ - (Q t)⁻¹ * complexify (A t)
  have hPd : ∀ t, ContinuousWithinAt A Set.univ t →
      HasDerivAt (fun s => (Q s)⁻¹) (P' t) t := by
    intro t hAt
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toContinuousLinearMap
      { toFun := complexify, map_add' := fun X Y => by ext; simp [complexify],
        map_smul' := fun c X => by ext; simp [complexify] }
    have h1 := hasDerivWithinAt_univ.1 ((stm_snd hI hApc (u 0)).2 t (u t) hAt)
    have h2 : HasDerivAt Φc (complexify (-(stm A 0 t * A t))) t := L.hasFDerivAt.comp_hasDerivAt t
        h1
    have h3 := (hasDerivAt_exp_ofReal_smul R t).mul h2
    have e : (fun s => (Q s)⁻¹) = fun s => E s * Φc s := funext hPeq
    rw [e]
    refine h3.congr_deriv ?_
    simp only [P', hPeq, E, Φc]
    have ht : complexify (-(stm A 0 t * A t)) = -(complexify (stm A 0 t) * complexify (A t)) := by
      rw [← complexify_mul]; ext; simp [complexify]
    rw [ht]
    have alg : ∀ (Rm Em F G : Matrix (Fin n) (Fin n) ℂ),
        Rm * Em * F + Em * (-(F * G)) = Rm * (Em * F) - Em * F * G := fun Rm Em F G => by
      simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    exact alg _ _ _ _
  -- periodicity and bounds
  have hg : Function.Periodic (fun t => ((Q t)⁻¹, Q t, A t)) T := fun t => by
    simp only [hQper, hper]
  obtain ⟨c1, hc1⟩ := exists_entry_bound_of_continuousOn (a := 0) (b := T) hPc.continuousOn
  obtain ⟨c2, hc2⟩ := exists_entry_bound_of_continuousOn (a := 0) (b := T) hQc.continuousOn
  have hAb := fun i j => (hApc.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j)
    (by fun_prop)).exists_bound (a := 0) (b := T) (Set.subset_univ _)
  choose c3 hc3 using hAb
  obtain ⟨cR, hcR⟩ : ∃ c, ∀ i j, ‖R i j‖ ≤ c :=
    ⟨∑ i, ∑ j, ‖R i j‖, fun i j => (Finset.single_le_sum (f := fun j => ‖R i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, ‖R i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))⟩
  set cA := ∑ i, ∑ j, max (c3 i j) 0
  have hcA : ∀ s ∈ Set.Icc 0 T, ∀ i j, ‖complexify (A s) i j‖ ≤ cA := fun s hs i j => by
    simp only [complexify, Matrix.map_apply, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs]
    refine (hc3 i j s hs).trans ((le_max_left _ 0).trans ?_)
    refine (Finset.single_le_sum (f := fun j => max (c3 i j) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, max (c3 i j) 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  set c := max (max c1 c2) (n * (cR * c1) + n * (c1 * cA))
  have hred : ∀ t, ∃ y ∈ Set.Icc 0 T, (Q t)⁻¹ = (Q y)⁻¹ ∧ Q t = Q y ∧ A t = A y := fun t => by
    obtain ⟨y, hy, hgy⟩ := hg.exists_mem_Ico₀ hT t
    simp only [Prod.mk.injEq] at hgy
    exact ⟨y, Set.Ico_subset_Icc_self hy, hgy⟩
  refine ⟨⟨hPc.continuousOn, fun t _ => Matrix.isUnit_nonsing_inv_det _ (hQdet t),
    {t | t ∈ Set.univ ∧ ¬ContinuousWithinAt A Set.univ t}, P', c, hApc.discont_finite,
    fun t _ => ?_⟩, fun x hx t => ?_⟩
  · obtain ⟨y, hy, hPy, hQy, hAy⟩ := hred t
    refine ⟨fun i j => ⟨?_, ?_⟩, fun htS i j => ⟨?_, ?_⟩⟩
    · change ‖(Q t)⁻¹ i j‖ ≤ c
      rw [hPy]; exact (hc1 y hy i j).trans ((le_max_left _ _).trans (le_max_left _ _))
    · change ‖((Q t)⁻¹)⁻¹ i j‖ ≤ c
      rw [Matrix.nonsing_inv_nonsing_inv _ (hQdet t), hQy]
      exact (hc2 y hy i j).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hAt : ContinuousWithinAt A Set.univ t := by
        by_contra h; exact htS ⟨Set.mem_univ _, h⟩
      let Lij : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact hasDerivWithinAt_univ.2 (Lij.hasFDerivAt.comp_hasDerivAt t (hPd t hAt))
    · simp only [P', hPy, hAy, Matrix.sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_apply_le hcR (hc1 y hy) i j)
        (norm_mul_apply_le (hc1 y hy) (hcA y hy) i j)).trans (le_max_right _ _))
  · have hz : ∀ s, (Q s)⁻¹ *ᵥ (fun i => (x s i : ℂ)) = E s *ᵥ (fun i => (x 0 i : ℂ)) := fun s => by
      have alg : ∀ (Qm Em : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ), Qm⁻¹ * Qm = 1 →
          Qm⁻¹ *ᵥ (Qm *ᵥ (Em *ᵥ v)) = Em *ᵥ v := fun Qm Em v h => by
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      rw [hsol x hx s]
      exact alg _ _ _ (Matrix.nonsing_inv_mul _ (hQdet s))
    have e : (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ)) =
        fun s => E s *ᵥ (fun i => (x 0 i : ℂ)) := funext hz
    rw [e, hz t]
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun X => X *ᵥ (fun i => (x 0 i : ℂ)),
        map_add' := fun X Y => Matrix.add_mulVec _ _ _,
        map_smul' := fun r X => by
          ext; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    have := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_ofReal_smul R t)
    refine this.congr_deriv ?_
    exact (Matrix.mulVec_mulVec (fun i => (x 0 i : ℂ)) R (E t)).symm

/-! ## The chapter 8 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

/-! ## The chapter 8 results (lane A), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Discrete-time response: the state
/-- If `x(t+1) = A(t)x(t) + B(t)u(t)` for every integer `t ≥ t₀`, then for every `t ≥ t₀`
`x(t) = Φ_d(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} Φ_d(t, τ+1)B(τ)u(τ)` (an empty sum is zero).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:eq-dtSTM-mulVec-add-sum"
  (title := "State response of a discrete-time LTV system")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ and $B(t) \in \mathbb{R}^{n\times m}$
    for $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, $u : \mathbb{Z} \to \mathbb{R}^m$, and let
    $x : \mathbb{Z} \to \mathbb{R}^n$ satisfy
    \[
    x(t+1) = A(t)x(t) + B(t)u(t) \qquad \text{for all } t \ge t_0 .
    \]
    Then for every $t \ge t_0$, with $\Phi_d$ the state transition matrix (\cref{def:dtSTM}),
    \[
    x(t) = \Phi_d(t, t_0)x(t_0) + \sum_{\tau = t_0}^{t-1}\Phi_d(t, \tau + 1)B(\tau)u(\tau),
    \]
    where an empty sum is zero.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- Induction on $t \ge t_0$. For $t = t_0$ the sum is empty and
    $\Phi_d(t_0, t_0) = I$. If the formula holds at $t$, then
    \[
    x(t+1) = A(t)\Phi_d(t, t_0)x(t_0) + \sum_{\tau = t_0}^{t-1}A(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau)
    + B(t)u(t) .
    \]
    By $A(t)\Phi_d(t, \sigma) = \Phi_d(t+1, \sigma)$ for $\sigma \le t$, the first two terms are
    $\Phi_d(t+1, t_0)x(t_0)$ and the sum up to $\tau = t - 1$ at time $t+1$; the last term is
    $\Phi_d(t+1, t+1)B(t)u(t)$, the missing $\tau = t$ term. -/)]
theorem eq_dtSTM_mulVec_add_sum (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ)
    (hx : ∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) :
    ∀ t, t₀ ≤ t →
      x t = dtSTM A t t₀ *ᵥ x t₀ +
        (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) :=
  fun t ht => ((dtLTV_response A B (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ))
    (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ))).1 t₀ u x
    (fun t => (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x t + (0 : Matrix (Fin n) (Fin m) ℝ) *ᵥ u t)
    hx (fun _ _ => rfl) t ht).1

-- Discrete-time response: the output
/-- If `x(t+1) = A(t)x(t) + B(t)u(t)` and `y(t) = C(t)x(t) + D(t)u(t)` for every integer `t ≥ t₀`,
then for every `t ≥ t₀`
`y(t) = C(t)Φ_d(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} C(t)Φ_d(t, τ+1)B(τ)u(τ) + D(t)u(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:output-eq-dtSTM-mulVec-add-sum"
  (title := "Output response of a discrete-time LTV system")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$,
    $C(t) \in \mathbb{R}^{p\times n}$ and $D(t) \in \mathbb{R}^{p\times m}$ for
    $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, $u : \mathbb{Z} \to \mathbb{R}^m$, and let
    $x : \mathbb{Z} \to \mathbb{R}^n$ and $y : \mathbb{Z} \to \mathbb{R}^p$ satisfy
    \[
    x(t+1) = A(t)x(t) + B(t)u(t), \qquad y(t) = C(t)x(t) + D(t)u(t) \qquad
    \text{for all } t \ge t_0 .
    \]
    Then for every $t \ge t_0$ (\cref{def:dtSTM})
    \[
    y(t) = C(t)\Phi_d(t, t_0)x(t_0) + \sum_{\tau = t_0}^{t-1}C(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau)
    + D(t)u(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- Substitute the state formula of \cref{thm:eq-dtSTM-mulVec-add-sum} into
    $y(t) = C(t)x(t) + D(t)u(t)$ and distribute $C(t)$ over the sum. -/)]
theorem output_eq_dtSTM_mulVec_add_sum (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (C : ℤ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℤ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ)
    (y : ℤ → Fin p → ℝ) (hx : ∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ u t)
    (hy : ∀ t, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) :
    ∀ t, t₀ ≤ t →
      y t = C t *ᵥ (dtSTM A t t₀ *ᵥ x t₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t :=
  fun t ht => ((dtLTV_response A B C D).1 t₀ u x y hx hy t ht).2

-- Discrete-time response: linearity
/-- The response map of `x(t+1) = A(t)x(t) + B(t)u(t)`, `y(t) = C(t)x(t) + D(t)u(t)` from `t₀`,
`S(x₀, u)(t) = C(t)Φ_d(t, t₀)x₀ + ∑_{τ=t₀}^{t-1} C(t)Φ_d(t, τ+1)B(τ)u(τ) + D(t)u(t)`, is linear
(`IsLinearResponse`), for all inputs `u : ℤ → ℝ^m`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:isLinearResponse-dtLTV"
  (title := "A discrete-time LTV system is linear")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$,
    $C(t) \in \mathbb{R}^{p\times n}$ and $D(t) \in \mathbb{R}^{p\times m}$ for
    $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, and for $x_0 \in \mathbb{R}^n$,
    $u : \mathbb{Z} \to \mathbb{R}^m$ and $t \in \mathbb{Z}$ let (\cref{def:dtSTM})
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi_d(t, t_0)x_0
    + \sum_{\tau = t_0}^{t-1}C(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau) + D(t)u(t) .
    \]
    Then $\mathcal S$ is linear from $t_0$ in the sense of \cref{def:isLinearResponse}, with every
    input $u : \mathbb{Z} \to \mathbb{R}^m$ allowed.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- Each of the three terms is a matrix times $x_0$ or a finite sum of matrices times
    values of $u$, so it is linear in $(x_0, u)$; hence so is their sum. -/)]
theorem isLinearResponse_dtLTV (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (C : ℤ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℤ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℤ) :
    let S : (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    IsLinearResponse ⊤ t₀ S :=
  (dtLTV_response A B C D).2.1 t₀

-- Discrete-time response: the zero-input part
/-- With zero input, the response map of the discrete-time LTV system from `t₀` is
`S(x₀, 0)(t) = C(t)Φ_d(t, t₀)x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:dtLTV-response-zero-input"
  (title := "Zero-input response of a discrete-time LTV system")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$,
    $C(t) \in \mathbb{R}^{p\times n}$ and $D(t) \in \mathbb{R}^{p\times m}$ for
    $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, and let $\mathcal S$ be the response map
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi_d(t, t_0)x_0
    + \sum_{\tau = t_0}^{t-1}C(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau) + D(t)u(t)
    \]
    (\cref{def:dtSTM}). Then for every $x_0 \in \mathbb{R}^n$ and $t \in \mathbb{Z}$,
    \[
    \mathcal S(x_0, 0)(t) = C(t)\Phi_d(t, t_0)x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- With $u = 0$ every term of the sum and $D(t)u(t)$ are zero. -/)]
theorem dtLTV_response_zero_input (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (C : ℤ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℤ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℤ) :
    let S : (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    ∀ x₀ t, S x₀ 0 t = C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) :=
  (dtLTV_response A B C D).2.2.1 t₀

-- Discrete-time response: zero-input plus zero-state
/-- The response map of the discrete-time LTV system from `t₀` splits as
`S(x₀, u)(t) = S(x₀, 0)(t) + S(0, u)(t)`: zero-input response plus zero-state response.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:dtLTV-response-eq-zeroInput-add-zeroState"
  (title := "Zero-input plus zero-state response, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$,
    $C(t) \in \mathbb{R}^{p\times n}$ and $D(t) \in \mathbb{R}^{p\times m}$ for
    $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, and let $\mathcal S$ be the response map
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi_d(t, t_0)x_0
    + \sum_{\tau = t_0}^{t-1}C(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau) + D(t)u(t)
    \]
    (\cref{def:dtSTM}). Then for every $x_0 \in \mathbb{R}^n$, $u : \mathbb{Z} \to \mathbb{R}^m$
    and $t \in \mathbb{Z}$,
    \[
    \mathcal S(x_0, u)(t) = \mathcal S(x_0, 0)(t) + \mathcal S(0, u)(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- $\mathcal S(x_0, 0)(t)$ is the first term $C(t)\Phi_d(t, t_0)x_0$, and
    $\mathcal S(0, u)(t)$ is the sum plus $D(t)u(t)$; adding them gives $\mathcal S(x_0, u)(t)$.
    -/)]
theorem dtLTV_response_eq_zeroInput_add_zeroState (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (C : ℤ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℤ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℤ) :
    let S : (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    ∀ x₀ u t, S x₀ u t = S x₀ 0 t + S 0 u t :=
  (dtLTV_response A B C D).2.2.2.1 t₀

-- Discrete-time response: the zero-state part is linear in u
/-- The zero-state response of the discrete-time LTV system from `t₀` is linear in the input:
`S(0, α₁u₁ + α₂u₂)(t) = α₁S(0, u₁)(t) + α₂S(0, u₂)(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.1. -/
@[blueprint "thm:dtLTV-zeroState-smul-add-smul"
  (title := "The zero-state response is linear in the input, discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$,
    $C(t) \in \mathbb{R}^{p\times n}$ and $D(t) \in \mathbb{R}^{p\times m}$ for
    $t \in \mathbb{Z}$, let $t_0 \in \mathbb{Z}$, and let $\mathcal S$ be the response map
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi_d(t, t_0)x_0
    + \sum_{\tau = t_0}^{t-1}C(t)\Phi_d(t, \tau + 1)B(\tau)u(\tau) + D(t)u(t)
    \]
    (\cref{def:dtSTM}). Then for all $\alpha_1, \alpha_2 \in \mathbb{R}$, all
    $u_1, u_2 : \mathbb{Z} \to \mathbb{R}^m$ and all $t \in \mathbb{Z}$,
    \[
    \mathcal S(0, \alpha_1u_1 + \alpha_2u_2)(t) = \alpha_1\mathcal S(0, u_1)(t)
    + \alpha_2\mathcal S(0, u_2)(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.1.
  -/)
  (proof := /-- With $x_0 = 0$ the response is a finite sum of matrices times values of $u$ plus
    $D(t)u(t)$, and matrix-vector products and finite sums are linear. -/)]
theorem dtLTV_zeroState_smul_add_smul (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ) (C : ℤ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℤ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℤ) :
    let S : (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    ∀ (α₁ α₂ : ℝ) (u₁ u₂ : ℤ → Fin m → ℝ) t,
      S 0 (α₁ • u₁ + α₂ • u₂) t = α₁ • S 0 u₁ t + α₂ • S 0 u₂ t :=
  (dtLTV_response A B C D).2.2.2.2 t₀

-- Discrete-time transition matrix: invertibility
/-- For integers `s ≤ t`, `Φ_d(t, s)` is invertible if and only if every `A(τ)`,
`s ≤ τ ≤ t-1`, is.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:isUnit-det-dtSTM-iff"
  (title := "When the discrete-time transition matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$, and let
    $s \le t$ be integers. Then $\Phi_d(t, s)$ (\cref{def:dtSTM}) is invertible if and only if
    $A(\tau)$ is invertible for every integer $\tau$ with $s \le \tau \le t - 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1.
  -/)
  (proof := /-- By \cref{thm:dtSTM-det},
    $\det\Phi_d(t, s) = \det A(t-1)\cdots\det A(s)$, and a finite product of real numbers is
    nonzero if and only if every factor is. -/)]
theorem isUnit_det_dtSTM_iff (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {t s : ℤ} (hst : s ≤ t) :
    IsUnit (dtSTM A t s).det ↔ ∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det :=
  ((dtSTM_props A).1 t s s le_rfl hst).2.2.2.2.1

-- Discrete-time transition matrix: the extended composition rule
/-- Extend the discrete-time transition matrix to `Φ(a, b) = Φ_d(a, b)` for `b ≤ a` and
`Φ(a, b) = Φ_d(b, a)⁻¹` for `b > a`, defined when `b ≤ a` or every `A(τ)`, `a ≤ τ < b`, is
invertible. Then `Φ(t, s)Φ(s, r) = Φ(t, r)` whenever all three are defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.1. -/
@[blueprint "thm:dtSTM-extended-mul"
  (title := "Composition rule for the extended discrete-time transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$ for $t \in \mathbb{Z}$. For integers
    $a, b$ put (\cref{def:dtSTM})
    \[
    \Phi(a, b) =
    \begin{cases}
    \Phi_d(a, b), & b \le a,\\
    \Phi_d(b, a)^{-1}, & b > a,
    \end{cases}
    \]
    and call $\Phi(a, b)$ \emph{defined} if $b \le a$, or if $A(\tau)$ is invertible for every
    integer $\tau$ with $a \le \tau < b$. Then for all integers $t, s, r$ such that
    $\Phi(t, s)$, $\Phi(s, r)$ and $\Phi(t, r)$ are defined,
    \[
    \Phi(t, s)\Phi(s, r) = \Phi(t, r) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.1.
  -/)
  (proof := /-- Split into the six orders of $t, s, r$. If $r \le s \le t$ this is
    \cref{thm:dtSTM-mul}. In every other order, write the largest-to-smallest transition matrix
    as a product of two by \cref{thm:dtSTM-mul}, and cancel a factor
    $\Phi_d(a, b)\Phi_d(a, b)^{-1} = I$ or $\Phi_d(a, b)^{-1}\Phi_d(a, b) = I$; the factor is
    invertible by \cref{thm:isUnit-det-dtSTM-iff}, since the definedness hypotheses make every
    $A(\tau)$ involved invertible. When $t < s < r$, use $(MN)^{-1} = N^{-1}M^{-1}$ and
    $\Phi_d(r, s)\Phi_d(s, t) = \Phi_d(r, t)$. -/)]
theorem dtSTM_extended_mul (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    let Defined : ℤ → ℤ → Prop := fun a b => b ≤ a ∨ ∀ τ, a ≤ τ → τ < b → IsUnit (A τ).det
    let Φ : ℤ → ℤ → Matrix (Fin n) (Fin n) ℝ := fun a b =>
      if b ≤ a then dtSTM A a b else (dtSTM A b a)⁻¹
    ∀ t s r : ℤ, Defined t s → Defined s r → Defined t r → Φ t s * Φ s r = Φ t r :=
  (dtSTM_props A).2

-- The commuting case: the exponential formula is a solution
/-- If `A` is piecewise continuous on `[t₀, ∞)` and `A(t)` commutes with `∫_{t₀}^t A(s) ds` for
all `t ≥ t₀`, then `x(t) = e^{∫_{t₀}^t A(s) ds}x₀` solves `ẋ = A(t)x` on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.2. -/
@[blueprint "thm:isLTVSolutionOn-exp-matIntegral-mulVec"
  (title := "The commuting case: the exponential solves the equation")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$
    be piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), with
    \[
    A(t)\int_{t_0}^tA(s)\,ds = \int_{t_0}^tA(s)\,ds\;A(t) \qquad \text{for all } t \ge t_0
    \]
    (\cref{def:matIntegral}). Then for every $x_0 \in \mathbb{R}^n$ the function
    \[
    x(t) = e^{\int_{t_0}^tA(s)\,ds}\,x_0
    \]
    is a solution of $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.2.
  -/)
  (proof := /-- By \cref{thm:stm-eq-exp-matIntegral},
    $e^{\int_{t_0}^tA(s)\,ds} = \Phi(t, t_0)$ for every $t \ge t_0$ (\cref{def:stm}). The columns
    of $\Phi(\cdot, t_0)$ solve $\dot x = A(t)x$ on $[t_0, \infty)$, hence so does
    $\Phi(\cdot, t_0)x_0$, which agrees with $e^{\int_{t_0}^tA(s)\,ds}x_0$ on $[t_0, \infty)$. -/)]
theorem isLTVSolutionOn_exp_matIntegral_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ) :
    IsLTVSolutionOn (Set.Ici t₀) A (fun t => NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) :=
  (stm_eq_exp_of_commute A t₀ hA hcomm x₀).1.1

-- The commuting case: the initial value
/-- In the commuting case, `x(t) = e^{∫_{t₀}^t A(s) ds}x₀` takes the value `x(t₀) = x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.2. -/
@[blueprint "thm:exp-matIntegral-self-mulVec"
  (title := "The commuting case: the initial value")
  (latexEnv := "lemma")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$
    be piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), with
    $A(t)$ commuting with $\int_{t_0}^tA(s)\,ds$ (\cref{def:matIntegral}) for all $t \ge t_0$.
    Then for every $x_0 \in \mathbb{R}^n$
    \[
    e^{\int_{t_0}^{t_0}A(s)\,ds}\,x_0 = x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.2.
  -/)
  (proof := /-- $\int_{t_0}^{t_0}A(s)\,ds = 0$ and $e^0 = I$. -/)]
theorem exp_matIntegral_self_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ) :
    NormedSpace.exp (matIntegral A t₀ t₀) *ᵥ x₀ = x₀ :=
  (stm_eq_exp_of_commute A t₀ hA hcomm x₀).1.2

-- The commuting case: every solution is the exponential formula
/-- In the commuting case, every solution `x` of `ẋ = A(t)x` on `[t₀, ∞)` with `x(t₀) = x₀` is
`x(t) = e^{∫_{t₀}^t A(s) ds}x₀` for every `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.2. -/
@[blueprint "thm:eq-exp-matIntegral-mulVec-of-isLTVSolutionOn"
  (title := "The commuting case: uniqueness")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$
    be piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), with
    $A(t)$ commuting with $\int_{t_0}^tA(s)\,ds$ (\cref{def:matIntegral}) for all $t \ge t_0$.
    Let $x_0 \in \mathbb{R}^n$ and let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = A(t)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}) with $x(t_0) = x_0$. Then
    \[
    x(t) = e^{\int_{t_0}^tA(s)\,ds}\,x_0 \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.2.
  -/)
  (proof := /-- Every solution on $[t_0, \infty)$ satisfies $x(t) = \Phi(t, t_0)x(t_0)$ for
    $t \ge t_0$ (\cref{def:stm}), and $\Phi(t, t_0) = e^{\int_{t_0}^tA(s)\,ds}$ by
    \cref{thm:stm-eq-exp-matIntegral}. -/)]
theorem eq_exp_matIntegral_mulVec_of_isLTVSolutionOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn (Set.Ici t₀) A x) (hx₀ : x t₀ = x₀) :
    ∀ t, t₀ ≤ t → x t = NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀ :=
  (stm_eq_exp_of_commute A t₀ hA hcomm x₀).2.1 x hx hx₀

-- The commuting case: the state transition matrix
/-- If `A` is piecewise continuous on `[t₀, ∞)` and `A(t)` commutes with `∫_{t₀}^t A(s) ds` for
all `t ≥ t₀`, then `Φ(t, t₀) = e^{∫_{t₀}^t A(s) ds}` for every `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.2. -/
@[blueprint "thm:stm-eq-exp-matIntegral"
  (title := "The commuting case: the state transition matrix")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$
    be piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), with
    $A(t)$ commuting with $\int_{t_0}^tA(s)\,ds$ (\cref{def:matIntegral}) for all $t \ge t_0$.
    Then (\cref{def:stm})
    \[
    \Phi(t, t_0) = e^{\int_{t_0}^tA(s)\,ds} \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.2.
  -/)
  (proof := /-- Put $\Gamma(t) = \int_{t_0}^tA(s)\,ds$. The Peano--Baker terms are
    $\Pi_k(t) = \Gamma(t)^k/k!$ for $t \ge t_0$, by induction on $k$: since $A(s)$ commutes
    with $\Gamma(s)$, the function $s \mapsto \Gamma(s)^{k+1}/(k+1)!$ is continuous with
    derivative $A(s)\Gamma(s)^k/k!$ away from the jumps of $A$, so it equals
    $\int_{t_0}^tA(s)\Pi_k(s)\,ds = \Pi_{k+1}(t)$. Summing the Peano--Baker series,
    $\Phi(t, t_0) = \sum_k\Gamma(t)^k/k! = e^{\Gamma(t)}$. -/)]
theorem stm_eq_exp_matIntegral (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) :
    ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) :=
  (stm_eq_exp_of_commute A t₀ hA hcomm 0).2.2

-- Commuting cases: a scalar multiple of the identity
/-- If `a` is piecewise continuous on an interval `I ∋ t₀`, then `A(t) = a(t)I` commutes with
`∫_{t₀}^t A(s) ds` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-smul-one-matIntegral"
  (title := "A scalar multiple of the identity commutes with its integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$, and let
    $a : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Then for every $t \in I$, $A(t) = a(t)I_n$ commutes
    with $\int_{t_0}^tA(s)\,ds$ (\cref{def:matIntegral}):
    \[
    a(t)I_n\int_{t_0}^ta(s)I_n\,ds = \int_{t_0}^ta(s)I_n\,ds\;a(t)I_n .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- This is \cref{thm:commute-smul-matIntegral} with the constant matrix
    $I_n$. -/)]
theorem commute_smul_one_matIntegral (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (a : ℝ → ℝ) (ha : IsPiecewiseContinuousOn I a) :
    ∀ t ∈ I, Commute (a t • (1 : Matrix (Fin n) (Fin n) ℝ))
      (matIntegral (fun s => a s • (1 : Matrix (Fin n) (Fin n) ℝ)) t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).1 a ha

-- Commuting cases: a constant matrix
/-- A constant matrix `A₀` commutes with `∫_{t₀}^t A₀ ds` for every `t` in an interval `I ∋ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-const-matIntegral"
  (title := "A constant matrix commutes with its integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$, and
    $A_0 \in \mathbb{R}^{n\times n}$. Then for every $t \in I$ (\cref{def:matIntegral})
    \[
    A_0\int_{t_0}^tA_0\,ds = \int_{t_0}^tA_0\,ds\;A_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- The entries of the constant function $A_0$ are integrable on $[t_0, t]$, and
    $A_0$ commutes with itself, so the entrywise argument of
    \cref{thm:commute-matIntegral-of-forall-commute} gives
    $A_0\int_{t_0}^tA_0\,ds = \int_{t_0}^tA_0A_0\,ds = \int_{t_0}^tA_0\,ds\;A_0$. -/)]
theorem commute_const_matIntegral (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ t ∈ I, Commute A₀ (matIntegral (fun _ => A₀) t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).2.1 A₀

-- Commuting cases: a scalar function times a constant matrix
/-- If `f` is piecewise continuous on an interval `I ∋ t₀`, then `A(t) = f(t)A₀` commutes with
`∫_{t₀}^t A(s) ds` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-smul-matIntegral"
  (title := "A scalar function times a constant matrix commutes with its integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$,
    $A_0 \in \mathbb{R}^{n\times n}$, and let $f : \mathbb{R} \to \mathbb{R}$ be piecewise
    continuous on $I$ (\cref{def:isPiecewiseContinuousOn}). Then for every $t \in I$,
    $A(t) = f(t)A_0$ commutes with $\int_{t_0}^tA(s)\,ds$ (\cref{def:matIntegral}):
    \[
    f(t)A_0\int_{t_0}^tf(s)A_0\,ds = \int_{t_0}^tf(s)A_0\,ds\;f(t)A_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- Any two values commute, $f(t)A_0 \cdot f(s)A_0 = f(t)f(s)A_0^2 =
    f(s)A_0 \cdot f(t)A_0$, and the entries $f(s)(A_0)_{ij}$ are integrable on $[t_0, t]
    \subseteq I$ because $f$ is piecewise continuous there. The entrywise argument of
    \cref{thm:commute-matIntegral-of-forall-commute} then applies. -/)]
theorem commute_smul_matIntegral (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ) (hf : IsPiecewiseContinuousOn I f) :
    ∀ t ∈ I, Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).2.2.1 f A₀ hf

-- Commuting cases: two commuting matrices
/-- If `A₁A₂ = A₂A₁` and `f₁`, `f₂` are piecewise continuous on an interval `I ∋ t₀`, then
`A(t) = f₁(t)A₁ + f₂(t)A₂` commutes with `∫_{t₀}^t A(s) ds` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-add-smul-matIntegral"
  (title := "Combinations of two commuting matrices commute with their integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$,
    $A_1, A_2 \in \mathbb{R}^{n\times n}$ with $A_1A_2 = A_2A_1$, and let
    $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Then for every $t \in I$,
    $A(t) = f_1(t)A_1 + f_2(t)A_2$ commutes with $\int_{t_0}^tA(s)\,ds$
    (\cref{def:matIntegral}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- Any two values commute: expanding,
    $A(t)A(s) = \sum_{i,j}f_i(t)f_j(s)A_iA_j = \sum_{i,j}f_i(t)f_j(s)A_jA_i = A(s)A(t)$. The
    entries of $A$ are integrable on $[t_0, t] \subseteq I$ because $f_1, f_2$ are piecewise
    continuous there, and the entrywise argument of
    \cref{thm:commute-matIntegral-of-forall-commute} applies. -/)]
theorem commute_add_smul_matIntegral (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (h : A₁ * A₂ = A₂ * A₁)
    (hf₁ : IsPiecewiseContinuousOn I f₁) (hf₂ : IsPiecewiseContinuousOn I f₂) :
    ∀ t ∈ I, Commute (f₁ t • A₁ + f₂ t • A₂)
      (matIntegral (fun s => f₁ s • A₁ + f₂ s • A₂) t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).2.2.2.1 f₁ f₂ A₁ A₂ h hf₁ hf₂

-- Commuting cases: pairwise commuting matrices
/-- If `A₁, …, A_k` commute pairwise and `f₁, …, f_k` are piecewise continuous on an interval
`I ∋ t₀`, then `A(t) = ∑ᵢ fᵢ(t)Aᵢ` commutes with `∫_{t₀}^t A(s) ds` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-sum-smul-matIntegral"
  (title := "Combinations of pairwise commuting matrices commute with their integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$,
    $A_1, \dots, A_k \in \mathbb{R}^{n\times n}$ with $A_iA_j = A_jA_i$ for all $i, j$, and let
    $f_1, \dots, f_k : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Then for every $t \in I$,
    $A(t) = \sum_{i=1}^kf_i(t)A_i$ commutes with $\int_{t_0}^tA(s)\,ds$
    (\cref{def:matIntegral}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- Any two values commute: $A(t)A(s) = \sum_{i,j}f_i(t)f_j(s)A_iA_j
    = \sum_{i,j}f_i(t)f_j(s)A_jA_i = A(s)A(t)$. The entries of $A$ are finite sums of
    integrable functions on $[t_0, t] \subseteq I$, and the entrywise argument of
    \cref{thm:commute-matIntegral-of-forall-commute} applies. -/)]
theorem commute_sum_smul_matIntegral (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (k : ℕ) (f : Fin k → ℝ → ℝ) (Ai : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, Ai i * Ai j = Ai j * Ai i) (hf : ∀ i, IsPiecewiseContinuousOn I (f i)) :
    ∀ t ∈ I, Commute (∑ i, f i t • Ai i) (matIntegral (fun s => ∑ i, f i s • Ai i) t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).2.2.2.2.1 k f Ai h hf

-- Commuting cases: values that commute with each other
/-- If `A` is piecewise continuous on an interval `I ∋ t₀` and `A(t)A(s) = A(s)A(t)` for all
`t, s ∈ I`, then `A(t)` commutes with `∫_{t₀}^t A(s) ds` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:commute-matIntegral-of-forall-commute"
  (title := "Commuting values commute with the integral")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}) with $A(t)A(s) = A(s)A(t)$ for all $t, s \in I$. Then
    for every $t \in I$ (\cref{def:matIntegral})
    \[
    A(t)\int_{t_0}^tA(s)\,ds = \int_{t_0}^tA(s)\,ds\;A(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- The entries of $A$ are piecewise continuous, hence integrable on
    $[t_0, t] \subseteq I$. Entrywise, pulling the constant $A(t)$ inside the integral,
    \[
    \Bigl(A(t)\int_{t_0}^tA(s)\,ds\Bigr)_{ij} = \int_{t_0}^t\bigl(A(t)A(s)\bigr)_{ij}\,ds
    = \int_{t_0}^t\bigl(A(s)A(t)\bigr)_{ij}\,ds
    = \Bigl(\int_{t_0}^tA(s)\,ds\;A(t)\Bigr)_{ij},
    \]
    using $A(t)A(s) = A(s)A(t)$ for every $s$ between $t_0$ and $t$ (such $s$ lie in $I$). -/)]
theorem commute_matIntegral_of_forall_commute (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (hc : ∀ t ∈ I, ∀ s ∈ I, A t * A s = A s * A t) :
    ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t) :=
  (commute_matIntegral_cases I hI t₀ ht₀).2.2.2.2.2 A hA hc

-- Commuting cases: the transition matrix of f(t)A₀
/-- If `f` is piecewise continuous on an interval `I ∋ t₀`, the state transition matrix of
`A(t) = f(t)A₀` is `Φ(t, t₀) = e^{F(t)A₀}`, `F(t) = ∫_{t₀}^t f(s) ds`, for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:stm-smul-eq-exp"
  (title := "Transition matrix of a scalar function times a constant matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$,
    $A_0 \in \mathbb{R}^{n\times n}$, and let $f : \mathbb{R} \to \mathbb{R}$ be piecewise
    continuous on $I$ (\cref{def:isPiecewiseContinuousOn}). Then the state transition matrix
    (\cref{def:stm}) of $A(t) = f(t)A_0$ is
    \[
    \Phi(t, t_0) = e^{F(t)A_0}, \qquad F(t) = \int_{t_0}^tf(s)\,ds,
    \qquad \text{for every } t \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- $X(t) = e^{F(t)A_0}$ is continuous on $I$ with $X(t_0) = I$, and wherever $f$ is
    continuous within $I$, $\dot F(t) = f(t)$, so $\dot X(t) = f(t)A_0e^{F(t)A_0} = A(t)X(t)$.
    Thus $X$ is a matrix solution of $\dot X = A(t)X$ on $I$, and a matrix solution with
    $X(t_0) = I$ is $\Phi(\cdot, t_0)$ on all of $I$. -/)]
theorem stm_smul_eq_exp (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (f : ℝ → ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (hf : IsPiecewiseContinuousOn I f) :
    ∀ t ∈ I, stm (fun s => f s • A₀) t t₀ = NormedSpace.exp ((∫ s in t₀..t, f s) • A₀) :=
  (stm_eq_exp_of_smul I hI t₀ ht₀).1 f A₀ hf

-- Commuting cases: the transition matrix of f₁(t)A₁ + f₂(t)A₂
/-- If `A₁A₂ = A₂A₁` and `f₁`, `f₂` are piecewise continuous on an interval `I ∋ t₀`, the state
transition matrix of `A(t) = f₁(t)A₁ + f₂(t)A₂` is `Φ(t, t₀) = e^{F₁(t)A₁}e^{F₂(t)A₂}`,
`Fᵢ(t) = ∫_{t₀}^t fᵢ(s) ds`, for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.2. -/
@[blueprint "thm:stm-add-smul-eq-exp-mul-exp"
  (title := "Transition matrix of a combination of two commuting matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, $t_0 \in I$,
    $A_1, A_2 \in \mathbb{R}^{n\times n}$ with $A_1A_2 = A_2A_1$, and let
    $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Then the state transition matrix (\cref{def:stm}) of
    $A(t) = f_1(t)A_1 + f_2(t)A_2$ is
    \[
    \Phi(t, t_0) = e^{F_1(t)A_1}e^{F_2(t)A_2}, \qquad F_i(t) = \int_{t_0}^tf_i(s)\,ds,
    \qquad \text{for every } t \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.2.
  -/)
  (proof := /-- $X(t) = e^{F_1(t)A_1}e^{F_2(t)A_2}$ is continuous on $I$ with $X(t_0) = I$.
    Off the jumps of $f_1$ and $f_2$, the product rule gives
    $\dot X = f_1A_1e^{F_1A_1}e^{F_2A_2} + e^{F_1A_1}f_2A_2e^{F_2A_2}$, and $A_2$ commutes with
    $e^{F_1A_1}$ because $A_1A_2 = A_2A_1$, so $\dot X(t) = A(t)X(t)$. Thus $X$ is a matrix
    solution of $\dot X = A(t)X$ on $I$ with $X(t_0) = I$, hence equals $\Phi(\cdot, t_0)$ on
    $I$. -/)]
theorem stm_add_smul_eq_exp_mul_exp (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I)
    (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ) (h : A₁ * A₂ = A₂ * A₁)
    (hf₁ : IsPiecewiseContinuousOn I f₁) (hf₂ : IsPiecewiseContinuousOn I f₂) :
    ∀ t ∈ I, stm (fun s => f₁ s • A₁ + f₂ s • A₂) t t₀ =
      NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
        NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂) :=
  (stm_eq_exp_of_smul I hI t₀ ht₀).2 f₁ f₂ A₁ A₂ h hf₁ hf₂

/-! ## The chapter 8 results (lane B), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- The Peano–Baker series solves the matrix equation
/-- Let `A` be piecewise continuous on `[t₀, t₁]`. For every matrix `X₀`, the matrix function
`X(t) = Π(t, t₀)X₀`, with `Π` the Peano–Baker series `peanoBaker`, solves `Ẋ = A(t)X` on
`[t₀, t₁]` in the sense of `IsLTVMatSolutionOn`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3. -/
@[blueprint "thm:isLTVMatSolutionOn-peanoBaker-mul"
  (title := "Existence: the Peano–Baker series solves Ẋ = A(t)X")
  (statement := /-- Let $t_0, t_1 \in \mathbb{R}$, let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$
    be piecewise continuous on $[t_0, t_1]$ (\cref{def:isPiecewiseContinuousOn}), and let
    $X_0 \in \mathbb{R}^{n\times n}$. Then the matrix function
    \[
    X(t) = \Pi(t, t_0)X_0 ,
    \]
    where $\Pi$ is the Peano--Baker series (\cref{def:peanoBaker}), solves
    $\dot X = A(t)X$ on $[t_0, t_1]$ (\cref{def:isLTVMatSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3.
  -/)
  (proof := /-- Let $M$ bound the entries of $A$ on $[t_0, t_1]$ (a piecewise-continuous function
    is bounded on a compact interval). By induction on $k$, the entries of the terms satisfy
    $|\Pi_k(t)_{ij}| \le (nM)^k (t - t_0)^k / k!$ on $[t_0, t_1]$
    (\cref{def:matPeanoBakerTerm}), so by the Weierstrass test the series converges uniformly on
    $[t_0, t_1]$ to a continuous limit $\Pi(t, t_0)$
    (\cref{thm:tendstoUniformlyOn-sum-matPeanoBakerTerm}).
    Integrating the recursion $\Pi_{k+1}(t) = \int_{t_0}^t A(s)\Pi_k(s)\,ds$ term by term,
    which uniform convergence allows, gives
    \[
    \Pi(t, t_0) = I + \int_{t_0}^t A(s)\Pi(s, t_0)\,ds \qquad (t \in [t_0, t_1]) .
    \]
    By the fundamental theorem of calculus the right-hand side has derivative
    $A(t)\Pi(t, t_0)$ within $[t_0, t_1]$ at every $t$ where $A$ is continuous, that is, outside
    the finitely many jumps of $A$. Multiplying on the right by the constant $X_0$ keeps
    continuity and turns the derivative into $A(t)\Pi(t, t_0)X_0$, so every column of
    $\Pi(\cdot, t_0)X_0$ solves $\dot x = A(t)x$ on $[t_0, t_1]$. -/)]
theorem isLTVMatSolutionOn_peanoBaker_mul (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    IsLTVMatSolutionOn (Set.Icc t₀ t₁) A (fun t => peanoBaker A t t₀ * X₀) :=
  (peanoBaker_converges A t₀ t₁ hA X₀).1.1

-- The Peano–Baker series converges uniformly
/-- Let `A` be piecewise continuous on `[t₀, t₁]`. The partial sums of the Peano–Baker series
`∑_{k<N} Π_k(t)` (terms `matPeanoBakerTerm A t₀ k`) converge to `Π(t, t₀)` (`peanoBaker`)
uniformly for `t ∈ [t₀, t₁]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3. -/
@[blueprint "thm:tendstoUniformlyOn-sum-matPeanoBakerTerm"
  (title := "The Peano–Baker series converges uniformly")
  (statement := /-- Let $t_0, t_1 \in \mathbb{R}$ and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $[t_0, t_1]$
    (\cref{def:isPiecewiseContinuousOn}). Let $\Pi_k(t)$ be the terms of the Peano--Baker series
    of $A$ from $t_0$ (\cref{def:matPeanoBakerTerm}). Then, as $N \to \infty$,
    \[
    \sum_{k=0}^{N-1} \Pi_k(t) \longrightarrow \Pi(t, t_0)
    \qquad \text{uniformly in } t \in [t_0, t_1] ,
    \]
    where $\Pi(t, t_0)$ is the Peano--Baker series (\cref{def:peanoBaker}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3.
  -/)
  (proof := /-- If $t_1 < t_0$ the interval is empty and there is nothing to prove. Otherwise let
    $M \ge 0$ bound the entries of $A$ on $[t_0, t_1]$; the entries are integrable there. By
    induction on $k$, each entry of $\Pi_k$ is continuous on $[t_0, t_1]$ and
    \[
    |\Pi_k(t)_{ij}| \le (nM)^k \frac{(t - t_0)^k}{k!} \le \frac{(nM(t_1 - t_0))^k}{k!}
    \qquad (t \in [t_0, t_1]) ,
    \]
    the induction step integrating $\bigl|\sum_l A(s)_{il}\Pi_k(s)_{lj}\bigr| \le
    nM \cdot (nM)^k (s - t_0)^k / k!$ from $t_0$ to $t$. The bounds are summable (their sum is
    $e^{nM(t_1 - t_0)}$), so by the Weierstrass test the series converges uniformly on
    $[t_0, t_1]$, and its sum is $\Pi(t, t_0)$. -/)]
theorem tendstoUniformlyOn_sum_matPeanoBakerTerm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) :
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, matPeanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Set.Icc t₀ t₁) :=
  (peanoBaker_converges A t₀ t₁ hA 1).2.2.2

-- Fundamental matrices: invertible at one time
/-- `X` is a fundamental matrix of `ẋ = A(t)x` on `I` exactly when it solves `Ẋ = A(t)X` on `I`
and `det X(t₀) ≠ 0` at some `t₀ ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.2. -/
@[blueprint "thm:isFundamentalMatrix-iff-det-ne-zero"
  (title := "Fundamental matrix: nonzero determinant at one time")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and $A, X : \mathbb{R} \to \mathbb{R}^{n\times n}$.
    Then $X$ is a fundamental matrix of $\dot x = A(t)x$ on $I$
    (\cref{def:isFundamentalMatrix}) if and only if $X$ solves $\dot X = A(t)X$ on $I$
    (\cref{def:isLTVMatSolutionOn}) and
    \[
    \det X(t_0) \ne 0 \qquad \text{for some } t_0 \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.2.
  -/)
  (proof := /-- The definition asks that $\det X(t_0)$ be invertible in $\mathbb{R}$ for some
    $t_0 \in I$, and a real number is invertible exactly when it is nonzero. -/)]
theorem isFundamentalMatrix_iff_det_ne_zero (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsFundamentalMatrix I A X ↔ IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, (X t₀).det ≠ 0 :=
  (isFundamentalMatrix_iff I A X).1

-- Fundamental matrices: columns with independent initial values
/-- `X` is a fundamental matrix of `ẋ = A(t)x` on `I` exactly when each column of `X` solves
`ẋ = A(t)x` on `I` (`IsLTVSolutionOn`) and the columns `x₁(t₀), …, xₙ(t₀)` are linearly
independent at some `t₀ ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.2. -/
@[blueprint "thm:isFundamentalMatrix-iff-linearIndependent"
  (title := "Fundamental matrix: solutions with independent initial values")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ and $A, X : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    and write $x_1(t), \dots, x_n(t)$ for the columns of $X(t)$. Then $X$ is a fundamental matrix
    of $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}) if and only if
    \begin{itemize}
    \item every column $x_j$ solves $\dot x = A(t)x$ on $I$ (\cref{def:isLTVSolutionOn}), and
    \item for some $t_0 \in I$ the vectors $x_1(t_0), \dots, x_n(t_0)$ are linearly independent.
    \end{itemize}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.2.
  -/)
  (proof := /-- A matrix solves $\dot X = A(t)X$ on $I$ exactly when each of its columns solves
    $\dot x = A(t)x$ on $I$ (\cref{def:isLTVMatSolutionOn}). The columns of a square matrix are
    linearly independent if and only if the matrix is invertible, that is, if and only if its
    determinant is nonzero. Now apply \cref{thm:isFundamentalMatrix-iff-det-ne-zero}. -/)]
theorem isFundamentalMatrix_iff_linearIndependent (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsFundamentalMatrix I A X ↔
      (∀ j, IsLTVSolutionOn I A (fun t i => X t i j)) ∧
        ∃ t₀ ∈ I, LinearIndependent ℝ (fun j i => X t₀ i j) :=
  (isFundamentalMatrix_iff I A X).2

-- Liouville's formula
/-- Let `A` be piecewise continuous on an interval `I` and let `X` solve `Ẋ = A(t)X` on `I`. For
`t₀, t ∈ I`, `det X(t) = det X(t₀) exp(∫_{t₀}^t tr A(s) ds)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.4. -/
@[blueprint "thm:det-ltvMatSolution-eq-mul-exp"
  (title := "Liouville's formula")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X : \mathbb{R} \to \mathbb{R}^{n\times n}$
    solve $\dot X = A(t)X$ on $I$ (\cref{def:isLTVMatSolutionOn}). Let $t_0 \in I$. Then for
    every $t \in I$,
    \[
    \det X(t) = \det X(t_0)\,\exp\Bigl(\int_{t_0}^t \operatorname{tr} A(s)\,ds\Bigr) ,
    \]
    with the oriented integral when $t < t_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.4.
  -/)
  (proof := /-- Every solution of $\dot X = A(t)X$ on $I$ satisfies
    $X(t) = \Phi(t, t_0)X(t_0)$ (uniqueness of solutions, Theorem~8.5), so
    $\det X(t) = \det \Phi(t, t_0)\,\det X(t_0)$. For the transition matrix
    (\cref{def:stm}) put $d(t) = \det \Phi(t, t_0)$ and
    $\gamma(t) = \int_{t_0}^t \operatorname{tr} A(s)\,ds$. Both are continuous on $I$, and at
    every $t \in I$ where $A$ is continuous, Jacobi's formula (\cref{thm:hasDerivWithinAt-det})
    gives $\dot d = \operatorname{tr} A(t)\,d$ and $\dot\gamma = \operatorname{tr} A(t)$, so
    $\frac{d}{dt}\bigl(d(t)e^{-\gamma(t)}\bigr) = 0$. As $A$ has only finitely many jumps in
    every bounded interval, $d\,e^{-\gamma}$ is constant on $I$, equal to its value $1$ at
    $t_0$. Hence $\det\Phi(t, t_0) = e^{\gamma(t)}$, which gives the formula. -/)]
theorem det_ltvMatSolution_eq_mul_exp (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsLTVMatSolutionOn I A X) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    ∀ t ∈ I, (X t).det = (X t₀).det * Real.exp (∫ s in t₀..t, (A s).trace) :=
  (det_ltvMatSolution_eq I hI A hA X hX t₀ ht₀).1

-- A solution invertible at one time is invertible at all times
/-- Let `A` be piecewise continuous on an interval `I` and let `X` solve `Ẋ = A(t)X` on `I`. If
`det X(t₀) ≠ 0` for some `t₀ ∈ I`, then `det X(t) ≠ 0` for every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.4. -/
@[blueprint "thm:det-ltvMatSolution-ne-zero"
  (title := "A solution invertible at one time is invertible at all times")
  (latexEnv := "corollary")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X : \mathbb{R} \to \mathbb{R}^{n\times n}$
    solve $\dot X = A(t)X$ on $I$ (\cref{def:isLTVMatSolutionOn}). Let $t_0 \in I$. If
    $\det X(t_0) \ne 0$, then
    \[
    \det X(t) \ne 0 \qquad \text{for every } t \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.4.
  -/)
  (proof := /-- By \cref{thm:det-ltvMatSolution-eq-mul-exp},
    $\det X(t) = \det X(t_0)\exp\bigl(\int_{t_0}^t \operatorname{tr} A(s)\,ds\bigr)$, a product
    of two nonzero numbers. -/)]
theorem det_ltvMatSolution_ne_zero (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsLTVMatSolutionOn I A X) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (X t₀).det ≠ 0 → ∀ t ∈ I, (X t).det ≠ 0 :=
  (det_ltvMatSolution_eq I hI A hA X hX t₀ ht₀).2.1

-- A fundamental matrix is invertible at all times
/-- Let `A` be piecewise continuous on an interval `I`. Every fundamental matrix `X` of
`ẋ = A(t)x` on `I` is invertible at every `t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.4 and Definition 8.3. -/
@[blueprint "thm:isUnit-det-of-isFundamentalMatrix"
  (title := "A fundamental matrix is invertible at all times")
  (latexEnv := "corollary")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). If $X$ is a fundamental matrix of $\dot x = A(t)x$ on
    $I$ (\cref{def:isFundamentalMatrix}), then $X(t)$ is invertible, $\det X(t) \ne 0$, for
    every $t \in I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.4 and Definition~8.3.
  -/)
  (proof := /-- By definition $X$ solves $\dot X = A(t)X$ on $I$ and $\det X(t_0) \ne 0$ for some
    $t_0 \in I$. Apply \cref{thm:det-ltvMatSolution-ne-zero}. -/)]
theorem isUnit_det_of_isFundamentalMatrix (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    ∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X → ∀ t ∈ I, IsUnit (X t).det :=
  fun X hX t ht => ((stm_eq_mul_inv I hI A hA).2 X hX t ht t ht).1

-- Right multiplication by an invertible constant keeps a fundamental matrix
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. For every constant invertible matrix `C`, `X(t)C` is a fundamental matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:isFundamentalMatrix-mul-right"
  (title := "X(t)C is a fundamental matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). For every
    $C \in \mathbb{R}^{n\times n}$ with $\det C \ne 0$, the matrix function $t \mapsto X(t)C$ is
    a fundamental matrix of $\dot x = A(t)x$ on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- Column $j$ of $X(t)C$ is $X(t)c_j$, with $c_j$ the $j$-th column of $C$, a
    constant linear combination of the columns of $X$; it is continuous on $I$ and, wherever the
    columns of $X$ have derivatives $A(t)x_i(t)$, it has derivative $A(t)X(t)c_j$. So $XC$ solves
    $\dot X = A(t)X$ on $I$ (the exceptional set is the union of those of the columns). If
    $\det X(t_0) \ne 0$ then $\det(X(t_0)C) = \det X(t_0)\det C \ne 0$. -/)]
theorem isFundamentalMatrix_mul_right (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ∀ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C.det → IsFundamentalMatrix I A (fun t => X t * C) :=
  (isFundamentalMatrix_mul I hI A hA X hX).1

-- Every fundamental matrix is X(t)C
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. Every fundamental matrix `X̃` satisfies `X̃(t) = X(t)(X(t₀)⁻¹X̃(t₀))` for all
`t₀, t ∈ I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:eq-mul-inv-mul-of-isFundamentalMatrix"
  (title := "Every fundamental matrix is X(t)C")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). If $\tilde X$ is another
    fundamental matrix of $\dot x = A(t)x$ on $I$, then for all $t_0, t \in I$,
    \[
    \tilde X(t) = X(t)\,C, \qquad C = X(t_0)^{-1}\tilde X(t_0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- Every solution of $\dot X = A(t)X$ on $I$ satisfies
    $\tilde X(t) = \Phi(t, t_0)\tilde X(t_0)$ (uniqueness of solutions, Theorem~8.5), and
    $\Phi(t, t_0) = X(t)X(t_0)^{-1}$ by \cref{thm:stm-eq-mul-inv-of-isFundamentalMatrix}.
    Hence $\tilde X(t) = X(t)X(t_0)^{-1}\tilde X(t_0)$. -/)]
theorem eq_mul_inv_mul_of_isFundamentalMatrix (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ∀ Xt : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A Xt →
      ∀ t₀ ∈ I, ∀ t ∈ I, Xt t = X t * ((X t₀)⁻¹ * Xt t₀) :=
  (isFundamentalMatrix_mul I hI A hA X hX).2

-- Every solution is X(t)c
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. Every solution `x` of `ẋ = A(t)x` on `I` is `x(t) = X(t)c` on `I` for a
constant vector `c`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:exists-eq-fundamental-mulVec"
  (title := "Every solution is X(t)c")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). If
    $x : \mathbb{R} \to \mathbb{R}^n$ solves $\dot x = A(t)x$ on $I$
    (\cref{def:isLTVSolutionOn}), then there is $c \in \mathbb{R}^n$ with
    \[
    x(t) = X(t)c \qquad \text{for every } t \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- Pick $t_0 \in I$ with $\det X(t_0) \ne 0$ and put $c = X(t_0)^{-1}x(t_0)$. Every
    solution satisfies $x(t) = \Phi(t, t_0)x(t_0)$ (uniqueness of solutions, Theorem~8.5), and
    $\Phi(t, t_0) = X(t)X(t_0)^{-1}$ by \cref{thm:stm-eq-mul-inv-of-isFundamentalMatrix}, so
    $x(t) = X(t)c$. -/)]
theorem exists_eq_fundamental_mulVec (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → ∃ c : Fin n → ℝ, ∀ t ∈ I, x t = X t *ᵥ c :=
  (ltvSolution_eq_fundamental_mulVec I hI A hA X hX).1

-- X(t)c is a solution
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. For every constant vector `c`, `x(t) = X(t)c` solves `ẋ = A(t)x` on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:isLTVSolutionOn-fundamental-mulVec"
  (title := "X(t)c is a solution")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). For every $c \in \mathbb{R}^n$,
    the function $x(t) = X(t)c$ solves $\dot x = A(t)x$ on $I$ (\cref{def:isLTVSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- $X(t)c = \sum_j c_j x_j(t)$ is a constant linear combination of the columns of $X$,
    each of which solves $\dot x = A(t)x$ on $I$. It is continuous on $I$ and, outside the union
    of the columns' finite exceptional sets, has derivative
    $\sum_j c_j A(t)x_j(t) = A(t)X(t)c$ within $I$. -/)]
theorem isLTVSolutionOn_fundamental_mulVec (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ∀ c : Fin n → ℝ, IsLTVSolutionOn I A (fun t => X t *ᵥ c) :=
  (ltvSolution_eq_fundamental_mulVec I hI A hA X hX).2

-- The inverse of a fundamental matrix is continuous
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. Then `t ↦ X(t)⁻¹` is continuous on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:continuousOn-fundamental-inv"
  (title := "The inverse of a fundamental matrix is continuous")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). Then $t \mapsto X(t)^{-1}$ is
    continuous on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- Pick $t_0 \in I$ with $\det X(t_0) \ne 0$. For $s \in I$, $X(s)$ is invertible
    (\cref{thm:isUnit-det-of-isFundamentalMatrix}) and
    $\Phi(t_0, s) = X(t_0)X(s)^{-1}$ (\cref{thm:stm-eq-mul-inv-of-isFundamentalMatrix}), so
    \[
    X(s)^{-1} = X(t_0)^{-1}\Phi(t_0, s) \qquad (s \in I) .
    \]
    The map $s \mapsto \Phi(t_0, s)$ is continuous on $I$: it equals
    $\Phi_{-A^\top}(s, t_0)^\top$, the transpose of the transition matrix of the adjoint equation
    $\dot z = -A(t)^\top z$, which is continuous in its first argument. -/)]
theorem continuousOn_fundamental_inv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ContinuousOn (fun t => (X t)⁻¹) I :=
  (hasDerivWithinAt_fundamental_inv I hI A hA X hX).1

-- Derivative of the inverse of a fundamental matrix
/-- Let `A` be piecewise continuous on an interval `I` and `X` a fundamental matrix of
`ẋ = A(t)x` on `I`. At every `t ∈ I` where `A` is continuous within `I`, `t ↦ X(t)⁻¹` has
derivative `-X(t)⁻¹A(t)` within `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.3. -/
@[blueprint "thm:hasDerivWithinAt-fundamental-inv-of-continuousWithinAt"
  (title := "Derivative of the inverse of a fundamental matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $X$ be a fundamental matrix of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}). At every $t \in I$ at which the
    restriction of $A$ to $I$ is continuous, the function $s \mapsto X(s)^{-1}$ has derivative
    within $I$ (one-sided at an endpoint of $I$)
    \[
    \frac{d}{dt}X(t)^{-1} = -X(t)^{-1}A(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.3.
  -/)
  (proof := /-- As in \cref{thm:continuousOn-fundamental-inv},
    $X(s)^{-1} = X(t_0)^{-1}\Phi(t_0, s)$ on $I$ for a fixed $t_0 \in I$. Where $A$ is continuous
    within $I$, the map $s \mapsto \Phi(t_0, s) = \Phi_{-A^\top}(s, t_0)^\top$ has derivative
    $\bigl(-A(s)^\top\Phi_{-A^\top}(s, t_0)\bigr)^\top = -\Phi(t_0, s)A(s)$. Multiplying on the
    left by the constant $X(t_0)^{-1}$ gives the derivative
    $-X(t_0)^{-1}\Phi(t_0, t)A(t) = -X(t)^{-1}A(t)$. -/)]
theorem hasDerivWithinAt_fundamental_inv_of_continuousWithinAt (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    ∀ t ∈ I, ContinuousWithinAt A I t →
      HasDerivWithinAt (fun s => (X s)⁻¹) (-((X t)⁻¹ * A t)) I t :=
  (hasDerivWithinAt_fundamental_inv I hI A hA X hX).2

-- Fundamental matrices exist
/-- Let `A` be piecewise continuous on a nonempty interval `I`. Then `ẋ = A(t)x` has a
fundamental matrix on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.3. -/
@[blueprint "thm:exists-isFundamentalMatrix"
  (title := "Fundamental matrices exist")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). If $I$ is nonempty, then $\dot x = A(t)x$ has a
    fundamental matrix on $I$ (\cref{def:isFundamentalMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.3.
  -/)
  (proof := /-- Pick $\tau \in I$. The transition matrix $X(t) = \Phi(t, \tau)$ solves
    $\dot X = A(t)X$ on $I$ (\cref{thm:stm-isLTVMatSolutionOn}) and
    $\det X(\tau) = \det I = 1$. -/)]
theorem exists_isFundamentalMatrix (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    I.Nonempty → ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X :=
  (stm_eq_mul_inv I hI A hA).1

-- The state transition matrix from a fundamental matrix
/-- Let `A` be piecewise continuous on an interval `I`. For every fundamental matrix `X` of
`ẋ = A(t)x` on `I` and all `t, τ ∈ I`, `Φ(t, τ) = X(t)X(τ)⁻¹`, where `Φ` is `stm`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 8.3. -/
@[blueprint "thm:stm-eq-mul-inv-of-isFundamentalMatrix"
  (title := "Φ(t, τ) = X(t)X(τ)⁻¹")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). For every fundamental matrix $X$ of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}) and all $t, \tau \in I$, the state
    transition matrix (\cref{def:stm}) is
    \[
    \Phi(t, \tau) = X(t)X(\tau)^{-1} .
    \]
    Here $X(\tau)$ is invertible by \cref{thm:isUnit-det-of-isFundamentalMatrix}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~8.3.
  -/)
  (proof := /-- Every solution of $\dot X = A(t)X$ on $I$ satisfies $X(u) = \Phi(u, \tau)X(\tau)$
    for $u \in I$ (uniqueness of solutions, Theorem~8.5). Taking $u = t_0$ with
    $\det X(t_0) \ne 0$ gives $\det\Phi(t_0, \tau)\det X(\tau) \ne 0$, so $X(\tau)$ is invertible;
    taking $u = t$ and multiplying on the right by $X(\tau)^{-1}$ gives
    $\Phi(t, \tau) = X(t)X(\tau)^{-1}$. -/)]
theorem stm_eq_mul_inv_of_isFundamentalMatrix (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    ∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X → ∀ t ∈ I, ∀ τ ∈ I,
      stm A t τ = X t * (X τ)⁻¹ :=
  fun X hX t ht τ hτ => ((stm_eq_mul_inv I hI A hA).2 X hX t ht τ hτ).2

-- X(t)X(τ)⁻¹ does not depend on the fundamental matrix
/-- Let `A` be piecewise continuous on an interval `I`. For any two fundamental matrices `X`, `X'`
of `ẋ = A(t)x` on `I` and all `t, τ ∈ I`, `X(t)X(τ)⁻¹ = X'(t)X'(τ)⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.4. -/
@[blueprint "thm:mul-inv-eq-mul-inv-of-isFundamentalMatrix"
  (title := "The transition matrix does not depend on the fundamental matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). If $X$ and $X'$ are fundamental matrices of
    $\dot x = A(t)x$ on $I$ (\cref{def:isFundamentalMatrix}), then for all $t, \tau \in I$,
    \[
    X(t)X(\tau)^{-1} = X'(t)X'(\tau)^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.4.
  -/)
  (proof := /-- Both sides equal $\Phi(t, \tau)$ by
    \cref{thm:stm-eq-mul-inv-of-isFundamentalMatrix}. -/)]
theorem mul_inv_eq_mul_inv_of_isFundamentalMatrix (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    ∀ X X' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X →
      IsFundamentalMatrix I A X' → ∀ t ∈ I, ∀ τ ∈ I, X t * (X τ)⁻¹ = X' t * (X' τ)⁻¹ :=
  (stm_unique I hI A hA).1

-- Uniqueness: the solution with value I at τ is Φ(·, τ)
/-- Let `A` be piecewise continuous on an interval `I` and `τ ∈ I`. Every solution `Y` of
`Ẋ = A(t)X` on `I` with `Y(τ) = I` equals `Φ(·, τ)` on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.4. -/
@[blueprint "thm:eq-stm-of-isLTVMatSolutionOn"
  (title := "Φ(·, τ) is the unique solution with value I at τ")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), and let $\tau \in I$. If
    $Y : \mathbb{R} \to \mathbb{R}^{n\times n}$ solves $\dot Y = A(t)Y$ on $I$
    (\cref{def:isLTVMatSolutionOn}) and $Y(\tau) = I$, then
    \[
    Y(t) = \Phi(t, \tau) \qquad \text{for every } t \in I ,
    \]
    where $\Phi$ is the state transition matrix (\cref{def:stm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.4.
  -/)
  (proof := /-- Let $\Psi(t) = \Phi_{-A^\top}(t, \tau)^\top$, built from the adjoint equation
    $\dot z = -A(t)^\top z$. For every solution $x$ of $\dot x = A(t)x$ on $I$, the function
    $\Psi(t)x(t)$ is continuous on $I$ with derivative
    $-\Psi(t)A(t)x(t) + \Psi(t)A(t)x(t) = 0$ off the jumps of $A$, hence constant, equal to
    $x(\tau)$. The same argument applied to $\Psi(t)\Phi(t, \tau)$ gives $\Psi(t)\Phi(t, \tau) = I$,
    so $x(t) = \Phi(t, \tau)x(\tau)$. Applied to the columns of $Y$, this gives
    $Y(t) = \Phi(t, \tau)Y(\tau) = \Phi(t, \tau)$. -/)]
theorem eq_stm_of_isLTVMatSolutionOn (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    ∀ τ ∈ I, ∀ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLTVMatSolutionOn I A Y → Y τ = 1 →
      ∀ t ∈ I, Y t = stm A t τ :=
  fun τ hτ => ((stm_unique I hI A hA).2.1 τ hτ).2

/-! ## The chapter 8 results (lane C), one theorem per part

Each theorem below is one part of one of George's results above (`ltv_zero_input`,
`ltv_stm_props`, `ltv_variation_of_constants`, `ltv_response`, `ltv_response_not_timeInvariant`,
`ltv_change_of_variables`), stated as he states it and proved from it. -/

-- Zero-input response of an LTV system: the formula is a solution
/-- Let `A(·)` be piecewise continuous on an interval `I` containing `t₀`. For every `x₀`, the
function `x(t) = Φ(t, t₀)x₀` solves `ẋ = A(t)x` on `I` (`IsLTVSolutionOn`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.5. -/
@[blueprint "thm:isLTVSolutionOn-stm-mulVec"
  (title := "Zero-input response of an LTV system: the formula is a solution")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}), and let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$. Then
    \[
    x(t) = \Phi(t, t_0)x_0
    \]
    is a solution of $\dot x = A(t)x$ on $I$ (\cref{def:isLTVSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.5.
  -/)
  (proof := /-- The matrix function $t \mapsto \Phi(t, t_0)$ solves $\dot X = A(t)X$ on $I$
    (\cref{def:isLTVMatSolutionOn}): each of its columns solves $\dot x = A(t)x$ on $I$. The
    vector $\Phi(t, t_0)x_0$ is a fixed linear combination of these columns. A linear combination
    of solutions on $I$ is again a solution: it is continuous on $I$, and outside the union of
    the exceptional sets, which still has finitely many points in every bounded interval, its
    derivative is the same combination of the derivatives $A(t)x_j(t)$. -/)]
theorem isLTVSolutionOn_stm_mulVec (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    IsLTVSolutionOn I A (fun t => stm A t t₀ *ᵥ x₀) :=
  (ltv_zero_input I hI A hA t₀ ht₀ x₀).1.1

-- Zero-input response of an LTV system: every solution is the formula
/-- Let `A(·)` be piecewise continuous on an interval `I` containing `t₀`. Every solution of
`ẋ = A(t)x` on `I` (`IsLTVSolutionOn`) with `x(t₀) = x₀` is `x(t) = Φ(t, t₀)x₀` at every `t ∈ I`,
before and after `t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.5. -/
@[blueprint "thm:eq-stm-mulVec-of-isLTVSolutionOn"
  (title := "Zero-input response of an LTV system")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}), and let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$. If
    $x : \mathbb{R} \to \mathbb{R}^n$ is a solution of $\dot x = A(t)x$ on $I$
    (\cref{def:isLTVSolutionOn}) with $x(t_0) = x_0$, then
    \[
    x(t) = \Phi(t, t_0)x_0 \qquad \text{for all } t \in I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.5.
  -/)
  (proof := /-- Put $w(t) = \Phi(t, t_0)^{-1}x(t)$ for $t \in I$. It is continuous on $I$, and
    outside a set with finitely many points in every bounded interval (the exceptional set of
    $x$ and the discontinuities of $A$) its derivative is
    \[
    \dot w = -\Phi(t, t_0)^{-1}A(t)x(t) + \Phi(t, t_0)^{-1}A(t)x(t) = 0 .
    \]
    A continuous function on an interval whose derivative vanishes off such a set is constant,
    so $w(t) = w(t_0) = x_0$ on all of $I$, on both sides of $t_0$, and
    $x(t) = \Phi(t, t_0)x_0$. -/)]
theorem eq_stm_mulVec_of_isLTVSolutionOn (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn I A x)
    (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, x t = stm A t t₀ *ᵥ x₀ :=
  (ltv_zero_input I hI A hA t₀ ht₀ x₀).2 x hx hx₀

-- Properties of the state transition matrix: invertibility
/-- Let `A(·)` be piecewise continuous on an interval `I`. For all `t, s ∈ I` the state transition
matrix `Φ(t, s)` is invertible: `det Φ(t, s)` is a unit.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:isUnit-det-stm"
  (title := "The state transition matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For all $t, s \in I$,
    \[
    \det \Phi(t, s) \ne 0 ,
    \]
    that is, $\Phi(t, s)$ is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(iii).
  -/)
  (proof := /-- By \cref{thm:stm-mul-stm} with $r = t$, and
    $\Phi(t, t) = I$, $\Phi(t, s)\Phi(s, t) = I$. Taking determinants,
    $\det \Phi(t, s)\det \Phi(s, t) = 1$, so $\det \Phi(t, s) \ne 0$. -/)]
theorem isUnit_det_stm (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, IsUnit (stm A t s).det :=
  fun t ht s hs => (ltv_stm_props I hI A hA t ht s hs s hs).2.2.1

-- Properties of the state transition matrix: the inverse
/-- Let `A(·)` be piecewise continuous on an interval `I`. For all `t, s ∈ I`,
`Φ(t, s)⁻¹ = Φ(s, t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:inv-stm"
  (title := "Inverse of the state transition matrix")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For all $t, s \in I$,
    \[
    \Phi(t, s)^{-1} = \Phi(s, t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(iii).
  -/)
  (proof := /-- By \cref{thm:stm-mul-stm} with $r = t$, and
    $\Phi(t, t) = I$, $\Phi(t, s)\Phi(s, t) = I$. A right inverse of a
    square matrix is its inverse. -/)]
theorem inv_stm (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, (stm A t s)⁻¹ = stm A s t :=
  fun t ht s hs => (ltv_stm_props I hI A hA t ht s hs s hs).2.2.2.1

-- Properties of the state transition matrix: continuity in the second argument
/-- Let `A(·)` be piecewise continuous on an interval `I`. For every `t ∈ I` the function
`s ↦ Φ(t, s)` is continuous on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:continuousOn-stm-snd"
  (title := "The state transition matrix is continuous in its second argument")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). For every $t \in I$ the function $s \mapsto \Phi(t, s)$ is continuous
    on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(v).
  -/)
  (proof := /-- By \cref{thm:inv-stm}, $\Phi(t, s) = \Phi(s, t)^{-1}$ for $s \in I$. The
    function $s \mapsto \Phi(s, t)$ is continuous on $I$ (\cref{thm:stm-isLTVMatSolutionOn}) and
    invertible at every $s \in I$ (\cref{thm:isUnit-det-stm}), and matrix inversion is
    continuous on invertible matrices (cofactors divided by a nonzero determinant). -/)]
theorem continuousOn_stm_snd (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ContinuousOn (fun s' => stm A t s') I :=
  fun t ht => (ltv_stm_props I hI A hA t ht t ht t ht).2.2.2.2.2.1.1

-- Properties of the state transition matrix: derivative in the second argument
/-- Let `A(·)` be piecewise continuous on an interval `I` and `t, s ∈ I`. If `A` is continuous
within `I` at `s`, then `s' ↦ Φ(t, s')` has derivative `-Φ(t, s)A(s)` at `s` within `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.6. -/
@[blueprint "thm:hasDerivWithinAt-stm-snd"
  (title := "Derivative of the state transition matrix in its second argument")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), with state transition matrix $\Phi(t, \tau)$
    (\cref{def:stm}). Let $t, s \in I$, and suppose the restriction of $A$ to $I$ is continuous
    at $s$. Then the restriction of $s' \mapsto \Phi(t, s')$ to $I$ is differentiable at $s$
    (one-sided if $s$ is an endpoint of $I$), with
    \[
    \frac{\partial}{\partial s}\Phi(t, s) = -\Phi(t, s)A(s) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.6(v).
  -/)
  (proof := /-- By \cref{thm:inv-stm}, $\Phi(t, s') = \Phi(s', t)^{-1}$ for $s' \in I$. Since $A$ is
    continuous within $I$ at $s$, $s' \mapsto \Phi(s', t)$ has derivative $A(s)\Phi(s, t)$ at
    $s$ within $I$ (fundamental theorem of calculus applied to
    $\Phi(s', t) = I + \int_t^{s'} A(\sigma)\Phi(\sigma, t)\,d\sigma$), and the derivative of
    $X \mapsto X^{-1}$ at an invertible $X$ in the direction $H$ is $-X^{-1}HX^{-1}$. So the
    derivative is
    \[
    -\Phi(s, t)^{-1}A(s)\Phi(s, t)\Phi(s, t)^{-1} = -\Phi(t, s)A(s) . \qedhere
    \] -/)]
theorem hasDerivWithinAt_stm_snd (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, ContinuousWithinAt A I s →
      HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s :=
  fun t ht s hs => (ltv_stm_props I hI A hA t ht s hs s hs).2.2.2.2.2.1.2

-- Variation of constants: the formula is a solution
/-- Let `A(·)`, `B(·)` and `u` be piecewise continuous on an interval `I` containing `t₀`. For
every `x₀`, the variation-of-constants formula
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ` solves `ẋ = A(t)x + B(t)u` on `I ∩ [t₀, ∞)`
(`IsLTVForcedSolutionOn`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.7. -/
@[blueprint "thm:isLTVForcedSolutionOn-stm-mulVec-add-integral"
  (title := "Variation of constants: the formula is a solution")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the state transition matrix of
    $A$ (\cref{def:stm}), and let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$. Then
    \[
    x(t) = \Phi(t, t_0)x_0 + \int_{t_0}^t \Phi(t, \tau)B(\tau)u(\tau)\,d\tau
    \]
    is a solution of $\dot x = A(t)x + B(t)u$ on $I \cap [t_0, \infty)$
    (\cref{def:isLTVForcedSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.7.
  -/)
  (proof := /-- By \cref{thm:stm-mul-stm}, $\Phi(t, \tau) = \Phi(t, t_0)\Phi(t_0, \tau)$ for
    $t, \tau \in I$, so
    \[
    x(t) = \Phi(t, t_0)\Bigl(x_0 + \int_{t_0}^t h(\tau)\,d\tau\Bigr), \qquad
    h(\tau) = \Phi(t_0, \tau)B(\tau)u(\tau) .
    \]
    The function $h$ is piecewise continuous on $I$ (\cref{thm:continuousOn-stm-snd}), so its
    integral is continuous on $I$ and, by the fundamental theorem of calculus, has derivative
    $h(t)$ wherever $A$, $B$ and $u$ are continuous within $I$. There, by the product rule and
    $\frac{\partial}{\partial t}\Phi(t, t_0) = A(t)\Phi(t, t_0)$ (valid where $A$ is continuous
    within $I$), $\dot x(t) = A(t)x(t) + \Phi(t, t_0)\Phi(t_0, t)B(t)u(t)
    = A(t)x(t) + B(t)u(t)$. The
    discontinuities of $A$, $B$, $u$ in $I$ are finitely many in every bounded interval, and a
    solution on $I$ is a solution on $I \cap [t_0, \infty)$. -/)]
theorem isLTVForcedSolutionOn_stm_mulVec_add_integral (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u (fun t =>
      stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)) :=
  (ltv_variation_of_constants I hI A B u hA hB hu t₀ ht₀ x₀).1.1

-- Variation of constants: every solution is the formula
/-- Let `A(·)`, `B(·)` and `u` be piecewise continuous on an interval `I` containing `t₀`. Every
solution of `ẋ = A(t)x + B(t)u` on `I ∩ [t₀, ∞)` (`IsLTVForcedSolutionOn`) with `x(t₀) = x₀` is
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ` for every `t ∈ I` with `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.7. -/
@[blueprint "thm:eq-stm-mulVec-add-integral-of-isLTVForcedSolutionOn"
  (title := "Variation of constants")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the state transition matrix of
    $A$ (\cref{def:stm}), and let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$. If
    $x : \mathbb{R} \to \mathbb{R}^n$ is a solution of $\dot x = A(t)x + B(t)u$ on
    $I \cap [t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn}) with $x(t_0) = x_0$, then
    \[
    x(t) = \Phi(t, t_0)x_0 + \int_{t_0}^t \Phi(t, \tau)B(\tau)u(\tau)\,d\tau
    \qquad \text{for all } t \in I,\ t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.7.
  -/)
  (proof := /-- Let $x_f$ be the formula. By
    \cref{thm:isLTVForcedSolutionOn-stm-mulVec-add-integral} it is a solution on
    $I \cap [t_0, \infty)$, and $x_f(t_0) = \Phi(t_0, t_0)x_0 = x_0$. The difference
    $e = x - x_f$ is continuous on $I \cap [t_0, \infty)$ and,
    off the union of the two exceptional sets, has derivative
    $\dot e = A(t)x + B(t)u - A(t)x_f - B(t)u = A(t)e$; so it solves $\dot e = A(t)e$ on the
    interval $I \cap [t_0, \infty)$ (\cref{def:isLTVSolutionOn}), on which $A$ is still piecewise
    continuous, with $e(t_0) = 0$. By \cref{thm:eq-stm-mulVec-of-isLTVSolutionOn},
    $e(t) = \Phi(t, t_0)0 = 0$ there. -/)]
theorem eq_stm_mulVec_add_integral_of_isLTVForcedSolutionOn (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x)
    (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, t₀ ≤ t → x t = stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ) :=
  (ltv_variation_of_constants I hI A B u hA hB hu t₀ ht₀ x₀).2 x hx hx₀

-- Complete response of an LTV system: the output formula
/-- Let `A(·)`, `B(·)`, `C(·)`, `D(·)` and `u` be piecewise continuous on an interval `I`
containing `t₀`. If `x` solves `ẋ = A(t)x + B(t)u` on `I ∩ [t₀, ∞)` and `y = C(t)x + D(t)u` there,
then for every `t ∈ I` with `t ≥ t₀`,
`y(t) = C(t)Φ(t, t₀)x(t₀) + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ + D(t)u(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8. -/
@[blueprint "thm:output-eq-of-isLTVForcedSolutionOn"
  (title := "Complete response of an LTV system")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be
    piecewise continuous on $I$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the
    state transition matrix of $A$ (\cref{def:stm}), and let $t_0 \in I$. Let
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$, let
    $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of $\dot x = A(t)x + B(t)u$ on
    $I \cap [t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn}), and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = C(t)x(t) + D(t)u(t)$ for all $t \in I$,
    $t \ge t_0$. Then for all $t \in I$ with $t \ge t_0$
    \[
    y(t) = C(t)\Phi(t, t_0)x(t_0) + \int_{t_0}^t C(t)\Phi(t, \tau)B(\tau)u(\tau)\,d\tau
    + D(t)u(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8.
  -/)
  (proof := /-- By \cref{thm:eq-stm-mulVec-add-integral-of-isLTVForcedSolutionOn} with
    $x_0 = x(t_0)$,
    $x(t) = \Phi(t, t_0)x(t_0) + \int_{t_0}^t \Phi(t, \tau)B(\tau)u(\tau)\,d\tau$. Multiply by
    $C(t)$, move the constant matrix $C(t)$ inside the integral (the integrand is piecewise
    continuous, hence integrable, on $[t_0, t]$), and add $D(t)u(t)$. -/)]
theorem output_eq_of_isLTVForcedSolutionOn (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hu : IsPiecewiseContinuousOn I u) (hx : IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x)
    (hy : ∀ t ∈ I, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) :
    ∀ t ∈ I, t₀ ≤ t → y t = C t *ᵥ (stm A t t₀ *ᵥ x t₀) +
      (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t :=
  (ltv_response I hI A B C D hA hB hC hD t₀ ht₀).1 u x y hu hx hy

-- Complete response of an LTV system: the response map is linear
/-- Let `A(·)`, `B(·)`, `C(·)`, `D(·)` be piecewise continuous on an interval `I` containing `t₀`,
and let `𝒮(x₀, u)(t) = C(t)Φ(t, t₀)x₀ + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ + D(t)u(t)` be the
response map. For piecewise continuous inputs `u₁`, `u₂` and every `t ∈ I` with `t ≥ t₀`,
`𝒮(α₁x₁ + α₂x₂, α₁u₁ + α₂u₂)(t) = α₁𝒮(x₁, u₁)(t) + α₂𝒮(x₂, u₂)(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8. -/
@[blueprint "thm:ltv-response-superposition"
  (title := "An LTV system is linear")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be
    piecewise continuous on $I$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the
    state transition matrix of $A$ (\cref{def:stm}), let $t_0 \in I$, and let
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi(t, t_0)x_0
    + \int_{t_0}^t C(t)\Phi(t, \tau)B(\tau)u(\tau)\,d\tau + D(t)u(t)
    \]
    for $x_0 \in \mathbb{R}^n$ and $u : \mathbb{R} \to \mathbb{R}^m$. Let
    $\alpha_1, \alpha_2 \in \mathbb{R}$, $x_1, x_2 \in \mathbb{R}^n$, and let
    $u_1, u_2 : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$. Then for all
    $t \in I$ with $t \ge t_0$
    \[
    \mathcal S(\alpha_1x_1 + \alpha_2x_2,\ \alpha_1u_1 + \alpha_2u_2)(t)
    = \alpha_1\mathcal S(x_1, u_1)(t) + \alpha_2\mathcal S(x_2, u_2)(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8.
  -/)
  (proof := /-- The first and last terms of $\mathcal S$ are linear in $x_0$ and in $u(t)$. The
    integrands $\tau \mapsto C(t)\Phi(t, \tau)B(\tau)u_i(\tau)$ are piecewise continuous, hence
    integrable, on $[t_0, t] \subseteq I$ (\cref{thm:continuousOn-stm-snd}), so the integral of
    their combination is the same combination of their integrals. -/)]
theorem ltv_response_superposition (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : ℝ → Fin m → ℝ)
    (hu₁ : IsPiecewiseContinuousOn I u₁) (hu₂ : IsPiecewiseContinuousOn I u₂) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    ∀ t ∈ I, t₀ ≤ t →
      S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t :=
  (ltv_response I hI A B C D hA hB hC hD t₀ ht₀).2.1 α₁ α₂ x₁ x₂ u₁ u₂ hu₁ hu₂

-- Complete response of an LTV system: the zero-input response
/-- With the response map `𝒮(x₀, u)(t) = C(t)Φ(t, t₀)x₀ + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ +
D(t)u(t)`, the zero-input response is `𝒮(x₀, 0)(t) = C(t)Φ(t, t₀)x₀`, for every `x₀` and every
real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8. -/
@[blueprint "thm:ltv-response-zero-input"
  (title := "Zero-input response of an LTV system")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be
    piecewise continuous on $I$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the
    state transition matrix of $A$ (\cref{def:stm}), let $t_0 \in I$, and let
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi(t, t_0)x_0
    + \int_{t_0}^t C(t)\Phi(t, \tau)B(\tau)u(\tau)\,d\tau + D(t)u(t)
    \]
    for $x_0 \in \mathbb{R}^n$ and $u : \mathbb{R} \to \mathbb{R}^m$. Then for every
    $x_0 \in \mathbb{R}^n$ and every $t \in \mathbb{R}$
    \[
    \mathcal S(x_0, 0)(t) = C(t)\Phi(t, t_0)x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8.
  -/)
  (proof := /-- With $u = 0$ the integrand is $0$, so the integral is $0$, and
    $D(t)u(t) = 0$. -/)]
theorem ltv_response_zero_input (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) (t : ℝ) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    S x₀ 0 t = C t *ᵥ (stm A t t₀ *ᵥ x₀) :=
  (ltv_response I hI A B C D hA hB hC hD t₀ ht₀).2.2.1 x₀ t

-- Complete response of an LTV system: zero-input plus zero-state response
/-- With the response map `𝒮(x₀, u)(t) = C(t)Φ(t, t₀)x₀ + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ +
D(t)u(t)`, for a piecewise continuous input `u` and every `t ∈ I` with `t ≥ t₀`, the response is
the zero-input response plus the zero-state response: `𝒮(x₀, u)(t) = 𝒮(x₀, 0)(t) + 𝒮(0, u)(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8. -/
@[blueprint "thm:ltv-response-eq-zeroInput-add-zeroState"
  (title := "Zero-input plus zero-state response of an LTV system")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be
    piecewise continuous on $I$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi(t, \tau)$ be the
    state transition matrix of $A$ (\cref{def:stm}), let $t_0 \in I$, and let
    \[
    \mathcal S(x_0, u)(t) = C(t)\Phi(t, t_0)x_0
    + \int_{t_0}^t C(t)\Phi(t, \tau)B(\tau)u(\tau)\,d\tau + D(t)u(t)
    \]
    for $x_0 \in \mathbb{R}^n$ and $u : \mathbb{R} \to \mathbb{R}^m$. Let
    $x_0 \in \mathbb{R}^n$ and let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $I$. Then for all $t \in I$ with $t \ge t_0$
    \[
    \mathcal S(x_0, u)(t) = \mathcal S(x_0, 0)(t) + \mathcal S(0, u)(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8.
  -/)
  (proof := /-- $\mathcal S(x_0, 0)(t) = C(t)\Phi(t, t_0)x_0$
    (\cref{thm:ltv-response-zero-input}), and $\mathcal S(0, u)(t)$ is the integral term plus
    $D(t)u(t)$, since $\Phi(t, t_0)0 = 0$. Their sum is $\mathcal S(x_0, u)(t)$. -/)]
theorem ltv_response_eq_zeroInput_add_zeroState (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ)
    (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    ∀ t ∈ I, t₀ ≤ t → S x₀ u t = S x₀ 0 t + S 0 u t :=
  (ltv_response I hI A B C D hA hB hC hD t₀ ht₀).2.2.2 x₀ u hu

-- A discrete-time LTV system whose transition matrix is not shift-invariant
/-- For the scalar discrete-time system `x(t + 1) = (t + 1)x(t)` on `ℤ`, the transition matrix is
not shift-invariant: `Φ_d(2 + 1, 0 + 1) ≠ Φ_d(2, 0)` (the values are `6` and `2`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8 and Example 8.1. -/
@[blueprint "thm:dtSTM-factorial-shift-ne"
  (title := "A discrete-time transition matrix that is not shift-invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $A(t) = t + 1 \in \mathbb{R}^{1\times 1}$ for $t \in \mathbb{Z}$, with
    discrete-time state transition matrix $\Phi_d(t, \tau)$ (\cref{def:dtSTM}). Then
    \[
    \Phi_d(2 + 1, 0 + 1) \ne \Phi_d(2, 0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8 and Example~8.1.
  -/)
  (proof := /-- $\Phi_d(3, 1) = A(2)A(1) = 3 \cdot 2 = 6$ and
    $\Phi_d(2, 0) = A(1)A(0) = 2 \cdot 1 = 2$. -/)]
theorem dtSTM_factorial_shift_ne :
    let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
    dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 :=
  ltv_response_not_timeInvariant.1.1

-- A discrete-time LTV system that is not time-invariant
/-- For the scalar discrete-time system `x(t + 1) = (t + 1)x(t)` on `ℤ`, the zero-input response
map `𝒮(t₀, x₀, u)(t) = Φ_d(t, t₀)x₀` (no inputs) is not time-invariant (`IsTimeInvariantResponse`,
all initial states, input set `{0}`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8 and Example 8.1. -/
@[blueprint "thm:not-isTimeInvariantResponse-dtSTM-factorial"
  (title := "A discrete-time LTV system that is not time-invariant")
  (statement := /-- Let $A(t) = t + 1 \in \mathbb{R}^{1\times 1}$ for $t \in \mathbb{Z}$, with
    discrete-time state transition matrix $\Phi_d(t, \tau)$ (\cref{def:dtSTM}), and let
    $\mathcal S(t_0, x_0, u)(t) = \Phi_d(t, t_0)x_0$ be the zero-input response map of
    $x(t + 1) = A(t)x(t)$, for $t_0, t \in \mathbb{Z}$, $x_0 \in \mathbb{R}$ and inputs
    $u : \mathbb{Z} \to \mathbb{R}^0$. Then $\mathcal S$ is not time-invariant on
    $X_0 = \mathbb{R}$ and $\mathcal U = \{0\}$ (\cref{def:isTimeInvariantResponse}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8 and Example~8.1.
  -/)
  (proof := /-- Time-invariance with $t_0 = 0$, shift $T = 1$, $x_0 = 1$, $u = 0$ and $t = 2$
    would give $\Phi_d(2 + 1, 0 + 1) = \Phi_d(2, 0)$, contradicting
    \cref{thm:dtSTM-factorial-shift-ne}. -/)]
theorem not_isTimeInvariantResponse_dtSTM_factorial :
    let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
    let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 0 → ℝ) → ℤ → Fin 1 → ℝ := fun t₀ x₀ _ t =>
      dtSTM A t t₀ *ᵥ x₀
    ¬ IsTimeInvariantResponse Set.univ {0} S :=
  ltv_response_not_timeInvariant.1.2

-- A continuous-time LTV system whose transition matrix is not shift-invariant
/-- For `ẋ = A(t)x` with `A(t) = [0 1; 0 1/t]`, the state transition matrix is not shift-invariant:
`Φ(2 + 1, 1 + 1) ≠ Φ(2, 1)` (the values are `[1 5/4; 0 3/2]` and `[1 3/2; 0 2]`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8 and Example 8.9. -/
@[blueprint "thm:stm-triangular-shift-ne"
  (title := "A continuous-time transition matrix that is not shift-invariant")
  (latexEnv := "lemma")
  (statement := /-- Let
    \[
    A(t) = \begin{bmatrix} 0 & 1 \\ 0 & 1/t \end{bmatrix} \qquad (t \in \mathbb{R})
    \]
    (with $1/0 = 0$), with state transition matrix $\Phi(t, \tau)$ (\cref{def:stm}). Then
    \[
    \Phi(2 + 1, 1 + 1) \ne \Phi(2, 1) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8 and Example~8.9.
  -/)
  (proof := /-- For $t, \tau \ge 1$,
    $\Phi(t, \tau) = \begin{bmatrix} 1 & (t^2 - \tau^2)/(2\tau) \\ 0 & t/\tau \end{bmatrix}$
    (Example~8.9), so $\Phi(3, 2) = \begin{bmatrix} 1 & 5/4 \\ 0 & 3/2 \end{bmatrix}$ and
    $\Phi(2, 1) = \begin{bmatrix} 1 & 3/2 \\ 0 & 2 \end{bmatrix}$, whose $(2, 2)$ entries
    differ. -/)]
theorem stm_triangular_shift_ne :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    stm A (2 + 1) (1 + 1) ≠ stm A 2 1 :=
  ltv_response_not_timeInvariant.2.1

-- A continuous-time LTV system that is not time-invariant
/-- For `ẋ = A(t)x` with `A(t) = [0 1; 0 1/t]`, the zero-input response map
`𝒮(t₀, x₀, u)(t) = Φ(t, t₀)x₀` (no inputs) is not time-invariant (`IsTimeInvariantResponse`, all
initial states, input set `{0}`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.8 and Example 8.9. -/
@[blueprint "thm:not-isTimeInvariantResponse-stm-triangular"
  (title := "A continuous-time LTV system that is not time-invariant")
  (statement := /-- Let
    \[
    A(t) = \begin{bmatrix} 0 & 1 \\ 0 & 1/t \end{bmatrix} \qquad (t \in \mathbb{R})
    \]
    (with $1/0 = 0$), with state transition matrix $\Phi(t, \tau)$ (\cref{def:stm}), and let
    $\mathcal S(t_0, x_0, u)(t) = \Phi(t, t_0)x_0$ be the zero-input response map of
    $\dot x = A(t)x$, for $t_0, t \in \mathbb{R}$, $x_0 \in \mathbb{R}^2$ and inputs
    $u : \mathbb{R} \to \mathbb{R}^0$. Then $\mathcal S$ is not time-invariant on
    $X_0 = \mathbb{R}^2$ and $\mathcal U = \{0\}$ (\cref{def:isTimeInvariantResponse}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.8 and Example~8.9.
  -/)
  (proof := /-- Time-invariance with $t_0 = 1$, shift $T = 1$, $x_0 = (0, 1)$, $u = 0$ and
    $t = 2$ would give $\Phi(3, 2)x_0 = \Phi(2, 1)x_0$. By the values in
    \cref{thm:stm-triangular-shift-ne}, the second entries are $3/2$ and $2$. -/)]
theorem not_isTimeInvariantResponse_stm_triangular :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    let S : ℝ → (Fin 2 → ℝ) → (ℝ → Fin 0 → ℝ) → ℝ → Fin 2 → ℝ := fun t₀ x₀ _ t =>
      stm A t t₀ *ᵥ x₀
    ¬ IsTimeInvariantResponse Set.univ {0} S :=
  ltv_response_not_timeInvariant.2.2

-- Time-varying change of state variables: z = P(t)x solves the new equation
/-- Let `P(t)` be continuous and invertible on an interval `I`, with derivative `Ṗ = P'` off a set
with finitely many points in every bounded interval, `P'` piecewise continuous. If `x` solves
`ẋ = A(t)x + B(t)u` on `I` (with `y = C(t)x + D(t)u` on `I` and `x(t₀) = x₀`), then `z = P(t)x`
solves `ż = Â(t)z + B̂(t)u` on `I`, where `Â = ṖP⁻¹ + PAP⁻¹` and `B̂ = PB`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:isLTVForcedSolutionOn-mulVec-of-changeOfVariables"
  (title := "Time-varying change of state variables: $z = P(t)x$ solves the new equation")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Write
    \[
    \hat A(t) = P'(t)P(t)^{-1} + P(t)A(t)P(t)^{-1}, \qquad \hat B(t) = P(t)B(t) .
    \]
    Let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$, let $x : \mathbb{R} \to \mathbb{R}^n$ be a
    solution of $\dot x = A(t)x + B(t)u$ on $I$ (\cref{def:isLTVForcedSolutionOn}) with
    $x(t_0) = x_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = C(t)x(t) + D(t)u(t)$ for all $t \in I$. Then $z(t) = P(t)x(t)$ is a solution of
    $\dot z = \hat A(t)z + \hat B(t)u$ on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- $z = Px$ is continuous on $I$. Off the union of $E$ and the exceptional set of
    $x$, which still has finitely many points in every bounded interval, the product rule gives
    \[
    \dot z = P'x + P\dot x = P'P^{-1}z + P\bigl(AP^{-1}z + Bu\bigr)
    = \hat Az + \hat Bu ,
    \]
    using $x = P^{-1}z$. -/)]
theorem isLTVForcedSolutionOn_mulVec_of_changeOfVariables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hx : IsLTVForcedSolutionOn I A B u x) (hy : ∀ t ∈ I, y t = C t *ᵥ x t + D t *ᵥ u t)
    (hx₀ : x t₀ = x₀) :
    IsLTVForcedSolutionOn I (fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹)
      (fun t => P t * B t) u (fun t => P t *ᵥ x t) :=
  ((ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).1 x₀ x y hx hy hx₀).1

-- Time-varying change of state variables: the output in the new coordinates
/-- With `P` as in `isLTVForcedSolutionOn_mulVec_of_changeOfVariables`: if `x` solves
`ẋ = A(t)x + B(t)u` on `I`, `x(t₀) = x₀`, and `y = C(t)x + D(t)u` on `I`, then
`y = Ĉ(t)z + D(t)u` on `I` for `z = P(t)x`, where `Ĉ = CP⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:output-eq-mulVec-of-changeOfVariables"
  (title := "Time-varying change of state variables: the output equation")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$, let
    $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of $\dot x = A(t)x + B(t)u$ on $I$
    (\cref{def:isLTVForcedSolutionOn}) with $x(t_0) = x_0$, and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = C(t)x(t) + D(t)u(t)$ for all $t \in I$.
    Then for all $t \in I$
    \[
    y(t) = \hat C(t)\bigl(P(t)x(t)\bigr) + D(t)u(t), \qquad \hat C(t) = C(t)P(t)^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- $C(t)P(t)^{-1}P(t)x(t) = C(t)x(t)$ since $P(t)$ is invertible. -/)]
theorem output_eq_mulVec_of_changeOfVariables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hx : IsLTVForcedSolutionOn I A B u x) (hy : ∀ t ∈ I, y t = C t *ᵥ x t + D t *ᵥ u t)
    (hx₀ : x t₀ = x₀) :
    ∀ t ∈ I, y t = (C t * (P t)⁻¹) *ᵥ (P t *ᵥ x t) + D t *ᵥ u t :=
  ((ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).1 x₀ x y hx hy hx₀).2.1

-- Time-varying change of state variables: back to the original equation
/-- With `P` as in `isLTVForcedSolutionOn_mulVec_of_changeOfVariables`: if `z` solves
`ż = Â(t)z + B̂(t)u` on `I` (with `y = Ĉ(t)z + D(t)u` on `I` and `z(t₀) = P(t₀)x₀`), where
`Â = ṖP⁻¹ + PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, then `x = P(t)⁻¹z` solves `ẋ = A(t)x + B(t)u` on `I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:isLTVForcedSolutionOn-inv-mulVec-of-changeOfVariables"
  (title := "Time-varying change of state variables: the converse")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Write
    \[
    \hat A(t) = P'(t)P(t)^{-1} + P(t)A(t)P(t)^{-1}, \qquad \hat B(t) = P(t)B(t), \qquad
    \hat C(t) = C(t)P(t)^{-1} .
    \]
    Let $t_0 \in I$ and $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a
    solution of $\dot z = \hat A(t)z + \hat B(t)u$ on $I$ (\cref{def:isLTVForcedSolutionOn}) with
    $z(t_0) = P(t_0)x_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat C(t)z(t) + D(t)u(t)$ for all $t \in I$. Then $x(t) = P(t)^{-1}z(t)$ is a
    solution of $\dot x = A(t)x + B(t)u$ on $I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- $P^{-1}$ is continuous on $I$ (inversion is continuous on invertible matrices),
    and off $E$ it has derivative $-P^{-1}P'P^{-1}$. Off the union of $E$ and the exceptional
    set of $z$, the product rule gives
    \[
    \dot x = -P^{-1}P'P^{-1}z + P^{-1}\bigl((P'P^{-1} + PAP^{-1})z + PBu\bigr)
    = AP^{-1}z + Bu = Ax + Bu . \qedhere
    \] -/)]
theorem isLTVForcedSolutionOn_inv_mulVec_of_changeOfVariables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hz : IsLTVForcedSolutionOn I (fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹)
      (fun t => P t * B t) u z)
    (hy : ∀ t ∈ I, y t = (C t * (P t)⁻¹) *ᵥ z t + D t *ᵥ u t) (hz₀ : z t₀ = P t₀ *ᵥ x₀) :
    IsLTVForcedSolutionOn I A B u (fun t => (P t)⁻¹ *ᵥ z t) :=
  ((ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).2.1 x₀ z y hz hy hz₀).1

-- Time-varying change of state variables: the output in the original coordinates
/-- With `P` as in `isLTVForcedSolutionOn_mulVec_of_changeOfVariables`: if `z` solves
`ż = Â(t)z + B̂(t)u` on `I`, `z(t₀) = P(t₀)x₀`, and `y = Ĉ(t)z + D(t)u` on `I`, then
`y = C(t)x + D(t)u` on `I` for `x = P(t)⁻¹z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:output-eq-inv-mulVec-of-changeOfVariables"
  (title := "Time-varying change of state variables: the output equation of the converse")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Write $\hat A$, $\hat B$, $\hat C$ as in
    \cref{thm:isLTVForcedSolutionOn-inv-mulVec-of-changeOfVariables}. Let $t_0 \in I$ and
    $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot z = \hat A(t)z + \hat B(t)u$ on $I$ (\cref{def:isLTVForcedSolutionOn}) with
    $z(t_0) = P(t_0)x_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat C(t)z(t) + D(t)u(t)$ for all $t \in I$. Then for all $t \in I$
    \[
    y(t) = C(t)\bigl(P(t)^{-1}z(t)\bigr) + D(t)u(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- $\hat C(t)z(t) = C(t)P(t)^{-1}z(t)$ by associativity of matrix
    multiplication. -/)]
theorem output_eq_inv_mulVec_of_changeOfVariables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hz : IsLTVForcedSolutionOn I (fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹)
      (fun t => P t * B t) u z)
    (hy : ∀ t ∈ I, y t = (C t * (P t)⁻¹) *ᵥ z t + D t *ᵥ u t) (hz₀ : z t₀ = P t₀ *ᵥ x₀) :
    ∀ t ∈ I, y t = C t *ᵥ ((P t)⁻¹ *ᵥ z t) + D t *ᵥ u t :=
  ((ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).2.1 x₀ z y hz hy hz₀).2.1

-- Time-varying change of state variables: the initial state of the converse
/-- With `P` as in `isLTVForcedSolutionOn_mulVec_of_changeOfVariables`: if `z` solves
`ż = Â(t)z + B̂(t)u` on `I` with `z(t₀) = P(t₀)x₀` (and `y = Ĉ(t)z + D(t)u` on `I`), then
`x = P(t)⁻¹z` starts at `x(t₀) = P(t₀)⁻¹z(t₀) = x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:inv-mulVec-eq-of-changeOfVariables"
  (title := "Time-varying change of state variables: the initial state of the converse")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Write $\hat A$, $\hat B$, $\hat C$ as in
    \cref{thm:isLTVForcedSolutionOn-inv-mulVec-of-changeOfVariables}. Let $t_0 \in I$ and
    $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot z = \hat A(t)z + \hat B(t)u$ on $I$ (\cref{def:isLTVForcedSolutionOn}) with
    $z(t_0) = P(t_0)x_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat C(t)z(t) + D(t)u(t)$ for all $t \in I$. Then
    \[
    P(t_0)^{-1}z(t_0) = x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- $P(t_0)^{-1}z(t_0) = P(t_0)^{-1}P(t_0)x_0 = x_0$, since $P(t_0)$ is
    invertible. -/)]
theorem inv_mulVec_eq_of_changeOfVariables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ)
    (hz : IsLTVForcedSolutionOn I (fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹)
      (fun t => P t * B t) u z)
    (hy : ∀ t ∈ I, y t = (C t * (P t)⁻¹) *ᵥ z t + D t *ᵥ u t) (hz₀ : z t₀ = P t₀ *ᵥ x₀) :
    (P t₀)⁻¹ *ᵥ z t₀ = x₀ :=
  ((ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).2.1 x₀ z y hz hy hz₀).2.2

-- Time-varying change of state variables: the response map is unchanged
/-- With `P` as in `isLTVForcedSolutionOn_mulVec_of_changeOfVariables` and `Â = ṖP⁻¹ + PAP⁻¹`,
`B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`, the response maps agree once initial states are matched by
`z₀ = P(t₀)x₀`: `𝒮̂(t₀, P(t₀)x₀, u)(t) = 𝒮(t₀, x₀, u)(t)` for every `x₀` and every `t ∈ I` with
`t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.5. -/
@[blueprint "thm:ltv-response-changeOfVariables-eq"
  (title := "Time-varying change of state variables: the response map is unchanged")
  (latexEnv := "lemma")
  (statement := /-- Let $I \subseteq \mathbb{R}$ be an interval, and let
    $A : \mathbb{R} \to \mathbb{R}^{n\times n}$, $B : \mathbb{R} \to \mathbb{R}^{n\times m}$,
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ and
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $I$
    (\cref{def:isPiecewiseContinuousOn}). Let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    with $P$ continuous on $I$, $P(t)$ invertible for every $t \in I$, and $P'$ piecewise
    continuous on $I$, and let $E \subseteq \mathbb{R}$ have finitely many points in every
    bounded interval, such that at every $t \in I \setminus E$ the restriction of $P$ to $I$ is
    differentiable with $\dot P(t) = P'(t)$. Write
    \[
    \hat A(t) = P'(t)P(t)^{-1} + P(t)A(t)P(t)^{-1}, \qquad \hat B(t) = P(t)B(t), \qquad
    \hat C(t) = C(t)P(t)^{-1} ,
    \]
    and let $\Phi$ and $\hat\Phi$ be the state transition matrices of $A$ and $\hat A$
    (\cref{def:stm}). Let $t_0 \in I$. Then for every $x_0 \in \mathbb{R}^n$ and every
    $t \in I$ with $t \ge t_0$
    \[
    \begin{aligned}
    &\hat C(t)\hat\Phi(t, t_0)P(t_0)x_0
      + \int_{t_0}^t \hat C(t)\hat\Phi(t, \tau)\hat B(\tau)u(\tau)\,d\tau + D(t)u(t) \\
    &\qquad = C(t)\Phi(t, t_0)x_0
      + \int_{t_0}^t C(t)\Phi(t, \tau)B(\tau)u(\tau)\,d\tau + D(t)u(t) ,
    \end{aligned}
    \]
    that is, $\hat{\mathcal S}(t_0, P(t_0)x_0, u)(t) = \mathcal S(t_0, x_0, u)(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.5.
  -/)
  (proof := /-- By \cref{thm:stm-change-of-variables},
    $\hat\Phi(t, \tau) = P(t)\Phi(t, \tau)P(\tau)^{-1}$ for $t, \tau \in I$. Hence
    $\hat C(t)\hat\Phi(t, \tau)P(\tau) = C(t)P(t)^{-1}P(t)\Phi(t, \tau)P(\tau)^{-1}P(\tau)
    = C(t)\Phi(t, \tau)$. Apply this with $\tau = t_0$ to the first term, and with
    $\tau \in [t_0, t] \subseteq I$ to the integrand (note
    $\hat B(\tau)u(\tau) = P(\tau)B(\tau)u(\tau)$); the feedthrough terms are equal. -/)]
theorem ltv_response_changeOfVariables_eq (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u)
    (x₀ : Fin n → ℝ) :
    let Ah : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹
    let Bh : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t => P t * B t
    let Ch : ℝ → Matrix (Fin p) (Fin n) ℝ := fun t => C t * (P t)⁻¹
    ∀ t ∈ I, t₀ ≤ t →
      Ch t *ᵥ (stm Ah t t₀ *ᵥ (P t₀ *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) + D t *ᵥ u t =
        C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
          D t *ᵥ u t :=
  (ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀ ht₀ u
    hu).2.2 x₀

/-! ## The chapter 8 results (lane D), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Shift invariance of the state transition matrix
/-- If `ẋ = A(t)x` is `T`-periodic, then shifting both arguments of the state transition matrix
by the period changes nothing: `Φ(t + T, τ + T) = Φ(t, τ)` for all real `t, τ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 8.2. -/
@[blueprint "thm:stm-add-add-of-isPeriodicLTV"
  (title := "Shift invariance of Φ")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}), with state
    transition matrix $\Phi$ (\cref{def:stm}). Then
    \[
    \Phi(t + T, \tau + T) = \Phi(t, \tau) \qquad \text{for all } t, \tau \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~8.2.
  -/)
  (proof := /-- Fix $\tau$ and put $Y(t) = \Phi(t + T, \tau + T)$. Wherever $A$ is continuous,
    $\dot Y(t) = A(t + T)\Phi(t + T, \tau + T) = A(t)Y(t)$, so $Y$ solves $\dot X = A(t)X$ on
    $\mathbb{R}$, and $Y(\tau) = \Phi(\tau + T, \tau + T) = I$. Every matrix solution satisfies
    $Y(t) = \Phi(t, \tau)Y(\tau)$, hence $Y(t) = \Phi(t, \tau)$. -/)]
theorem stm_add_add_of_isPeriodicLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ t τ : ℝ, stm A (t + T) (τ + T) = stm A t τ :=
  (stm_periodic_shift A T hA).1

-- Advancing by whole periods
/-- If `ẋ = A(t)x` is `T`-periodic, then advancing the first argument of the state transition
matrix by `k` periods multiplies it by the `k`-th power of the one-period matrix:
`Φ(t + kT, τ) = Φ(t, τ)Φ(τ + T, τ)ᵏ` for all real `t, τ` and `k = 0, 1, 2, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 8.2. -/
@[blueprint "thm:stm-add-nat-mul-of-isPeriodicLTV"
  (title := "Advancing Φ by whole periods")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}), with state
    transition matrix $\Phi$ (\cref{def:stm}). Then
    \[
    \Phi(t + kT, \tau) = \Phi(t, \tau)\,\Phi(\tau + T, \tau)^k
    \qquad \text{for all } t, \tau \in \mathbb{R} \text{ and } k = 0, 1, 2, \dots .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~8.2.
  -/)
  (proof := /-- Induction on $k$; the case $k = 0$ is trivial. For the step, write
    $t + (k+1)T = (t + T) + kT$ and use the induction hypothesis at $t + T$, then the composition
    law and the shift invariance $\Phi(t + T, \tau + T) = \Phi(t, \tau)$
    (\cref{thm:stm-add-add-of-isPeriodicLTV}):
    \[
    \Phi(t + T, \tau) = \Phi(t + T, \tau + T)\,\Phi(\tau + T, \tau)
    = \Phi(t, \tau)\,\Phi(\tau + T, \tau) .
    \]
    -/)]
theorem stm_add_nat_mul_of_isPeriodicLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ (t τ : ℝ) (k : ℕ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k :=
  (stm_periodic_shift A T hA).2.1

-- Sampling a periodic solution once per period
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then every solution on `ℝ`
satisfies `x(kT) = Mᵏx(0)` for `k = 0, 1, 2, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 8.2. -/
@[blueprint "thm:ltvSolution-nat-mul-eq-monodromy-pow-mulVec"
  (title := "A periodic solution sampled once per period")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $x : \mathbb{R} \to \mathbb{R}^n$ be a
    solution of $\dot x = A(t)x$ on $\mathbb{R}$ (\cref{def:isLTVSolutionOn}). Then
    \[
    x(kT) = M^k x(0) \qquad (k = 0, 1, 2, \dots) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~8.2.
  -/)
  (proof := /-- Every solution satisfies $x(kT) = \Phi(kT, 0)x(0)$, and with $t = \tau = 0$
    \cref{thm:stm-add-nat-mul-of-isPeriodicLTV} gives
    $\Phi(kT, 0) = \Phi(0, 0)\Phi(T, 0)^k = M^k$. -/)]
theorem ltvSolution_nat_mul_eq_monodromy_pow_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x →
      ∀ k : ℕ, x (k * T) = monodromy A T ^ k *ᵥ x 0 :=
  (stm_periodic_shift A T hA).2.2

-- The one-period matrix from τ is similar to the monodromy matrix
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then for every real `τ` the
one-period matrix from `τ` is similar to `M`: `Φ(τ + T, τ) = Φ(τ, 0)MΦ(τ, 0)⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:stm-add-period-eq-conj-monodromy"
  (title := "The one-period matrix is similar to the monodromy matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}). Then
    \[
    \Phi(\tau + T, \tau) = \Phi(\tau, 0)\,M\,\Phi(\tau, 0)^{-1}
    \qquad \text{for all } \tau \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- $\Phi(\tau, 0)^{-1} = \Phi(0, \tau)$. By the composition law and shift
    invariance (\cref{thm:stm-add-add-of-isPeriodicLTV}),
    \[
    \Phi(\tau + T, \tau) = \Phi(\tau + T, T)\,\Phi(T, 0)\,\Phi(0, \tau)
    = \Phi(\tau, 0)\,M\,\Phi(\tau, 0)^{-1} .
    \]
    -/)]
theorem stm_add_period_eq_conj_monodromy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ τ : ℝ, stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ :=
  fun τ => ((floquet_multipliers A T hA).1 τ).2.1

-- The one-period matrix has the multipliers as eigenvalues, with multiplicity
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then for every real `τ` the
one-period matrix `Φ(τ + T, τ)` has the same characteristic polynomial as `M` (both read as
complex matrices): its eigenvalues are the Floquet multipliers, with multiplicity.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:charpoly-complexify-stm-add-period"
  (title := "The one-period matrix has the multipliers as eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}). For every $\tau \in \mathbb{R}$, the matrices
    $\Phi(\tau + T, \tau)$ and $M$, viewed as complex matrices (\cref{def:matrix-complexify}),
    have the same characteristic polynomial.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- By \cref{thm:stm-add-period-eq-conj-monodromy},
    $\Phi(\tau + T, \tau) = PMP^{-1}$ with $P = \Phi(\tau, 0)$ invertible, and complexification
    respects products. Similar matrices have the same characteristic polynomial:
    $\chi_{PMP^{-1}} = \chi_{MP^{-1}P} = \chi_M$. -/)]
theorem charpoly_complexify_stm_add_period (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ τ : ℝ, (complexify (stm A (τ + T) τ)).charpoly = (complexify (monodromy A T)).charpoly :=
  fun τ => ((floquet_multipliers A T hA).1 τ).2.2.1

-- The one-period matrix has the multipliers as eigenvalues, as a set
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then for every real `τ` the
one-period matrix has the same spectrum as `M`: `σ(Φ(τ + T, τ)) = σ(M)` (both read as complex
matrices). The Floquet multipliers do not depend on the starting time `τ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:spectrum-complexify-stm-add-period"
  (title := "The multipliers do not depend on the starting time")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}). For every $\tau \in \mathbb{R}$, viewing real
    matrices as complex ones (\cref{def:matrix-complexify}),
    \[
    \sigma\bigl(\Phi(\tau + T, \tau)\bigr) = \sigma(M) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- The spectrum of a complex matrix is the set of roots of its characteristic
    polynomial, and the two characteristic polynomials agree by
    \cref{thm:charpoly-complexify-stm-add-period}. -/)]
theorem spectrum_complexify_stm_add_period (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    ∀ τ : ℝ, spectrum ℂ (complexify (stm A (τ + T) τ)) = spectrum ℂ (complexify (monodromy A T)) :=
  fun τ => ((floquet_multipliers A T hA).1 τ).2.2.2

-- The product of the multipliers is det M
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, and `μ₁, …, μₙ` are the Floquet
multipliers listed with multiplicity (the characteristic polynomial of `M`, read over `ℂ`, is
`∏ (X - μᵢ)`), then `μ₁μ₂⋯μₙ = det M`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:prod-eq-det-monodromy"
  (title := "The product of the multipliers is det M")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $\mu_1, \dots, \mu_n \in \mathbb{C}$
    satisfy
    \[
    \chi_M(s) = \prod_{i=1}^n (s - \mu_i) ,
    \]
    where $\chi_M$ is the characteristic polynomial of $M$ viewed as a complex matrix
    (\cref{def:matrix-complexify}). Then
    \[
    \mu_1\mu_2\cdots\mu_n = \det M .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- The determinant of the complexification is $\det M$, and
    $\det M = (-1)^n\chi_M(0) = (-1)^n\prod_i (-\mu_i) = \prod_i \mu_i$. -/)]
theorem prod_eq_det_monodromy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (mu : Fin n → ℂ)
    (hmu : (complexify (monodromy A T)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    ∏ i, mu i = ((monodromy A T).det : ℂ) :=
  ((floquet_multipliers A T hA).2 mu hmu).1

-- Liouville's formula for the monodromy matrix
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then
`det M = exp(∫₀ᵀ tr A(s) ds)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:det-monodromy-eq-exp"
  (title := "Determinant of the monodromy matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}). Then
    \[
    \det M = \exp\Bigl(\int_0^T \operatorname{tr} A(s)\,ds\Bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- $M = \Phi(T, 0)$, and Liouville's formula
    $\det \Phi(t, s) = \exp\bigl(\int_s^t \operatorname{tr} A(\sigma)\,d\sigma\bigr)$ holds for
    every piecewise continuous $A$ on $\mathbb{R}$. -/)]
theorem det_monodromy_eq_exp (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) := by
  obtain ⟨-, hApc, -⟩ := hA
  exact det_stm_eq_exp Set.ordConnected_univ hApc (Set.mem_univ T) (Set.mem_univ 0)

-- The monodromy matrix is invertible
/-- If `ẋ = A(t)x` is `T`-periodic with monodromy matrix `M`, then `det M ≠ 0`: no Floquet
multiplier is zero.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 8.6. -/
@[blueprint "thm:det-monodromy-ne-zero"
  (title := "The monodromy matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}). Then $\det M \ne 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~8.6.
  -/)
  (proof := /-- $\det M = \exp\bigl(\int_0^T \operatorname{tr} A(s)\,ds\bigr) > 0$ by
    \cref{thm:det-monodromy-eq-exp}. -/)]
theorem det_monodromy_ne_zero (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) :
    (monodromy A T).det ≠ 0 := by
  rw [det_monodromy_eq_exp A T hA]
  exact (Real.exp_pos _).ne'

-- Floquet: the factorization Φ(t, 0) = Q(t)e^{Rt}
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. With `Q(t) = Φ(t, 0)e^{-Rt}`, the state transition matrix factors as
`Φ(t, 0) = Q(t)e^{Rt}` for every real `t` (read over `ℂ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-stm-eq-mul-exp"
  (title := "Floquet factorization of Φ")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then
    \[
    \Phi(t, 0) = Q(t)\,e^{Rt} \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- $Q(t)e^{Rt} = \Phi(t, 0)e^{-Rt}e^{Rt} = \Phi(t, 0)$, since $-Rt$ and $Rt$
    commute and so $e^{-Rt}e^{Rt} = e^{0} = I$. -/)]
theorem floquet_stm_eq_mul_exp (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    ∀ t : ℝ, complexify (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R) :=
  (floquet A T hA R hR).1

-- Floquet: Q is periodic
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. Then `Q(t) = Φ(t, 0)e^{-Rt}` is `T`-periodic: `Q(t + T) = Q(t)` for every
real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-periodic"
  (title := "Floquet: Q is periodic")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then
    \[
    Q(t + T) = Q(t) \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- By the composition law and shift invariance
    (\cref{thm:stm-add-add-of-isPeriodicLTV}),
    $\Phi(t + T, 0) = \Phi(t + T, T)\Phi(T, 0) = \Phi(t, 0)M$, and $e^{-R(t+T)} = e^{-RT}e^{-Rt}$
    because $RT$ and $Rt$ commute. Hence
    \[
    Q(t + T) = \Phi(t, 0)\,M\,e^{-RT}e^{-Rt} = \Phi(t, 0)\,e^{RT}e^{-RT}e^{-Rt} = Q(t) .
    \]
    -/)]
theorem floquet_periodic (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    ∀ t : ℝ, Q (t + T) = Q t :=
  (floquet A T hA R hR).2.1

-- Floquet: Q is continuous
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. Then `Q(t) = Φ(t, 0)e^{-Rt}` is continuous on `ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-continuous"
  (title := "Floquet: Q is continuous")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Then $Q(t) = \Phi(t, 0)e^{-Rt}$ is continuous on
    $\mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- $t \mapsto \Phi(t, 0)$ is continuous (it solves $\dot X = A(t)X$ on
    $\mathbb{R}$), complexification is continuous, and $t \mapsto e^{-Rt}$ is continuous; the
    product of continuous matrix functions is continuous. -/)]
theorem floquet_continuous (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    Continuous Q :=
  (floquet A T hA R hR).2.2.1

-- Floquet: Q is invertible
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. Then `Q(t) = Φ(t, 0)e^{-Rt}` is invertible for every real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-isUnit-det"
  (title := "Floquet: Q is invertible")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then $\det Q(t)$ is
    invertible, that is $\det Q(t) \ne 0$, for every $t \in \mathbb{R}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- $\det Q(t) = \det \Phi(t, 0)\,\det e^{-Rt}$. The first factor is
    $\exp\bigl(\int_0^t \operatorname{tr} A(s)\,ds\bigr) \ne 0$ by Liouville's formula, and
    $e^{-Rt}$ is invertible with inverse $e^{Rt}$. -/)]
theorem floquet_isUnit_det (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    ∀ t : ℝ, IsUnit (Q t).det :=
  (floquet A T hA R hR).2.2.2.1

-- Floquet: Q(0) = I
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. Then `Q(t) = Φ(t, 0)e^{-Rt}` satisfies `Q(0) = I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-zero"
  (title := "Floquet: Q(0) = I")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then $Q(0) = I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- $Q(0) = \Phi(0, 0)e^{0} = I \cdot I = I$. -/)]
theorem floquet_zero (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    Q 0 = 1 :=
  (floquet A T hA R hR).2.2.2.2.1

-- Floquet: the eigenvalues of R are Floquet exponents
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. Then every eigenvalue `ρ` of `R` is a Floquet exponent: `e^{ρT}` is an
eigenvalue of `M` (a Floquet multiplier).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-exp-mem-spectrum"
  (title := "Floquet: the eigenvalues of R are Floquet exponents")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where $M$ is viewed as a complex matrix (\cref{def:matrix-complexify}). Then
    \[
    \rho \in \sigma(R) \implies e^{\rho T} \in \sigma(M) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- If $\rho \in \sigma(R)$ then $\rho T \in \sigma(TR)$, and by the spectral mapping
    theorem for the exponential $e^{\rho T} \in \sigma(e^{RT}) = \sigma(M)$. -/)]
theorem floquet_exp_mem_spectrum (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    ∀ ρ ∈ spectrum ℂ R, Complex.exp (ρ * T) ∈ spectrum ℂ (complexify (monodromy A T)) :=
  (floquet A T hA R hR).2.2.2.2.2.1

-- Floquet: every solution is a periodic modulation of an LTI solution
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. With `Q(t) = Φ(t, 0)e^{-Rt}`, every solution on `ℝ` is
`x(t) = Q(t)e^{Rt}x(0)` for every real `t` (read in `ℂⁿ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.10. -/
@[blueprint "thm:floquet-ltvSolution-eq"
  (title := "Floquet form of the solutions")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices and vectors are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then every solution
    $x : \mathbb{R} \to \mathbb{R}^n$ of $\dot x = A(t)x$ on $\mathbb{R}$
    (\cref{def:isLTVSolutionOn}) satisfies, in $\mathbb{C}^n$,
    \[
    x(t) = Q(t)\,e^{Rt}x(0) \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.10.
  -/)
  (proof := /-- Every solution satisfies $x(t) = \Phi(t, 0)x(0)$, and
    $\Phi(t, 0) = Q(t)e^{Rt}$ by \cref{thm:floquet-stm-eq-mul-exp}. -/)]
theorem floquet_ltvSolution_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) :=
  (floquet A T hA R hR).2.2.2.2.2.2

-- Periodic systems are reducible: Q⁻¹ is a Lyapunov transformation
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. With `Q(t) = Φ(t, 0)e^{-Rt}`, the change of coordinates `z = Q(t)⁻¹x` is a
Lyapunov transformation on `ℝ` (with complex entries in general).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 8.1. -/
@[blueprint "thm:isLyapunovTransformation-floquet-inv"
  (title := "Q⁻¹ is a Lyapunov transformation")
  (latexEnv := "corollary")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Then
    $t \mapsto Q(t)^{-1}$ is a Lyapunov transformation on $\mathbb{R}$
    (\cref{def:isLyapunovTransformation}), with complex entries.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~8.1.
  -/)
  (proof := /-- $P = Q^{-1}$ equals $e^{Rt}\Phi(0, t)$, a product of continuous invertible
    matrix functions. $Q$ is continuous, $T$-periodic and invertible
    (\cref{thm:floquet-continuous}, \cref{thm:floquet-periodic}, \cref{thm:floquet-isUnit-det}),
    so $Q$ and $Q^{-1}$ are bounded on $\mathbb{R}$: their values on $\mathbb{R}$ are their values
    on the compact interval $[0, T]$. Wherever $A$ is continuous,
    $\dot P = RQ^{-1} - Q^{-1}A(t)$, which is bounded because $R$ is constant, $Q^{-1}$ is
    bounded, and the periodic piecewise continuous $A$ is bounded. The points where $A$ is not
    continuous are finitely many in every bounded interval. -/)]
theorem isLyapunovTransformation_floquet_inv (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    IsLyapunovTransformation Set.univ (fun t => (Q t)⁻¹) :=
  (floquet_reducible A T hA R hR).1

-- Periodic systems are reducible: in the new coordinates ż = Rz
/-- Let `ẋ = A(t)x` be `T`-periodic with monodromy matrix `M`, and let `R` be a complex matrix
with `e^{RT} = M`. With `Q(t) = Φ(t, 0)e^{-Rt}`, for every solution `x` on `ℝ` the new state
`z(t) = Q(t)⁻¹x(t)` (read in `ℂⁿ`) has derivative `Rz(t)` at every real `t`: in the new
coordinates the system is the time-invariant `ż = Rz`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 8.1. -/
@[blueprint "thm:hasDerivAt-floquet-inv-mulVec"
  (title := "Periodic systems are reducible")
  (latexEnv := "corollary")
  (statement := /-- Let $\dot x = A(t)x$ be $T$-periodic (\cref{def:isPeriodicLTV}) with
    monodromy matrix $M$ (\cref{def:monodromy}), and let $R \in \mathbb{C}^{n\times n}$ satisfy
    $e^{RT} = M$, where real matrices and vectors are viewed as complex ones
    (\cref{def:matrix-complexify}). Put $Q(t) = \Phi(t, 0)e^{-Rt}$. Let
    $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of $\dot x = A(t)x$ on $\mathbb{R}$
    (\cref{def:isLTVSolutionOn}) and $z(t) = Q(t)^{-1}x(t) \in \mathbb{C}^n$. Then $z$ is
    differentiable at every $t \in \mathbb{R}$ and
    \[
    \dot z(t) = R\,z(t) \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~8.1.
  -/)
  (proof := /-- By \cref{thm:floquet-ltvSolution-eq}, $x(t) = Q(t)e^{Rt}x(0)$, so
    $z(t) = e^{Rt}x(0)$, whose derivative is $Re^{Rt}x(0) = Rz(t)$ at every $t$. -/)]
theorem hasDerivAt_floquet_inv_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (hA : IsPeriodicLTV A T) (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : NormedSpace.exp ((T : ℂ) • R) = complexify (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      complexify (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      HasDerivAt (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ))
        (R *ᵥ ((Q t)⁻¹ *ᵥ fun i => (x t i : ℂ))) t :=
  (floquet_reducible A T hA R hR).2

end LinearSystems
