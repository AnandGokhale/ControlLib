/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.ODEs.DefsPeanoBaker
public import ControlLib.ODEs.ODE_properties
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Architect

/-!
# The Peano-Baker series in a Banach algebra

Theorems about `peanoBakerTerm` and `stateTransitionMatrix` (from `DefsPeanoBaker.lean`) for a
coefficient `A : ℝ → 𝔸` in a real Banach algebra `𝔸`.

The coefficient is only assumed integrable between the times involved, so it may jump, as a
piecewise-continuous `A` does. Then `t ↦ Φ(t, t₀)` is an integral solution of `Ẋ = A(t) X` from `1`
(`isIntegralSolution_stateTransitionMatrix`), before and after `t₀`, and
`Φ(t, s) Φ(s, τ) = Φ(t, τ)` (`stateTransitionMatrix_mul`). The derivatives in `t` and in the initial
time exist at every time at which `A` is continuous
(`hasDerivWithinAt_stateTransitionMatrix`, `hasDerivWithinAt_stateTransitionMatrix_snd`).

The only structure used is the algebra's: products, sums and integrals, a submultiplicative
norm, and completeness. Matrices under any submultiplicative norm and the continuous linear
operators `E →L[ℝ] E` on a Banach space are both instances.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5.
-/

@[expose] public section

namespace LinearSystems

open scoped Nat
open MeasureTheory intervalIntegral

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {A : ℝ → 𝔸}

omit [CompleteSpace 𝔸] in
/-- **Each Peano-Baker term is continuous** in `t` on the segment between `t₀` and `t₁`, for `A`
integrable there.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5. -/
@[blueprint "lem:continuousOn-peanoBakerTerm"
  (title := "Continuity of the Peano--Baker terms")
  (latexEnv := "lemma")
  (statement := /-- For $A$ integrable between $t_0$ and $t_1$, each term $P_k(t,t_0)$ of the
    Peano--Baker series is continuous in $t$ on the segment between them.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5.
  -/)
  (proof := /-- Induction on $k$: $P_0$ is constant, and $P_{k+1}$ is the primitive of the
    product of $A$, which is integrable, and the continuous function $P_k(\cdot,t_0)$. -/)]
theorem continuousOn_peanoBakerTerm {t₀ t₁ : ℝ} (hA : IntervalIntegrable A volume t₀ t₁) (k : ℕ) :
    ContinuousOn (fun t => peanoBakerTerm A k t t₀) (Set.uIcc t₀ t₁) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact continuousOn_primitive_interval' (hA.mul_continuousOn ih) Set.left_mem_uIcc

/-- **Power rule, shifted to the base point.** `∫ s in a..b, (s - a)^k = (b - a)^(k+1) / (k+1)`:
the integral behind the factorial `1 / k!` in `peanoBakerTerm_const`. -/
theorem integral_sub_pow (k : ℕ) (a b : ℝ) :
    ∫ s in a..b, (s - a) ^ k = (b - a) ^ (k + 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ k) a]
  simp [integral_pow]

omit [CompleteSpace 𝔸] in
/-- **The factorial bound on the Peano-Baker terms**: if `A` is integrable between `t₀` and `t`,
`‖P_k(t, t₀)‖ ≤ ‖1‖ |∫ ‖A‖|^k / k!`, the integral running from `t₀` to `t`, before or after `t₀`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5. -/
@[blueprint "lem:norm-peanoBakerTerm-le"
  (title := "Factorial bound on the Peano--Baker terms")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be integrable between $t_0$ and $t$, in either order.  Then
    \[
      \|P_k(t,t_0)\| \le \|I\|\,
        \frac{\bigl|\int_{t_0}^{t} \|A(s)\|\,\mathrm{d}s\bigr|^k}{k!} .
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5.
  -/)
  (proof := /-- Write $\alpha(s) = \int_{t_0}^s \|A\|$.  Induction on $k$: by submultiplicativity
    and the induction hypothesis the integrand $A(s) P_k(s,t_0)$ is at most
    $\|I\|\,\|A(s)\|\,|\alpha(s)|^k/k!$.  The sign of $\alpha$ is constant between $t_0$ and
    $t$, so $\bigl|\int_{t_0}^t \|A\|\,|\alpha|^k\bigr| = |\alpha(t)|^{k+1}/(k+1)$
    by \cref{lem:integral-mul-pow-primitive}. -/)]
theorem norm_peanoBakerTerm_le {t₀ t : ℝ} (hA : IntervalIntegrable A volume t₀ t) (k : ℕ) :
    ‖peanoBakerTerm A k t t₀‖ ≤ ‖(1 : 𝔸)‖ * (|∫ s in t₀..t, ‖A s‖| ^ k / (k)!) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    set α : ℝ → ℝ := fun s => ∫ r in t₀..s, ‖A r‖
    -- The sign of `α` is constant between `t₀` and `t`.
    obtain ⟨ε, hε, hα⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ s ∈ Set.uIcc t₀ t, |α s| = ε * α s := by
      rcases le_total t₀ t with h | h
      · refine ⟨1, abs_one, fun s hs => ?_⟩
        rw [Set.uIcc_of_le h] at hs
        rw [one_mul, abs_of_nonneg (integral_nonneg hs.1 fun _ _ => norm_nonneg _)]
      · refine ⟨-1, by simp, fun s hs => ?_⟩
        rw [Set.uIcc_of_ge h] at hs
        have : 0 ≤ ∫ r in s..t₀, ‖A r‖ := integral_nonneg hs.2 fun _ _ => norm_nonneg _
        rw [neg_one_mul, abs_of_nonpos (by simp only [α]; rw [integral_symm]; linarith)]
    have h_cont : ContinuousOn (fun s => |α s| ^ k) (Set.uIcc t₀ t) :=
      (continuousOn_primitive_interval' hA.norm Set.left_mem_uIcc).abs.pow k
    calc ‖peanoBakerTerm A (k + 1) t t₀‖
        = ‖∫ s in t₀..t, A s * peanoBakerTerm A k s t₀‖ := by rw [peanoBakerTerm_succ]
      _ ≤ |∫ s in t₀..t, ‖(1 : 𝔸)‖ / (k)! * (‖A s‖ * |α s| ^ k)| := by
          refine norm_integral_le_abs_of_norm_le (ae_restrict_of_forall_mem measurableSet_uIoc
            fun s hs => ?_) ((hA.norm.mul_continuousOn h_cont).const_mul _)
          calc ‖A s * peanoBakerTerm A k s t₀‖ ≤ ‖A s‖ * ‖peanoBakerTerm A k s t₀‖ :=
                norm_mul_le _ _
            _ ≤ ‖A s‖ * (‖(1 : 𝔸)‖ * (|α s| ^ k / (k)!)) := by
                gcongr
                exact ih (hA.mono_set (Set.uIcc_subset_uIcc_left (Set.uIoc_subset_uIcc hs)))
            _ = _ := by ring
      _ = |∫ s in t₀..t, ‖(1 : 𝔸)‖ / (k)! * ε ^ k * (‖A s‖ * α s ^ k)| := by
          congr 1
          refine integral_congr fun s hs => ?_
          simp only [hα s hs]
          ring
      _ = ‖(1 : 𝔸)‖ * (|α t| ^ (k + 1) / (k + 1)!) := by
          rw [intervalIntegral.integral_const_mul, integral_mul_pow_primitive hA.norm,
            Nat.factorial_succ]
          simp only [abs_mul, abs_div, abs_pow, hε, one_pow, mul_one, abs_norm, Nat.abs_cast,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1), α]
          push_cast
          field_simp

/-- **The Peano-Baker series converges**: if `A` is integrable between `t₀` and `t`, in either
order, `∑ k, P_k(t, t₀)` is summable, so `stateTransitionMatrix` is its sum.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5. -/
@[blueprint "lem:summable-peanoBakerTerm"
  (title := "Summability of the Peano--Baker series")
  (latexEnv := "lemma")
  (statement := /-- The Peano--Baker series $\sum_{k=0}^\infty P_k(t,t_0)$ converges absolutely,
    for $A$ integrable between $t_0$ and $t$ (in either order).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5.
  -/)
  (proof := /-- Compare with the exponential series of $\bigl|\int_{t_0}^t \|A\|\bigr|$ by
    \cref{lem:norm-peanoBakerTerm-le}. -/)]
theorem summable_peanoBakerTerm {t₀ t : ℝ} (hA : IntervalIntegrable A volume t₀ t) :
    Summable (fun k => peanoBakerTerm A k t t₀) :=
  ((Real.summable_pow_div_factorial _).mul_left _).of_norm_bounded (norm_peanoBakerTerm_le hA)

/-- **The Peano-Baker series converges uniformly** on the segment between `t₀` and `t₁`, for `A`
integrable there.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 8.3. -/
@[blueprint "thm:tendstoUniformlyOn-sum-peanoBakerTerm"
  (title := "The Peano-Baker series converges uniformly")
  (statement := /-- Let $A$ be integrable between $t_0$ and $t_1$, in either order.  Then
    $\sum_{k < N} P_k(t, t_0) \to \Phi(t, t_0)$ as $N \to \infty$, uniformly in $t$ between
    $t_0$ and $t_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~8.3.
  -/)
  (proof := /-- By \cref{lem:norm-peanoBakerTerm-le} the terms are bounded on the whole segment by
    $\|I\|\, c^k / k!$ with $c = \bigl|\int_{t_0}^{t_1} \|A\|\bigr|$, and these bounds are
    summable. -/)]
theorem tendstoUniformlyOn_sum_peanoBakerTerm {t₀ t₁ : ℝ}
    (hA : IntervalIntegrable A volume t₀ t₁) :
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, peanoBakerTerm A k t t₀)
      (fun t => stateTransitionMatrix A t t₀) Filter.atTop (Set.uIcc t₀ t₁) := by
  set c := |∫ s in t₀..t₁, ‖A s‖|
  refine tendstoUniformlyOn_tsum_nat (u := fun k => ‖(1 : 𝔸)‖ * (c ^ k / (k)!))
    ((Real.summable_pow_div_factorial _).mul_left _) fun k t ht => ?_
  have hsub := Set.uIcc_subset_uIcc_left ht
  refine (norm_peanoBakerTerm_le (hA.mono_set hsub) k).trans ?_
  gcongr
  exact abs_integral_mono_interval (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hA.norm

/-- **The state transition matrix is an integral solution of `Ẋ = A(t) X` from `1`**: for `A`
integrable between `t₀` and `t₁`, in either order, `Φ(t, t₀) = 1 + ∫ s in t₀..t, A(s) Φ(s, t₀)` at
every `t` between them.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5, Theorem 5.1. -/
@[blueprint "thm:isIntegralSolution-stateTransitionMatrix"
  (title := "The state transition matrix solves the matrix equation")
  (statement := /-- Let $A$ be integrable between $t_0$ and $t_1$, in either order. Then
    $t \mapsto \Phi(t,t_0)$ is an integral solution (\cref{def:isIntegralSolution}) of
    $\dot X = A(t) X$ with initial value $I$ on the segment between $t_0$ and $t_1$:
    \[
      \Phi(t,t_0) = I + \int_{t_0}^{t} A(s)\,\Phi(s,t_0)\,\mathrm{d}s .
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5, Theorem 5.1.
  -/)
  (proof := /-- By \cref{lem:norm-peanoBakerTerm-le} the functions $A(s) P_k(s,t_0)$ are dominated
    by $\|A(s)\|$ times the terms of a convergent series, so the series
    $\sum_k A(s) P_k(s,t_0) = A(s)\Phi(s,t_0)$ may be integrated term by term. This gives
    $\int_{t_0}^t A\,\Phi = \sum_k P_{k+1}(t,t_0) = \Phi(t,t_0) - I$. -/)]
theorem isIntegralSolution_stateTransitionMatrix {t₀ t₁ : ℝ}
    (hA : IntervalIntegrable A volume t₀ t₁) :
    IsIntegralSolution t₀ t₁ (fun t => stateTransitionMatrix A t t₀) 1 (fun t X => A t * X) := by
  intro t ht
  replace hA : IntervalIntegrable A volume t₀ t := hA.mono_set (Set.uIcc_subset_uIcc_left ht)
  set c := |∫ s in t₀..t, ‖A s‖|
  have hA_sub : ∀ s ∈ Set.uIcc t₀ t, IntervalIntegrable A volume t₀ s := fun s hs =>
    hA.mono_set (Set.uIcc_subset_uIcc_left hs)
  have h_term_int : ∀ k, IntervalIntegrable (fun s => A s * peanoBakerTerm A k s t₀) volume t₀ t :=
    fun k => hA.mul_continuousOn (continuousOn_peanoBakerTerm hA k)
  -- The terms, and so their sum, are bounded by one convergent series on the whole segment.
  have h_le : ∀ k, ∀ s ∈ Set.uIcc t₀ t,
      ‖peanoBakerTerm A k s t₀‖ ≤ ‖(1 : 𝔸)‖ * (c ^ k / (k)!) := fun k s hs => by
    refine (norm_peanoBakerTerm_le (hA_sub s hs) k).trans ?_
    gcongr
    exact abs_integral_mono_interval (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc
      (Set.uIcc_subset_uIcc_left hs)) (Filter.Eventually.of_forall fun _ => norm_nonneg _) hA.norm
  have h_bound : Summable fun k : ℕ => ‖(1 : 𝔸)‖ * (c ^ k / (k)!) :=
    (Real.summable_pow_div_factorial c).mul_left _
  have h_cont : ContinuousOn (fun s => stateTransitionMatrix A s t₀) (Set.uIcc t₀ t) :=
    continuousOn_tsum (fun k => continuousOn_peanoBakerTerm hA k) h_bound h_le
  refine ⟨hA.mul_continuousOn h_cont, ?_⟩
  have h_sum : HasSum (fun k => ∫ s in t₀..t, A s * peanoBakerTerm A k s t₀)
      (∫ s in t₀..t, A s * stateTransitionMatrix A s t₀) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k s => ‖A s‖ * (‖(1 : 𝔸)‖ * (c ^ k / (k)!)))
      (fun k => (h_term_int k).aestronglyMeasurable_restrict_uIoc)
      (fun k => Filter.Eventually.of_forall fun s hs => (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (h_le k s (Set.uIoc_subset_uIcc hs)) (norm_nonneg _)))
      (Filter.Eventually.of_forall fun s _ => h_bound.mul_left _) ?_
      (Filter.Eventually.of_forall fun s hs =>
        (summable_peanoBakerTerm (hA_sub s (Set.uIoc_subset_uIcc hs))).hasSum.mul_left (A s))
    simp_rw [tsum_mul_left]
    exact hA.norm.mul_const _
  rw [← h_sum.tsum_eq]
  simp_rw [stateTransitionMatrix, (summable_peanoBakerTerm hA).tsum_eq_zero_add,
    peanoBakerTerm_zero, peanoBakerTerm_succ]

omit [CompleteSpace 𝔸] in
/-- **`Φ(t₀, t₀) = 1`**, the initial condition in (5.2).

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5. -/
@[blueprint "thm:stateTransitionMatrix-self"
  (title := "The state transition matrix at the initial time")
  (statement := /-- $\Phi(t_0,t_0) = I$.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5.
  -/)
  (proof := /-- Every term of the Peano--Baker series beyond $k=0$ integrates over the
    degenerate interval $[t_0,t_0]$ and vanishes. -/)]
theorem stateTransitionMatrix_self (t₀ : ℝ) :
    stateTransitionMatrix A t₀ t₀ = 1 := by
  have hterm : ∀ k, peanoBakerTerm A k t₀ t₀ =
      if k = 0 then (1 : 𝔸) else 0 := by
    intro k
    cases k with
    | zero => simp
    | succ k => simp [peanoBakerTerm_succ]
  rw [stateTransitionMatrix, tsum_congr hterm,
    tsum_ite_eq 0 (fun _ => (1 : 𝔸))]

/-- **Uniqueness for linear equations**, before and after the initial time. Two integral solutions
of `ż = L(t) z` from the same value at `a`, with `L` integrable between `a` and `b`, agree at every
time between `a` and `b`, where `b` may lie on either side of `a`. -/
@[blueprint "thm:ODE-solution-unique-linear"
  (title := "Uniqueness for linear equations")
  (statement := /-- Let $L : \mathbb{R} \to (F \to_L F)$ be integrable between $a$ and $b$, in
    either order. If $z$ and $w$ are integral solutions (\cref{def:isIntegralSolution}) of
    $\dot z = L(t) z$ from the same value $z_0$ at $a$, then $z = w$ between $a$ and $b$. -/)
  (proof := /-- $\|L(t) z - L(t) w\| \le \|L(t)\|\,\|z - w\|$ with $\|L\|$ integrable; apply
    \cref{thm:isIntegralSolution-eqOn-of-norm-sub-le}. -/)]
theorem ODE_solution_unique_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {L : ℝ → F →L[ℝ] F} {z w : ℝ → F} {z₀ : F} {a b : ℝ}
    (hL : IntervalIntegrable L volume a b)
    (hz : IsIntegralSolution a b z z₀ (fun t x => L t x))
    (hw : IsIntegralSolution a b w z₀ (fun t x => L t x)) : Set.EqOn z w (Set.uIcc a b) :=
  hz.eqOn_of_norm_sub_le hL.norm hw fun t _ => by
    rw [← map_sub]
    exact (L t).le_opNorm _

/-- **The semigroup property** (Hespanha, P5.3): `Φ(t, s) Φ(s, τ) = Φ(t, τ)` for all times, in
any order, for `A` integrable between them.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5, Property P5.3. -/
@[blueprint "thm:stateTransitionMatrix-mul"
  (title := "Semigroup property")
  (statement := /-- Let $A$ be integrable between $\tau$ and $s$ and between $s$ and $t$. Then
    $\Phi(t, s)\,\Phi(s, \tau) = \Phi(t, \tau)$, for $t, s, \tau$ in any order.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5, Property P5.3.
  -/)
  (proof := /-- Both sides are integral solutions of $\dot Z = A(t) Z$ in $t$
    (\cref{thm:isIntegralSolution-stateTransitionMatrix}) with value $\Phi(s, \tau)$ at $t = s$
    (\cref{thm:stateTransitionMatrix-self}); apply \cref{thm:ODE-solution-unique-linear}. -/)]
theorem stateTransitionMatrix_mul {t s τ : ℝ} (hτs : IntervalIntegrable A volume τ s)
    (hst : IntervalIntegrable A volume s t) :
    stateTransitionMatrix A t s * stateTransitionMatrix A s τ = stateTransitionMatrix A t τ := by
  have h_mul : IntervalIntegrable (fun r => ContinuousLinearMap.mul ℝ 𝔸 (A r)) volume s t :=
    ⟨(ContinuousLinearMap.mul ℝ 𝔸).integrable_comp hst.1,
      (ContinuousLinearMap.mul ℝ 𝔸).integrable_comp hst.2⟩
  suffices h : Set.EqOn (fun r => stateTransitionMatrix A r s * stateTransitionMatrix A s τ)
      (fun r => stateTransitionMatrix A r τ) (Set.uIcc s t) from h Set.right_mem_uIcc
  refine ODE_solution_unique_linear h_mul (z₀ := stateTransitionMatrix A s τ) (fun r hr => ?_)
    fun r hr => ?_
  · obtain ⟨h_int, h_eq⟩ := isIntegralSolution_stateTransitionMatrix hst r hr
    simp only [ContinuousLinearMap.mul_apply', ← mul_assoc]
    refine ⟨h_int.mul_continuousOn continuousOn_const, ?_⟩
    have h_const := ((ContinuousLinearMap.mul ℝ 𝔸).flip
      (stateTransitionMatrix A s τ)).intervalIntegral_comp_comm h_int
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h_const h_eq
    rw [h_const, h_eq, add_mul, one_mul]
  · have hsr := hst.mono_set (Set.uIcc_subset_uIcc_left hr)
    obtain ⟨h_int, h_eq⟩ :=
      isIntegralSolution_stateTransitionMatrix (hτs.trans hsr) r Set.right_mem_uIcc
    obtain ⟨h_int', h_eq'⟩ := isIntegralSolution_stateTransitionMatrix hτs s Set.right_mem_uIcc
    simp only [ContinuousLinearMap.mul_apply'] at h_eq h_eq' ⊢
    refine ⟨h_int'.symm.trans h_int, ?_⟩
    rw [h_eq, h_eq', add_assoc, integral_add_adjacent_intervals h_int' (h_int'.symm.trans h_int)]

/-- **Invertibility** (Hespanha, P5.4): for `A` integrable between `τ` and `t`,
`Φ(t, τ) Φ(τ, t) = 1`, so `Φ(t, τ)` is invertible with inverse `Φ(τ, t)`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5, Property P5.4. -/
@[blueprint "thm:stateTransitionMatrix-mul-swap"
  (title := "Invertibility of the state transition matrix")
  (statement := /-- For $A$ integrable between $\tau$ and $t$,
    $\Phi(t, \tau)\,\Phi(\tau, t) = 1$.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5, Property P5.4.
  -/)
  (proof := /-- \cref{thm:stateTransitionMatrix-mul} with $s = \tau$ and $\tau = t$, then
    \cref{thm:stateTransitionMatrix-self}. -/)]
theorem stateTransitionMatrix_mul_swap {t τ : ℝ} (hA : IntervalIntegrable A volume τ t) :
    stateTransitionMatrix A t τ * stateTransitionMatrix A τ t = 1 := by
  rw [stateTransitionMatrix_mul hA.symm hA, stateTransitionMatrix_self]

/-- `Φ(t, τ)` as a unit of the algebra, with inverse `Φ(τ, t)`. -/
private lemma exists_unit_eq_stateTransitionMatrix {t τ : ℝ}
    (hA : IntervalIntegrable A volume τ t) :
    ∃ u : 𝔸ˣ, (u : 𝔸) = stateTransitionMatrix A t τ ∧
      ((u⁻¹ : 𝔸ˣ) : 𝔸) = stateTransitionMatrix A τ t :=
  ⟨⟨stateTransitionMatrix A t τ, stateTransitionMatrix A τ t, stateTransitionMatrix_mul_swap hA,
    stateTransitionMatrix_mul_swap hA.symm⟩, rfl, rfl⟩

/-- The state transition matrix is continuous in the current time, on every interval on which `A` is
locally integrable. -/
@[blueprint "lem:continuousOn-stateTransitionMatrix"
  (title := "Continuity of the state transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and $t_0 \in I$. Then
    $t \mapsto \Phi(t,t_0)$ is continuous on $I$. -/)
  (proof := /-- Near a point of $I$, $I$ agrees with a segment $[a, b] \subseteq I$, on which
    $\Phi(t,t_0) = \Phi(t,a)\,\Phi(a,t_0)$ (\cref{thm:stateTransitionMatrix-mul}) and
    $\Phi(\cdot,a)$ is continuous (\cref{lem:isIntegralSolution-continuousOn}). -/)]
theorem continuousOn_stateTransitionMatrix {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContinuousOn (fun t => stateTransitionMatrix A t t₀) I := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab, h_near⟩ := exists_Icc_mem_nhdsWithin ht
  have h_cont := (isIntegralSolution_stateTransitionMatrix
    (hA.intervalIntegrable hI ha hb)).continuousOn
  rw [Set.uIcc_of_le (hab.1.trans hab.2)] at h_cont
  exact (((h_cont.mul_const (stateTransitionMatrix A a t₀)).congr fun z hz =>
    (stateTransitionMatrix_mul (hA.intervalIntegrable hI ht₀ ha)
      (hA.intervalIntegrable hI ha (hI.out ha hb hz))).symm) t hab).mono_of_mem_nhdsWithin h_near

/-- The state transition matrix is continuous in the initial time, on every interval on which `A` is
locally integrable. -/
@[blueprint "lem:continuousOn-stateTransitionMatrix-snd"
  (title := "Continuity of the state transition matrix in the initial time")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and $t \in I$. Then
    $\tau \mapsto \Phi(t,\tau)$ is continuous on $I$. -/)
  (proof := /-- $\Phi(t, \tau)$ is the inverse of $\Phi(\tau, t)$
    (\cref{thm:stateTransitionMatrix-mul-swap}), which is continuous in $\tau$
    (\cref{lem:continuousOn-stateTransitionMatrix}), and inversion is continuous at the invertible
    elements. -/)]
theorem continuousOn_stateTransitionMatrix_snd {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn A I) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun τ => stateTransitionMatrix A t τ) I := fun τ hτ => by
  have h_inv : ∀ σ ∈ I, stateTransitionMatrix A t σ =
      Ring.inverse (stateTransitionMatrix A σ t) := fun σ hσ => by
    obtain ⟨u, hu, hu_inv⟩ := exists_unit_eq_stateTransitionMatrix (hA.intervalIntegrable hI ht hσ)
    rw [← hu, ← hu_inv, Ring.inverse_unit]
  obtain ⟨u, hu, -⟩ := exists_unit_eq_stateTransitionMatrix (hA.intervalIntegrable hI ht hτ)
  exact ((hu ▸ NormedRing.inverse_continuousAt u :
    ContinuousAt Ring.inverse (stateTransitionMatrix A τ t)).comp_continuousWithinAt
      (f := fun σ => stateTransitionMatrix A σ t)
      (continuousOn_stateTransitionMatrix hI hA ht τ hτ)).congr h_inv (h_inv τ hτ)

/-- **The state transition matrix solves `Φ̇(t, t₀) = A(t) Φ(t, t₀)`** at every time `t` at which
`A` is continuous: on an interval `I` on which `A` is locally integrable, `Φ(·, t₀)` has derivative
`A(t) Φ(t, t₀)` within `I` at every `t ∈ I` at which `A` is continuous within `I`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5, Theorem 5.1. -/
@[blueprint "thm:hasDerivWithinAt-stateTransitionMatrix"
  (title := "Derivative of the state transition matrix")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and $t_0, t \in I$. If the
    restriction of $A$ to $I$ is continuous at $t$, then
    \[
      \dot\Phi(t,t_0) = A(t)\,\Phi(t,t_0),
    \]
    the derivative being taken within $I$.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 5, Theorem 5.1.
  -/)
  (proof := /-- $\Phi(\cdot,t_0)$ is $I$ plus the primitive of $A\,\Phi(\cdot,t_0)$
    (\cref{thm:isIntegralSolution-stateTransitionMatrix}), which is continuous at $t$; apply
    \cref{lem:hasDerivWithinAt-integral-of-continuousWithinAt}. -/)]
theorem hasDerivWithinAt_stateTransitionMatrix {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn A I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hAt : ContinuousWithinAt A I t) :
    HasDerivWithinAt (fun z => stateTransitionMatrix A z t₀)
      (A t * stateTransitionMatrix A t t₀) I t := by
  have h_sol := fun z (hz : z ∈ I) =>
    isIntegralSolution_stateTransitionMatrix (hA.intervalIntegrable hI ht₀ hz) z Set.right_mem_uIcc
  exact ((hasDerivWithinAt_integral_of_continuousWithinAt hI (fun z hz => (h_sol z hz).1) ht
    (hAt.mul (continuousOn_stateTransitionMatrix hI hA ht₀ t ht))).const_add 1).congr
    (fun z hz => (h_sol z hz).2) (h_sol t ht).2

/-- **The derivative in the initial time**: `∂Φ(t, τ)/∂τ = -Φ(t, τ) A(τ)`, at every `τ` at which
`A` is continuous. On an interval `I` on which `A` is locally integrable, the derivative is taken
within `I`.

Reference: Khalil, *Nonlinear Systems* (3rd ed.), proof of Theorem 4.12. -/
@[blueprint "thm:hasDerivWithinAt-stateTransitionMatrix-snd"
  (title := "Derivative in the initial time")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and $t, \tau \in I$. If the
    restriction of $A$ to $I$ is continuous at $\tau$, then
    \[
      \frac{\partial}{\partial \tau}\Phi(t, \tau) = -\Phi(t, \tau)\,A(\tau),
    \]
    the derivative being taken within $I$.

    Reference: Khalil, \emph{Nonlinear Systems} (3rd ed.), proof of Theorem 4.12. -/)
  (proof := /-- $\Phi(t, \sigma) = \Phi(\sigma, t)^{-1}$
    (\cref{thm:stateTransitionMatrix-mul-swap}). Differentiate $\sigma \mapsto \Phi(\sigma, t)$
    by \cref{thm:hasDerivWithinAt-stateTransitionMatrix} and the inverse by
    $d(M^{-1}) = -M^{-1}\,dM\,M^{-1}$:
    $-\Phi(t, \tau)\,A(\tau)\,\Phi(\tau, t)\,\Phi(t, \tau) = -\Phi(t, \tau)\,A(\tau)$. -/)]
theorem hasDerivWithinAt_stateTransitionMatrix_snd {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn A I) {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I)
    (hAτ : ContinuousWithinAt A I τ) :
    HasDerivWithinAt (fun σ => stateTransitionMatrix A t σ)
      (-(stateTransitionMatrix A t τ * A τ)) I τ := by
  have h_inv : ∀ σ ∈ I, stateTransitionMatrix A t σ =
      Ring.inverse (stateTransitionMatrix A σ t) := fun σ hσ => by
    obtain ⟨u, hu, hu_inv⟩ := exists_unit_eq_stateTransitionMatrix (hA.intervalIntegrable hI ht hσ)
    rw [← hu, ← hu_inv, Ring.inverse_unit]
  obtain ⟨u, hu, hu_inv⟩ := exists_unit_eq_stateTransitionMatrix (hA.intervalIntegrable hI ht hτ)
  have h_deriv := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivWithinAt τ
    (hasDerivWithinAt_stateTransitionMatrix hI hA ht hτ hAτ)
  refine (h_deriv.congr h_inv (h_inv τ hτ)).congr_deriv ?_
  simp [← hu, ← hu_inv, mul_assoc]

omit [CompleteSpace 𝔸] in
/-- **Exponential growth of the state transition matrix**: for `A` integrable between `t₀` and `t`,
`‖Φ(t, t₀)‖ ≤ ‖1‖ exp |∫ ‖A‖|`, the integral running from `t₀` to `t`. In particular
`‖Φ(t, t₀)‖ ≤ ‖1‖ e^{M |t - t₀|}` when `‖A‖ ≤ M` between them.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5. -/
@[blueprint "lem:norm-stateTransitionMatrix-le"
  (title := "Exponential growth bound")
  (latexEnv := "lemma")
  (statement := /-- If $A$ is integrable between $t_0$ and $t$, in either order, then
    \[
      \|\Phi(t, t_0)\| \le \|I\|\,
        \exp\Bigl|\int_{t_0}^{t} \|A(s)\|\,\mathrm{d}s\Bigr| .
    \] -/)
  (proof := /-- Sum the term bounds of \cref{lem:norm-peanoBakerTerm-le}: they are $\|I\|$ times
    the terms of the exponential series. -/)]
theorem norm_stateTransitionMatrix_le {t₀ t : ℝ} (hA : IntervalIntegrable A volume t₀ t) :
    ‖stateTransitionMatrix A t t₀‖ ≤ ‖(1 : 𝔸)‖ * Real.exp |∫ s in t₀..t, ‖A s‖| := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
  exact tsum_of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _).hasSum
    (norm_peanoBakerTerm_le hA)

/-- **Peano-Baker term for constant `A`** (Hespanha, equation (6.1)):
`P_k(t, t₀) = ((t - t₀)^k / k!) A^k`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 6, equation (6.1). -/
@[blueprint "lem:peanoBakerTerm-const"
  (title := "Peano--Baker terms for a constant matrix")
  (latexEnv := "lemma")
  (statement := /-- For a constant state matrix $A$, the $k$-th Peano--Baker term collapses to
    \[
      \Phi_k(t, t_0) = \frac{(t-t_0)^k}{k!}\,A^k .
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6, equation (6.1).
  -/)
  (proof := /-- Induction on $k$.  The $k = 0$ term is the identity.  For the step,
    $\Phi_{k+1}(t,t_0) = \int_{t_0}^{t} A\,\Phi_k(s,t_0)\,ds$; substituting the inductive
    hypothesis pulls $A^{k+1}$ out of the integral and leaves
    $\int_{t_0}^{t}(s-t_0)^k ds = (t-t_0)^{k+1}/(k+1)$, which combines with $1/k!$ to give
    $1/(k+1)!$. -/)]
theorem peanoBakerTerm_const (A : 𝔸) (k : ℕ) (t t₀ : ℝ) :
    peanoBakerTerm (fun _ => A) k t t₀ = ((t - t₀) ^ k / (k)! : ℝ) • A ^ k := by
  induction k generalizing t with
  | zero =>
    rw [peanoBakerTerm_zero]
    norm_num
  | succ k ih =>
    rw [peanoBakerTerm_succ]
    simp_rw [ih, Algebra.mul_smul_comm, ← pow_succ']
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hk_fac_ne : ((k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp_rw [div_eq_inv_mul, intervalIntegral.integral_const_mul, integral_sub_pow,
      Nat.factorial_succ]
    push_cast
    field_simp

/-- **Peano-Baker series for constant `A`** (Hespanha, equation (6.1)):
`Φ(t, t₀) = ∑ₖ ((t - t₀)^k / k!) A^k`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 6, equation (6.1). -/
@[blueprint "lem:stateTransitionMatrix-const-eq-tsum"
  (title := "The LTI state transition matrix as a series")
  (latexEnv := "lemma")
  (statement := /-- For a constant state matrix $A$, the state transition matrix is the power
    series
    \[
      \Phi(t, t_0) = \sum_{k=0}^{\infty} \frac{(t-t_0)^k}{k!}\,A^k .
    \]

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6, equation (6.1).
  -/)
  (proof := /-- Sum \cref{lem:peanoBakerTerm-const} termwise; the Peano--Baker series converges
    for any locally integrable state matrix, a constant one included. -/)]
theorem stateTransitionMatrix_const_eq_tsum (A : 𝔸) (t t₀ : ℝ) :
    stateTransitionMatrix (fun _ => A) t t₀ = ∑' k, ((t - t₀) ^ k / (k)! : ℝ) • A ^ k := by
  unfold stateTransitionMatrix
  exact tsum_congr fun k => peanoBakerTerm_const A k t t₀

/-- **The exponential as state transition matrix** (Hespanha, equation (6.2)): for constant `A`,
`Φ(t, t₀) = e^{(t - t₀) A}`, so every property of `stateTransitionMatrix` specializes to LTI
systems.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 6, equation (6.2). -/
@[blueprint "thm:stateTransitionMatrix-const"
  (title := "The LTI state transition matrix is $e^{A(t-t_{0})}$")
  (statement := /-- For a constant state matrix $A$, the state transition matrix is the matrix
    exponential:
    \[
      \Phi(t, t_0) = e^{A(t-t_0)} .
    \]
    This is the bridge that lets every property already proved for $\Phi$ in the time-varying
    setting — existence, uniqueness, the semigroup law, invertibility, variation of constants —
    be reused for LTI systems by specialization rather than reproved.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Chapter 6, equation (6.2).
  -/)
  (proof := /-- Both sides are power series in $A$: \cref{lem:stateTransitionMatrix-const-eq-tsum}
    for the left, the defining series of $\exp$ for the right.  Match them termwise. -/)]
theorem stateTransitionMatrix_const (A : 𝔸) (t t₀ : ℝ) :
    stateTransitionMatrix (fun _ => A) t t₀ = NormedSpace.exp ((t - t₀) • A) := by
  unfold stateTransitionMatrix
  simp only [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  refine tsum_congr fun k => ?_
  rw [peanoBakerTerm_const, smul_pow, smul_smul, div_eq_inv_mul]

/-! ### Change of algebra -/

omit [CompleteSpace 𝔸] in
/-- A continuous isomorphism of algebras carries the terms of the Peano-Baker series of `A` to
those of `e ∘ A`. -/
@[blueprint "lem:map-peanoBakerTerm"
  (title := "Peano--Baker terms under an algebra isomorphism")
  (latexEnv := "lemma")
  (statement := /-- Let $e : \mathfrak{A} \to \mathfrak{B}$ be a continuous isomorphism of real
    Banach algebras with continuous inverse.  Then $e(P_k(t, t_0))$ is the $k$-th Peano--Baker
    term (\cref{def:peanoBakerTerm}) of $t \mapsto e(A(t))$. -/)
  (proof := /-- Induction on $k$: $e$ preserves products and commutes with the integral. -/)]
theorem map_peanoBakerTerm {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (e : 𝔸 ≃A[ℝ] 𝔹)
    (A : ℝ → 𝔸) (k : ℕ) (t t₀ : ℝ) :
    e (peanoBakerTerm A k t t₀) = peanoBakerTerm (fun τ => e (A τ)) k t t₀ := by
  induction k generalizing t with
  | zero => exact map_one e
  | succ k ih =>
    simp only [peanoBakerTerm_succ, ← ih, ← map_mul, intervalIntegral]
    rw [map_sub]
    congr 1 <;> exact (e.toContinuousLinearEquiv.integral_comp_comm _).symm

omit [CompleteSpace 𝔸] in
/-- **The state transition matrix under a change of algebra**: a continuous isomorphism of algebras
carries the state transition matrix of `A` to that of `e ∘ A`.  Applied to the isomorphism between
matrices and operators, it identifies the state transition matrix of a matrix function with the
state transition operator. -/
@[blueprint "thm:map-stateTransitionMatrix"
  (title := "The state transition matrix under an algebra isomorphism")
  (statement := /-- Let $e : \mathfrak{A} \to \mathfrak{B}$ be a continuous isomorphism of real
    Banach algebras with continuous inverse.  Then $e(\Phi(t, t_0))$ is the state transition
    matrix (\cref{def:stateTransitionMatrix}) of $t \mapsto e(A(t))$. -/)
  (proof := /-- $e$ commutes with the sum of the series, and with each term
    (\cref{lem:map-peanoBakerTerm}). -/)]
theorem map_stateTransitionMatrix {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
    (e : 𝔸 ≃A[ℝ] 𝔹) (A : ℝ → 𝔸) (t t₀ : ℝ) :
    e (stateTransitionMatrix A t t₀) = stateTransitionMatrix (fun τ => e (A τ)) t t₀ := by
  simp only [stateTransitionMatrix, ← map_peanoBakerTerm]
  exact e.toContinuousLinearEquiv.map_tsum

end LinearSystems
