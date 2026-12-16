/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.ODEs.PeanoBaker
public import ControlLib.LinearSystems.Solutions.DefsCtsLTV
public import Mathlib.Analysis.Matrix.Normed
public import Architect

/-!
# Continuous-time solutions of linear time-varying systems

The solution theory of `ẋ = A(t) x + B(t) u(t)`, read on the system object `ContinuousLTV`: the
forced response `Φ(t, t₀) x₀ + ∫ τ in t₀..t, Φ(t, τ) B(τ) u(τ)` is a trajectory
(`isTrajectoryOn_forcedResponse`), and every trajectory is the forced response from its value at any
one time, before and after that time (`eq_forcedResponse_of_isTrajectoryOn`).  With `u = 0` it is
the homogeneous response `Φ(t, t₀) x₀`.

Trajectories are Carathéodory solutions, and the only assumption is that `A` and `t ↦ B(t) u(t)` are
locally integrable on the interval considered; continuity is asked for only where a derivative is
taken at a given time.  With continuous coefficients and input, trajectories are the classical
solutions (`ContinuousLTV.isTrajectoryOn_iff_isIntegralCurveOn`).

The analysis is the Banach-algebra theory of `PeanoBaker.lean`, at the algebra of operators on
the state space; this file applies it to states.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Chapter 5.
-/

@[expose] public section

namespace LinearSystems

open Matrix MeasureTheory Set

namespace ContinuousLTV

variable {E U Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace E] in
@[simp] lemma stateTransition_self (s : ContinuousLTV E U Y) (t : ℝ) (x : E) :
    s.stateTransition t t x = x := by
  simp [stateTransition, stateTransitionMatrix_self]

omit [CompleteSpace E] in
/-- At equal times the state transition operator is the identity, `Φ(t, t) = 1`. -/
lemma stateTransition_self_eq_one (s : ContinuousLTV E U Y) (t : ℝ) :
    s.stateTransition t t = 1 :=
  ContinuousLinearMap.ext (s.stateTransition_self t)

/-- For a constant state operator `A` the state transition operator is the exponential,
`Φ(t, t₀) = e^{(t - t₀) A}`. -/
lemma stateTransition_eq_exp_of_const (s : ContinuousLTV E U Y) {A : E →L[ℝ] E}
    (hA : ∀ τ, s.A τ = A) (t t₀ : ℝ) :
    s.stateTransition t t₀ = NormedSpace.exp ((t - t₀) • A) := by
  rw [stateTransition, show s.A = fun _ => A from funext hA, stateTransitionMatrix_const]

/-- **The state transition operator solves `Φ̇ = A Φ`** at every time at which `A` is continuous,
read on the system. -/
lemma hasDerivAt_stateTransition (s : ContinuousLTV E U Y) (hA : LocallyIntegrable s.A) {t : ℝ}
    (hAt : ContinuousAt s.A t) (t₀ : ℝ) :
    HasDerivAt (fun t => s.stateTransition t t₀)
      (s.A t * s.stateTransition t t₀) t :=
  (hasDerivWithinAt_stateTransitionMatrix ordConnected_univ (hA.locallyIntegrableOn _) trivial
    trivial hAt.continuousWithinAt).hasDerivAt
    Filter.univ_mem

/-- **The derivative in the initial time**, at every time at which `A` is continuous, read on the
system: `∂Φ(t, τ)/∂τ = -Φ(t, τ) A(τ)`. -/
lemma hasDerivAt_stateTransition_snd (s : ContinuousLTV E U Y) (hA : LocallyIntegrable s.A)
    (t : ℝ) {τ : ℝ} (hAτ : ContinuousAt s.A τ) :
    HasDerivAt (fun σ => s.stateTransition t σ)
      (-(s.stateTransition t τ * s.A τ)) τ :=
  (hasDerivWithinAt_stateTransitionMatrix_snd ordConnected_univ (hA.locallyIntegrableOn _) trivial
    trivial hAτ.continuousWithinAt).hasDerivAt
    Filter.univ_mem

/-- **The semigroup property**, on states: `Φ(t, σ) Φ(σ, τ) x = Φ(t, τ) x`, for times in any
order and `A` integrable between them. -/
@[blueprint "thm:continuousLTV-stateTransition-comp"
  (title := "Semigroup property of the state transition operator")
  (statement := /-- For $A$ integrable between $\tau$ and $\sigma$ and between $\sigma$ and $t$,
    $\Phi(t, \sigma)\,\Phi(\sigma, \tau)\,x = \Phi(t, \tau)\,x$ for every state $x$. -/)
  (proof := /-- \cref{thm:stateTransitionMatrix-mul} in the algebra of operators. -/)]
lemma stateTransition_comp (s : ContinuousLTV E U Y) {t σ τ : ℝ}
    (hτσ : IntervalIntegrable s.A volume τ σ) (hσt : IntervalIntegrable s.A volume σ t) (x : E) :
    s.stateTransition t σ (s.stateTransition σ τ x) = s.stateTransition t τ x :=
  DFunLike.congr_fun (stateTransitionMatrix_mul hτσ hσt) x

/-- The semigroup property as a product of operators: `Φ(t, σ) Φ(σ, τ) = Φ(t, τ)`. -/
lemma stateTransition_mul (s : ContinuousLTV E U Y) {t σ τ : ℝ}
    (hτσ : IntervalIntegrable s.A volume τ σ) (hσt : IntervalIntegrable s.A volume σ t) :
    s.stateTransition t σ * s.stateTransition σ τ = s.stateTransition t τ :=
  stateTransitionMatrix_mul hτσ hσt

/-- The state transition operator is continuous in the current time. -/
lemma continuousOn_stateTransition (s : ContinuousLTV E U Y) {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn s.A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    ContinuousOn (fun t => s.stateTransition t t₀) I :=
  continuousOn_stateTransitionMatrix hI hA ht₀

/-- The state transition operator is continuous in the initial time. -/
lemma continuousOn_stateTransition_snd (s : ContinuousLTV E U Y) {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn s.A I) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun τ => s.stateTransition t τ) I :=
  continuousOn_stateTransitionMatrix_snd hI hA ht

open scoped Matrix.Norms.Operator in
/-- **The state transition matrix, acting on states, is the state transition operator**: for a
matrix function `A`, `Φ_A(t, t₀)` read as an operator is the one of `A` read as operators.  The norm
on matrices only serves to define the Peano-Baker series. -/
@[blueprint "lem:toCLM-stateTransitionMatrix"
  (title := "The state transition matrix acting on states")
  (latexEnv := "lemma")
  (statement := /-- For $A : \mathbb{R} \to \mathbb{R}^{X \times X}$, the state transition matrix
    $\Phi(t, t_0)$ of $A$ (\cref{def:stateTransitionMatrix}), acting on $\mathbb{R}^X$, is the state
    transition operator of $A$ with each $A(t)$ acting on $\mathbb{R}^X$. -/)
  (proof := /-- \cref{thm:map-stateTransitionMatrix} for the isomorphism between square matrices
    and operators on $\mathbb{R}^X$, continuous in both directions since the spaces are finite
    dimensional. -/)]
lemma _root_.LinearSystems.toCLM_stateTransitionMatrix {X : Type*} [Fintype X] [DecidableEq X]
    (A : ℝ → Matrix X X ℝ) (t t₀ : ℝ) :
    (stateTransitionMatrix A t t₀).toCLM =
      stateTransitionMatrix (fun τ => (A τ).toCLM) t t₀ := by
  let e : Matrix X X ℝ ≃ₐ[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ)) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (X → ℝ))
  let e' : Matrix X X ℝ ≃A[ℝ] ((X → ℝ) →L[ℝ] (X → ℝ)) :=
    { e with
      continuous_toFun := LinearMap.continuous_of_finiteDimensional e.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap }
  exact map_stateTransitionMatrix e' A t t₀

open scoped Matrix.Norms.Operator in
/-- If the state operators of an LTV system on `ℝ^X` are the matrices `A(t)`, its state transition
operator is the state transition matrix of `A` acting on states. -/
@[blueprint "lem:continuousLTV-stateTransition-eq-toCLM"
  (title := "The state transition operator of a system given by matrices")
  (latexEnv := "lemma")
  (statement := /-- If the state operator $A(t)$ of an LTV system on $\mathbb{R}^X$ is given by a
    matrix for every $t$, the state transition operator (\cref{def:continuousLTV-stateTransition})
    is the state transition matrix of $A$ (\cref{def:stateTransitionMatrix}) acting on
    $\mathbb{R}^X$. -/)
  (proof := /-- \cref{lem:toCLM-stateTransitionMatrix}. -/)]
lemma stateTransition_eq_toCLM {X : Type*} [Fintype X] [DecidableEq X]
    {s : ContinuousLTV (X → ℝ) U Y} {A : ℝ → Matrix X X ℝ} (hA : ∀ t, s.A t = (A t).toCLM)
    (t t₀ : ℝ) : s.stateTransition t t₀ = (stateTransitionMatrix A t t₀).toCLM := by
  rw [toCLM_stateTransitionMatrix, stateTransition, funext hA]

/-! ## The forced response -/

omit [CompleteSpace E] in
@[simp] lemma forcedResponse_self (s : ContinuousLTV E U Y) (u : ℝ → U)
    (t₀ : ℝ) (x₀ : E) : s.forcedResponse u t₀ x₀ t₀ = x₀ := by
  simp [forcedResponse]

omit [CompleteSpace E] in
/-- Under zero input the forced response is the homogeneous response `Φ(t, t₀) x₀`. -/
@[simp, blueprint "lem:forcedResponse-zero"
  (title := "The forced response under zero input")
  (latexEnv := "lemma")
  (statement := /-- Under zero input the forced response (\cref{def:forcedResponse}) from $x_0$ is
    the homogeneous response $\Phi(t, t_0)\,x_0$. -/)]
lemma forcedResponse_zero (s : ContinuousLTV E U Y) (t₀ : ℝ) (x₀ : E) (t : ℝ) :
    s.forcedResponse 0 t₀ x₀ t = s.stateTransition t t₀ x₀ := by
  simp [forcedResponse]

/-- **The forced response is a trajectory** on every interval on which `A` and `t ↦ B(t) u(t)` are
locally integrable, before and after the initial time `t₀`.

Write `x(t) = Φ(t, t₀) w(t)` with `w(t) = x₀ + ∫ τ in t₀..t, Φ(t₀, τ) B(τ) u(τ)`, using the
semigroup property under the integral.  Both factors are absolutely continuous, so `x` is, and the
product rule gives `ẋ = A(t) Φ(t, t₀) w(t) + Φ(t, t₀) Φ(t₀, t) B(t) u(t) = A(t) x(t) + B(t) u(t)` at
almost every `t`.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Theorem 5.2. -/
@[blueprint "thm:isTrajectoryOn-forcedResponse"
  (title := "The forced response is a trajectory")
  (statement := /-- Let $I$ be an interval on which $A$ and $t \mapsto B(t)\,u(t)$ are locally
    integrable, and let $t_0 \in I$.  Then the forced response (\cref{def:forcedResponse}) from any
    state $x_0$ at time $t_0$ is a trajectory of $\dot x = A(t)x + B(t)u(t)$ on $I$
    (\cref{def:continuousLTV-isTrajectoryOn}).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Theorem 5.2. -/)
  (proof := /-- By the semigroup property (\cref{thm:continuousLTV-stateTransition-comp}),
    $x(t) = \Phi(t, t_0)\,w(t)$ with
    $w(t) = x_0 + \int_{t_0}^{t} \Phi(t_0, \tau) B(\tau) u(\tau)\,d\tau$.  On a segment in $I$,
    $\Phi(\cdot, t_0)$ and $w$ are primitives of integrable functions, so they are absolutely
    continuous and their product $x$ is too
    (\cref{lem:absolutelyContinuousOnInterval-clm-apply}).  By the product rule,
    $\dot x = A x + \Phi(t, t_0)\,\Phi(t_0, t)\,B u = A x + B u$ almost everywhere, and $x$ is the
    integral of its derivative
    (\cref{lem:absolutelyContinuousOnInterval-integral-eq-sub-of-ae-hasDerivAt}). -/)]
theorem isTrajectoryOn_forcedResponse (s : ContinuousLTV E U Y) {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn s.A I) {u : ℝ → U}
    (hBu : LocallyIntegrableOn (fun t => s.B t (u t)) I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (x₀ : E) :
    s.IsTrajectoryOn u (s.forcedResponse u t₀ x₀) I := by
  set g : ℝ → E := fun t => s.B t (u t)
  set w : ℝ → E := fun t => x₀ + ∫ τ in t₀..t, s.stateTransition t₀ τ (g τ)
  have hΦg : ∀ z ∈ I, IntervalIntegrable (fun τ => s.stateTransition t₀ τ (g τ)) volume t₀ z :=
    fun z hz => (hBu.intervalIntegrable hI ht₀ hz).continuousOn_clm_apply
      ((s.continuousOn_stateTransition_snd hI hA ht₀).mono (hI.uIcc_subset ht₀ hz))
  have hΦ : ∀ z ∈ I, IntervalIntegrable (fun τ => s.A τ * s.stateTransition τ t₀) volume t₀ z ∧
      s.stateTransition z t₀ = 1 + ∫ τ in t₀..z, s.A τ * s.stateTransition τ t₀ := fun z hz =>
    isIntegralSolution_stateTransitionMatrix (hA.intervalIntegrable hI ht₀ hz) z right_mem_uIcc
  have hx : ∀ t ∈ I, s.forcedResponse u t₀ x₀ t = s.stateTransition t t₀ (w t) := fun t ht => by
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hΦg t ht)]
    refine congrArg _ (intervalIntegral.integral_congr fun τ hτ => ?_)
    exact (s.stateTransition_comp (hA.intervalIntegrable hI (hI.uIcc_subset ht₀ ht hτ) ht₀)
      (hA.intervalIntegrable hI ht₀ ht) (g τ)).symm
  intro a b hab hJ
  have ha := hJ (left_mem_Icc.2 hab)
  have hb := hJ (right_mem_Icc.2 hab)
  have hsub : uIcc a b ⊆ I := hI.uIcc_subset ha hb
  -- on `[a, b]`, `Φ(·, t₀)` and `w` are primitives of integrable functions
  have hΦ_int := (hΦ a ha).1.symm.trans (hΦ b hb).1
  have hΦ_sub : ∀ t ∈ uIcc a b, s.stateTransition t t₀ - s.stateTransition a t₀ =
      ∫ τ in a..t, s.A τ * s.stateTransition τ t₀ := fun t ht => by
    rw [(hΦ t (hsub ht)).2, (hΦ a ha).2, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hΦ t (hsub ht)).1 (hΦ a ha).1]
  have hw_int := (hΦg a ha).symm.trans (hΦg b hb)
  have hw_sub : ∀ t ∈ uIcc a b, w t - w a = ∫ τ in a..t, s.stateTransition t₀ τ (g τ) :=
    fun t ht => by
      rw [add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hΦg t (hsub ht)) (hΦg a ha)]
  -- so `x = Φ(·, t₀) w` is absolutely continuous, and the field along it is integrable
  have hx_ac := ((absolutelyContinuousOnInterval_of_sub_eq_integral hΦ_int hΦ_sub).clm_apply
    (absolutelyContinuousOnInterval_of_sub_eq_integral hw_int hw_sub)).congr
      fun t ht => (hx t (hsub ht)).symm
  have hf : IntervalIntegrable
      (fun τ => s.vectorField u τ (s.forcedResponse u t₀ x₀ τ)) volume a b :=
    ((hA.intervalIntegrable hI ha hb).clm_apply_continuousOn hx_ac.continuousOn).add
      (hBu.intervalIntegrable hI ha hb)
  -- the product rule, at almost every time
  refine ⟨hf, (hx_ac.integral_eq_sub_of_ae_hasDerivAt hab hf ?_).symm⟩
  filter_upwards [ae_hasDerivAt_of_sub_eq_integral hΦ_int hΦ_sub,
    ae_hasDerivAt_of_sub_eq_integral hw_int hw_sub] with t htΦ htw ht
  have htI := hJ (Ioo_subset_Icc_self ht)
  convert ((htΦ ht).clm_apply (htw ht)).congr_of_eventuallyEq (Filter.eventually_of_mem
    (Ioo_mem_nhds ht.1 ht.2) fun r hr => hx r (hJ (Ioo_subset_Icc_self hr))) using 1
  simp only [vectorField_apply, mul_apply_eq_comp, hx t htI]
  rw [s.stateTransition_comp (hA.intervalIntegrable hI htI ht₀)
    (hA.intervalIntegrable hI ht₀ htI), stateTransition_self]

/-- **Uniqueness for linear systems, in both directions of time**: two trajectories under the same
input on an interval on which `A` is locally integrable, equal at one time, are equal at every time
of the interval.  Nothing is asked of `B` and `u`. -/
@[blueprint "thm:continuousLTV-isTrajectoryOn-eqOn"
  (title := "Uniqueness of the trajectories of a linear system")
  (statement := /-- Let $A$ be locally integrable on an interval $I$, and let $x$ and $y$ be
    trajectories of $\dot x = A(t)x + B(t)u(t)$ on $I$ (\cref{def:continuousLTV-isTrajectoryOn})
    with $x(t_0) = y(t_0)$ for some $t_0 \in I$.  Then $x = y$ on $I$. -/)
  (proof := /-- The field along $x$ and $y$ differs by at most $\|A(t)\|\,\|x(t) - y(t)\|$, and
    $\|A\|$ is integrable between $t_0$ and $t$: apply uniqueness of integral solutions in both
    directions of time, through \cref{lem:continuousSystem-isTrajectoryOn-isIntegralSolution}. -/)]
theorem IsTrajectoryOn.eqOn {s : ContinuousLTV E U Y} {I : Set ℝ} (hI : I.OrdConnected)
    (hA : LocallyIntegrableOn s.A I) {u : ℝ → U} {x y : ℝ → E} (hx : s.IsTrajectoryOn u x I)
    (hy : s.IsTrajectoryOn u y I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (h : x t₀ = y t₀) : EqOn x y I :=
  fun t ht => (hx.isIntegralSolution (hI.uIcc_subset ht₀ ht)).eqOn_of_norm_sub_le
    (hA.intervalIntegrable hI ht₀ ht).norm (h ▸ hy.isIntegralSolution (hI.uIcc_subset ht₀ ht))
    (fun r _ => by simpa [← map_sub] using (s.A r).le_opNorm (x r - y r)) right_mem_uIcc

/-- The input term `t ↦ B(t) u(t)` is integrable between any two times of an interval on which `A`
is locally integrable and there is a trajectory. -/
@[blueprint "lem:continuousLTV-isTrajectoryOn-intervalIntegrable-input"
  (title := "The input term along a trajectory is integrable")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and let
    $\dot x = A(t)x + B(t)u(t)$ have a trajectory on $I$
    (\cref{def:continuousLTV-isTrajectoryOn}).  Then $t \mapsto B(t)\,u(t)$ is integrable between
    any two times of $I$. -/)
  (proof := /-- It is the difference of the field along $x$, integrable by definition, and $A x$,
    integrable because $x$ is continuous
    (\cref{lem:intervalIntegrable-clm-apply-continuousOn}). -/)]
lemma IsTrajectoryOn.intervalIntegrable_input {s : ContinuousLTV E U Y} {I : Set ℝ}
    (hI : I.OrdConnected) (hA : LocallyIntegrableOn s.A I) {u : ℝ → U} {x : ℝ → E}
    (hx : s.IsTrajectoryOn u x I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun t => s.B t (u t)) volume a b := by
  have hJ := hI.uIcc_subset ha hb
  simpa using (hx.isIntegralSolution hJ b right_mem_uIcc).1.sub
    ((hA.intervalIntegrable hI ha hb).clm_apply_continuousOn ((hx.continuousOn hI).mono hJ))

/-- **Every trajectory under the input `u` is the forced response** from its value at any one time,
before and after that time.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Theorem 5.2. -/
@[blueprint "thm:eq-forcedResponse-of-isTrajectoryOn"
  (title := "Trajectories are forced responses")
  (statement := /-- Let $A$ be locally integrable on an interval $I$, let $x$ be a trajectory of
    $\dot x = A(t)x + B(t)u(t)$ on $I$ (\cref{def:continuousLTV-isTrajectoryOn}) and $t_0 \in I$.
    Then $x$ is the forced response (\cref{def:forcedResponse}) from $x(t_0)$ at time $t_0$, on all
    of $I$.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Theorem 5.2. -/)
  (proof := /-- $B u$ is the difference of the field along $x$ and $A x$, so it is integrable
    between $t_0$ and $t$, and the forced response is a trajectory there
    (\cref{thm:isTrajectoryOn-forcedResponse}).  It agrees with $x$ at $t_0$, hence at $t$
    (\cref{thm:continuousLTV-isTrajectoryOn-eqOn}). -/)]
theorem eq_forcedResponse_of_isTrajectoryOn (s : ContinuousLTV E U Y) {I : Set ℝ}
    (hI : I.OrdConnected) (hA : LocallyIntegrableOn s.A I) {u : ℝ → U} {x : ℝ → E}
    (hx : s.IsTrajectoryOn u x I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    x t = s.forcedResponse u t₀ (x t₀) t := by
  have hJ := hI.uIcc_subset ht₀ ht
  have hBu := IsTrajectoryOn.intervalIntegrable_input hI hA hx ht₀ ht
  exact IsTrajectoryOn.eqOn ordConnected_uIcc (hA.mono_set hJ) (hx.mono hJ)
    (s.isTrajectoryOn_forcedResponse ordConnected_uIcc (hA.mono_set hJ) hBu.locallyIntegrableOn_uIcc
      left_mem_uIcc (x t₀)) left_mem_uIcc (s.forcedResponse_self u t₀ (x t₀)).symm right_mem_uIcc

/-! ## The homogeneous response -/

/-- **The homogeneous response `t ↦ Φ(t, t₀) x₀` is a trajectory** under zero input, on every
interval on which `A` is locally integrable, before and after the initial time.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Theorem 5.1. -/
@[blueprint "thm:isTrajectoryOn-homogeneousResponse"
  (title := "The homogeneous response is a trajectory")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and $t_0 \in I$.  Then the
    homogeneous response $t \mapsto \Phi(t, t_0)\,x_0$ from any state $x_0$ is a trajectory on $I$
    (\cref{def:continuousLTV-isTrajectoryOn}) under zero input.

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Theorem 5.1. -/)
  (proof := /-- \cref{thm:isTrajectoryOn-forcedResponse} with $u = 0$. -/)]
theorem isTrajectoryOn_homogeneousResponse (s : ContinuousLTV E U Y) {I : Set ℝ}
    (hI : I.OrdConnected) (hA : LocallyIntegrableOn s.A I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (x₀ : E) :
    s.IsTrajectoryOn 0 (fun t => s.stateTransition t t₀ x₀) I := by
  simpa only [← forcedResponse_zero] using s.isTrajectoryOn_forcedResponse hI hA (u := 0)
    (by simpa using locallyIntegrableOn_const 0) ht₀ x₀

/-- **Every trajectory of the unforced system is the homogeneous response** `Φ(t, t₀) x(t₀)` from
its value at any one time, before and after that time.

Reference: Hespanha, *Linear Systems Theory* (2nd ed.), Theorem 5.1. -/
@[blueprint "thm:eq-homogeneousResponse-of-isTrajectoryOn"
  (title := "Trajectories of the unforced system are homogeneous responses")
  (statement := /-- Let $A$ be locally integrable on an interval $I$ and let $x$ be a trajectory on
    $I$ under zero input (\cref{def:continuousLTV-isTrajectoryOn}).  Then
    $x(t) = \Phi(t, t_0)\,x(t_0)$ for all $t_0, t \in I$
    (\cref{def:continuousLTV-stateTransition}).

    Reference: Hespanha, \emph{Linear Systems Theory} (2nd ed.), Theorem 5.1. -/)
  (proof := /-- \cref{thm:eq-forcedResponse-of-isTrajectoryOn} with $u = 0$. -/)]
theorem eq_homogeneousResponse_of_isTrajectoryOn (s : ContinuousLTV E U Y) {I : Set ℝ}
    (hI : I.OrdConnected) (hA : LocallyIntegrableOn s.A I) {x : ℝ → E}
    (hx : s.IsTrajectoryOn 0 x I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    x t = s.stateTransition t t₀ (x t₀) := by
  rw [s.eq_forcedResponse_of_isTrajectoryOn hI hA hx ht₀ ht, forcedResponse_zero]

/-! ## Well-posedness -/

/-- **A linear system is forward complete**: for `A` and `t ↦ B(t) u(t)` locally integrable on
`[t₀, ∞)`, every trajectory segment starting at `t₀` extends to `[t₀, ∞)`, as a forced response. -/
@[blueprint "thm:continuousLTV-isForwardCompleteOn"
  (title := "Linear systems are forward complete")
  (statement := /-- If $A$ and $t \mapsto B(t)\,u(t)$ are locally integrable on $[t_0, \infty)$, the
    system of \cref{def:continuousLTV-toContinuousSystem} is forward complete under $u$ from every
    set of states at time $t_0$ (\cref{def:continuousSystem-isForwardCompleteOn}). -/)
  (proof := /-- A trajectory on $[t_0, t_1]$ is the forced response from its initial state
    (\cref{thm:eq-forcedResponse-of-isTrajectoryOn}), which is a trajectory on $[t_0, \infty)$
    (\cref{thm:isTrajectoryOn-forcedResponse}). -/)]
theorem isForwardCompleteOn (s : ContinuousLTV E U Y) {u : ℝ → U} {t₀ : ℝ}
    (hA : LocallyIntegrableOn s.A (Ici t₀))
    (hBu : LocallyIntegrableOn (fun t => s.B t (u t)) (Ici t₀)) (S : Set E) :
    s.toContinuousSystem.IsForwardCompleteOn u t₀ S := fun _ x h_le hx _ =>
  ⟨s.forcedResponse u t₀ (x t₀),
    s.isTrajectoryOn_forcedResponse ordConnected_Ici hA hBu self_mem_Ici (x t₀),
    fun _ ht => (s.eq_forcedResponse_of_isTrajectoryOn ordConnected_Icc
      (hA.mono_set Icc_subset_Ici_self) hx (left_mem_Icc.2 h_le) ht).symm⟩

/-- **A linear system has unique solutions** under every input, for `A` locally integrable. -/
@[blueprint "thm:continuousLTV-hasUniqueSolutions"
  (title := "Linear systems have unique solutions")
  (statement := /-- If $A$ is locally integrable, the system of
    \cref{def:continuousLTV-toContinuousSystem} has unique solutions
    (\cref{def:continuousSystem-hasUniqueSolutions}) under every input. -/)
  (proof := /-- \cref{thm:continuousLTV-isTrajectoryOn-eqOn} on the segment $[t_0, t_1]$. -/)]
theorem hasUniqueSolutions (s : ContinuousLTV E U Y) (hA : LocallyIntegrable s.A) (u : ℝ → U) :
    s.toContinuousSystem.HasUniqueSolutions u := fun _ _ _ _ hx hy _ _ h₀ _ ht =>
  IsTrajectoryOn.eqOn ordConnected_Icc (hA.locallyIntegrableOn _) hx hy
    (left_mem_Icc.2 (ht.1.trans ht.2)) h₀ ht

/-- **The state transition map of a linear system is its state transition operator**: under zero
input, the general state transition map `φ(t; t₀, x₀)` of `s`
(`ContinuousSystem.stateTransitionMap`) is `Φ(t, t₀) x₀`, for `t ≥ t₀`.

The general theory of continuous-time systems therefore applies to linear systems with no
translation layer. -/
@[blueprint "thm:continuousLTV-stateTransitionMap-zero"
  (title := "The state transition map of a linear system")
  (statement := /-- If $A$ is locally integrable, then under zero input the state transition map
    (\cref{def:continuousSystem-stateTransitionMap}) of the system of
    \cref{def:continuousLTV-toContinuousSystem} is
    \[
      \varphi(t; t_0, x_0) = \Phi(t, t_0)\,x_0, \qquad t \ge t_0,
    \]
    with $\Phi$ the state transition operator (\cref{def:continuousLTV-stateTransition}). -/)
  (proof := /-- The homogeneous response is a trajectory on $[t_0, t]$
    (\cref{thm:isTrajectoryOn-homogeneousResponse}) and solutions are unique
    (\cref{thm:continuousLTV-hasUniqueSolutions}), so it is given by the state transition
    map (\cref{lem:continuousSystem-eq-stateTransitionMap}). -/)]
theorem stateTransitionMap_zero (s : ContinuousLTV E U Y) (hA : LocallyIntegrable s.A)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (x₀ : E) :
    s.toContinuousSystem.stateTransitionMap 0 t t₀ x₀ = s.stateTransition t t₀ x₀ := by
  have h := ContinuousSystem.eq_stateTransitionMap (s.hasUniqueSolutions hA 0)
    (s.isTrajectoryOn_homogeneousResponse ordConnected_Icc (hA.locallyIntegrableOn _)
      (left_mem_Icc.2 ht) x₀) t ⟨ht, le_rfl⟩
  rw [h, stateTransition_self]

end ContinuousLTV

end LinearSystems
