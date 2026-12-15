/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Realization
public import Architect

/-!
# Eigenvalue placement by state feedback

Chapter 17 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the closed loop `ẋ = (A + BK)x`; eigenvalue placement for controllable pairs, through the
controllable canonical form (`Matrix.companion`), Ackermann's formula, Heymann's lemma and the
multi-input case; stabilization by the Gramian feedback for time-invariant and time-varying
systems, with a prescribed decay rate; stabilizability as stabilization by feedback; eigenvalue
placement and deadbeat control in discrete time.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Spectrum.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: `μ ∈ σ(M)` for a `2 × 2` matrix iff `det(μI - M) = 0`, written out. -/
theorem mem_spectrum_fin_two_iff {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    μ ∈ spectrum K M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]
  simp

/-- Helper: the complex spectrum of a real `2 × 2` matrix whose characteristic polynomial factors
as `(s - a)(s - b)` over `ℂ`. -/
theorem spectrum_complexify_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℂ)
    (h : ∀ μ : ℂ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    spectrum ℂ (complexify M) = {a, b} := by
  ext μ
  rw [mem_spectrum_fin_two_iff]
  simp only [complexify, map_apply, Complex.coe_algebraMap]
  rw [← sub_eq_zero, h, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp

/-- `IsConjClosed μ`: the list `μ₁, …, μ_k` of complex numbers, read as a multiset, is
conjugate-closed. It contains `μ̄` with the same multiplicity whenever it contains `μ`, that is,
the multisets `{μ̄₁, …, μ̄_k}` and `{μ₁, …, μ_k}` are equal. The order of the list plays no role.
Equivalently, `∏ᵢ (λ - μᵢ)` has real coefficients; this is how
`controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod` uses it.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 17.2, before Theorem 17.1. -/
@[blueprint "def:isConjClosed"
  (title := "Conjugate-closed multiset")
  (statement := /-- A list $\mu_1, \dots, \mu_k$ of complex numbers is
    \emph{conjugate-closed} if, read as a multiset, it contains $\bar\mu$ with the same
    multiplicity whenever it contains $\mu$, that is, if the multisets
    \[
    \{\bar\mu_1, \dots, \bar\mu_k\} = \{\mu_1, \dots, \mu_k\}
    \]
    are equal. Every list of real numbers qualifies, as does $-1 + i, -1 - i$, while
    $-1 + i, -2$ does not.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~17.2, before Theorem~17.1.
  -/)]
def IsConjClosed {k : ℕ} (μ : Fin k → ℂ) : Prop :=
  Multiset.map (starRingEnd ℂ) (Finset.univ.val.map μ) = Finset.univ.val.map μ

end S7

/-! ## From `Model/LTI.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsCTSolution A B u x`: `x` solves the continuous-time state equation
`ẋ(t) = A(t)x(t) + B(t)u(t)` at every real `t`, with a two-sided derivative. An LTI model has
constant matrices, `fun _ => A`. This is the classical notion on all of `ℝ`; `IsCTSolutionOn` is
the one-sided notion from `t₀` for piecewise-continuous inputs, and ControlLib's
`ContinuousLTV.IsTrajectoryOn` the Carathéodory one.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 5.1. -/
@[blueprint "def:isCTSolution"
  (title := "Solution of $\\dot x = A(t)x + B(t)u$ on $\\mathbb{R}$")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ (the columns indexed by a finite set), and let
    $u : \mathbb{R} \to \mathbb{R}^m$. A function $x : \mathbb{R} \to \mathbb{R}^n$ is a
    \emph{solution} of $\dot x = A(t)x + B(t)u$ if at every $t \in \mathbb{R}$ it is
    differentiable with
    \[
    \dot x(t) = A(t)x(t) + B(t)u(t) .
    \]
    For an LTI model $A$ and $B$ are constant. This is the classical solution notion on all of
    $\mathbb{R}$, distinct from the solutions on $[t_0, \infty)$ of \cref{def:isCTSolutionOn}
    and from ControlLib's trajectories \cref{def:continuousLTV-isTrajectoryOn}
    (Carath\'eodory solutions).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~5.1.
  -/)]
def IsCTSolution {ι : Type*} [Fintype ι] (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t

/-- `l05:ex:thermalio` (part: change of state) Any invertible change of variables `x ↦ Sx`
gives another state of the same LTI model, with matrices `(SAS⁻¹, SB, CS⁻¹, D)`: `Sx` solves
`ż = SAS⁻¹z + SBu` and the output is `y = CS⁻¹(Sx) + Du`.
DECISION: stated for the LTI model `(A, B, C, D)` of `l05:def:ctss`, `S` with `det S ≠ 0`. -/
theorem change_of_state (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det) (u : ℝ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolution (fun _ => A) (fun _ => B) u x) :
    IsCTSolution (fun _ => S * A * S⁻¹) (fun _ => S * B) u (fun t => S *ᵥ x t) ∧
    ∀ t, C *ᵥ x t + D *ᵥ u t = (C * S⁻¹) *ᵥ (S *ᵥ x t) + D *ᵥ u t := by
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  refine ⟨fun t => ?_, fun t => ?_⟩
  · convert hasDerivAt_const_mulVec S (hx t) using 1
    rw [mulVec_mulVec, Matrix.mul_assoc (S * A), hSinv, Matrix.mul_one, mulVec_add,
      mulVec_mulVec, mulVec_mulVec]
  · rw [mulVec_mulVec, Matrix.mul_assoc, hSinv, Matrix.mul_one]

end S10

/-! ## From `Model/LTV.lean` -/

section S11

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open Set
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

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

end S11

/-! ## From `Stability/LTI.lean` -/

section S14

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: `e^{diag(d)t} = diag(e^{dᵢt})`. -/
lemma expm_diagonal (d : Fin n → ℝ) (t : ℝ) :
    NormedSpace.exp ((t : ℝ) • (diagonal d)) = diagonal fun i => Real.exp (d i * t) := by
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Real.exp_eq_exp_ℝ, mul_comm]

end S14

/-! ## From `Stability/LTV.lean` -/

section S15

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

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

end S15

/-! ## From `Structure/Controllability.lean` -/

section S16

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

/-- The sliding-window Gramian of `ẋ = A(t)x + B(t)u` with horizon `T`:
`W̄_T(t) = ∫_t^{t+T} Φ(t, τ)B(τ)B(τ)ᵀΦ(t, τ)ᵀ dτ`, integrated entrywise, with `Φ = stm A`. It
differs from `ltvGramian A B t (t + T)`, which uses `Φ(t + T, τ)`: the book's `W̄_T(t)` is that
Gramian carried back to time `t` by `Φ(t, t + T)`. Defined for every real `T` and `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 17.6.1, before Lemma 17.3. -/
@[blueprint "def:slidingGramian"
  (title := "Sliding-window Gramian")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, with state transition matrix $\Phi$
    (\cref{def:stm}), and let $T, t \in \mathbb{R}$. The \emph{sliding-window Gramian} with
    horizon $T$ at time $t$ is
    \[
    \bar W_T(t) = \int_t^{t+T}\Phi(t, \tau)B(\tau)B(\tau)^{\mathsf{T}}\Phi(t, \tau)^{\mathsf{T}}
    \,d\tau \in \mathbb{R}^{n\times n} ,
    \]
    the integral taken entrywise. The Gramian $W_c(t, t + T)$ of \cref{def:ltvGramian} uses
    $\Phi(t + T, \tau)$ in place of $\Phi(t, \tau)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~17.6.1.
  -/)]
noncomputable def slidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t..(t + T), (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j

/-- The weighted sliding-window Gramian of `ẋ = A(t)x + B(t)u` with horizon `T` and weight `γ`:
`W̄_T^{(γ)}(t) = ∫_t^{t+T} e^{2γ(t - τ)}Φ(t, τ)B(τ)B(τ)ᵀΦ(t, τ)ᵀ dτ`, integrated entrywise, with
`Φ = stm A`. Defined for every real `T`, `γ` and `t`; for `γ = 0` it is `slidingGramian`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 17.6.1, before Corollary 17.2. -/
@[blueprint "def:weightedSlidingGramian"
  (title := "Weighted sliding-window Gramian")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, with state transition matrix $\Phi$
    (\cref{def:stm}), and let $T, \gamma, t \in \mathbb{R}$. The \emph{weighted sliding-window
    Gramian} is
    \[
    \bar W_T^{(\gamma)}(t) = \int_t^{t+T}e^{2\gamma(t - \tau)}\,\Phi(t, \tau)B(\tau)
    B(\tau)^{\mathsf{T}}\Phi(t, \tau)^{\mathsf{T}}\,d\tau \in \mathbb{R}^{n\times n} ,
    \]
    the integral taken entrywise. For $\gamma = 0$ it is the sliding-window Gramian
    $\bar W_T(t)$ (\cref{def:slidingGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~17.6.1.
  -/)]
noncomputable def weightedSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T γ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t..(t + T),
    Real.exp (2 * γ * (t - τ)) * (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j

/-- `IsUniformlyControllable A B T c₁ c₂`: the system `ẋ = A(t)x + B(t)u` is uniformly
controllable with horizon `T` and constants `c₁`, `c₂`, that is, `0 < c₁ ≤ c₂` and
`c₁I ≤ W̄_T(t) ≤ c₂I` in the Loewner order for every real `t` (`slidingGramian`). The constants
are arguments because Theorem 17.5 and Corollary 17.2 name them; "uniformly controllable with
horizon `T`" alone is `∃ c₁ c₂, IsUniformlyControllable A B T c₁ c₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 17.6.1, before Lemma 17.3. -/
@[blueprint "def:isUniformlyControllable"
  (title := "Uniform controllability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, and let $T, c_1, c_2 \in \mathbb{R}$. The
    system $\dot x = A(t)x + B(t)u$ is \emph{uniformly controllable} with horizon $T$ and
    constants $c_1$, $c_2$ if $0 < c_1 \le c_2$ and
    \[
    c_1I \le \bar W_T(t) \le c_2I \qquad \text{for all } t \in \mathbb{R} ,
    \]
    that is, $\bar W_T(t) - c_1I$ and $c_2I - \bar W_T(t)$ are positive semidefinite, where
    $\bar W_T$ is the sliding-window Gramian (\cref{def:slidingGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~17.6.1.
  -/)]
def IsUniformlyControllable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℝ,
    (slidingGramian A B T t - c₁ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - slidingGramian A B T t).PosSemidef

/-- Helper (no book label, l17:lem:wdot): `∫ (X C(τ) Y)ᵢⱼ = (X (∫ C) Y)ᵢⱼ`, entrywise, for
continuous `C`. -/
lemma intervalIntegral_mul_mul_entry (X Y : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (hC : Continuous C) (a b : ℝ) (i j : Fin n) :
    ∫ τ in a..b, (X * C τ * Y) i j =
      (X * Matrix.of (fun k l => ∫ τ in a..b, C τ k l) * Y) i j := by
  have hCe : ∀ k l, Continuous fun τ => C τ k l := fun k l => hC.matrix_elem k l
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun l _ =>
    (continuous_finsetSum _ fun k _ => ((hCe k l).const_mul _).mul_const _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (((hCe k l).const_mul _).mul_const _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Helper (no book label, l17:lem:wdot): `d/dt ∫_t^{t+T} f = f(t + T) - f(t)` for continuous
`f`. -/
lemma hasDerivAt_integral_sliding {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun u => ∫ τ in u..(u + T), f τ) (f (t + T) - f t) t := by
  have hF : ∀ s, HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, f τ) (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h1 : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..(u + T), f τ) (f (t + T)) t := by
    have := (hF (t + T)).comp t ((hasDerivAt_id t).add_const T)
    simpa [Function.comp_def] using this
  have heq : (fun u => ∫ τ in u..(u + T), f τ) =
      fun u => (∫ τ in (0 : ℝ)..(u + T), f τ) - ∫ τ in (0 : ℝ)..u, f τ := by
    funext u
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  rw [heq]
  exact h1.sub (hF t)

/-- `l17:lem:wdot` For continuous, bounded `A(·)`, `B(·)` and a horizon `T > 0`, the sliding-window
Gramian `W̄_T(t)` is differentiable and
`(d/dt)W̄_T(t) = A(t)W̄_T(t) + W̄_T(t)A(t)ᵀ + E(t) - B(t)B(t)ᵀ`, where
`E(t) = Φ(t, t + T)B(t + T)B(t + T)ᵀΦ(t, t + T)ᵀ ≥ 0`.
DECISION: the §17.6.1 standing assumption "continuous and bounded" is `Continuous A`,
`Continuous B` and a uniform bound on the entries; the derivative is a matrix derivative in the
local `linftyOp` norm (approved `conv-ltv-coefficients`). -/
private theorem hasDerivAt_slidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let E := stm A t (t + T) * B (t + T) * (B (t + T))ᵀ * (stm A t (t + T))ᵀ
    HasDerivAt (slidingGramian A B T)
      (A t * slidingGramian A B T t + slidingGramian A B T t * (A t)ᵀ + E - B t * (B t)ᵀ) t ∧
    E.PosSemidef := by
  have _ := hAb
  have _ := hBb
  have _ := hT
  intro E
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  have hmul : ∀ a b c : ℝ, stm A a b * stm A b c = stm A a c := fun a b c =>
    stm_mul_stm Set.ordConnected_univ hpc trivial trivial trivial
  have hd0 : ∀ s, HasDerivAt (fun u => stm A u 0) (A s * stm A s 0) s := fun s =>
    hasDerivWithinAt_univ.1 (stm_hasDerivWithinAt_matrix Set.ordConnected_univ hpc trivial
      trivial hA.continuousWithinAt)
  have hc0 : Continuous fun τ => stm A 0 τ :=
    continuousOn_univ.1 (stm_snd Set.ordConnected_univ hpc trivial).1
  set h : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A 0 τ * (B τ * (B τ)ᵀ) * (stm A 0 τ)ᵀ
  have hhc : Continuous h :=
    (hc0.matrix_mul (hB.matrix_mul hB.matrix_transpose)).matrix_mul hc0.matrix_transpose
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun u => Matrix.of fun k l => ∫ τ in u..(u + T), h τ k l
  have hconj : ∀ a τ : ℝ, stm A a 0 * h τ * (stm A a 0)ᵀ =
      stm A a τ * B τ * (B τ)ᵀ * (stm A a τ)ᵀ := by
    intro a τ
    rw [← hmul a 0 τ]
    simp only [h, Matrix.transpose_mul, Matrix.mul_assoc]
  have hW : slidingGramian A B T = fun u => stm A u 0 * G u * (stm A u 0)ᵀ := by
    funext u
    ext i j
    rw [← intervalIntegral_mul_mul_entry _ _ h hhc]
    simp only [slidingGramian, Matrix.of_apply, hconj]
  have hG : HasDerivAt G (h (t + T) - h t) t := by
    refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l => ?_
    exact hasDerivAt_integral_sliding (hhc.matrix_elem k l) T t
  have hT' : HasDerivAt (fun u => (stm A u 0)ᵀ) ((A t * stm A t 0)ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t (hd0 t)
  have hder := ((hd0 t).mul hG).mul hT'
  refine ⟨?_, ?_⟩
  · rw [hW]
    convert hder using 1
    all_goals try rfl
    have h1 : stm A t 0 * h (t + T) * (stm A t 0)ᵀ = E := hconj t (t + T)
    have h2 : stm A t 0 * h t * (stm A t 0)ᵀ = B t * (B t)ᵀ := by
      rw [hconj t t, stm_self, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [← h1, ← h2, Matrix.transpose_mul]
    simp only [Pi.mul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  · have hE : E = (stm A t (t + T) * B (t + T)) * (stm A t (t + T) * B (t + T))ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp only [E, Matrix.mul_assoc]
    rw [hE]
    exact Matrix.posSemidef_self_mul_conjTranspose _

end S16

/-! ## From `Structure/CanonicalForms.lean` -/

section S19

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:def:ccf` A single-input system `ẋ = A_cx + b_cu` is in controllable canonical form if
`A_c` has ones on the superdiagonal, zeros elsewhere in its first `n - 1` rows and last row
`(-α₀, -α₁, …, -α_{n-1})`, and `b_c = (0, …, 0, 1)ᵀ = e_n`, for some real `α₀, …, α_{n-1}`.
DECISION: the form is the approved `Matrix.companion α`, `ccfB 1` (no new predicate); the
definition is stated
as the entries of those matrices (rows and columns counted from `0`, so the book's `α_{i-1}` is
`α i`). -/
private theorem ccfA_ccfB_spec (α : Fin n → ℝ) :
    (∀ i j : Fin n, (i : ℕ) + 1 < n → Matrix.companion α i j = if (j : ℕ) = i + 1 then 1 else 0) ∧
    (∀ i j : Fin n, (i : ℕ) + 1 = n → Matrix.companion α i j = -α j) ∧
    ∀ i : Fin n, ccfB 1 i 0 = if (i : ℕ) + 1 = n then 1 else 0 :=
  ⟨fun i j hi => by simp [Matrix.companion, hi.ne], fun i j hi => by simp [Matrix.companion, hi],
      fun i => by simp [ccfB]⟩

/-- Helper (no book label, l17:pro:charpoly): `A_cᵀ eₖ = eₖ₊₁` for `k + 1 < n`. -/
lemma ccfA_transpose_mulVec_single_of_lt (α : Fin n → ℝ) (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    (Matrix.companion α)ᵀ *ᵥ Pi.single k 1 = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  rw [mulVec_single_one]
  simp [Matrix.col, Matrix.companion, Pi.single_apply, Fin.ext_iff, hk.ne]

/-- Helper (no book label, l17:pro:charpoly): `A_cᵀ e_{n-1} = -α`. -/
lemma ccfA_transpose_mulVec_single_last (α : Fin n → ℝ) (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    (Matrix.companion α)ᵀ *ᵥ Pi.single k 1 = -α := by
  ext i
  rw [mulVec_single_one]
  simp [Matrix.col, Matrix.companion, hk]

/-- Helper (no book label, l17:pro:charpoly): `e₀` is a cyclic vector of `A_cᵀ`:
`(A_cᵀ)ᵏ e₀ = eₖ` for `k < n`. -/
lemma ccfA_transpose_pow_mulVec_single (α : Fin n → ℝ) (h0 : 0 < n) :
    ∀ k (hk : k < n), (Matrix.companion α)ᵀ ^ k *ᵥ Pi.single ⟨0, h0⟩ 1 = Pi.single ⟨k, hk⟩ 1
  | 0, _ => by rw [pow_zero, one_mulVec]
  | k + 1, hk => by
    rw [pow_succ', ← mulVec_mulVec, ccfA_transpose_pow_mulVec_single α h0 k (by omega),
      ccfA_transpose_mulVec_single_of_lt α ⟨k, by omega⟩ hk]

open Polynomial in
/-- The characteristic polynomial of the companion matrix `A_c = Matrix.companion α` is
`det(λI - A_c) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₁λ + α₀`: the entries of the last row, with their
signs reversed, are its coefficients.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.1. -/
@[blueprint "thm:charpoly-ccfA"
  (title := "Companion characteristic polynomial")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha_0, \dots, \alpha_{n-1} \in \mathbb{R}$ and let $A_c$ be their
    companion matrix (\cref{def:matrix-companion}). Then
    \[
    \det(\lambda I - A_c)
    = \lambda^n + \alpha_{n-1}\lambda^{n-1} + \dots + \alpha_1\lambda + \alpha_0 :
    \]
    the entries of the last row, with their signs reversed, are the coefficients of the
    characteristic polynomial.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.1.
  -/)
  (proof := /-- For $n = 0$ both sides are $1$. Let $n \ge 1$, $M = A_c^{\mathsf{T}}$ (which has
    the same characteristic polynomial $\chi$), $e_0, \dots, e_{n-1}$ the standard basis and
    $p(\lambda) = \lambda^n + \sum_i \alpha_i\lambda^i$. From the shape of $A_c$,
    $Me_k = e_{k+1}$ for $k < n - 1$ and $Me_{n-1} = -\alpha$, so $M^ke_0 = e_k$ for $k < n$
    and $M^ne_0 = -\alpha$. Hence for every polynomial $q$ of degree less than $n$,
    $q(M)e_0$ is the vector $(q_0, \dots, q_{n-1})$ of its coefficients, and
    $p(M)e_0 = -\alpha + \alpha = 0$. Both $\chi$ and $p$ are monic of degree $n$, so
    $r = \chi - p$ has degree less than $n$, and by Cayley--Hamilton
    $r(M)e_0 = \chi(M)e_0 - p(M)e_0 = 0$. So every coefficient of $r$ vanishes, and
    $\chi = p$. -/)]
theorem charpoly_ccfA (α : Fin n → ℝ) :
    (Matrix.companion α).charpoly = X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ) := by
  set p : ℝ[X] := X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)
  set M := (Matrix.companion α)ᵀ
  rw [← Matrix.charpoly_transpose]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p, Matrix.charpoly, Matrix.det_isEmpty]
  have hlow : (∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
    degree_sum_fin_lt α
  have hpdeg : p.degree = n := by
    simp only [p]
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hcdeg : M.charpoly.degree = n := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
  set r := M.charpoly - p
  have hr : r.degree < n := by
    have := degree_sub_lt_left (p := M.charpoly) (q := p) (by rw [hcdeg, hpdeg])
      (M.charpoly_monic.ne_zero)
      (by rw [M.charpoly_monic.leadingCoeff, (monic_X_pow_add hlow).leadingCoeff])
    rwa [hcdeg] at this
  have hrc : ∀ k, n ≤ k → r.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast hk))
  set e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  -- `q(M) e₀ = (q₀, …, q_{n-1})` for `deg q < n`
  have key : ∀ q : ℝ[X], (∀ k, n ≤ k → q.coeff k = 0) →
      aeval M q *ᵥ e0 = fun j : Fin n => q.coeff (j : ℕ) := by
    intro q hq
    have hqn : q.natDegree < n := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simpa using hn
      · by_contra h
        exact (leadingCoeff_ne_zero.2 hq0) (hq _ (not_lt.1 h))
    rw [aeval_eq_sum_range' hqn, Matrix.sum_mulVec]
    ext j
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [ccfA_transpose_pow_mulVec_single α hn j j.2]
      simp
    · intro k hk hkj
      rw [ccfA_transpose_pow_mulVec_single α hn k (Finset.mem_range.1 hk)]
      simp [Fin.ext_iff, Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_range.2 j.2) h
  -- `p(M) e₀ = 0`
  have hpe : aeval M p *ᵥ e0 = 0 := by
    have hlast : M ^ n *ᵥ e0 = -α := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ', ← mulVec_mulVec, ccfA_transpose_pow_mulVec_single α hn k (by omega),
        ccfA_transpose_mulVec_single_last α ⟨k, by omega⟩ rfl]
    have hsum : aeval M (∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)) *ᵥ e0 = α := by
      rw [key _ fun k hk => ?_]
      · ext j
        rw [Polynomial.finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Fin.val_ne_of_ne (Ne.symm hb)]
        · simp
      · rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [coeff_C_mul, coeff_X_pow]
        split_ifs with h
        · have := i.2; omega
        · rw [mul_zero]
    simp only [p, map_add, map_pow, aeval_X, Matrix.add_mulVec, hlast, hsum, neg_add_cancel]
  have hre : aeval M r *ᵥ e0 = 0 := by
    simp only [r, map_sub, Matrix.aeval_self_charpoly, zero_sub, Matrix.neg_mulVec, hpe, neg_zero]
  have hr0 : r = 0 := by
    ext k
    by_cases hk : n ≤ k
    · simpa using hrc k hk
    · have := congrFun ((key r hrc).symm.trans hre) ⟨k, not_le.1 hk⟩
      simpa using this
  exact (sub_eq_zero.1 hr0)

end S19

/-! ## From `Structure/Kalman.lean` -/

section S20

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

end S20

/-! ## From `Structure/Stabilizability.lean` -/

section S22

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

end S22

/-! ## From `Feedback/StateFeedback.lean` -/

section S25

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:def:feedback` A linear state feedback is an input `u = Kx + v`, `K ∈ ℝ^{m×n}`, and a
linear static output feedback an input `u = Ky + v`, `y = Cx`, `K ∈ ℝ^{m×p}`, with `v` a new
external input; substituting either law into `ẋ = Ax + Bu` gives the closed loop
`ẋ = (A + BK)x + Bv`, resp. `ẋ = (A + BKC)x + Bv`.
DECISION: the definition (a naming) is given content by the closed-loop equations displayed right
after it: for every gain, external input `v` and signal `x`, `x` solves the plant under the law iff
it solves the closed loop with input `v` (approved `IsCTSolution`, two-sided derivative at every
`t`). -/
private theorem isCTSolution_feedback_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ x t + v t) x ↔
        IsCTSolution (fun _ => A + B * K) (fun _ => B) v x) ∧
    ∀ (K : Matrix (Fin m) (Fin p) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ (C *ᵥ x t) + v t) x ↔
        IsCTSolution (fun _ => A + B * K * C) (fun _ => B) v x := by
  refine ⟨fun K v x => forall_congr' fun t => ?_, fun K v x => forall_congr' fun t => ?_⟩
  · rw [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, add_assoc]
  · rw [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      add_assoc]

/-- Helper (no book label, l17:pro:ccfplacement): the coefficient of `λʲ`, `j < n`, in
`λⁿ + aₙ₋₁λⁿ⁻¹ + ⋯ + a₀` is `aⱼ`. -/
lemma coeff_X_pow_add_sum_fin (a : Fin n → ℝ) (j : Fin n) :
    (X ^ n + ∑ i : Fin n, Polynomial.C (a i) * X ^ (i : ℕ) : ℝ[X]).coeff j = a j := by
  simp only [coeff_add, coeff_X_pow, (Fin.is_lt j).ne, ↓reduceIte, zero_add, finsetSum_coeff,
    coeff_C_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Fin.val_ne_of_ne (Ne.symm hb)]
  · simp

/-- Helper (no book label, l17:pro:ccfplacement): a monic real polynomial of degree `n` is
`λⁿ + βₙ₋₁λⁿ⁻¹ + ⋯ + β₀` with `βᵢ` its coefficients. -/
lemma eq_X_pow_add_sum_fin_of_monic {χd : ℝ[X]} (hm : χd.Monic) (hd : χd.natDegree = n) :
    χd = X ^ n + ∑ i : Fin n, Polynomial.C (χd.coeff i) * X ^ (i : ℕ) := by
  conv_lhs => rw [hm.as_sum, hd]
  rw [Finset.sum_range (fun i => Polynomial.C (χd.coeff i) * X ^ i)]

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

/-- Let `(A, b)` be a controllable single-input pair (`ControllableOn` on `[0, T]` for every
`T > 0`), `𝒞 = [b  Ab  ⋯  A^{n-1}b]` its square controllability matrix
(`controllabilityMatrix`, columns `(j, 0)`), and `p = e_nᵀ𝒞⁻¹` the last row of `𝒞⁻¹`, with
`e_n = ccfB 1`. Then `pAʲb = 0` for `j < n - 1` and `pA^{n-1}b = 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 17.1. -/
@[blueprint "thm:ctrb-lastRow-spec"
  (title := "The last row of the inverse controllability matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).
    Let $\mathcal{C} = \begin{bmatrix}b & Ab & \cdots & A^{n-1}b\end{bmatrix}$ be its
    controllability matrix (\cref{def:controllabilityMatrix}), an $n\times n$ matrix, let
    $e_n = (0, \dots, 0, 1)^{\mathsf{T}}$ (\cref{def:ccfB} with $\beta_0 = 1$), and let
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ be the last row of $\mathcal{C}^{-1}$. Then for
    $j = 0, \dots, n-1$,
    \[
    pA^jb = \begin{cases} 0, & j < n - 1,\\ 1, & j = n - 1 .\end{cases}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~17.1.
  -/)
  (proof := /-- Controllability makes $\mathcal{C}$ invertible
    (\cref{thm:controllableOn-iff-rank-ctrb}), so
    $p\,\mathcal{C} = e_n^{\mathsf{T}}\mathcal{C}^{-1}\mathcal{C} = e_n^{\mathsf{T}}$. Column $j$
    of $\mathcal{C}$ is $A^jb$, so the $j$-th entry of $p\,\mathcal{C}$ is $pA^jb$, and the
    $j$-th entry of $e_n^{\mathsf{T}}$ is $0$ for $j < n - 1$ and $1$ for $j = n - 1$. -/)]
theorem ctrb_lastRow_spec (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 := by
  intro 𝒞 p j hj
  have hdet : IsUnit 𝒞.det :=
    isUnit_iff_ne_zero.2 ((controllableOn_iff_det_ctrb A b one_pos).1 (hc 1 one_pos))
  have hp𝒞 : p * 𝒞 = (ccfB 1)ᵀ := by
    change (ccfB 1)ᵀ * 𝒞⁻¹ * 𝒞 = _
    exact (Matrix.mul_assoc _ _ _).trans (by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one])
  have h : (p * A ^ j * b) 0 0 = (p * 𝒞) 0 ⟨j, hj⟩ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h, hp𝒞]
  simp [ccfB]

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

/-- For a monic `χ` of degree `n` and a square `A`, `χ(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I`,
`β_i` the coefficients of `χ` (`Polynomial.aeval`). This is how Ackermann's formula evaluates the
desired polynomial at `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 17.1. -/
@[blueprint "thm:aeval-eq-pow-add-sum-of-monic"
  (title := "A monic polynomial evaluated at a matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let
    $\chi(\lambda) = \lambda^n + \beta_{n-1}\lambda^{n-1} + \dots + \beta_0 \in \mathbb{R}[\lambda]$
    be monic of degree $n$. Then
    \[
    \chi(A) = A^n + \beta_{n-1}A^{n-1} + \dots + \beta_1A + \beta_0I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~17.1.
  -/)
  (proof := /-- A monic polynomial of degree $n$ is $\lambda^n + \sum_{i<n}\beta_i\lambda^i$;
    evaluation at $A$ is an algebra homomorphism, sending $\lambda \mapsto A$ and the constant
    $\beta_i \mapsto \beta_iI$. -/)]
lemma aeval_eq_pow_add_sum_of_monic (A : Matrix (Fin n) (Fin n) ℝ) {χ : ℝ[X]} (hm : χ.Monic)
    (hd : χ.natDegree = n) :
    Polynomial.aeval A χ = A ^ n + ∑ i : Fin n, χ.coeff i • A ^ (i : ℕ) := by
  conv_lhs => rw [eq_X_pow_add_sum_fin_of_monic hm hd]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Helper (no book label, l17:cor:ackermann): if `PAP⁻¹ = A'` and `PB = B'` with `P`
invertible, then `A + BK` and `A' + B'(KP⁻¹)` have the same characteristic polynomial. -/
lemma charpoly_feedback_conj {A A' P : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hP : IsUnit P.det) (hA : P * A * P⁻¹ = A') (hB : P * B = B') (K : Matrix (Fin m) (Fin n) ℝ) :
    (A + B * K).charpoly = (A' + B' * (K * P⁻¹)).charpoly := by
  have h : A' + B' * (K * P⁻¹) = P * (A + B * K) * P⁻¹ := by
    rw [← hA, ← hB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [h, Matrix.charpoly_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hP]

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

/-- Helper (no book label, l17:lem:heymann): for a controllable `(A, B)`, the only `A`-invariant
subspace containing the range of `B` is the whole space. -/
lemma eq_top_of_controllable_of_invariant (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hc : ∀ T, 0 < T → ControllableOn A B T)
    (S : Submodule ℝ (Fin n → ℝ)) (hA : ∀ x ∈ S, A *ᵥ x ∈ S)
    (hB : ∀ w : Fin m → ℝ, B *ᵥ w ∈ S) : S = ⊤ := by
  have hn : Module.finrank ℝ (reachableSubspace A B) = n :=
    (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
  have htop : reachableSubspace A B = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hn, Module.finrank_fin_fun])
  have hle := (reachSub_extremal A B).2.2 S hA
    (by rintro _ ⟨w, rfl⟩; exact hB w)
  rw [htop] at hle
  exact top_le_iff.1 hle

/-- Helper (no book label, l17:lem:heymann): one step of Heymann's construction. If
`x₀, …, x_k` are independent with `x_{i+1} = Ax_i + Bu_i` and `k + 1 < n`, some input `w` makes
`Ax_k + Bw` independent of them. -/
lemma heymann_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) {k : ℕ} (hk : k + 1 < n)
    (x : Fin (k + 1) → Fin n → ℝ) (u : Fin k → Fin m → ℝ)
    (hrel : ∀ i : Fin k, x i.succ = A *ᵥ x i.castSucc + B *ᵥ u i) :
    ∃ w : Fin m → ℝ, A *ᵥ x (Fin.last k) + B *ᵥ w ∉ Submodule.span ℝ (Set.range x) := by
  by_contra! h
  set S := Submodule.span ℝ (Set.range x)
  have hB : ∀ w, B *ᵥ w ∈ S := fun w => by
    have h1 := h w
    have h0 := h 0
    rw [Matrix.mulVec_zero, add_zero] at h0
    simpa using S.sub_mem h1 h0
  have hgen : ∀ i, A *ᵥ x i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h 0
    · have : A *ᵥ x j.castSucc = x j.succ - B *ᵥ u j := by rw [hrel]; abel
      rw [this]
      exact S.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (hB _)
  have hA : ∀ y ∈ S, A *ᵥ y ∈ S := by
    have : S ≤ S.comap A.mulVecLin :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgen i)
    exact fun y hy => this hy
  have htop := eq_top_of_controllable_of_invariant A B hc S hA hB
  have h1 : Module.finrank ℝ S ≤ k + 1 := by
    have := finrank_range_le_card (R := ℝ) x
    rw [Fintype.card_fin] at this
    exact this
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- Helper (no book label, l17:lem:heymann): Heymann's sequence. For `b = Bv ≠ 0` and every
`k + 1 ≤ n` there are independent `x₀ = b, x₁, …, x_k` and inputs with `x_{i+1} = Ax_i + Bu_i`. -/
lemma heymann_seq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (b : Fin n → ℝ) (hb : b ≠ 0) :
    ∀ k : ℕ, k + 1 ≤ n → ∃ (x : Fin (k + 1) → Fin n → ℝ) (u : Fin k → Fin m → ℝ),
      x 0 = b ∧ (∀ i : Fin k, x i.succ = A *ᵥ x i.castSucc + B *ᵥ u i) ∧
      LinearIndependent ℝ x
  | 0, _ => ⟨fun _ => b, Fin.elim0, rfl, fun i => i.elim0,
      (linearIndependent_unique_iff (ι := Fin 1) (v := fun _ => b)).2 hb⟩
  | k + 1, hk => by
    obtain ⟨x, u, hx0, hrel, hli⟩ := heymann_seq A B hc b hb k (by omega)
    obtain ⟨w, hw⟩ := heymann_step A B hc (by omega) x u hrel
    refine ⟨Fin.snoc x (A *ᵥ x (Fin.last k) + B *ᵥ w), Fin.snoc u w, ?_, fun i => ?_,
      hli.finSnoc hw⟩
    · rw [← hx0]
      exact Fin.snoc_castSucc (α := fun _ => Fin n → ℝ) (i := 0) ..
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      · rw [Fin.succ_castSucc]
        simp only [Fin.snoc_castSucc]
        exact hrel j

/-- Heymann's lemma. Let `(A, B)` be controllable on every `[0, T]` (`ControllableOn`) and
`v ∈ ℝᵐ` with `b = Bv ≠ 0`. Then some `K₀ ∈ ℝ^{m×n}` makes the single-input pair `(A + BK₀, b)`
controllable on every `[0, T]`, `b` read as an `n × 1` matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 17.2. -/
@[blueprint "thm:heymann"
  (title := "Heymann's lemma")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, with
    $\dot x = Ax + Bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}),
    and let $v \in \mathbb{R}^m$ with $b = Bv \ne 0$. Then there is
    $K_0 \in \mathbb{R}^{m\times n}$ such that the single-input system
    \[
    \dot x = (A + BK_0)x + bu, \qquad b \in \mathbb{R}^{n\times 1},
    \]
    is controllable on $[0, T]$ for every $T > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~17.2.
  -/)
  (proof := /-- Build independent $x_1 = b, x_2, \dots, x_n$ with $x_{i+1} = Ax_i + Bu_i$. If
    $x_1, \dots, x_k$ ($k < n$) are built and $Ax_k + Bu$ lay in their span $S_k$ for every $u$,
    then $\mathcal{R}(B) \subseteq S_k$ (subtract $u = 0$) and $AS_k \subseteq S_k$ (as
    $Ax_i = x_{i+1} - Bu_i$), so $S_k$ would contain the reachable subspace
    (\cref{def:reachableSubspace}), which is $\mathbb{R}^n$ by controllability
    (\cref{thm:controllableOn-iff-rank-ctrb}), against $\dim S_k = k < n$. So some $u_k$ makes
    $x_{k+1}$ independent. With $X = [x_1\ \cdots\ x_n]$ invertible, let
    $K_0 = [u_1\ \cdots\ u_{n-1}\ 0]X^{-1}$. Then $(A + BK_0)x_i = x_{i+1}$, so
    $(A + BK_0)^{i-1}b = x_i$ and the controllability matrix of $(A + BK_0, b)$ is $X$, which is
    invertible. -/)]
theorem heymann (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (v : Fin m → ℝ) (hv : B *ᵥ v ≠ 0) :
    ∃ K₀ : Matrix (Fin m) (Fin n) ℝ,
      ∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim _ _) hv
    · exact ⟨n - 1, by omega⟩
  obtain ⟨x, u, hx0, hrel, hli⟩ := heymann_seq A B hc (B *ᵥ v) hv k le_rfl
  set X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => x j i
  have hXu : IsUnit X := Matrix.linearIndependent_col_iff_isUnit.1 hli
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).1 hXu
  set w : Fin (k + 1) → Fin m → ℝ := Fin.snoc (α := fun _ => Fin m → ℝ) u 0
  set U : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of fun i j => w j i
  refine ⟨U * X⁻¹, fun T hT => ?_⟩
  set A' := A + B * (U * X⁻¹)
  have hxj : ∀ j, x j = X *ᵥ Pi.single j 1 := fun j => by
    rw [mulVec_single_one]; rfl
  have hkey : ∀ j, (U * X⁻¹) *ᵥ x j = w j := fun j => by
    rw [hxj, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one,
      mulVec_single_one]
    rfl
  have hstep : ∀ i : Fin k, A' *ᵥ x i.castSucc = x i.succ := fun i => by
    rw [Matrix.add_mulVec, ← mulVec_mulVec, hkey, hrel]
    simp only [w, Fin.snoc_castSucc]
  have hpow : ∀ j (hj : j < k + 1), A' ^ j *ᵥ (B *ᵥ v) = x ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mulVec, ← hx0]; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
      exact hstep ⟨j, by omega⟩
  rw [controllableOn_iff_det_ctrb _ _ hT]
  have h𝒞 : (controllabilityMatrix A' (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
      (fun j : Fin (k + 1) => (j, (0 : Fin 1))) = X := by
    ext i j
    have := congrFun (hpow j j.2) i
    simp only [controllabilityMatrix, Matrix.submatrix_apply, Matrix.of_apply, id, X]
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [h𝒞]
  exact hdetX.ne_zero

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

/-- Helper (no book label, l17:thm:placement): the characteristic polynomial of the
complexification is the complexified characteristic polynomial. -/
lemma charpoly_complexify_eq_map (M : Matrix (Fin n) (Fin n) ℝ) :
    (complexify M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
  rw [← Matrix.charpoly_map]
  rfl

/-- Helper (no book label, l17:thm:placement): an uncontrollable pair has a mode that no state
feedback moves: some `μ ∈ ℂ` is a root of the characteristic polynomial of every `A + BK`. -/
lemma exists_fixed_mode_of_not_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ¬ ∀ T, 0 < T → ControllableOn A B T) :
    ∃ μ : ℂ, ∀ K : Matrix (Fin m) (Fin n) ℝ,
      ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 := by
  push Not at h
  obtain ⟨T, hT, hnc⟩ := h
  obtain ⟨η, μ, hη, hηA, hηB⟩ := (not_controllableOn_iff_exists_left_eigvec A B hT).1 hnc
  refine ⟨μ, fun K => ?_⟩
  rw [← charpoly_complexify_eq_map, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨η, hη, ?_⟩
  have hsplit : complexify (A + B * K) = complexify A + complexify B * complexify K := by
    ext i j
    simp [complexify, Matrix.mul_apply]
  rw [hsplit, Matrix.vecMul_sub, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηA, hηB,
    Matrix.zero_vecMul, add_zero, sub_eq_zero]
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]

/-- Helper (no book label, l17:thm:placement): the polynomial `∏ (λ - μᵢ)` of a
conjugate-closed list is the complexification of a monic real polynomial of degree `n`. -/
lemma exists_real_of_isConjClosed (μ : Fin n → ℂ) (hμ : IsConjClosed μ) :
    ∃ χ : ℝ[X], χ.Monic ∧ χ.natDegree = n ∧
      χ.map (algebraMap ℝ ℂ) = ∏ i, (X - Polynomial.C (μ i)) := by
  set q : ℂ[X] := ∏ i, (X - Polynomial.C (μ i))
  have hqm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hqd : q.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hconj : q.map (starRingEnd ℂ) = q := by
    have hq : q = ((Finset.univ.val.map μ).map fun a => X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hq, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hμ, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hlift : q ∈ lifts (algebraMap ℝ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    have h := congrArg (fun p => p.coeff k) hconj
    simp only [coeff_map] at h
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
    exact ⟨r, by rw [hr]; rfl⟩
  obtain ⟨χ, hmap, -, hχm⟩ := lifts_and_degree_eq_and_monic hlift hqm
  refine ⟨χ, hχm, ?_, hmap⟩
  rw [← hqd, ← hmap, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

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

/-- Helper (no book label, l17:thm:kleinman): the Hermitian form `η M η̄ᴴ` of a real matrix. -/
noncomputable def quadC (M : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) : ℂ :=
  η ⬝ᵥ (complexify M *ᵥ star η)

/-- Helper (no book label, l17:thm:kleinman): for symmetric real `M` and `η = a + ib`,
`η M η̄ = aᵀMa + bᵀMb`. -/
lemma quadC_eq_of_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (η : Fin n → ℂ) :
    quadC M η = (((fun i => (η i).re) ⬝ᵥ (M *ᵥ fun i => (η i).re) +
      (fun i => (η i).im) ⬝ᵥ (M *ᵥ fun i => (η i).im) : ℝ) : ℂ) := by
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hη : η = (fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ)) := by
    ext i
    simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hsη : star η = (fun i => (a i : ℂ)) - Complex.I • (fun i => (b i : ℂ)) := by
    ext i
    apply Complex.ext <;> simp [a, b]
  have hreal : ∀ x y : Fin n → ℝ, (fun i => (x i : ℂ)) ⬝ᵥ (complexify M *ᵥ fun i => (y i : ℂ)) =
      ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
    intro x y
    simp [dotProduct, mulVec, complexify, Complex.ofReal_sum, Finset.mul_sum]
  have hsym : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [quadC, hsη]
  conv_lhs => rw [hη]
  simp only [mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hreal, smul_eq_mul]
  rw [hsym]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Helper (no book label, l17:thm:kleinman): `ηX = μη` gives `η(XY)η̄ = μ (ηYη̄)`. -/
lemma quadC_mul_left {X Y : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* complexify X = μ • η) : quadC (X * Y) η = μ * quadC Y η := by
  rw [quadC, quadC, complexify_mul, ← mulVec_mulVec, dotProduct_mulVec, h, smul_dotProduct,
    smul_eq_mul]

/-- Helper (no book label, l17:thm:kleinman): `ηX = μη` gives `η(YXᵀ)η̄ = μ̄ (ηYη̄)`. -/
lemma quadC_mul_transpose {X Y : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* complexify X = μ • η) : quadC (Y * Xᵀ) η = star μ * quadC Y η := by
  have hs : complexify Xᵀ *ᵥ star η = star μ • star η := by
    have : complexify Xᵀ *ᵥ star η = star (η ᵥ* complexify X) := by
      ext i
      simp [mulVec, vecMul, dotProduct, complexify, mul_comm]
    rw [this, h, star_smul]
  rw [quadC, quadC, complexify_mul, ← mulVec_mulVec, hs, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Helper (no book label, l17:thm:kleinman): the form is additive. -/
lemma quadC_add (M N : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) :
    quadC (M + N) η = quadC M η + quadC N η := by
  have : complexify (M + N) = complexify M + complexify N := by ext i j; simp [complexify]
  rw [quadC, quadC, quadC, this, add_mulVec, dotProduct_add]

/-- Helper (no book label, l17:thm:kleinman): the form of `-M`. -/
lemma quadC_neg (M : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) :
    quadC (-M) η = -quadC M η := by
  have : complexify (-M) = -complexify M := by ext i j; simp [complexify]
  rw [quadC, quadC, this, neg_mulVec, dotProduct_neg]

/-- Helper (no book label, l17:thm:kleinman): `η(BBᵀ)η̄ = ‖Bᵀa‖² + ‖Bᵀb‖²`, `η = a + ib`. -/
lemma quadC_mul_transpose_self {k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (η : Fin n → ℂ) :
    quadC (B * Bᵀ) η = ((((fun i => (η i).re) ᵥ* B) ⬝ᵥ ((fun i => (η i).re) ᵥ* B) +
      ((fun i => (η i).im) ᵥ* B) ⬝ᵥ ((fun i => (η i).im) ᵥ* B) : ℝ) : ℂ) := by
  have h : ∀ x : Fin n → ℝ, x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = (x ᵥ* B) ⬝ᵥ (x ᵥ* B) := fun x => by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [quadC_eq_of_symm (by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) η, h, h]

/-- `l17:thm:kleinman` Let `(A, B)` be controllable, `T > 0`, and
`W̄_T = ∫_0^T e^{-At}BBᵀe^{-Aᵀt} dt`. Then `W̄_T` is symmetric positive definite,
`AW̄_T + W̄_TAᵀ = BBᵀ - e^{-AT}BBᵀe^{-AᵀT}`, and `u = Kx` with `K = -BᵀW̄_T⁻¹` makes
`A + BK = A - BBᵀW̄_T⁻¹` Hurwitz.
DECISION: `W̄_T` is the approved `gramian (-A) B T` (`e^{-At} = NormedSpace.exp ((t` : ℝ) • (-A)));
`e^{-AᵀT}` is
`(NormedSpace.exp ((T : ℝ) • (-A)))ᵀ`. -/
private theorem gramian_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    let W := gramian (-A) B T
    let K := -(Bᵀ * W⁻¹)
    W.PosDef ∧
    A * W + W * Aᵀ = B * Bᵀ - NormedSpace.exp ((T : ℝ) • (-A)) * B * Bᵀ * (NormedSpace.exp ((T : ℝ)
        • (-A)))ᵀ ∧
    A + B * K = A - B * Bᵀ * W⁻¹ ∧ IsHurwitz (A + B * K) := by
  intro W K
  -- `(-A, B)` is controllable
  have hcn : ∀ T, 0 < T → ControllableOn (-A) B T := by
    intro T' hT'
    rw [controllableOn_iff_rank_ctrb (-A) B hT']
    have hS := eq_top_of_controllable_of_invariant A B hc (reachableSubspace (-A) B)
      (fun x hx => by
        have h2 := (reachableSubspace (-A) B).neg_mem ((reachSub_extremal (-A) B).1 x hx)
        rwa [Matrix.neg_mulVec, neg_neg] at h2)
      (fun w => by
        have := pow_mul_mulVec_mem_range (-A) B 0 w
        rw [pow_zero, Matrix.one_mul] at this
        exact this)
    change Module.finrank ℝ (reachableSubspace (-A) B) = n
    rw [hS, finrank_top, Module.finrank_fin_fun]
  have hW : W.PosDef := (controllableOn_iff_gramian_posDef (-A) B hT).1 (hcn T hT)
  have hWsym : Wᵀ = W := gramian_transpose (-A) B T
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW.det_pos.ne'
  set E := NormedSpace.exp ((T : ℝ) • (-A)) * B * Bᵀ * (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ with
      hEdef
  -- the Lyapunov identity, by the fundamental theorem of calculus
  set F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => NormedSpace.exp ((t : ℝ) • (-A)) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • (-A)))ᵀ
  have hFc : Continuous F := continuous_gramian_integrand (-A) B
  have key : (-A) * W + W * (-A)ᵀ = F T - F 0 := by
    ext i j
    have h1 := intervalIntegral_lyap (-A) F hFc 0 T i j
    have h2 : ∫ t in (0)..T, ((-A) * F t + F t * (-A)ᵀ) i j = F T i j - F 0 i j := by
      refine integral_eq_sub_of_hasDerivAt (f := fun t => F t i j) (fun t _ => ?_) ?_
      · exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gramian_integrand (-A) B t)
      · exact (((continuous_const.matrix_mul hFc).add
          (hFc.matrix_mul continuous_const)).matrix_elem i j).intervalIntegrable 0 T
    rw [Matrix.sub_apply, ← h2, h1]
    rfl
  have hF0 : F 0 = B * Bᵀ := by simp [F]
  have hlyap : A * W + W * Aᵀ = B * Bᵀ - E := by
    have : A * W + W * Aᵀ = -((-A) * W + W * (-A)ᵀ) := by
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_add, neg_neg, neg_neg]
    rw [this, key, hF0, neg_sub]
  have hK : A + B * K = A - B * Bᵀ * W⁻¹ := by
    simp only [K, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  refine ⟨hW, hlyap, hK, (isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
  -- a left eigenvector of the closed loop
  rw [mem_spectrum_iff_det] at hμ
  obtain ⟨η, hη, hη0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hμ
  have heig : η ᵥ* complexify (A + B * K) = μ • η := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] at hη0
    exact (sub_eq_zero.1 hη0).symm
  set Acl := A + B * K
  have hcl : Acl * W + W * Aclᵀ = -(B * Bᵀ + E) := by
    have h1 : Acl * W = A * W - B * Bᵀ := by
      rw [show Acl = A - B * Bᵀ * W⁻¹ from hK, Matrix.sub_mul, Matrix.mul_assoc (B * Bᵀ),
        Matrix.nonsing_inv_mul W hWu, Matrix.mul_one]
    have h2 : W * Aclᵀ = W * Aᵀ - B * Bᵀ := by
      rw [show Acl = A - B * Bᵀ * W⁻¹ from hK, Matrix.transpose_sub, Matrix.mul_sub,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hWsym, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hWu,
        Matrix.one_mul]
    rw [h1, h2, sub_add_sub_comm, hlyap]
    abel
  have hE : E = (NormedSpace.exp ((T : ℝ) • (-A)) * B) * (NormedSpace.exp ((T : ℝ) • (-A)) * B)ᵀ :=
      by
    rw [Matrix.transpose_mul, hEdef]
    simp only [Matrix.mul_assoc]
  have hq := congrArg (fun M => quadC M η) hcl
  rw [quadC_add, quadC_mul_left heig, quadC_mul_transpose heig, quadC_neg, quadC_add,
    quadC_eq_of_symm hWsym, quadC_mul_transpose_self, hE, quadC_mul_transpose_self] at hq
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hre := congrArg Complex.re hq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hη
    ext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hwpos : 0 < a ⬝ᵥ (W *ᵥ a) + b ⬝ᵥ (W *ᵥ b) := by
    have ha := hW.posSemidef.dotProduct_mulVec_nonneg a
    have hb := hW.posSemidef.dotProduct_mulVec_nonneg b
    simp only [star_trivial] at ha hb
    rcases hab with h | h
    · have := hW.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
    · have := hW.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
  have hsB := dotProduct_self_star_nonneg (a ᵥ* B)
  have hsB' := dotProduct_self_star_nonneg (b ᵥ* B)
  have hsE := dotProduct_self_star_nonneg (a ᵥ* (NormedSpace.exp ((T : ℝ) • (-A)) * B))
  have hsE' := dotProduct_self_star_nonneg (b ᵥ* (NormedSpace.exp ((T : ℝ) • (-A)) * B))
  simp only [star_trivial] at hsB hsB' hsE hsE'
  by_contra hnot
  push Not at hnot
  have hμ0 : μ.re = 0 := by nlinarith
  have hB0a : a ᵥ* B = 0 := by
    rw [← dotProduct_self_eq_zero]
    nlinarith
  have hB0b : b ᵥ* B = 0 := by
    rw [← dotProduct_self_eq_zero]
    nlinarith
  have hηB : η ᵥ* complexify B = 0 := by
    ext l
    apply Complex.ext
    · exact (congrFun (re_vecMul_toℂ η B) l).trans (congrFun hB0a l)
    · exact (congrFun (im_vecMul_toℂ η B) l).trans (congrFun hB0b l)
  have hηA : η ᵥ* complexify A = μ • η := by
    have hsplit : complexify Acl = complexify A + complexify B * complexify K := by
      ext i j
      simp [Acl, complexify, Matrix.mul_apply]
    rw [hsplit, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηB, Matrix.zero_vecMul,
      add_zero] at heig
    exact heig
  exact (not_controllableOn_iff_exists_left_eigvec A B hT).2 ⟨η, μ, hη, hηA, hηB⟩ (hc T hT)

/-- Helper (no book label, l17:thm:ltv): Cauchy–Schwarz for a positive semidefinite form,
`(uᵀWv)² ≤ (uᵀWu)(vᵀWv)`. -/
lemma sq_dotProduct_mulVec_le {W : Matrix (Fin n) (Fin n) ℝ} (hWs : Wᵀ = W)
    (hW : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (W *ᵥ x)) (u v : Fin n → ℝ) :
    (u ⬝ᵥ (W *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (W *ᵥ u)) * (v ⬝ᵥ (W *ᵥ v)) := by
  have hsym : v ⬝ᵥ (W *ᵥ u) = u ⬝ᵥ (W *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hWs, dotProduct_comm]
  have hq : ∀ s : ℝ, 0 ≤ u ⬝ᵥ (W *ᵥ u) - 2 * s * (u ⬝ᵥ (W *ᵥ v)) +
      s ^ 2 * (v ⬝ᵥ (W *ᵥ v)) := by
    intro s
    have := hW (u - s • v)
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym] at this
    nlinarith
  rcases (hW v).lt_or_eq with hv | hv
  · have := hq ((u ⬝ᵥ (W *ᵥ v)) / (v ⬝ᵥ (W *ᵥ v)))
    rw [div_pow] at this
    have h2 : (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) ≤ u ⬝ᵥ (W *ᵥ u) := by
      have e : 2 * (u ⬝ᵥ (W *ᵥ v) / v ⬝ᵥ (W *ᵥ v)) * u ⬝ᵥ (W *ᵥ v) -
          (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) ^ 2 * v ⬝ᵥ (W *ᵥ v) =
          (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) := by
        field_simp
        ring
      linarith
    rwa [div_le_iff₀ hv] at h2
  · -- `vᵀWv = 0` forces `uᵀWv = 0`
    have h0 : u ⬝ᵥ (W *ᵥ v) = 0 := by
      by_contra hne
      have h1 := hq ((u ⬝ᵥ (W *ᵥ u) + 1) / (2 * (u ⬝ᵥ (W *ᵥ v))))
      rw [← hv, mul_zero, add_zero] at h1
      have h2 : 2 * ((u ⬝ᵥ (W *ᵥ u) + 1) / (2 * (u ⬝ᵥ (W *ᵥ v)))) * (u ⬝ᵥ (W *ᵥ v)) =
          u ⬝ᵥ (W *ᵥ u) + 1 := by
        field_simp
      linarith
    rw [h0, ← hv]
    simp

/-- Helper (no book label, l17:thm:ltv): if `c₁‖x‖² ≤ xᵀWx ≤ c₂‖x‖²` (`c₁ > 0`, `W` symmetric
and invertible), then `‖x‖² ≤ c₂ xᵀW⁻¹x` and `c₁ xᵀW⁻¹x ≤ ‖x‖²`. -/
lemma inv_quad_bounds {W : Matrix (Fin n) (Fin n) ℝ} (hWs : Wᵀ = W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂)
    (hb : ∀ x : Fin n → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x) ∧ x ⬝ᵥ (W *ᵥ x) ≤ c₂ * (x ⬝ᵥ x))
    (hWu : IsUnit W.det) (x : Fin n → ℝ) :
    x ⬝ᵥ x ≤ c₂ * (x ⬝ᵥ (W⁻¹ *ᵥ x)) ∧ c₁ * (x ⬝ᵥ (W⁻¹ *ᵥ x)) ≤ x ⬝ᵥ x := by
  set y := W⁻¹ *ᵥ x
  have hx : x = W *ᵥ y := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv W hWu, one_mulVec]
  have hq : x ⬝ᵥ y = y ⬝ᵥ (W *ᵥ y) := by
    conv_lhs => rw [hx]
    rw [dotProduct_comm]
  have hxx : x ⬝ᵥ x = y ⬝ᵥ (W *ᵥ x) := by
    calc x ⬝ᵥ x = (W *ᵥ y) ⬝ᵥ x := by rw [← hx]
      _ = y ⬝ᵥ (W *ᵥ x) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hWs, dotProduct_comm]
  have hdd : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ z := fun z => by
    simpa using dotProduct_self_star_nonneg z
  have hWn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ (W *ᵥ z) := fun z =>
    le_trans (mul_nonneg hc₁.le (hdd z)) (hb z).1
  have hcs1 := sq_dotProduct_mulVec_le (W := 1) (by simp) (fun z => by simpa using hdd z) x y
  simp only [one_mulVec] at hcs1
  have hcsW := sq_dotProduct_mulVec_le hWs hWn y x
  rw [← hxx, ← hq] at hcsW
  have hy := (hb y).1
  have hxW := (hb x).2
  rw [← hq] at hy
  have hq0 : 0 ≤ x ⬝ᵥ y := le_trans (mul_nonneg hc₁.le (hdd y)) hy
  constructor
  · rcases (hdd x).lt_or_eq with h | h
    · have : (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ y) * (c₂ * (x ⬝ᵥ x)) :=
        hcsW.trans (mul_le_mul_of_nonneg_left hxW hq0)
      nlinarith
    · rw [← h]
      exact mul_nonneg hc₂ hq0
  · rcases hq0.lt_or_eq with h | h
    · nlinarith [hdd x, hdd y]
    · rw [← h, mul_zero]
      exact hdd x

/-- Helper (no book label, l17:thm:ltv): `vᵀ(GGᵀ)v = ‖Gᵀv‖²`. -/
lemma dotProduct_mul_transpose_mulVec {k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((G * Gᵀ) *ᵥ v) = (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- Helper (no book label, l17:thm:ltv): the sliding-window Gramian is symmetric. -/
lemma slidingGramian_transpose (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T t : ℝ) :
    (slidingGramian A B T t)ᵀ = slidingGramian A B T t := by
  ext i j
  simp only [Matrix.transpose_apply, slidingGramian, Matrix.of_apply]
  congr 1
  funext τ
  rw [← Matrix.transpose_apply (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Helper (no book label, l17:thm:ltv): a solution of `ẋ = A(t)x` on `[t₀, ∞)` with `A`
continuous has the derivative `A(t)x(t)` within `[t₀, ∞)` at every `t ≥ t₀`. -/
lemma IsLTVSolutionOn.hasDerivWithinAt_of_continuous {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {t₀ : ℝ} {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn (Set.Ici t₀) A x)
    {t : ℝ} (ht : t₀ ≤ t) : HasDerivWithinAt x (A t *ᵥ x t) (Set.Ici t₀) t := by
  have hpc : IsPiecewiseContinuousOn (Set.Ici t₀) A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  have hI := Set.ordConnected_Ici (a := t₀)
  have hd := stm_hasDerivWithinAt_matrix hI hpc Set.self_mem_Ici (Set.mem_Ici.2 ht)
    hA.continuousWithinAt
  have hd' := hasDerivWithinAt_mulVec hd (hasDerivWithinAt_const t (Set.Ici t₀) (x t₀))
  rw [Matrix.mulVec_zero, add_zero, ← mulVec_mulVec,
    ← ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx (Set.mem_Ici.2 ht)] at hd'
  exact hd'.congr (fun s hs => ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx hs)
    (ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx (Set.mem_Ici.2 ht))

/-- `l17:thm:ltv` Let `A(·)`, `B(·)` be continuous (and bounded, §17.6.1), let
`ẋ = A(t)x + B(t)u` be uniformly controllable with horizon `T` (constants `c₁`, `c₂`), and
`u = K(t)x` with `K(t) = -B(t)ᵀW̄_T(t)⁻¹`. Then along every trajectory of the closed loop
`ẋ = (A(t) + B(t)K(t))x` the function `V(t, x) = xᵀW̄_T(t)⁻¹x` satisfies
`(d/dt)V(t, x(t)) = -‖B(t)ᵀW̄_T(t)⁻¹x(t)‖₂² - ‖B(t + T)ᵀΦ(t, t + T)ᵀW̄_T(t)⁻¹x(t)‖₂² ≤ 0`, and the
closed loop is uniformly stable: `‖x(t)‖₂ ≤ √(c₂/c₁)‖x(t₀)‖₂` for all `t ≥ t₀`.
DECISION: trajectories are solutions on `[t₀, ∞)` (approved `IsLTVSolutionOn`) for every real
`t₀`; the derivative is taken within `[t₀, ∞)` (one-sided at `t₀`); "uniformly stable" is stated
as the displayed bound, the form the theorem gives; the bridge to Ch. 11's `IsUniformlyStableLTV` is
`gramian_feedback_ltv_uniformlyStable`. -/
private theorem gramian_feedback_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (slidingGramian A B T t)⁻¹
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => -((B t)ᵀ * H t)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t →
        let w₁ := (B t)ᵀ *ᵥ (H t *ᵥ x t)
        let w₂ := (B (t + T))ᵀ *ᵥ ((stm A t (t + T))ᵀ *ᵥ (H t *ᵥ x t))
        HasDerivWithinAt (fun s => x s ⬝ᵥ (H s *ᵥ x s)) (-(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂)
          (Set.Ici t₀) t ∧
        -(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂ ≤ 0 ∧
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
  intro H K t₀ x hx
  obtain ⟨hc₁, hc₁₂, hUb⟩ := hU
  set W := slidingGramian A B T with hWdef
  set Acl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => A t + B t * K t
  set E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => stm A s (s + T) * B (s + T) * (B (s + T))ᵀ * (stm A s (s + T))ᵀ
  have hWs : ∀ s, (W s)ᵀ = W s := slidingGramian_transpose A B T
  have hdd : ∀ {k : ℕ} (z : Fin k → ℝ), 0 ≤ z ⬝ᵥ z := fun z => by
    simpa using dotProduct_self_star_nonneg z
  have hWb : ∀ s (v : Fin n → ℝ), c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W s *ᵥ v) ∧
      v ⬝ᵥ (W s *ᵥ v) ≤ c₂ * (v ⬝ᵥ v) := by
    intro s v
    have h1 := (hUb s).1.dotProduct_mulVec_nonneg v
    have h2 := (hUb s).2.dotProduct_mulVec_nonneg v
    have hsm : ∀ c : ℝ, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v := fun c => by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h1 h2
    constructor <;> linarith
  have hWu : ∀ s, IsUnit (W s).det := by
    intro s
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
    intro a b hab
    have h0 : W s *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h1 := (hWb s (a - b)).1
    rw [h0, dotProduct_zero] at h1
    have h2 : (a - b) ⬝ᵥ (a - b) = 0 := le_antisymm (by nlinarith [hdd (a - b)]) (hdd _)
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => A s * W s + W s * (A s)ᵀ + E s - B s * (B s)ᵀ
  have hWd : ∀ s, HasDerivAt W (W' s) s := fun s =>
    (hasDerivAt_slidingGramian A B hA hB hAb hBb T hT s).1
  set H' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => -(H s * W' s * H s)
  have hHd : ∀ s, HasDerivAt H (H' s) s := fun s =>
    hasDerivWithinAt_univ.1 (hasDerivWithinAt_matrix_inv (hWd s).hasDerivWithinAt (hWu s))
  have hHs : ∀ s, (H s)ᵀ = H s := fun s => by
    rw [show H s = (W s)⁻¹ from rfl, Matrix.transpose_nonsing_inv, hWs]
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun s => (hHd s).continuousAt
  have hAcl : Continuous Acl :=
    hA.add (hB.matrix_mul (hB.matrix_transpose.matrix_mul hHc).neg)
  have hWH : ∀ s, W s * H s = 1 := fun s => Matrix.mul_nonsing_inv _ (hWu s)
  have hHW : ∀ s X, H s * (W s * X) = X := fun s X => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hWu s), Matrix.one_mul]
  have halg : ∀ s, (Acl s)ᵀ * H s + H s * Acl s + H' s =
      -(H s * (B s * (B s)ᵀ) * H s) - H s * E s * H s := by
    intro s
    simp only [Acl, K, H', W', Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hHs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hWH, hHW,
      Matrix.mul_one]
    abel
  have hHdot : ∀ s v, v ⬝ᵥ (H s *ᵥ (H s *ᵥ v)) = (H s *ᵥ v) ⬝ᵥ (H s *ᵥ v) := fun s v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hHs]
  have hval : ∀ s, x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s) =
      -(((B s)ᵀ *ᵥ (H s *ᵥ x s)) ⬝ᵥ ((B s)ᵀ *ᵥ (H s *ᵥ x s))) -
        ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s))) ⬝ᵥ
          ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s))) := by
    intro s
    have hE : E s = (stm A s (s + T) * B (s + T)) * (stm A s (s + T) * B (s + T))ᵀ := by
      simp only [E, Matrix.transpose_mul, Matrix.mul_assoc]
    have key : ∀ G : Matrix (Fin n) (Fin n) ℝ, x s ⬝ᵥ ((H s * G * H s) *ᵥ x s) =
        (H s *ᵥ x s) ⬝ᵥ (G *ᵥ (H s *ᵥ x s)) := fun G => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hHs]
    rw [halg, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, key, key, hE,
      dotProduct_mul_transpose_mulVec, dotProduct_mul_transpose_mulVec, Matrix.transpose_mul,
      ← mulVec_mulVec]
  have hV : ∀ s, t₀ ≤ s → HasDerivWithinAt (fun r => x r ⬝ᵥ (H r *ᵥ x r))
      (x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s)) (Set.Ici t₀) s := fun s hs =>
    (hasDerivWithinAt_quadForm_ltv (Set.Ici t₀) Set.ordConnected_Ici Acl
      (isPiecewiseContinuousOn_of_continuousOn hAcl.continuousOn) H H' (fun r _ => hHs r)
      (fun r _ => (hHd r).hasDerivWithinAt) x hx).1 s hs
      (hx.hasDerivWithinAt_of_continuous hAcl hs)
  have hneg : ∀ s, x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s) ≤ 0 := fun s => by
    rw [hval]
    nlinarith [hdd ((B s)ᵀ *ᵥ (H s *ᵥ x s)),
      hdd ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s)))]
  intro t ht w₁ w₂
  have hVt := hV t ht
  rw [hval] at hVt
  refine ⟨hVt, by rw [← hval]; exact hneg t, ?_⟩
  -- `V` is nonincreasing on `[t₀, ∞)`
  have hanti : AntitoneOn (fun r => x r ⬝ᵥ (H r *ᵥ x r)) (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun s hs => (hV s hs).continuousWithinAt) (fun s hs => ?_) (fun s _ => hneg s)
    rw [interior_Ici] at hs ⊢
    exact (hV s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
  have hle := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hb1 := (inv_quad_bounds (hWs t) hc₁ (hc₁.le.trans hc₁₂) (hWb t) (hWu t) (x t)).1
  have hb2 := (inv_quad_bounds (hWs t₀) hc₁ (hc₁.le.trans hc₁₂) (hWb t₀) (hWu t₀) (x t₀)).2
  simp only at hle
  have hfin : x t ⬝ᵥ x t ≤ c₂ / c₁ * (x t₀ ⬝ᵥ x t₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
    nlinarith [mul_le_mul_of_nonneg_left hle hc₂]
  rw [← Real.sqrt_mul (div_nonneg (hc₁.le.trans hc₁₂) hc₁.le)]
  exact Real.sqrt_le_sqrt hfin

/-- Helper (no book label, l17:cor:rate): `(c • I)⁻¹ = c⁻¹ • I` for `c ≠ 0`. -/
lemma inv_smul_one_of_ne {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.one_mul, one_smul])

/-- Helper (no book label, l17:cor:rate): shifting `A` by `γI` scales the transition matrix,
`Φ_{A+γI}(t, τ) = e^{γ(t - τ)}Φ_A(t, τ)`. -/
lemma stm_add_smul_one (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A) (γ t τ : ℝ) :
    stm (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) t τ =
      Real.exp (γ * (t - τ)) • stm A t τ := by
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  set e : ℝ → ℝ := fun s => Real.exp (γ * s)
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hne : ∀ s, e s ≠ 0 := fun s => (Real.exp_pos _).ne'
  set P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => e s • 1
  set P' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (e s * (γ * 1)) • 1
  have hPc : Continuous P := he.smul continuous_const
  have hP'c : Continuous P' := (he.mul continuous_const).smul continuous_const
  have hPinv : ∀ s ∈ Set.univ, IsUnit (P s).det := fun s _ => by
    have h1 : P s * ((e s)⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (hne s), Matrix.one_mul, one_smul]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h1)
  have hP' : ∀ s ∈ Set.univ, s ∉ (∅ : Set ℝ) → HasDerivWithinAt P (P' s) Set.univ s :=
    fun s _ _ => by
      have h1 : HasDerivAt e (e s * (γ * 1)) s :=
        (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul γ)
      exact (h1.smul_const (1 : Matrix (Fin n) (Fin n) ℝ)).hasDerivWithinAt
  have h := stm_change_of_variables Set.univ Set.ordConnected_univ A hpc P P' hPc.continuousOn
    hPinv ∅ (by simp) hP' (isPiecewiseContinuousOn_of_continuousOn hP'c.continuousOn) t trivial
    τ trivial
  have hfun : (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) =
      fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    funext s
    simp only [P, P', inv_smul_one_of_ne (hne s), smul_mul_smul_comm, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_one]
    rw [mul_inv_cancel₀ (hne s), one_smul, add_comm]
    congr 2
    field_simp [hne s]
  rw [hfun] at h
  rw [h]
  simp only [P, inv_smul_one_of_ne (hne τ), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, e]
  congr 1
  rw [← Real.exp_neg, ← Real.exp_add]
  ring_nf

/-- Helper (no book label, l17:cor:rate): `vᵀ(∫ G)v = ∫ vᵀGv` for an entrywise integral of a
continuous matrix function. -/
lemma dotProduct_of_integral_mulVec (g : ℝ → Matrix (Fin n) (Fin n) ℝ) (hg : Continuous g)
    (a b : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j => ∫ τ in a..b, g τ i j) *ᵥ v) = ∫ τ in a..b, v ⬝ᵥ (g τ *ᵥ v) := by
  have hge : ∀ i j, Continuous fun τ => g τ i j := fun i j => hg.matrix_elem i j
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  have hc : ∀ i j, Continuous fun τ => v i * (g τ i j * v j) := fun i j => by
    have := hge i j
    fun_prop
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (show Continuous fun τ => ∑ j, v i * (g τ i j * v j) from
      continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Helper (no book label, l17:cor:rate): the integrand of the sliding Gramian is continuous in
`τ`. -/
lemma continuous_slidingGramian_integrand (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B) (t : ℝ) :
    Continuous fun τ => stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ := by
  have hc : Continuous fun τ => stm A t τ :=
    continuousOn_univ.1 (stm_snd Set.ordConnected_univ
      (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn) trivial).1
  exact ((hc.matrix_mul hB).matrix_mul hB.matrix_transpose).matrix_mul hc.matrix_transpose

/-- Helper (no book label, l17:cor:rate): `W̄_T^{(γ)}` for `(A, B)` is the sliding Gramian of
`(A + γI, B)`. -/
lemma weightedSlidingGramian_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (T γ t : ℝ) :
    weightedSlidingGramian A B T γ t =
      slidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T t := by
  ext i j
  simp only [weightedSlidingGramian, slidingGramian, Matrix.of_apply, stm_add_smul_one A hA]
  congr 1
  funext τ
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_apply,
    smul_eq_mul]
  rw [show 2 * γ * (t - τ) = γ * (t - τ) + γ * (t - τ) by ring, Real.exp_add]
  ring

/-- Helper (no book label, l17:thm:ltv): the Loewner bounds of uniform controllability as
quadratic-form bounds. -/
lemma quad_bounds_of_isUniformlyControllable {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {T c₁ c₂ : ℝ} (hU : IsUniformlyControllable A B T c₁ c₂)
    (t : ℝ) (v : Fin n → ℝ) :
    c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ∧
      v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ≤ c₂ * (v ⬝ᵥ v) := by
  have h1 := (hU.2.2 t).1.dotProduct_mulVec_nonneg v
  have h2 := (hU.2.2 t).2.dotProduct_mulVec_nonneg v
  have hsm : ∀ c : ℝ, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v := fun c => by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

/-- Helper (no book label, l17:cor:rate): quadratic-form bounds give the Loewner bounds of
uniform controllability. -/
lemma isUniformlyControllable_of_quad_bounds {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {T c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hb : ∀ t (v : Fin n → ℝ), c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ∧
      v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ≤ c₂ * (v ⬝ᵥ v)) :
    IsUniformlyControllable A B T c₁ c₂ := by
  refine ⟨hc₁, hc₁₂, fun t => ⟨?_, ?_⟩⟩
  all_goals
    have hsm : ∀ (c : ℝ) (v : Fin n → ℝ), (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v :=
      fun c v => by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        slidingGramian_transpose, Matrix.transpose_smul, Matrix.transpose_one]
    · have := hb t v
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      linarith [this.1, this.2]

/-- Helper (no book label, l17:cor:rate): `(A + γI, B)` is uniformly controllable with constants
`e^{-2γT}c₁`, `c₂` when `(A, B)` is, with `c₁`, `c₂` (`γ ≥ 0`). -/
lemma isUniformlyControllable_shift (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B) {T c₁ c₂ : ℝ}
    (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsUniformlyControllable (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T
      (Real.exp (-2 * γ * T) * c₁) c₂ := by
  have ⟨hc₁, hc₁₂, _⟩ := hU
  have hE1 : Real.exp (-2 * γ * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine isUniformlyControllable_of_quad_bounds (mul_pos (Real.exp_pos _) hc₁)
    ((mul_le_of_le_one_left hc₁.le hE1).trans hc₁₂) fun t v => ?_
  set M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ
  have hMc : Continuous M := continuous_slidingGramian_integrand A B hA hB t
  set q : ℝ → ℝ := fun τ => v ⬝ᵥ (M τ *ᵥ v)
  have hqc : Continuous q := continuous_const.dotProduct (hMc.matrix_mulVec continuous_const)
  have hq0 : ∀ τ, 0 ≤ q τ := fun τ => by
    have : M τ = (stm A t τ * B τ) * (stm A t τ * B τ)ᵀ := by
      simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [q]
    rw [this, dotProduct_mul_transpose_mulVec]
    simpa using dotProduct_self_star_nonneg ((stm A t τ * B τ)ᵀ *ᵥ v)
  set w : ℝ → ℝ := fun τ => Real.exp (2 * γ * (t - τ))
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub continuous_id))
  have hW : v ⬝ᵥ (slidingGramian A B T t *ᵥ v) = ∫ τ in t..(t + T), q τ :=
    dotProduct_of_integral_mulVec M hMc t (t + T) v
  have hWγ : v ⬝ᵥ (slidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T t *ᵥ v)
      = ∫ τ in t..(t + T), w τ * q τ := by
    rw [← weightedSlidingGramian_eq A B hA]
    have : weightedSlidingGramian A B T γ t =
        Matrix.of fun i j => ∫ τ in t..(t + T), (w τ • M τ) i j := by
      ext i j
      simp [weightedSlidingGramian, w, M]
    rw [this]
    refine (dotProduct_of_integral_mulVec (fun τ => w τ • M τ) (hwc.smul hMc) _ _ v).trans ?_
    congr 1
    funext τ
    simp only [q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : t ≤ t + T := by linarith
  have hb := quad_bounds_of_isUniformlyControllable hU t v
  rw [hW] at hb
  rw [hWγ]
  constructor
  · have hmono : ∫ τ in t..(t + T), Real.exp (-2 * γ * T) * q τ ≤ ∫ τ in t..(t + T), w τ * q τ :=
      intervalIntegral.integral_mono_on hle ((continuous_const.mul hqc).intervalIntegrable _ _)
        ((hwc.mul hqc).intervalIntegrable _ _) fun τ hτ =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hτ.2])) (hq0 τ)
    rw [intervalIntegral.integral_const_mul] at hmono
    nlinarith [hb.1, Real.exp_pos (-2 * γ * T)]
  · have hmono : ∫ τ in t..(t + T), w τ * q τ ≤ ∫ τ in t..(t + T), q τ :=
      intervalIntegral.integral_mono_on hle ((hwc.mul hqc).intervalIntegrable _ _)
        (hqc.intervalIntegrable _ _) fun τ hτ =>
          mul_le_of_le_one_left (hq0 τ) (Real.exp_le_one_iff.2 (by nlinarith [hτ.1]))
    linarith [hb.2]

/-- Let `A(·)`, `B(·)` be continuous with bounded entries, let `ẋ = A(t)x + B(t)u` be uniformly
controllable with horizon `T > 0` and constants `c₁`, `c₂` (`IsUniformlyControllable`), and let
`γ > 0`. With `K_γ(t) = -B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹` (`weightedSlidingGramian`), every solution `x`
of the closed loop `ẋ = (A(t) + B(t)K_γ(t))x` on `[t₀, ∞)` (`IsLTVSolutionOn`), for any real
`t₀`, satisfies `‖x(t)‖₂ ≤ e^{γT}√(c₂/c₁)e^{-γ(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀`. In the
sense of Ch. 11 this is `isUniformlyExponentiallyStableLTV_gramian_feedback`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 17.2. -/
@[blueprint "thm:gramian-feedback-rate"
  (title := "Gramian feedback with a prescribed rate")
  (latexEnv := "corollary")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, let
    $T > 0$, let $\dot x = A(t)x + B(t)u$ be uniformly controllable with horizon $T$ and
    constants $c_1$, $c_2$ (\cref{def:isUniformlyControllable}), and let $\gamma > 0$. Let
    $u = K_\gamma(t)x$ with
    \[
    K_\gamma(t) = -B(t)^{\mathsf{T}}\bigl(\bar W_T^{(\gamma)}(t)\bigr)^{-1}
    \]
    (\cref{def:weightedSlidingGramian}). Then for every $t_0 \in \mathbb{R}$, every solution
    $x$ of the closed loop $\dot x = \bigl(A(t) + B(t)K_\gamma(t)\bigr)x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le e^{\gamma T}\sqrt{c_2/c_1}\;e^{-\gamma(t - t_0)}\lVert x(t_0)\rVert_2
    \qquad\text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~17.2.
  -/)
  (proof := /-- $\bar W_T^{(\gamma)}(t)$ is the sliding-window Gramian of the pair
    $(A + \gamma I, B)$, whose state transition matrix is $e^{\gamma(t - \tau)}\Phi(t, \tau)$.
    On the window $t \le \tau \le t + T$ the weight satisfies
    $e^{-2\gamma T} \le e^{2\gamma(t - \tau)} \le 1$, and the integrand is positive
    semidefinite, so
    $e^{-2\gamma T}c_1I \le \bar W_T^{(\gamma)}(t) \le c_2I$: the shifted pair, again
    continuous with bounded entries, is uniformly controllable with constants
    $e^{-2\gamma T}c_1$ and $c_2$, and $K_\gamma$ is its Gramian gain. Let $x$ solve the closed
    loop and put $z(t) = e^{\gamma(t - t_0)}x(t)$; then
    $\dot z = (A(t) + \gamma I + B(t)K_\gamma(t))z$ and $z(t_0) = x(t_0)$.
    Applied to the shifted pair, \cref{thm:sqrt-ltvSolution-le-of-isUniformlyControllable} gives
    $\lVert z(t)\rVert_2 \le \sqrt{c_2/(e^{-2\gamma T}c_1)}\,\lVert z(t_0)\rVert_2
    = e^{\gamma T}\sqrt{c_2/c_1}\,\lVert x(t_0)\rVert_2$, and
    $\lVert x(t)\rVert_2 = e^{-\gamma(t - t_0)}\lVert z(t)\rVert_2$. -/)]
theorem gramian_feedback_rate (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ :=
      fun t => -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.exp (γ * T) * Real.sqrt (c₂ / c₁) * Real.exp (-γ * (t - t₀)) *
          Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
  intro K t₀ x hx t ht
  have ⟨hc₁, hc₁₂, _⟩ := hU
  set A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA' : Continuous A' := hA.add continuous_const
  have hAb' : ∃ M : ℝ, ∀ t i j, |A' t i j| ≤ M := by
    obtain ⟨M, hM⟩ := hAb
    refine ⟨M + |γ|, fun s i j => ?_⟩
    change |(A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (hM s i j) ?_)
    rw [abs_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hU' := isUniformlyControllable_shift A B hA hB hT hU hγ.le
  have hG : ∀ s, weightedSlidingGramian A B T γ s = slidingGramian A' B T s :=
    weightedSlidingGramian_eq A B hA T γ
  set e : ℝ → ℝ := fun s => Real.exp (γ * (s - t₀))
  set z : ℝ → Fin n → ℝ := fun s => e s • x s
  have hz : IsLTVSolutionOn (Set.Ici t₀)
      (fun s => A' s + B s * -((B s)ᵀ * (slidingGramian A' B T s)⁻¹)) z := by
    obtain ⟨hxc, S, hS, hxd⟩ := hx
    have hec : Continuous e := Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))
    refine ⟨hec.continuousOn.smul hxc, S, hS, fun s hs hsS => ?_⟩
    have he : HasDerivWithinAt e (e s * (γ * 1)) (Set.Ici t₀) s :=
      ((Real.hasDerivAt_exp _).comp s (((hasDerivAt_id s).sub_const t₀).const_mul γ))
        |>.hasDerivWithinAt
    convert he.smul (hxd s hs hsS) using 1
    simp only [z, A', K, ← hG s, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rw [smul_add, smul_add, smul_add, smul_smul, mul_one]
    abel
  have key := (gramian_feedback_ltv A' B hA' hB hAb' hBb T _ c₂ hT hU' t₀ z hz t ht).2.2
  have hz0 : z t₀ = x t₀ := by simp [z, e]
  have hzt : Real.sqrt (z t ⬝ᵥ z t) = e t * Real.sqrt (x t ⬝ᵥ x t) := by
    simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    rw [Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos _).le]
  have hcst : Real.sqrt (c₂ / (Real.exp (-2 * γ * T) * c₁)) =
      Real.exp (γ * T) * Real.sqrt (c₂ / c₁) := by
    have : c₂ / (Real.exp (-2 * γ * T) * c₁) = Real.exp (γ * T) * Real.exp (γ * T) * (c₂ / c₁) := by
      rw [← Real.exp_add, show -2 * γ * T = -(γ * T + γ * T) by ring, Real.exp_neg]
      field_simp
    rw [this, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hzt, hz0, hcst] at key
  have hinv : Real.exp (-γ * (t - t₀)) * e t = 1 := by
    rw [← Real.exp_add, show -γ * (t - t₀) + γ * (t - t₀) = 0 by ring, Real.exp_zero]
  calc Real.sqrt (x t ⬝ᵥ x t) = Real.exp (-γ * (t - t₀)) * (e t * Real.sqrt (x t ⬝ᵥ x t)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-γ * (t - t₀)) *
        (Real.exp (γ * T) * Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by ring

/-- Under the hypotheses of `sqrt_ltvSolution_le_of_isUniformlyControllable`, the Gramian
feedback closed loop `ẋ = (A(t) - B(t)B(t)ᵀW̄_T(t)⁻¹)x` (`slidingGramian`) is uniformly stable in
the sense of Ch. 11 (`IsUniformlyStableLTV`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.5. -/
@[blueprint "thm:isUniformlyStableLTV-gramian-feedback"
  (title := "The Gramian feedback closed loop is uniformly stable")
  (latexEnv := "corollary")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, let
    $T > 0$, and let $\dot x = A(t)x + B(t)u$ be uniformly controllable with horizon $T$ and
    constants $c_1$, $c_2$ (\cref{def:isUniformlyControllable}). Then the closed loop
    \[
    \dot x = \bigl(A(t) - B(t)B(t)^{\mathsf{T}}\bar W_T(t)^{-1}\bigr)x
    \]
    (\cref{def:slidingGramian}) is uniformly stable (\cref{def:isUniformlyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.5.
  -/)
  (proof := /-- Given $\varepsilon > 0$, take $\delta = \varepsilon/\sqrt{c_2/c_1}$. If
    $\lVert x(t_0)\rVert_2 \le \delta$, then
    \cref{thm:sqrt-ltvSolution-le-of-isUniformlyControllable} gives
    $\lVert x(t)\rVert_2 \le \sqrt{c_2/c_1}\,\delta = \varepsilon$ for all $t \ge t_0$. -/)]
theorem isUniformlyStableLTV_gramian_feedback (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    IsUniformlyStableLTV (fun t => A t + B t * -((B t)ᵀ * (slidingGramian A B T t)⁻¹)) := by
  intro ε hε
  have hs : 0 < Real.sqrt (c₂ / c₁) :=
    Real.sqrt_pos.2 (div_pos (hU.1.trans_le hU.2.1) hU.1)
  refine ⟨ε / Real.sqrt (c₂ / c₁), div_pos hε hs, fun t₀ _ x hx h0 t ht => ?_⟩
  have := (gramian_feedback_ltv A B hA hB hAb hBb T c₁ c₂ hT hU t₀ x hx t ht).2.2
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := this
    _ ≤ Real.sqrt (c₂ / c₁) * (ε / Real.sqrt (c₂ / c₁)) := mul_le_mul_of_nonneg_left h0 hs.le
    _ = ε := by field_simp

/-- Under the hypotheses of `gramian_feedback_rate`, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹)x` (`weightedSlidingGramian`) is uniformly exponentially
stable in the sense of Ch. 11 (`IsUniformlyExponentiallyStableLTV`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 17.2. -/
@[blueprint "thm:isUniformlyExponentiallyStableLTV-gramian-feedback"
  (title := "The weighted Gramian feedback closed loop is uniformly exponentially stable")
  (latexEnv := "corollary")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, let
    $T > 0$, let $\dot x = A(t)x + B(t)u$ be uniformly controllable with horizon $T$ and
    constants $c_1$, $c_2$ (\cref{def:isUniformlyControllable}), and let $\gamma > 0$. Then the
    closed loop
    \[
    \dot x = \Bigl(A(t) - B(t)B(t)^{\mathsf{T}}\bigl(\bar W_T^{(\gamma)}(t)\bigr)^{-1}\Bigr)x
    \]
    (\cref{def:weightedSlidingGramian}) is uniformly exponentially stable
    (\cref{def:isUniformlyExponentiallyStableLTV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~17.2.
  -/)
  (proof := /-- Take the constants $e^{\gamma T}\sqrt{c_2/c_1} \ge 1$ and $\gamma > 0$; the
    bound is \cref{thm:gramian-feedback-rate}. -/)]
theorem isUniformlyExponentiallyStableLTV_gramian_feedback (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    IsUniformlyExponentiallyStableLTV
      (fun t => A t + B t * -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)) := by
  refine ⟨Real.exp (γ * T) * Real.sqrt (c₂ / c₁), γ,
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_sqrt.2 ((one_le_div hU.1).2 hU.2.1)), hγ,
    fun t₀ _ x hx t ht => gramian_feedback_rate A B hA hB hAb hBb T c₁ c₂ hT hU γ hγ t₀ x hx t ht⟩

/-- In the coordinates of a controllability decomposition (`IsCtrbBasis`, `r = dim ℛ(A, B)`,
`A₁₁` and `A₂₂` the diagonal blocks of `P⁻¹AP` on the index ranges `0, …, r - 1` and
`r, …, n - 1`, `B₁` the first `r` rows of `P⁻¹B`), for every `K̂ ∈ ℝ^{m×n}` with first `r`
columns `K̂₁`: `σ(A + BK̂P⁻¹) = σ(A₁₁ + B₁K̂₁) ∪ σ(A₂₂)` (complex spectra, `complexify`). The book
takes `K = [K₁ 0]P⁻¹`, columns `j ≥ r` of `K̂` zero; this holds for every `K̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.6. -/
@[blueprint "thm:spectrum-feedback-ctrbBasis"
  (title := "Stabilization: the closed-loop spectrum splits")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $r = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $r$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, r-1\}$ and
    $J = \{r, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$,
    $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}) and $B_1 = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}).
    Then for every $\hat K \in \mathbb{R}^{m\times n}$, with $\hat K_1 = \hat K_{:,I}$
    (\cref{def:colsOf}),
    \[
    \sigma(A + B\hat KP^{-1}) = \sigma(A_{11} + B_1\hat K_1) \cup \sigma(A_{22}) ,
    \]
    the spectra taken over $\mathbb{C}$ (\cref{def:matrix-complexify}). In particular this holds
    for the book's gains $K = \begin{bmatrix}K_1 & 0\end{bmatrix}P^{-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.6.
  -/)
  (proof := /-- Similarity does not change the spectrum, and
    $P^{-1}(A + B\hat KP^{-1})P = P^{-1}AP + P^{-1}B\hat K$. In $P^{-1}AP$ the block in rows $J$
    and columns $I$ vanishes (\cref{thm:A21-eq-zero-of-isCtrbBasis}), and the rows $J$ of
    $P^{-1}B$ vanish (\cref{thm:B2-eq-zero-of-isCtrbBasis}), hence so do the rows $J$ of
    $P^{-1}B\hat K$. So $P^{-1}AP + P^{-1}B\hat K$ is block upper triangular with diagonal blocks
    $A_{11} + B_1\hat K_1$ and $A_{22}$; its characteristic polynomial is the product of theirs,
    and its eigenvalues are the union of theirs. (The argument covers every $0 \le r \le n$.) -/)]
lemma spectrum_feedback_ctrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) {r : ℕ}
    (hr : Module.finrank ℝ (reachableSubspace A B) = r) (Kh : Matrix (Fin m) (Fin n) ℝ) :
    spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
      spectrum ℂ (complexify (blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) +
        rowsOf (idxSet 0 r) (P⁻¹ * B) * colsOf (idxSet 0 r) Kh)) ∪
      spectrum ℂ (complexify (blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P))) := by
  have hrn : r ≤ n := hr ▸ (Submodule.finrank_le _).trans (by simp)
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition_of_le A B r hr hrn P hP
  have hPu := hP.1
  have hF : P⁻¹ * (A + B * (Kh * P⁻¹)) * P = P⁻¹ * A * P + P⁻¹ * B * Kh := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hPu, Matrix.mul_one]
  have hBK : ∀ i j : Fin n, r ≤ (i : ℕ) → (P⁻¹ * B * Kh) i j = 0 := fun i j hi => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hB2 i l hi, zero_mul]
  have hF21 : ∀ i j : Fin n, r ≤ (i : ℕ) → (j : ℕ) < r →
      (P⁻¹ * A * P + P⁻¹ * B * Kh) i j = 0 := fun i j hi hj => by
    rw [Matrix.add_apply, hA21 i j hi hj, hBK i j hi, add_zero]
  have h11 : blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P + P⁻¹ * B * Kh) =
      blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) +
        rowsOf (idxSet 0 r) (P⁻¹ * B) * colsOf (idxSet 0 r) Kh := by
    ext a b
    simp only [blk, rowsOf, colsOf, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.mul_apply, id]
  have h22 : blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P + P⁻¹ * B * Kh) =
      blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P) := by
    ext a b
    simp only [blk, Matrix.submatrix_apply, Matrix.add_apply]
    rw [hBK _ _ (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ a)).1, add_zero]
  rw [← spectrum_complexify_conj_inv _ P hPu, hF]
  ext μ
  simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complexify_eq_map]
  rw [charpoly_eq_mul_blk_of_blockTriangular r _ hF21, h11, h22, Polynomial.map_mul,
    Polynomial.root_mul]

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

/-- Helper (no book label, l17:thm:dt): `rank 𝒞(A, B) = n` is controllability on every
horizon. -/
lemma rank_ctrb_eq_iff_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (controllabilityMatrix A B).rank = n ↔ ∀ T, 0 < T → ControllableOn A B T :=
  ⟨fun h _T hT => (controllableOn_iff_rank_ctrb A B hT).2 h,
    fun h => (controllableOn_iff_rank_ctrb A B one_pos).1 (h 1 one_pos)⟩

/-- Helper (no book label, l17:def:deadbeat): over a field, a square matrix is nilpotent iff its
characteristic polynomial is `λⁿ`. -/
lemma isNilpotent_iff_charpoly_eq_X_pow {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    IsNilpotent M ↔ M.charpoly = X ^ n := by
  constructor
  · intro h
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 this.eq_zero
  · intro h
    refine ⟨n, ?_⟩
    have := Matrix.aeval_self_charpoly M
    rwa [h, map_pow, aeval_X] at this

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

/-- Discrete-time single-input placement. If `rank 𝒞(A, b) = n` (`controllabilityMatrix`) and
`χ_d` is monic real of degree `n`, a gain `k ∈ ℝ^{1×n}` gives `det(λI - A - bk) = χ_d(λ)` iff it
is Ackermann's gain `k = -e_nᵀ𝒞⁻¹χ_d(A)`, `𝒞 = [b Ab ⋯ A^{n-1}b]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.7. -/
@[blueprint "thm:dt-placement-single"
  (title := "Discrete-time placement: the single-input gain")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$ with
    $\operatorname{rank}\mathcal{C}(A, b) = n$ (\cref{def:controllabilityMatrix}), and let
    $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$. Let
    $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b] \in \mathbb{R}^{n\times n}$ and
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ (\cref{def:ccfB}). Then for every
    $k \in \mathbb{R}^{1\times n}$,
    \[
    \det(\lambda I - A - bk) = \chi_d(\lambda) \iff k = -\,p\,\chi_d(A) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.7.
  -/)
  (proof := /-- By the Kalman rank condition (\cref{thm:controllableOn-iff-rank-ctrb}),
    $\operatorname{rank}\mathcal{C}(A, b) = n$ makes $\dot x = Ax + bu$ controllable on every
    $[0, T]$. Ackermann's gain achieves $\chi_d$ (\cref{thm:ackermann-charpoly-eq}) and is the
    only gain that does (\cref{thm:ackermann-unique}). -/)]
theorem dt_placement_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (controllabilityMatrix A b).rank = n) (χd : ℝ[X]) (hm : χd.Monic) (hd : χd.natDegree = n)
        :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, (A + b * k).charpoly = χd ↔
      k = -(p * Polynomial.aeval A χd) := by
  intro 𝒞 p k
  obtain ⟨-, hach, huniq⟩ := ackermann A b ((rank_ctrb_eq_iff_controllable A b).1 hr) χd hm hd
  exact ⟨huniq k, fun h => h ▸ hach⟩

/-- Deadbeat control. A state feedback `u = Kx` for `x(k + 1) = Ax(k) + Bu(k)` is deadbeat if
`A + BK` is nilpotent (Mathlib's `IsNilpotent`; no new definition). Equivalently, every
eigenvalue of `A + BK` is zero: `A + BK` is nilpotent iff every `μ ∈ σ(A + BK)` (complex
spectrum, `complexify`) is `0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 17.3. -/
@[blueprint "thm:isNilpotent-iff-spectrum-zero"
  (title := "Deadbeat control: nilpotent iff every eigenvalue is zero")
  (latexEnv := "lemma")
  (statement := /-- A state feedback $u = Kx$ for $x(k + 1) = Ax(k) + Bu(k)$ is called
    \emph{deadbeat} if $A + BK$ is nilpotent. Let $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$ and $K \in \mathbb{R}^{m\times n}$. Then $A + BK$ is nilpotent
    if and only if every eigenvalue of $A + BK$ is zero:
    \[
    \mu \in \sigma(A + BK) \implies \mu = 0 ,
    \]
    the spectrum taken over $\mathbb{C}$ (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~17.3.
  -/)
  (proof := /-- Over a field an $n \times n$ matrix is nilpotent if and only if its
    characteristic polynomial is $\lambda^n$: the forward direction because the characteristic
    polynomial of a nilpotent matrix differs from $\lambda^n$ by a nilpotent polynomial, the
    converse by the Cayley--Hamilton theorem. The characteristic polynomial of the
    complexification is that of $A + BK$ with coefficients mapped into $\mathbb{C}$, so it equals
    $\lambda^n$ over $\mathbb{R}$ if and only if over $\mathbb{C}$. If it is $\lambda^n$, its only
    root is $0$. Conversely, a monic complex polynomial of degree $n$ splits into
    $\prod_{i=1}^{n}(\lambda - \mu_i)$ over its roots; if every root is $0$, it is
    $\lambda^n$. -/)]
theorem isNilpotent_iff_spectrum_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsNilpotent (A + B * K) ↔ ∀ μ ∈ spectrum ℂ (complexify (A + B * K)), μ = 0 := by
  set M := A + B * K
  rw [isNilpotent_iff_charpoly_eq_X_pow]
  have hmap : M.charpoly = X ^ n ↔ (complexify M).charpoly = X ^ n := by
    rw [charpoly_complexify_eq_map, ← Polynomial.map_X (algebraMap ℝ ℂ), ← Polynomial.map_pow]
    exact (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective).eq_iff.symm
  rw [hmap]
  constructor
  · intro h μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h, IsRoot, eval_pow, eval_X] at hμ
    exact pow_eq_zero_iff'.1 hμ |>.1
  · intro h
    set p := (complexify M).charpoly
    have hm : p.Monic := Matrix.charpoly_monic _
    have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hdeg : p.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hroots : p.roots = Multiset.replicate n 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨hcard.trans hdeg, fun μ hμ => h μ ?_⟩
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (mem_roots hm.ne_zero).1 hμ
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard, hroots]
    simp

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

/-- Single-input deadbeat control. For a single input `b` with `rank 𝒞(A, b) = n`, let `𝒞` be the
square controllability matrix `[b Ab ⋯ A^{n-1}b]` and `p = e_nᵀ𝒞⁻¹` its last inverse row
(`e_n = ccfB 1`). The deadbeat gain is unique and equals `kᵀ = -pAⁿ`: for every
`k ∈ ℝ^{1×n}`, `A + bk` is nilpotent iff `k = -pAⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.3. -/
@[blueprint "thm:deadbeat-single"
  (title := "Deadbeat control: the single-input deadbeat gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$ with
    $\operatorname{rank}\mathcal C(A, b) = n$ (\cref{def:controllabilityMatrix}), let
    $\mathcal C = \begin{bmatrix} b & Ab & \cdots & A^{n-1}b \end{bmatrix} \in
    \mathbb{R}^{n\times n}$, and let $p = e_n^{\mathsf{T}}\mathcal C^{-1}$, where
    $e_n = (0, \dots, 0, 1)^{\mathsf{T}}$ (\cref{def:ccfB} with $\beta_0 = 1$). Then for every
    $k^{\mathsf{T}} \in \mathbb{R}^{1\times n}$,
    \[
    A + bk^{\mathsf{T}} \text{ is nilpotent} \iff k^{\mathsf{T}} = -pA^n
    = -e_n^{\mathsf{T}}\mathcal C^{-1}A^n .
    \]
    So the deadbeat gain (\cref{thm:isNilpotent-iff-spectrum-zero}) is unique and given by this
    formula.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.3.
  -/)
  (proof := /-- $A + bk^{\mathsf{T}}$ is nilpotent if and only if its characteristic polynomial is
    $\lambda^n$ (as in \cref{thm:isNilpotent-iff-spectrum-zero}). By the single-input case of
    discrete-time eigenvalue placement (Theorem~17.7), with Ackermann's formula, a gain achieves
    the monic degree-$n$ polynomial $\chi_d$ if and only if
    $k^{\mathsf{T}} = -e_n^{\mathsf{T}}\mathcal C^{-1}\chi_d(A)$. Take $\chi_d(\lambda) =
    \lambda^n$,
    for which $\chi_d(A) = A^n$. -/)]
theorem deadbeat_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (controllabilityMatrix A b).rank = n) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, IsNilpotent (A + b * k) ↔ k = -(p * A ^ n) := by
  intro 𝒞 p k
  rw [isNilpotent_iff_charpoly_eq_X_pow,
    dt_placement_single A b hr (X ^ n) (monic_X_pow n) (natDegree_X_pow n) k, map_pow, aeval_X]

end S25

/-! ## From `LinearSystemsBook/Ch17.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics
open scoped Matrix
variable {n m p : ℕ}
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:def:feedback` A linear state feedback is an input `u = Kx + v`, `K ∈ ℝ^{m×n}`, and a
linear static output feedback an input `u = Ky + v`, `y = Cx`, `K ∈ ℝ^{m×p}`, with `v` a new
external input; substituting either law into `ẋ = Ax + Bu` gives the closed loop
`ẋ = (A + BK)x + Bv`, resp. `ẋ = (A + BKC)x + Bv`.
DECISION: the definition (a naming) is given content by the closed-loop equations displayed right
after it: for every gain, external input `v` and signal `x`, `x` solves the plant under the law iff
it solves the closed loop with input `v` (approved `IsCTSolution`, two-sided derivative at every
`t`). -/
private theorem feedback_closed_loop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ x t + v t) x ↔
        IsCTSolution (fun _ => A + B * K) (fun _ => B) v x) ∧
    ∀ (K : Matrix (Fin m) (Fin p) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ (C *ᵥ x t) + v t) x ↔
        IsCTSolution (fun _ => A + B * K * C) (fun _ => B) v x :=
  LinearSystems.isCTSolution_feedback_iff A B C

/-- `l17:def:ccf` A single-input system `ẋ = A_cx + b_cu` is in controllable canonical form if
`A_c` has ones on the superdiagonal, zeros elsewhere in its first `n - 1` rows and last row
`(-α₀, -α₁, …, -α_{n-1})`, and `b_c = (0, …, 0, 1)ᵀ = e_n`, for some real `α₀, …, α_{n-1}`.
DECISION: the form is the approved `Matrix.companion α`, `ccfB 1` (no new predicate); the
definition is stated
as the entries of those matrices (rows and columns counted from `0`, so the book's `α_{i-1}` is
`α i`). -/
private theorem ccf_spec (α : Fin n → ℝ) :
    (∀ i j : Fin n, (i : ℕ) + 1 < n → Matrix.companion α i j = if (j : ℕ) = i + 1 then 1 else 0) ∧
    (∀ i j : Fin n, (i : ℕ) + 1 = n → Matrix.companion α i j = -α j) ∧
    ∀ i : Fin n, ccfB 1 i 0 = if (i : ℕ) + 1 = n then 1 else 0 :=
  LinearSystems.ccfA_ccfB_spec α

/-- `l17:pro:charpoly` The characteristic polynomial of `A_c` is
`χ_{A_c}(λ) = det(λI - A_c) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₁λ + α₀`: the entries of the last row,
with their signs reversed, are its coefficients.
DECISION: `det(λI - A_c)` is Mathlib's `charpoly` (approved l04:pro:charpoly). -/
private theorem ccf_charpoly (α : Fin n → ℝ) :
    (Matrix.companion α).charpoly = X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ) :=
  LinearSystems.charpoly_ccfA α

/-- `l17:lem:lastrow` Let `(A, b)` be controllable and `p = e_nᵀ𝒞⁻¹` the last row of `𝒞⁻¹`. Then
`pb = pAb = ⋯ = pA^{n-2}b = 0` and `pA^{n-1}b = 1`. -/
private theorem lastrow (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 :=
  LinearSystems.ctrb_lastRow_spec A b hc

/-- `l17:lem:wdot` For continuous, bounded `A(·)`, `B(·)` and a horizon `T > 0`, the sliding-window
Gramian `W̄_T(t)` is differentiable and
`(d/dt)W̄_T(t) = A(t)W̄_T(t) + W̄_T(t)A(t)ᵀ + E(t) - B(t)B(t)ᵀ`, where
`E(t) = Φ(t, t + T)B(t + T)B(t + T)ᵀΦ(t, t + T)ᵀ ≥ 0`.
DECISION: the §17.6.1 standing assumption "continuous and bounded" is `Continuous A`,
`Continuous B` and a uniform bound on the entries; the derivative is a matrix derivative in the
local `linftyOp` norm (approved `conv-ltv-coefficients`). -/
private theorem slidingGramian_deriv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let E := stm A t (t + T) * B (t + T) * (B (t + T))ᵀ * (stm A t (t + T))ᵀ
    HasDerivAt (slidingGramian A B T)
      (A t * slidingGramian A B T t + slidingGramian A B T t * (A t)ᵀ + E - B t * (B t)ᵀ) t ∧
    E.PosSemidef :=
  LinearSystems.hasDerivAt_slidingGramian A B hA hB hAb hBb T hT t

/-- `l17:thm:ltv` (part: Ch. 11 bridge) Under the hypotheses of l17:thm:ltv, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀW̄_T(t)⁻¹)x` is uniformly stable in the sense of Ch. 11 (l11:def:stable).
A bridge to Ch. 11. -/
private theorem gramian_feedback_ltv_uniformlyStable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    IsUniformlyStableLTV (fun t => A t + B t * -((B t)ᵀ * (slidingGramian A B T t)⁻¹)) :=
  LinearSystems.isUniformlyStableLTV_gramian_feedback A B hA hB hAb hBb T c₁ c₂ hT hU

/-- `l17:cor:rate` (part: Ch. 11 bridge) Under the hypotheses of l17:cor:rate, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹)x` is uniformly exponentially stable in the sense of Ch. 11
(l11:def:ues). A bridge to Ch. 11. -/
private theorem gramian_feedback_rate_ues (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    IsUniformlyExponentiallyStableLTV
      (fun t => A t + B t * -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_gramian_feedback A B hA hB hAb hBb T c₁ c₂ hT hU γ
    hγ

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
private theorem stabilizing_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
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
          IsHurwitz (A + B * (Kh * P⁻¹)) :=
  LinearSystems.isStabilizable_iff_exists_hurwitz_feedback A B

/-- `l17:def:deadbeat` A state feedback `u = Kx` for `x(k + 1) = Ax(k) + Bu(k)` is deadbeat if
`A + BK` is nilpotent, i.e. if every eigenvalue of `A + BK` is zero.
DECISION: "deadbeat" is Mathlib's `IsNilpotent (A + B * K)` (no new definition); the "i.e." is
stated as an equivalence, eigenvalues over `ℂ`. -/
private theorem deadbeat_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsNilpotent (A + B * K) ↔ ∀ μ ∈ spectrum ℂ (complexify (A + B * K)), μ = 0 :=
  LinearSystems.isNilpotent_iff_spectrum_zero A B K

/-- `l17:pro:deadbeat` If `u = Kx` is deadbeat then `(A + BK)ⁿ = 0`, so the closed-loop state
satisfies `x(k) = 0` for every `k ≥ n` and every `x(0)`. If `(A, B)` is reachable, a deadbeat gain
exists.
DECISION: the closed-loop state is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`; reachable is
`rank 𝒞(A, B) = n` (l17:thm:dt). -/
private theorem deadbeat_prop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) →
      (A + B * K) ^ n = 0 ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) →
        ∀ k, n ≤ k → x k = 0) ∧
    ((controllabilityMatrix A B).rank = n → ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B *
        K)) :=
  LinearSystems.deadbeat A B

end SChap

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 17 results, one theorem per part (feedback, the placement theorem, the
controllable canonical form)

Each theorem below is one part of one of George's results above (state and output feedback,
Definition 17.1; eigenvalue placement, Theorem 17.1; placement in controllable canonical form,
Proposition 17.2), stated as he states it and proved from it. The entries of the controllable
canonical form (Definition 17.2, George's `ccfA_ccfB_spec`) are the unfolding of
`Matrix.companion` and `ccfB` and get no theorem here. Proposition 17.1 is `charpoly_ccfA` and
Lemma 17.1 is `ctrb_lastRow_spec`, each a single statement.

Conventions: "controllable" without a horizon is `∀ T, 0 < T → ControllableOn A B T`; a
single-input gain `kᵀ` is the row `Matrix.replicateRow (Fin 1) k`, and `e_n` is `ccfB 1`;
indices count from `0`, so the book's `kᵢ`, `α_{i-1}`, `β_{i-1}` are `k (i-1)`, `α (i-1)`,
`χ_d.coeff (i-1)` here. -/

/-! ### State and output feedback (Definition 17.1) -/

-- State feedback gives the closed loop ẋ = (A + BK)x + Bv
/-- Under the state feedback `u = Kx + v`, a signal `x` solves `ẋ = Ax + Bu` iff it solves the
closed loop `ẋ = (A + BK)x + Bv` (`IsCTSolution`, a derivative at every real `t`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 17.1. -/
@[blueprint "thm:isCTSolution-stateFeedback-iff"
  (title := "The state-feedback closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $K \in \mathbb{R}^{m\times n}$, $v : \mathbb{R} \to \mathbb{R}^m$ and
    $x : \mathbb{R} \to \mathbb{R}^n$. Then $x$ solves $\dot x = Ax + Bu$ under the linear state
    feedback $u(t) = Kx(t) + v(t)$ (\cref{def:isCTSolution}) if and only if $x$ solves the closed
    loop
    \[
    \dot x = (A + BK)x + Bv .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~17.1.
  -/)
  (proof := /-- For every $t$,
    $Ax(t) + B\bigl(Kx(t) + v(t)\bigr) = (A + BK)x(t) + Bv(t)$, so the two conditions on the
    derivative $\dot x(t)$ coincide. -/)]
theorem isCTSolution_stateFeedback_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (v : ℝ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) :
    IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ x t + v t) x ↔
      IsCTSolution (fun _ => A + B * K) (fun _ => B) v x :=
  (isCTSolution_feedback_iff A B (0 : Matrix (Fin 0) (Fin n) ℝ)).1 K v x

-- Output feedback gives the closed loop ẋ = (A + BKC)x + Bv
/-- Under the static output feedback `u = Ky + v`, `y = Cx`, a signal `x` solves `ẋ = Ax + Bu`
iff it solves the closed loop `ẋ = (A + BKC)x + Bv` (`IsCTSolution`, a derivative at every real
`t`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 17.1. -/
@[blueprint "thm:isCTSolution-outputFeedback-iff"
  (title := "The output-feedback closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $K \in \mathbb{R}^{m\times p}$,
    $v : \mathbb{R} \to \mathbb{R}^m$ and $x : \mathbb{R} \to \mathbb{R}^n$. Then $x$ solves
    $\dot x = Ax + Bu$ under the linear static output feedback $u(t) = Ky(t) + v(t)$,
    $y(t) = Cx(t)$ (\cref{def:isCTSolution}) if and only if $x$ solves the closed loop
    \[
    \dot x = (A + BKC)x + Bv .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~17.1.
  -/)
  (proof := /-- For every $t$,
    $Ax(t) + B\bigl(KCx(t) + v(t)\bigr) = (A + BKC)x(t) + Bv(t)$, so the two conditions on the
    derivative $\dot x(t)$ coincide. -/)]
theorem isCTSolution_outputFeedback_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin p) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) :
    IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ (C *ᵥ x t) + v t) x ↔
      IsCTSolution (fun _ => A + B * K * C) (fun _ => B) v x :=
  (isCTSolution_feedback_iff A B C).2 K v x

/-! ### Eigenvalue placement (Theorem 17.1) -/

-- Controllable iff every conjugate-closed eigenvalue list is placeable
/-- `(A, B)` is controllable (`ControllableOn` on `[0, T]` for every `T > 0`) iff for every
conjugate-closed list `μ₁, …, μₙ` of complex numbers (`IsConjClosed`) some real gain `K` gives
`A + BK` exactly these eigenvalues, counted with multiplicity: the characteristic polynomial of
`A + BK`, read over `ℂ` (`complexify`), is `∏ᵢ (λ - μᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.1. -/
@[blueprint "thm:controllableOn-iff-forall-isConjClosed-exists-charpoly-eq-prod"
  (title := "Eigenvalue placement: eigenvalue lists")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. The
    system $\dot x = Ax + Bu$ is controllable on $[0, T]$ for every $T > 0$
    (\cref{def:controllableOn}) if and only if for every conjugate-closed list
    $\mu_1, \dots, \mu_n \in \mathbb{C}$ (\cref{def:isConjClosed}) there is a real gain
    $K \in \mathbb{R}^{m\times n}$ with
    \[
    \det\bigl(\lambda I - (A + BK)\bigr) = \prod_{i=1}^n (\lambda - \mu_i) ,
    \]
    $A + BK$ read as a complex matrix (\cref{def:matrix-complexify}); that is, the eigenvalues of
    $A + BK$, counted with multiplicity, are $\mu_1, \dots, \mu_n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.1, (i) $\Leftrightarrow$ (ii).
  -/)
  (proof := /-- ($\Rightarrow$) Conjugating the coefficients of
    $q(\lambda) = \prod_i (\lambda - \mu_i)$ permutes its factors, since the list is
    conjugate-closed, so $q$ has real coefficients: $q$ is a monic real polynomial of degree
    $n$ read over $\mathbb{C}$. By
    \cref{thm:controllableOn-iff-forall-monic-exists-charpoly-eq} some real $K$ has
    $\det(\lambda I - A - BK) = q(\lambda)$, and the characteristic polynomial of a real matrix
    read over $\mathbb{C}$ is its real characteristic polynomial read over $\mathbb{C}$.

    ($\Leftarrow$) Suppose $(A, B)$ is not controllable on some $[0, T]$, $T > 0$. By the PBH
    eigenvector test (\cref{thm:not-controllableOn-iff-exists-left-eigenvector}) there are
    $\lambda_0 \in \mathbb{C}$ and $\eta \ne 0$ with $\eta^{\mathsf{T}} A =
    \lambda_0\eta^{\mathsf{T}}$ and $\eta^{\mathsf{T}} B = 0$. Then
    $\eta^{\mathsf{T}}(A + BK) = \lambda_0\eta^{\mathsf{T}}$ for every $K$, so $\lambda_0$ is a
    root of $\det(\lambda I - A - BK)$ for every $K$. The constant list
    $\mu_i = \operatorname{Re}\lambda_0 + 1$ is real, hence conjugate-closed, so some $K$ has
    $\det(\lambda I - A - BK) = (\lambda - \operatorname{Re}\lambda_0 - 1)^n$; its only root has
    real part $\operatorname{Re}\lambda_0 + 1 \ne \operatorname{Re}\lambda_0$, a contradiction.
    -/)]
theorem controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (complexify (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i)) :=
  (eigenvalue_placement A B).1

-- Controllable iff every monic real degree-n polynomial is a closed-loop characteristic polynomial
/-- `(A, B)` is controllable (`ControllableOn` on `[0, T]` for every `T > 0`) iff for every
monic real polynomial `χ_d` of degree `n` some real gain `K` has `det(λI - A - BK) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.1. -/
@[blueprint "thm:controllableOn-iff-forall-monic-exists-charpoly-eq"
  (title := "Eigenvalue placement: characteristic polynomials")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. The
    system $\dot x = Ax + Bu$ is controllable on $[0, T]$ for every $T > 0$
    (\cref{def:controllableOn}) if and only if for every monic polynomial $\chi_d$ of degree $n$
    with real coefficients there is a real gain $K \in \mathbb{R}^{m\times n}$ with
    \[
    \det(\lambda I - A - BK) = \chi_d(\lambda) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.1, (i) $\Leftrightarrow$ (iii).
  -/)
  (proof := /-- ($\Rightarrow$) If $B = 0$, controllability forces
    $n = \operatorname{rank}\mathcal{C}(A, 0) = 0$ (\cref{thm:controllableOn-iff-rank-ctrb}),
    and then $\chi_d = 1 = \det(\lambda I - A - B\cdot 0)$. If $B \ne 0$ this is the multi-input
    placement theorem, Theorem~17.3, which reduces to a single input (Sections~17.3--17.5).

    ($\Leftarrow$) Suppose $(A, B)$ is not controllable on some $[0, T]$, $T > 0$. As in
    \cref{thm:controllableOn-iff-forall-isConjClosed-exists-charpoly-eq-prod}, the PBH test
    (\cref{thm:not-controllableOn-iff-exists-left-eigenvector}) gives $\lambda_0 \in \mathbb{C}$
    that is a root of $\det(\lambda I - A - BK)$ for every $K$. With
    $\chi_d(\lambda) = (\lambda - \operatorname{Re}\lambda_0 - 1)^n$, monic of degree $n$, some
    $K$ has $\det(\lambda I - A - BK) = \chi_d(\lambda)$, whose only root has real part
    $\operatorname{Re}\lambda_0 + 1 \ne \operatorname{Re}\lambda_0$, a contradiction. -/)]
theorem controllableOn_iff_forall_monic_exists_charpoly_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd :=
  (eigenvalue_placement A B).2

/-! ### Placement in controllable canonical form (Proposition 17.2) -/

-- Feedback keeps the controllable canonical form
/-- For the controllable canonical form `A_c = Matrix.companion α`, `b_c = e_n = ccfB 1` and a
gain `kᵀ` (`Matrix.replicateRow (Fin 1) k`), `A_c + b_ckᵀ` is again a companion matrix, with
coefficients `αᵢ - kᵢ`: its last row is `(k₀ - α₀, …, k_{n-1} - α_{n-1})`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.2. -/
@[blueprint "thm:companion-add-ccfB-mul-replicateRow"
  (title := "Feedback keeps the controllable canonical form")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha = (\alpha_0, \dots, \alpha_{n-1})$ and
    $k = (k_0, \dots, k_{n-1})$ be real, let $A_c$ be the companion matrix of $\alpha$
    (\cref{def:matrix-companion}) and $b_c = e_n = (0, \dots, 0, 1)^{\mathsf{T}}$
    (\cref{def:ccfB} with $\beta_0 = 1$). Then $A_c + b_ck^{\mathsf{T}}$ is the companion
    matrix of $\alpha_0 - k_0, \dots, \alpha_{n-1} - k_{n-1}$: it differs from $A_c$ only in its
    last row, which is
    $\begin{bmatrix}k_0 - \alpha_0 & k_1 - \alpha_1 & \cdots & k_{n-1} - \alpha_{n-1}\end{bmatrix}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.2 (the book's $k_{i+1}$ is $k_i$ here).
  -/)
  (proof := /-- $b_ck^{\mathsf{T}} = e_nk^{\mathsf{T}}$ is the matrix whose last row is
    $k^{\mathsf{T}}$ and whose other rows vanish, so adding it to $A_c$ changes only the last
    row, $-\alpha_i$ becoming $k_i - \alpha_i = -(\alpha_i - k_i)$. Entry by entry this is the
    companion matrix of $\alpha - k$. -/)]
theorem companion_add_ccfB_mul_replicateRow (α k : Fin n → ℝ) :
    Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k =
      Matrix.companion (fun i => α i - k i) :=
  ((ccf_placement α).1 k).1

-- The closed-loop characteristic polynomial in controllable canonical form
/-- For the controllable canonical form `A_c = Matrix.companion α`, `b_c = ccfB 1` and a gain
`kᵀ`, `det(λI - A_c - b_ckᵀ) = λⁿ + (α_{n-1} - k_{n-1})λ^{n-1} + ⋯ + (α₀ - k₀)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.2. -/
@[blueprint "thm:charpoly-companion-add-ccfB-mul-replicateRow"
  (title := "Closed-loop characteristic polynomial in canonical form")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha = (\alpha_0, \dots, \alpha_{n-1})$ and
    $k = (k_0, \dots, k_{n-1})$ be real, let $A_c$ be the companion matrix of $\alpha$
    (\cref{def:matrix-companion}) and $b_c = e_n = (0, \dots, 0, 1)^{\mathsf{T}}$
    (\cref{def:ccfB} with $\beta_0 = 1$). Then
    \[
    \det(\lambda I - A_c - b_ck^{\mathsf{T}})
    = \lambda^n + \sum_{i=0}^{n-1} (\alpha_i - k_i)\lambda^i .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.2 (the book's $k_{i+1}$ is $k_i$ here).
  -/)
  (proof := /-- By \cref{thm:companion-add-ccfB-mul-replicateRow}, $A_c + b_ck^{\mathsf{T}}$ is
    the companion matrix of $\alpha - k$, whose characteristic polynomial is
    $\lambda^n + \sum_i (\alpha_i - k_i)\lambda^i$ by \cref{thm:charpoly-ccfA}. -/)]
theorem charpoly_companion_add_ccfB_mul_replicateRow (α k : Fin n → ℝ) :
    (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly =
      X ^ n + ∑ i : Fin n, Polynomial.C (α i - k i) * X ^ (i : ℕ) :=
  ((ccf_placement α).1 k).2

-- Exactly one gain places a given characteristic polynomial in canonical form
/-- For the controllable canonical form `A_c = Matrix.companion α`, `b_c = ccfB 1` and a monic
real `χ_d` of degree `n` with coefficients `β₀, …, β_{n-1}` below the leading one, a gain `kᵀ`
achieves `det(λI - A_c - b_ckᵀ) = χ_d(λ)` iff `kᵢ = αᵢ - βᵢ` for every `i`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.2. -/
@[blueprint "thm:charpoly-companion-add-ccfB-mul-replicateRow-eq-iff"
  (title := "The unique placing gain in canonical form")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha = (\alpha_0, \dots, \alpha_{n-1})$ and
    $k = (k_0, \dots, k_{n-1})$ be real, let $A_c$ be the companion matrix of $\alpha$
    (\cref{def:matrix-companion}) and $b_c = e_n = (0, \dots, 0, 1)^{\mathsf{T}}$
    (\cref{def:ccfB} with $\beta_0 = 1$), and let
    $\chi_d(\lambda) = \lambda^n + \beta_{n-1}\lambda^{n-1} + \dots + \beta_0$ be a monic real
    polynomial of degree $n$. Then
    \[
    \det(\lambda I - A_c - b_ck^{\mathsf{T}}) = \chi_d(\lambda)
    \quad\Longleftrightarrow\quad
    k_i = \alpha_i - \beta_i \quad\text{for } i = 0, \dots, n-1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.2 (the book's $k_{i+1} = \alpha_i - \beta_i$).
  -/)
  (proof := /-- By \cref{thm:charpoly-companion-add-ccfB-mul-replicateRow} the left side is
    $\lambda^n + \sum_i (\alpha_i - k_i)\lambda^i$, and $\chi_d$, monic of degree $n$, is
    $\lambda^n + \sum_i \beta_i\lambda^i$. Two such polynomials are equal iff their coefficients
    of $\lambda^0, \dots, \lambda^{n-1}$ agree, that is, iff $\alpha_i - k_i = \beta_i$ for every
    $i$: one equation per unknown, with exactly one solution. -/)]
theorem charpoly_companion_add_ccfB_mul_replicateRow_eq_iff (α : Fin n → ℝ) {χd : ℝ[X]}
    (hm : χd.Monic) (hd : χd.natDegree = n) (k : Fin n → ℝ) :
    (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly = χd ↔
      k = fun i => α i - χd.coeff i :=
  (ccf_placement α).2 χd hm hd k

end PartsA

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

/-! ## The chapter 17 results, one theorem per part (canonical form, Ackermann, multi-input and
discrete-time placement)

Each theorem below is one part of one of George's results above (the conversion to controllable
canonical form, Theorem 17.2; Ackermann's formula, Corollary 17.1; multi-input placement,
Theorem 17.3; discrete-time placement, Theorem 17.7), stated as he states it and proved from it.
Heymann's lemma (Lemma 17.2, `heymann`) and the single-input discrete-time formula
(`dt_placement_single`) are single statements and carry their own blueprint entries. The
expansion `χ_d(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I` of Corollary 17.1 is George's general helper
`aeval_eq_pow_add_sum_of_monic`, and the existence half of Theorem 17.3 is the
controllable-implies-placeable direction of Theorem 17.1 (`eigenvalue_placement`, which needs no
`B ≠ 0`); neither gets a theorem here.

Single-input conventions: `b` is an `n × 1` matrix, a gain is a row `k ∈ ℝ^{1×n}` (the book's
`kᵀ`), and `𝒞` is the square controllability matrix `[b Ab ⋯ A^{n-1}b]`, the columns `(j, 0)` of
`controllabilityMatrix A b`. The row `p = e_nᵀ𝒞⁻¹` is `(ccfB 1)ᵀ * 𝒞⁻¹`. -/

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Conversion to controllable canonical form (Theorem 17.2) -/

-- Conversion to canonical form: the transformation is invertible
/-- Let `(A, b)` be controllable on every `[0, T]` (`ControllableOn`), `p = e_nᵀ𝒞⁻¹` the last
row of the inverse of the square controllability matrix (`controllabilityMatrix`), and `P` the
matrix with rows `p, pA, …, pA^{n-1}`. Then `P` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.2. -/
@[blueprint "thm:ccf-conversion-isUnit-det"
  (title := "Conversion to canonical form: the transformation is invertible")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).
    Let $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b] \in \mathbb{R}^{n\times n}$ be the
    controllability matrix (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ its last inverse row, with $e_n$ as in
    \cref{def:ccfB}, and
    \[
    P = \begin{bmatrix}p\\ pA\\ \vdots\\ pA^{n-1}\end{bmatrix} \in \mathbb{R}^{n\times n} .
    \]
    Then $\det P \ne 0$: $P$ is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.2.
  -/)
  (proof := /-- Controllability makes $\mathcal{C}$ invertible
    (\cref{thm:controllableOn-iff-rank-ctrb}). By Lemma~17.1, $pA^jb = 0$ for $j \le n - 2$ and
    $pA^{n-1}b = 1$, so the $(i, j)$ entry $pA^{i+j}b$ of $P\mathcal{C}$ ($0 \le i, j \le n-1$)
    vanishes for $i + j \le n - 2$ and equals $1$ for $i + j = n - 1$. Reversing the columns of
    $\mathcal{C}$ makes $P\mathcal{C}$ lower triangular with ones on the diagonal, so
    $\det P \cdot \det\mathcal{C} = \pm 1$ and $\det P \ne 0$. -/)]
theorem ccf_conversion_isUnit_det (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    IsUnit P.det :=
  (ccf_conversion A b hc).1

-- Conversion to canonical form: the state matrix
/-- In the setting of `ccf_conversion_isUnit_det`, `PAP⁻¹ = A_c`, the companion matrix
(`Matrix.companion`) of the coefficients `α₀, …, α_{n-1}` of
`χ_A(λ) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.2. -/
@[blueprint "thm:ccf-conversion-conj-eq-companion"
  (title := "Conversion to canonical form: the state matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).
    Let $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ (\cref{def:ccfB}), $P$ the matrix with rows
    $p, pA, \dots, pA^{n-1}$, and let
    $\chi_A(\lambda) = \det(\lambda I - A) = \lambda^n + \alpha_{n-1}\lambda^{n-1} + \dots +
    \alpha_0$. Then
    \[
    PAP^{-1} = A_c ,
    \]
    the companion matrix of $\alpha_0, \dots, \alpha_{n-1}$ (\cref{def:matrix-companion}), with
    last row $(-\alpha_0, \dots, -\alpha_{n-1})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.2.
  -/)
  (proof := /-- Row $i$ of $PA$ is $pA^{i+1}$. For $i \le n - 2$ this is row $i + 1$ of $P$,
    which is row $i$ of $A_cP$. For the last row, the Cayley--Hamilton theorem gives
    $A^n = -\sum_{l=0}^{n-1}\alpha_lA^l$, so $pA^n = -\sum_l \alpha_l\,pA^l$, the last row of
    $A_cP$. Hence $PA = A_cP$, and $P$ is invertible
    (\cref{thm:ccf-conversion-isUnit-det}). -/)]
theorem ccf_conversion_conj_eq_companion (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Matrix (Fin n) (Fin 1) ℝ) (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    P * A * P⁻¹ = Matrix.companion (fun i => A.charpoly.coeff i) :=
  (ccf_conversion A b hc).2.1

-- Conversion to canonical form: the input matrix
/-- In the setting of `ccf_conversion_isUnit_det`, `Pb = e_n`, the input matrix `ccfB 1` of the
canonical form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.2. -/
@[blueprint "thm:ccf-conversion-mul-eq-ccfB"
  (title := "Conversion to canonical form: the input matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).
    Let $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ and $P$ the matrix with rows
    $p, pA, \dots, pA^{n-1}$. Then
    \[
    Pb = e_n = \begin{bmatrix}0\\ \vdots\\ 0\\ 1\end{bmatrix} ,
    \]
    the input matrix $B_c$ of \cref{def:ccfB} with $\beta_0 = 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.2.
  -/)
  (proof := /-- Entry $i$ of $Pb$ is $pA^ib$, which by Lemma~17.1 is $0$ for $i \le n - 2$ and
    $1$ for $i = n - 1$. -/)]
theorem ccf_conversion_mul_eq_ccfB (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    P * b = ccfB 1 :=
  (ccf_conversion A b hc).2.2.1

-- Conversion to canonical form: solutions correspond
/-- In the setting of `ccf_conversion_isUnit_det`, the change of state `z = Px` turns
`ẋ = Ax + bu` into the controllable canonical form `ż = A_cz + e_nu`: for every input `u`, `x`
solves the first equation (`IsCTSolution`) iff `Px` solves the second, with `A_c` the companion
matrix of the coefficients of `χ_A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.2. -/
@[blueprint "thm:ccf-conversion-isCTSolution-iff"
  (title := "Conversion to canonical form: solutions correspond")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).
    Let $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$, $P$ the matrix with rows
    $p, pA, \dots, pA^{n-1}$, and $A_c$ the companion matrix (\cref{def:matrix-companion}) of
    the coefficients $\alpha_0, \dots, \alpha_{n-1}$ of
    $\chi_A(\lambda) = \lambda^n + \alpha_{n-1}\lambda^{n-1} + \dots + \alpha_0$. Then for every
    input $u : \mathbb{R} \to \mathbb{R}^1$ and every $x : \mathbb{R} \to \mathbb{R}^n$,
    \[
    \dot x = Ax + bu \quad\Longleftrightarrow\quad \dot z = A_cz + e_nu, \qquad z(t) = Px(t),
    \]
    each read as a solution at every $t \in \mathbb{R}$ (\cref{def:isCTSolution}), with $e_n$ as
    in \cref{def:ccfB}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.2.
  -/)
  (proof := /-- $P$ is invertible (\cref{thm:ccf-conversion-isUnit-det}), $PAP^{-1} = A_c$
    (\cref{thm:ccf-conversion-conj-eq-companion}) and $Pb = e_n$
    (\cref{thm:ccf-conversion-mul-eq-ccfB}). If $\dot x = Ax + bu$, then
    $\dot z = P\dot x = PAP^{-1}z + Pbu = A_cz + e_nu$. Conversely, if $\dot z = A_cz + e_nu$,
    then $x = P^{-1}z$ has
    $\dot x = P^{-1}A_cPx + P^{-1}e_nu = Ax + bu$. -/)]
theorem ccf_conversion_isCTSolution_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Matrix (Fin n) (Fin 1) ℝ) (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => b) u x ↔
        IsCTSolution (fun _ => Matrix.companion (fun i => A.charpoly.coeff i)) (fun _ => ccfB 1) u
          (fun t => P *ᵥ x t) :=
  (ccf_conversion A b hc).2.2.2

/-! ### Ackermann's formula (Corollary 17.1) -/

-- Ackermann's formula places the eigenvalues
/-- Let `(A, b)` be controllable on every `[0, T]` and `χ_d` monic of degree `n`. Ackermann's
gain `k = -pχ_d(A)`, `p = e_nᵀ𝒞⁻¹`, gives `det(λI - A - bk) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 17.1. -/
@[blueprint "thm:ackermann-charpoly-eq"
  (title := "Ackermann's formula")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}),
    and let $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$. Let
    $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ (\cref{def:ccfB}), and
    \[
    k = -\,p\,\chi_d(A) \in \mathbb{R}^{1\times n} .
    \]
    Then $\det(\lambda I - A - bk) = \chi_d(\lambda)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~17.1.
  -/)
  (proof := /-- Let $P$ be the transformation of \cref{thm:ccf-conversion-isUnit-det}, so
    $PAP^{-1} = A_c$ (\cref{thm:ccf-conversion-conj-eq-companion}) and $Pb = e_n$
    (\cref{thm:ccf-conversion-mul-eq-ccfB}). Write
    $\chi_d(\lambda) = \lambda^n + \sum_i \beta_i\lambda^i$ and $\chi_A$ with coefficients
    $\alpha_i$. Since row $i$ of $P$ is $pA^i$ and $\chi_A(A) = 0$ (Cayley--Hamilton),
    \[
    k = p\,\chi_A(A) - p\,\chi_d(A) = \sum_{i=0}^{n-1}(\alpha_i - \beta_i)\,pA^i = k_zP ,
    \qquad (k_z)_i = \alpha_i - \beta_i .
    \]
    Then $A + bk = P^{-1}(A_c + e_nk_z)P$ is similar to $A_c + e_nk_z$, whose characteristic
    polynomial is $\chi_d$ by Proposition~17.2. -/)]
theorem ackermann_charpoly_eq (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    (A + b * k).charpoly = χd :=
  (ackermann A b hc χd hm hd).2.1

-- Ackermann's gain is the only one
/-- In the setting of `ackermann_charpoly_eq`, every gain `k'` with
`det(λI - A - bk') = χ_d(λ)` is Ackermann's gain `k = -pχ_d(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 17.1. -/
@[blueprint "thm:ackermann-unique"
  (title := "Ackermann's gain is unique")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $b \in \mathbb{R}^{n\times 1}$, with
    $\dot x = Ax + bu$ controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}),
    and let $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$. Let
    $\mathcal{C} = [b\ Ab\ \cdots\ A^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ (\cref{def:ccfB}) and $k = -\,p\,\chi_d(A)$. If
    $k' \in \mathbb{R}^{1\times n}$ satisfies $\det(\lambda I - A - bk') = \chi_d(\lambda)$, then
    $k' = k$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~17.1.
  -/)
  (proof := /-- With $P$ as in \cref{thm:ccf-conversion-isUnit-det}, $A + bk'$ is similar to
    $A_c + e_n(k'P^{-1})$ (\cref{thm:ccf-conversion-conj-eq-companion},
    \cref{thm:ccf-conversion-mul-eq-ccfB}), so $k'P^{-1}$ achieves $\chi_d$ for the canonical
    pair. By Proposition~17.2 it is the unique such gain $k_z$, and $k' = k_zP = k$ as in
    \cref{thm:ackermann-charpoly-eq}. -/)]
theorem ackermann_unique (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly = χd → k' = k :=
  (ackermann A b hc χd hm hd).2.2

/-! ### Multi-input placement (Theorem 17.3) -/

-- Multi-input placement: Heymann's gain plus Ackermann's gain
/-- Let `(A, B)` be controllable on every `[0, T]`, `B ≠ 0`, and `χ_d` monic of degree `n`.
For every `v` with `Bv ≠ 0` and every `K₀` making `(A + BK₀, Bv)` controllable (the conclusion of
Heymann's lemma, `heymann`), the gain `K = K₀ + vk`, with `k = -pχ_d(A + BK₀)` Ackermann's gain
for `(A + BK₀, Bv)`, gives `det(λI - A - BK) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.3. -/
@[blueprint "thm:mimo-placement-charpoly-eq"
  (title := "Multi-input placement")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, with
    $B \ne 0$ and $\dot x = Ax + Bu$ controllable on $[0, T]$ for every $T > 0$
    (\cref{def:controllableOn}), and let $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$.
    Let $v \in \mathbb{R}^m$ with $b = Bv \ne 0$, and let $K_0 \in \mathbb{R}^{m\times n}$ be such
    that $(A_0, b)$, $A_0 = A + BK_0$, is controllable on $[0, T]$ for every $T > 0$. With
    $\mathcal{C} = [b\ A_0b\ \cdots\ A_0^{n-1}b]$ (\cref{def:controllabilityMatrix}),
    $p = e_n^{\mathsf{T}}\mathcal{C}^{-1}$ (\cref{def:ccfB}) and Ackermann's gain
    $k = -\,p\,\chi_d(A_0) \in \mathbb{R}^{1\times n}$, the gain
    \[
    K = K_0 + vk \in \mathbb{R}^{m\times n}
    \]
    satisfies $\det(\lambda I - A - BK) = \chi_d(\lambda)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.3.
  -/)
  (proof := /-- $B(K_0 + vk) = BK_0 + (Bv)k = BK_0 + bk$, so $A + BK = A_0 + bk$, whose
    characteristic polynomial is $\chi_d$ by Ackermann's formula
    (\cref{thm:ackermann-charpoly-eq}) for the controllable pair $(A_0, b)$. -/)]
theorem mimo_placement_charpoly_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (hB : B ≠ 0) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) (v : Fin m → ℝ) (hv : B *ᵥ v ≠ 0) (K₀ : Matrix (Fin m) (Fin n) ℝ)
    (hK₀ : ∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) :
    let A₀ := A + B * K₀
    let 𝒞 := (controllabilityMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
      (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
    (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd :=
  (mimo_placement A B hc hB χd hm hd).2 v hv K₀ hK₀

/-! ### Discrete-time placement (Theorem 17.7) -/

-- Discrete-time placement: reachability iff arbitrary placement
/-- `rank 𝒞(A, B) = n` (`controllabilityMatrix`; discrete-time reachability) iff for every monic
real `χ_d` of degree `n` some `K ∈ ℝ^{m×n}` has `det(λI - A - BK) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.7. -/
@[blueprint "thm:rank-controllabilityMatrix-eq-iff-forall-exists-charpoly-eq"
  (title := "Discrete-time placement: reachability iff arbitrary placement")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $\operatorname{rank}\mathcal{C}(A, B) = n$ (\cref{def:controllabilityMatrix}) if and only if
    for every monic $\chi_d \in \mathbb{R}[\lambda]$ of degree $n$ there is
    $K \in \mathbb{R}^{m\times n}$ with
    \[
    \det(\lambda I - A - BK) = \chi_d(\lambda) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.7.
  -/)
  (proof := /-- By the Kalman rank condition (\cref{thm:controllableOn-iff-rank-ctrb}),
    $\operatorname{rank}\mathcal{C}(A, B) = n$ iff $\dot x = Ax + Bu$ is controllable on every
    $[0, T]$, $T > 0$, and that is equivalent to arbitrary placement by Theorem~17.1. The
    statement involves only $A$, $B$ and $K$, so it holds verbatim for
    $x(k+1) = Ax(k) + Bu(k)$. -/)]
theorem rank_controllabilityMatrix_eq_iff_forall_exists_charpoly_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (controllabilityMatrix A B).rank = n ↔ ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
      ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd :=
  (dt_placement A B).1

-- Discrete-time placement: the unreachable eigenvalues are fixed
/-- If `rank 𝒞(A, B) ≠ n`, `P` is a basis matrix of the controllability decomposition
(`IsCtrbBasis`) and `A₂₂` the unreachable block of `P⁻¹AP` (`blk`, `idxSet`), then every
eigenvalue of `A₂₂` is an eigenvalue of `A + BK` for every `K`, over `ℂ` (`complexify`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.7. -/
@[blueprint "thm:spectrum-blk-subset-spectrum-add-mul-of-isCtrbBasis"
  (title := "Discrete-time placement: the unreachable eigenvalues are fixed")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $\operatorname{rank}\mathcal{C}(A, B) \ne n$ (\cref{def:controllabilityMatrix}), let
    $r = \dim\mathcal{R}(A, B)$ (\cref{def:reachableSubspace}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $r$ columns in
    $\mathcal{R}(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{r, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Then, reading the real
    matrices as complex ones (\cref{def:matrix-complexify}),
    \[
    \sigma(A_{22}) \subseteq \sigma(A + BK) \qquad \text{for every } K \in \mathbb{R}^{m\times n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.7.
  -/)
  (proof := /-- Write $\hat K = KP$. In the coordinates of the controllability decomposition,
    $P^{-1}(A + BK)P = P^{-1}AP + P^{-1}B\hat K$ is block upper triangular with diagonal blocks
    $A_{11} + B_1\hat K_1$ and $A_{22}$, because the lower-left block of $P^{-1}AP$ and the lower
    block of $P^{-1}B$ vanish (Theorem~15.1). So
    $\sigma(A + BK) = \sigma(A_{11} + B_1\hat K_1) \cup \sigma(A_{22}) \supseteq
    \sigma(A_{22})$. -/)]
theorem spectrum_blk_subset_spectrum_add_mul_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hr : (controllabilityMatrix A B).rank ≠ n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let r := Module.finrank ℝ (reachableSubspace A B)
    let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
    ∀ K : Matrix (Fin m) (Fin n) ℝ,
      spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A + B * K)) :=
  ((dt_placement A B).2 hr P hP).1

-- Discrete-time placement: a Schur feedback exists iff the unreachable eigenvalues are stable
/-- In the setting of `spectrum_blk_subset_spectrum_add_mul_of_isCtrbBasis`, some `K` makes
`A + BK` Schur (`IsSchur`) iff every eigenvalue of `A₂₂` lies in the open unit disk.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.7. -/
@[blueprint "thm:exists-isSchur-add-mul-iff-of-isCtrbBasis"
  (title := "Discrete-time placement: Schur feedback iff stable unreachable eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $\operatorname{rank}\mathcal{C}(A, B) \ne n$ (\cref{def:controllabilityMatrix}), let
    $r = \dim\mathcal{R}(A, B)$ (\cref{def:reachableSubspace}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $r$ columns in
    $\mathcal{R}(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{r, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Then there is
    $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Schur (\cref{def:stability-isSchur}) if and
    only if
    \[
    |\mu| < 1 \qquad \text{for every } \mu \in \sigma(A_{22}) ,
    \]
    the spectrum taken over $\mathbb{C}$ (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.7.
  -/)
  (proof := /-- If $A + BK$ is Schur, every $\mu \in \sigma(A_{22})$ is an eigenvalue of
    $A + BK$ (\cref{thm:spectrum-blk-subset-spectrum-add-mul-of-isCtrbBasis}), so $|\mu| < 1$.
    Conversely, the pair $(A_{11}, B_1)$ is controllable, so by Theorem~17.1 some $K_1$ gives
    $A_{11} + B_1K_1$ all eigenvalues $0$; with $K = [K_1\ 0]P^{-1}$,
    $\sigma(A + BK) = \sigma(A_{11} + B_1K_1) \cup \sigma(A_{22}) = \{0\} \cup \sigma(A_{22})$
    (as in Theorem~17.6), which lies in the open unit disk. -/)]
theorem exists_isSchur_add_mul_iff_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hr : (controllabilityMatrix A B).rank ≠ n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let r := Module.finrank ℝ (reachableSubspace A B)
    let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
    (∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K)) ↔
      ∀ μ ∈ spectrum ℂ (complexify A₂₂), ‖μ‖ < 1 :=
  ((dt_placement A B).2 hr P hP).2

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

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 17 results, one theorem per part

Each theorem below is one part of one of George's results above (stabilization by the Gramian,
Theorem 17.4; the derivative of the sliding-window Gramian, Lemma 17.3; Gramian feedback for
time-varying systems, Theorem 17.5), stated as he states it and proved from it. Parts that are
instances of Mathlib facts get no theorem here: `A + BK = A - BBᵀW̄_T⁻¹` is ring algebra
(`mul_neg`, `sub_eq_add_neg`, `Matrix.mul_assoc`), `E(t) ≥ 0` is
`Matrix.posSemidef_self_mul_conjTranspose` (for `Φ(t, t + T)B(t + T)`), and
`-‖w₁‖² - ‖w₂‖² ≤ 0` is `dotProduct_self_star_nonneg`. Corollary 17.2 (`gramian_feedback_rate`)
and the bridges to Ch. 11 (`isUniformlyStableLTV_gramian_feedback`,
`isUniformlyExponentiallyStableLTV_gramian_feedback`) are single statements. -/

/-! ### Stabilization by the Gramian (Theorem 17.4) -/

-- The Gramian of (-A, B) is positive definite
/-- If `(A, B)` is controllable on every horizon (`ControllableOn`) and `T > 0`, the Gramian
`W̄_T = ∫₀ᵀ e^{-At}BBᵀe^{-Aᵀt} dt`, the controllability Gramian of `(-A, B)` (`gramian`), is
symmetric positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.4. -/
@[blueprint "thm:posDef-gramian-neg"
  (title := "The Gramian of the time-reversed pair is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $(A, B)$ be controllable on $[0, T']$ for every $T' > 0$ (\cref{def:controllableOn}), and
    let $T > 0$. Then
    \[
    \bar W_T = \int_0^T e^{-At}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} t}\,dt ,
    \]
    the controllability Gramian of $(-A, B)$ on $[0, T]$ (\cref{def:gramian}), is symmetric
    positive definite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.4.
  -/)
  (proof := /-- The pair $(-A, B)$ is controllable: its reachable subspace is invariant under
    $A$ (it is invariant under $-A$) and contains the range of $B$, so by the controllability of
    $(A, B)$ it is all of $\mathbb{R}^n$, and the rank test applies. By
    \cref{thm:controllableOn-iff-gramian-posDef}, applied to $(-A, B)$ on $[0, T]$, its
    Gramian $\bar W_T$ is positive definite. -/)]
theorem posDef_gramian_neg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    (gramian (-A) B T).PosDef :=
  (gramian_feedback A B hc T hT).1

-- The Lyapunov identity of the Gramian of (-A, B)
/-- If `(A, B)` is controllable on every horizon and `T > 0`, the Gramian
`W̄_T = ∫₀ᵀ e^{-At}BBᵀe^{-Aᵀt} dt` (`gramian (-A) B T`) satisfies
`AW̄_T + W̄_TAᵀ = BBᵀ - e^{-AT}BBᵀe^{-AᵀT}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.4. -/
@[blueprint "thm:lyap-gramian-neg"
  (title := "The Lyapunov identity of the Gramian of the time-reversed pair")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $(A, B)$ be controllable on $[0, T']$ for every $T' > 0$ (\cref{def:controllableOn}), let
    $T > 0$, and let $\bar W_T = \int_0^T e^{-At}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} t}\,dt$ be the
    controllability Gramian of $(-A, B)$ on $[0, T]$ (\cref{def:gramian}). Then
    \[
    A\bar W_T + \bar W_TA^{\mathsf{T}} = BB^{\mathsf{T}} - e^{-AT}BB^{\mathsf{T}}
    e^{-A^{\mathsf{T}} T} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.4.
  -/)
  (proof := /-- Put $F(t) = e^{-At}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} t}$. Then
    $\dot F(t) = -AF(t) - F(t)A^{\mathsf{T}}$, so integrating from $0$ to $T$ gives
    $F(T) - F(0) = -A\bar W_T - \bar W_TA^{\mathsf{T}}$. Since $F(0) = BB^{\mathsf{T}}$ and
    $F(T) = e^{-AT}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} T}$, this rearranges to the identity. -/)]
theorem lyap_gramian_neg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    let W := gramian (-A) B T
    A * W + W * Aᵀ =
      B * Bᵀ - NormedSpace.exp ((T : ℝ) • (-A)) * B * Bᵀ * (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ := by
  intro W
  exact (gramian_feedback A B hc T hT).2.1

-- The Gramian feedback makes A + BK Hurwitz
/-- If `(A, B)` is controllable on every horizon and `T > 0`, the state feedback `u = Kx` with
`K = -BᵀW̄_T⁻¹`, where `W̄_T = ∫₀ᵀ e^{-At}BBᵀe^{-Aᵀt} dt` (`gramian (-A) B T`), makes
`A + BK = A - BBᵀW̄_T⁻¹` Hurwitz (`IsHurwitz`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.4. -/
@[blueprint "thm:isHurwitz-gramian-feedback"
  (title := "Stabilization by the Gramian")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $(A, B)$ be controllable on $[0, T']$ for every $T' > 0$ (\cref{def:controllableOn}), let
    $T > 0$, and let $\bar W_T = \int_0^T e^{-At}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} t}\,dt$ be the
    controllability Gramian of $(-A, B)$ on $[0, T]$ (\cref{def:gramian}). Then the state
    feedback $u = Kx$ with
    \[
    K = -B^{\mathsf{T}} \bar W_T^{-1}
    \]
    makes $A + BK = A - BB^{\mathsf{T}} \bar W_T^{-1}$ Hurwitz
    (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.4.
  -/)
  (proof := /-- Put $H = \bar W_T^{-1}$, positive definite by \cref{thm:posDef-gramian-neg},
    $A_K = A + BK = A - BB^{\mathsf{T}} H$ and
    $E = e^{-AT}BB^{\mathsf{T}} e^{-A^{\mathsf{T}} T} \ge 0$. By \cref{thm:lyap-gramian-neg},
    $A_K\bar W_T + \bar W_TA_K^{\mathsf{T}} = -(BB^{\mathsf{T}} + E)$. Let
    $\eta^{\mathsf{T}} A_K = \lambda\eta^{\mathsf{T}}$ with $\eta \ne 0$ complex. Taking the form
    of both sides at $\eta$ gives
    $2\operatorname{Re}(\lambda)\,\eta^*\bar W_T\eta = -\lVert B^{\mathsf{T}}\eta\rVert_2^2
    - \lVert B^{\mathsf{T}} e^{-A^{\mathsf{T}} T}\eta\rVert_2^2 \le 0$, and
    $\eta^*\bar W_T\eta > 0$, so $\operatorname{Re}\lambda \le 0$. If
    $\operatorname{Re}\lambda = 0$, then $B^{\mathsf{T}}\eta = 0$, so
    $\eta^{\mathsf{T}} A = \eta^{\mathsf{T}} A_K = \lambda\eta^{\mathsf{T}}$ and
    $\eta^{\mathsf{T}} B = 0$: by the eigenvector test
    (\cref{thm:not-controllableOn-iff-exists-left-eigenvector}) $(A, B)$ would not be
    controllable. So every eigenvalue of $A_K$ has negative real part. -/)]
theorem isHurwitz_gramian_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    let K := -(Bᵀ * (gramian (-A) B T)⁻¹)
    IsHurwitz (A + B * K) := by
  intro K
  exact (gramian_feedback A B hc T hT).2.2.2

/-! ### The sliding-window Gramian (Lemma 17.3) -/

-- The derivative of the sliding-window Gramian
/-- For continuous `A(·)`, `B(·)` with bounded entries and a horizon `T > 0`, the sliding-window
Gramian `W̄_T(t)` (`slidingGramian`) is differentiable at every `t`, with
`(d/dt)W̄_T(t) = A(t)W̄_T(t) + W̄_T(t)A(t)ᵀ + E(t) - B(t)B(t)ᵀ`, where
`E(t) = Φ(t, t + T)B(t + T)B(t + T)ᵀΦ(t, t + T)ᵀ` and `Φ = stm A`. The derivative is taken in
the `linftyOp` norm on matrices.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 17.3. -/
@[blueprint "thm:hasDerivAt-slidingGramian-of-continuous"
  (title := "Derivative of the sliding-window Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, with state
    transition matrix $\Phi$ (\cref{def:stm}), let $T > 0$ and $t \in \mathbb{R}$, and let
    $\bar W_T$ be the sliding-window Gramian (\cref{def:slidingGramian}). Then $\bar W_T$ is
    differentiable at $t$ and
    \[
    \dot{\bar W}_T(t) = A(t)\bar W_T(t) + \bar W_T(t)A(t)^{\mathsf{T}} + E(t) -
    B(t)B(t)^{\mathsf{T}} ,
    \]
    where
    \[
    E(t) = \Phi(t, t + T)B(t + T)B(t + T)^{\mathsf{T}}\Phi(t, t + T)^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~17.3.
  -/)
  (proof := /-- Since $\Phi(u, \tau) = \Phi(u, 0)\Phi(0, \tau)$,
    \[
    \bar W_T(u) = \Phi(u, 0)\,G(u)\,\Phi(u, 0)^{\mathsf{T}}, \qquad
    G(u) = \int_u^{u+T} h(\tau)\,d\tau, \quad
    h(\tau) = \Phi(0, \tau)B(\tau)B(\tau)^{\mathsf{T}}\Phi(0, \tau)^{\mathsf{T}} ,
    \]
    with $h$ continuous. Then $\dot G(t) = h(t + T) - h(t)$, and
    $\partial_t\Phi(t, 0) = A(t)\Phi(t, 0)$ (\cref{thm:stm-hasDerivWithinAt-matrix}). The
    product rule gives
    $\dot{\bar W}_T(t) = A(t)\bar W_T(t) + \bar W_T(t)A(t)^{\mathsf{T}}
    + \Phi(t, 0)(h(t + T) - h(t))\Phi(t, 0)^{\mathsf{T}}$, and the last term is
    $E(t) - B(t)B(t)^{\mathsf{T}}$, using $\Phi(t, t) = I$. -/)]
theorem hasDerivAt_slidingGramian_of_continuous (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let E := stm A t (t + T) * B (t + T) * (B (t + T))ᵀ * (stm A t (t + T))ᵀ
    HasDerivAt (slidingGramian A B T)
      (A t * slidingGramian A B T t + slidingGramian A B T t * (A t)ᵀ + E - B t * (B t)ᵀ) t := by
  intro E
  exact (hasDerivAt_slidingGramian A B hA hB hAb hBb T hT t).1

/-! ### Gramian feedback for time-varying systems (Theorem 17.5) -/

-- The derivative of V = xᵀW̄_T⁻¹x along the closed loop
/-- Let `A(·)`, `B(·)` be continuous with bounded entries, let `ẋ = A(t)x + B(t)u` be uniformly
controllable with horizon `T > 0` and constants `c₁`, `c₂` (`IsUniformlyControllable`), and let
`K(t) = -B(t)ᵀH(t)` with `H(t) = W̄_T(t)⁻¹` (`slidingGramian`). Along every solution `x` of the
closed loop `ẋ = (A(t) + B(t)K(t))x` on `[t₀, ∞)` (`IsLTVSolutionOn`), for every `t ≥ t₀`,
`V(s) = x(s)ᵀH(s)x(s)` has the derivative within `[t₀, ∞)`
`-‖B(t)ᵀH(t)x(t)‖² - ‖B(t + T)ᵀΦ(t, t + T)ᵀH(t)x(t)‖²` at `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.5. -/
@[blueprint "thm:hasDerivWithinAt-quadForm-inv-slidingGramian"
  (title := "The Gramian Lyapunov function along the time-varying closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, with state
    transition matrix $\Phi$ (\cref{def:stm}), let $T > 0$, and let $\dot x = A(t)x + B(t)u$ be
    uniformly controllable with horizon $T$ and constants $c_1$, $c_2$
    (\cref{def:isUniformlyControllable}). Put $H(t) = \bar W_T(t)^{-1}$
    (\cref{def:slidingGramian}) and
    \[
    K(t) = -B(t)^{\mathsf{T}} H(t) .
    \]
    Let $t_0 \in \mathbb{R}$ and let $x$ be a solution of the closed loop
    $\dot x = \bigl(A(t) + B(t)K(t)\bigr)x$ on $[t_0, \infty)$ (\cref{def:isLTVSolutionOn}).
    Then for every $t \ge t_0$ the function $V(s) = x(s)^{\mathsf{T}} H(s)x(s)$ is
    differentiable at $t$ within $[t_0, \infty)$, with
    \[
    \dot V(t) = -\bigl\lVert B(t)^{\mathsf{T}} H(t)x(t)\bigr\rVert_2^2
    - \bigl\lVert B(t + T)^{\mathsf{T}}\Phi(t, t + T)^{\mathsf{T}} H(t)x(t)\bigr\rVert_2^2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.5.
  -/)
  (proof := /-- The lower bound $\bar W_T \ge c_1I$ makes $\bar W_T(s)$ invertible, and
    $\dot H = -H\dot{\bar W}_TH$. By \cref{thm:hasDerivAt-slidingGramian-of-continuous},
    \[
    \dot H = -HA - A^{\mathsf{T}} H - HEH + HBB^{\mathsf{T}} H ,
    \]
    with $E$ as there. With $A_K = A - BB^{\mathsf{T}} H$ and
    $\dot x = A_Kx$ (\cref{thm:stm-hasDerivWithinAt-matrix}),
    \[
    \dot V = x^{\mathsf{T}}(A_K^{\mathsf{T}} H + HA_K + \dot H)x
    = -x^{\mathsf{T}} HBB^{\mathsf{T}} Hx - x^{\mathsf{T}} HEHx ,
    \]
    and $x^{\mathsf{T}} HEHx = \lVert B(t + T)^{\mathsf{T}}\Phi(t, t + T)^{\mathsf{T}}
    Hx\rVert_2^2$. -/)]
theorem hasDerivWithinAt_quadForm_inv_slidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (slidingGramian A B T t)⁻¹
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => -((B t)ᵀ * H t)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t →
        let w₁ := (B t)ᵀ *ᵥ (H t *ᵥ x t)
        let w₂ := (B (t + T))ᵀ *ᵥ ((stm A t (t + T))ᵀ *ᵥ (H t *ᵥ x t))
        HasDerivWithinAt (fun s => x s ⬝ᵥ (H s *ᵥ x s)) (-(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂)
          (Set.Ici t₀) t := by
  intro H K t₀ x hx t ht w₁ w₂
  exact (gramian_feedback_ltv A B hA hB hAb hBb T c₁ c₂ hT hU t₀ x hx t ht).1

-- Gramian feedback makes the time-varying closed loop uniformly stable
/-- Let `A(·)`, `B(·)` be continuous with bounded entries, let `ẋ = A(t)x + B(t)u` be uniformly
controllable with horizon `T > 0` and constants `c₁`, `c₂` (`IsUniformlyControllable`), and let
`K(t) = -B(t)ᵀW̄_T(t)⁻¹` (`slidingGramian`). Every solution `x` of the closed loop
`ẋ = (A(t) + B(t)K(t))x` on `[t₀, ∞)` (`IsLTVSolutionOn`), for any real `t₀`, satisfies
`‖x(t)‖₂ ≤ √(c₂/c₁)‖x(t₀)‖₂` for all `t ≥ t₀`. In the sense of Ch. 11 this is
`isUniformlyStableLTV_gramian_feedback`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.5. -/
@[blueprint "thm:sqrt-ltvSolution-le-of-isUniformlyControllable"
  (title := "Gramian feedback for LTV systems")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be continuous with bounded entries, let
    $T > 0$, and let $\dot x = A(t)x + B(t)u$ be uniformly controllable with horizon $T$ and
    constants $c_1$, $c_2$ (\cref{def:isUniformlyControllable}). Let $u = K(t)x$ with
    \[
    K(t) = -B(t)^{\mathsf{T}} \bar W_T(t)^{-1}
    \]
    (\cref{def:slidingGramian}). Then for every $t_0 \in \mathbb{R}$, every solution $x$ of the
    closed loop $\dot x = \bigl(A(t) + B(t)K(t)\bigr)x$ on $[t_0, \infty)$
    (\cref{def:isLTVSolutionOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{c_2/c_1}\,\lVert x(t_0)\rVert_2 \qquad
    \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.5.
  -/)
  (proof := /-- Put $H(t) = \bar W_T(t)^{-1}$ and $V(t) = x(t)^{\mathsf{T}} H(t)x(t)$. By
    \cref{thm:hasDerivWithinAt-quadForm-inv-slidingGramian}, $\dot V \le 0$ on $[t_0, \infty)$,
    so $V$ is nonincreasing there. The bounds $c_1I \le \bar W_T \le c_2I$ invert to
    $c_2^{-1}I \le H \le c_1^{-1}I$, hence
    \[
    c_2^{-1}\lVert x(t)\rVert_2^2 \le V(t) \le V(t_0) \le c_1^{-1}\lVert x(t_0)\rVert_2^2 ,
    \]
    which is the bound. -/)]
theorem sqrt_ltvSolution_le_of_isUniformlyControllable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => -((B t)ᵀ * (slidingGramian A B T t)⁻¹)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
  intro K t₀ x hx t ht
  exact (gramian_feedback_ltv A B hA hB hAb hBb T c₁ c₂ hT hU t₀ x hx t ht).2.2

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

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 17 results, one theorem per part (stabilization and deadbeat control)

Each theorem below is one part of one of George's results above (stabilizing state feedback,
Theorem 17.6; deadbeat control, Proposition 17.3), stated as he states it and proved from it.
The spectrum splitting of Theorem 17.6, `σ(A + BK) = σ(A₁₁ + B₁K₁) ∪ σ(A₂₂)` for
`K = [K₁ 0]P⁻¹`, gets no theorem here: George's helper `spectrum_feedback_ctrbBasis` states it
for every `K̂` (the columns `j ≥ r` need not vanish). Definition 17.3 (a deadbeat gain is one with
`A + BK` nilpotent, i.e. with every eigenvalue zero) is `isNilpotent_iff_spectrum_zero`, and the
single-input part of Proposition 17.3 is `deadbeat_single`, each a single statement.

Conventions: `P` is a basis matrix of the controllability decomposition (`IsCtrbBasis`; `x = Pz`),
`r = dim ℛ(A, B)`, `A₁₁` and `A₂₂` are the diagonal blocks of `P⁻¹AP` on the index ranges
`0, …, r - 1` and `r, …, n - 1` (`blk`, `idxSet`), and `B₁` the first `r` rows of `P⁻¹B`
(`rowsOf`). The book's gain `K = [K₁ 0]P⁻¹` is `K̂P⁻¹` for a `K̂ ∈ ℝ^{m×n}` whose columns
`j ≥ r` vanish, with `K₁ = colsOf (idxSet 0 r) K̂`. Spectra are complex (`complexify`). The
discrete-time closed loop is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`, and "reachable" is
`rank 𝒞(A, B) = n`. -/

/-! ### Stabilizing state feedback (Theorem 17.6) -/

-- Stabilizable iff some state feedback makes the closed loop Hurwitz
/-- `(A, B)` is stabilizable (`IsStabilizable`) iff some gain `K ∈ ℝ^{m×n}` makes `A + BK`
Hurwitz (`IsHurwitz`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.6. -/
@[blueprint "thm:isStabilizable-iff-exists-isHurwitz-add-mul"
  (title := "Stabilizable iff some state feedback is stabilizing")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $(A, B)$ is stabilizable (\cref{def:isStabilizable}) if and only if there is a gain
    $K \in \mathbb{R}^{m\times n}$ such that
    \[
    A + BK \quad\text{is Hurwitz (\cref{def:stability-isHurwitz}).}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.6.
  -/)
  (proof := /-- ($\Leftarrow$) Let $A + BK$ be Hurwitz. If $\eta \ne 0$ satisfied
    $\eta^{\mathsf{T}}A = \lambda\eta^{\mathsf{T}}$ and $\eta^{\mathsf{T}}B = 0$ with
    $\operatorname{Re}\lambda \ge 0$, then $\eta^{\mathsf{T}}(A + BK) = \lambda\eta^{\mathsf{T}}$,
    so $\lambda$ would be an eigenvalue of $A + BK$ with $\operatorname{Re}\lambda \ge 0$
    (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). Hence $(A, B)$ is stabilizable by the
    eigenvector test \cref{thm:isStabilizable-iff-forall-left-eigenvector}.

    ($\Rightarrow$) Take a basis matrix $P$ of the controllability decomposition
    (\cref{def:isCtrbBasis}). By \cref{thm:exists-charpoly-A11-add-B1-mul-eq-prod-of-isCtrbBasis}
    there is $K_1$ with every eigenvalue of $A_{11} + B_1K_1$ equal to $-1$, so
    $A_{11} + B_1K_1$ is Hurwitz; $A_{22}$ is Hurwitz because $(A, B)$ is stabilizable
    (\cref{thm:isStabilizable-iff-forall-isHurwitz-blk}). By
    \cref{thm:isHurwitz-add-mul-mul-inv-of-isCtrbBasis} the gain
    $K = \begin{bmatrix}K_1 & 0\end{bmatrix}P^{-1}$ makes $A + BK$ Hurwitz. -/)]
theorem isStabilizable_iff_exists_isHurwitz_add_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsStabilizable A B ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K) :=
  (isStabilizable_iff_exists_hurwitz_feedback A B).1

-- The controllable block can be given any conjugate-closed spectrum
/-- In the coordinates of a controllability decomposition (`IsCtrbBasis`,
`r = dim ℛ(A, B)`, `A₁₁`, `B₁` as above), every conjugate-closed list `μ` of `r` complex numbers
(`IsConjClosed`) is placed, with multiplicity, as the eigenvalues of `A₁₁ + B₁K₁` by some gain
`K = [K₁ 0]P⁻¹`: there is a `K̂ ∈ ℝ^{m×n}` whose columns `j ≥ r` vanish with
`det(λI - (A₁₁ + B₁K̂₁)) = ∏ᵢ (λ - μᵢ)`, `K̂₁` the first `r` columns of `K̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.6. -/
@[blueprint "thm:exists-charpoly-A11-add-B1-mul-eq-prod-of-isCtrbBasis"
  (title := "Stabilization: placing the eigenvalues of the controllable block")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $r = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $r$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, r-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $B_1 = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}). Then for every conjugate-closed list
    $\mu_1, \dots, \mu_r \in \mathbb{C}$ (\cref{def:isConjClosed}) there is
    $\hat K \in \mathbb{R}^{m\times n}$ with $\hat K_{ij} = 0$ for every $j \ge r$ such that, with
    $K_1 = \hat K_{:,I}$ (\cref{def:colsOf}),
    \[
    \det\bigl(\lambda I - (A_{11} + B_1K_1)\bigr) = \prod_{i=1}^{r} (\lambda - \mu_i) ,
    \]
    the characteristic polynomial taken over $\mathbb{C}$ (\cref{def:matrix-complexify}). The
    gain $K = \hat KP^{-1}$ is the book's $\begin{bmatrix}K_1 & 0\end{bmatrix}P^{-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.6.
  -/)
  (proof := /-- The pair $(A_{11}, B_1)$ is controllable (Theorem~15.1, in the form valid for
    every $0 \le r \le n$). Eigenvalue placement for controllable pairs (Theorem~17.1) gives
    $K_1 \in \mathbb{R}^{m\times r}$ with
    $\det(\lambda I - (A_{11} + B_1K_1)) = \prod_i (\lambda - \mu_i)$. Let $\hat K = K_1E$, where
    $E \in \mathbb{R}^{r\times n}$ consists of the first $r$ rows of the identity: its columns
    $j \ge r$ vanish and $\hat K_{:,I} = K_1$. -/)]
theorem exists_charpoly_A₁₁_add_B₁_mul_eq_prod_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let r := Module.finrank ℝ (reachableSubspace A B)
    let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
    let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
    ∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
      ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
        (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
          ∏ i, (X - Polynomial.C (μ i)) :=
  ((isStabilizable_iff_exists_hurwitz_feedback A B).2 P hP).2.1

-- Hurwitz uncontrollable block and stabilized controllable block give a Hurwitz closed loop
/-- In the coordinates of a controllability decomposition (`IsCtrbBasis`,
`r = dim ℛ(A, B)`, `A₁₁`, `A₂₂`, `B₁` as above), let `K̂ ∈ ℝ^{m×n}` have vanishing columns
`j ≥ r` and let `K₁` be its first `r` columns. If `A₂₂` is Hurwitz and `A₁₁ + B₁K₁` is Hurwitz
(`IsHurwitz`), then so is `A + BK` for the gain `K = K̂P⁻¹ = [K₁ 0]P⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 17.6. -/
@[blueprint "thm:isHurwitz-add-mul-mul-inv-of-isCtrbBasis"
  (title := "Stabilization: Hurwitz blocks give a Hurwitz closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $r = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $r$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, r-1\}$ and
    $J = \{r, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$,
    $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}) and $B_1 = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}).
    Let $\hat K \in \mathbb{R}^{m\times n}$ have $\hat K_{ij} = 0$ for every $j \ge r$, and let
    $K_1 = \hat K_{:,I}$ (\cref{def:colsOf}). If $A_{22}$ and $A_{11} + B_1K_1$ are Hurwitz
    (\cref{def:stability-isHurwitz}), then
    \[
    A + B\hat KP^{-1} \quad\text{is Hurwitz,}
    \]
    that is, the gain $K = \begin{bmatrix}K_1 & 0\end{bmatrix}P^{-1}$ makes $A + BK$ Hurwitz.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~17.6.
  -/)
  (proof := /-- By \cref{thm:spectrum-feedback-ctrbBasis},
    $\sigma(A + B\hat KP^{-1}) = \sigma(A_{11} + B_1K_1) \cup \sigma(A_{22})$, and every element
    of either set has negative real part (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). -/)]
theorem isHurwitz_add_mul_mul_inv_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let r := Module.finrank ℝ (reachableSubspace A B)
    let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
    let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
    let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
    ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
      IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
        IsHurwitz (A + B * (Kh * P⁻¹)) :=
  ((isStabilizable_iff_exists_hurwitz_feedback A B).2 P hP).2.2

/-! ### Deadbeat control (Proposition 17.3) -/

-- A deadbeat closed-loop matrix vanishes at the n-th power
/-- If the gain `K` is deadbeat, that is, `A + BK` is nilpotent (`IsNilpotent`), then
`(A + BK)ⁿ = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.3. -/
@[blueprint "thm:pow-eq-zero-of-isNilpotent-add-mul"
  (title := "Deadbeat control: the closed-loop matrix vanishes at the n-th power")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $K \in \mathbb{R}^{m\times n}$, and let the state feedback $u = Kx$ be deadbeat, that is,
    $A + BK$ is nilpotent (\cref{thm:isNilpotent-iff-spectrum-zero}). Then
    \[
    (A + BK)^n = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.3.
  -/)
  (proof := /-- A nilpotent $n \times n$ matrix over a field has characteristic polynomial
    $\lambda^n$, so the Cayley--Hamilton theorem gives $(A + BK)^n = 0$. -/)]
theorem pow_eq_zero_of_isNilpotent_add_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsNilpotent (A + B * K)) :
    (A + B * K) ^ n = 0 :=
  ((deadbeat A B).1 K hK).1

-- Deadbeat control drives every state to zero in n steps
/-- If the gain `K` is deadbeat (`A + BK` nilpotent, `IsNilpotent`), every state sequence of the
closed loop `x(k + 1) = Ax(k) + B(Kx(k))` satisfies `x(k) = 0` for every `k ≥ n`, whatever
`x(0)` is.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.3. -/
@[blueprint "thm:eq-zero-of-isNilpotent-add-mul-of-le"
  (title := "Deadbeat control ends the transient in n steps")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $K \in \mathbb{R}^{m\times n}$ with $A + BK$ nilpotent (the feedback $u = Kx$ is deadbeat,
    \cref{thm:isNilpotent-iff-spectrum-zero}), and let $x : \mathbb{N} \to \mathbb{R}^n$ satisfy
    \[
    x(k + 1) = Ax(k) + B\bigl(Kx(k)\bigr) \qquad\text{for all } k \in \mathbb{N} .
    \]
    Then $x(k) = 0$ for every $k \ge n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.3.
  -/)
  (proof := /-- By induction $x(k) = (A + BK)^kx(0)$. For $k \ge n$,
    $x(k) = (A + BK)^{k-n}(A + BK)^nx(0) = 0$ by
    \cref{thm:pow-eq-zero-of-isNilpotent-add-mul}. -/)]
theorem eq_zero_of_isNilpotent_add_mul_of_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsNilpotent (A + B * K))
    (x : ℕ → Fin n → ℝ) (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) (k : ℕ)
    (hk : n ≤ k) :
    x k = 0 :=
  ((deadbeat A B).1 K hK).2 x hx k hk

-- A reachable pair has a deadbeat gain
/-- If `(A, B)` is reachable, `rank 𝒞(A, B) = n` (`controllabilityMatrix`), there is a deadbeat
gain: some `K ∈ ℝ^{m×n}` makes `A + BK` nilpotent (`IsNilpotent`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 17.3. -/
@[blueprint "thm:exists-isNilpotent-add-mul-of-rank-eq"
  (title := "A reachable pair has a deadbeat gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $\operatorname{rank}\mathcal C(A, B) = n$ (\cref{def:controllabilityMatrix}). Then there is
    $K \in \mathbb{R}^{m\times n}$ such that
    \[
    A + BK \quad\text{is nilpotent,}
    \]
    that is, the state feedback $u = Kx$ is deadbeat (\cref{thm:isNilpotent-iff-spectrum-zero}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~17.3.
  -/)
  (proof := /-- By discrete-time eigenvalue placement (Theorem~17.7) applied to the monic
    polynomial $\chi_d(\lambda) = \lambda^n$ of degree $n$, there is $K$ with
    $\det(\lambda I - (A + BK)) = \lambda^n$. By the Cayley--Hamilton theorem $(A + BK)^n = 0$,
    so $A + BK$ is nilpotent. -/)]
theorem exists_isNilpotent_add_mul_of_rank_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hr : (controllabilityMatrix A B).rank = n) :
    ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) :=
  (deadbeat A B).2 hr

end PartsD

end PartsD

end LinearSystems
