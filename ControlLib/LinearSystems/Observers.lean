/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.StateFeedback
public import ControlLib.MatrixAlgebra.Stability.Continuous.Hurwitz
public import ControlLib.MatrixAlgebra.Stability.Discrete.Schur
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import Architect

/-!
# Observers and output feedback

Chapter 18 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
state observers and the Luenberger observer, with the error dynamics `ė = (A + LC)e`;
eigenvalue placement for observers and Ackermann's formula for observers; observers for
detectable systems; Gramian-based observers for time-invariant and time-varying systems, with a
prescribed decay rate; observer-based compensators and the separation principle, with hidden
modes; observers and deadbeat observers in discrete time.

George Pappas's statements and proofs, copied from LinearSystems.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/LinearODE.lean` -/

section S2

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: if `F(0) = I` and every entry of `F` satisfies `Ḟᵢⱼ = (AF)ᵢⱼ`, then `F(t) = e^{At}`. -/
theorem expm_eq_of_hasDerivAt_entries (A : Matrix (Fin n) (Fin n) ℝ)
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (hF0 : F 0 = 1)
    (hF : ∀ i j t, HasDerivAt (fun s => F s i j) ((A * F t) i j) t) (t : ℝ) :
    NormedSpace.exp ((t : ℝ) • A) = F t := by
  refine ext_of_mulVec_single fun j => ?_
  have hcol : ∀ s, F s *ᵥ Pi.single j 1 = fun i => F s i j := fun s => by
    ext i; simp [mulVec_single]
  have hder : ∀ s, HasDerivAt (fun s => F s *ᵥ Pi.single j 1)
      (A *ᵥ (F s *ᵥ Pi.single j 1)) s := fun s => by
    simp only [hcol]
    refine hasDerivAt_pi.2 fun i => ?_
    have h := hF i j s
    convert h using 1
    rw [← hcol, mulVec_mulVec]; simp [mulVec_single]
  exact (eq_exp_smul_mulVec_of_hasDerivAt A _ _ hder (by rw [hF0, one_mulVec]) t).symm

end S2

/-! ## From `Model/LTVExamples.lean` -/

section S13

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open scoped Real
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l08:ex:switched): the spectrum from a factored `2 × 2` characteristic
polynomial. -/
theorem switched_spectrum_of_charpoly {B : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (h : B.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    spectrum ℂ B = {a, b} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
  simp [sub_eq_zero]

end S13

/-! ## From `Stability/LTI.lean` -/

section S16

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l10:ex:integral): `[a b; b d] > 0` when `a > 0` and `ad - b² > 0`. -/
lemma posDef_fin_two_of (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b * b) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    refine (mul_pos_iff_of_pos_left ha).1 ?_
    have e : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b * b) * x 1 ^ 2 := by ring
    rw [e]
    rcases hx' with h | h
    · by_cases h1 : x 1 = 0
      · rw [h1]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' h)]
      · have := sq_pos_of_ne_zero h1; positivity
    · have := sq_pos_of_ne_zero h; positivity

end S16

/-! ## From `Structure/Observability.lean` -/

section S19

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The window observability Gramian of `ẋ = A(t)x`, `y = C(t)x` with horizon `T`, transported
to the present instant: `W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, integrated entrywise,
with `Φ = stateTransitionMatrix A`. It equals `Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)` (`obsl_W_eq`,
    with
`ltvObsGramian`). The dual of `slidingGramian`, whose window `[t, t + T]` looks forward.
Defined for every real `T` and `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "def:obsSlidingGramian"
  (title := "Window observability Gramian")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, with state transition matrix $\Phi$
    (\cref{def:stateTransitionMatrix}), and let $T,
        t \in \mathbb{R}$. The \emph{window observability Gramian}
    with horizon $T$ at time $t$ is
    \[
    \bar W_o(t) = \int_{t-T}^{t}\Phi(\tau, t)^{\mathsf{T}} C(\tau)^{\mathsf{T}} C(\tau)
    \Phi(\tau, t)\,d\tau \in \mathbb{R}^{n\times n} ,
    \]
    the integral taken entrywise. It is the observability Gramian $W_o(t - T, t)$ of
    \cref{def:ltvObsGramian} transported to time $t$ by $\Phi(t - T, t)$; compare the
    sliding-window Gramian \cref{def:slidingGramian}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)]
noncomputable def obsSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in (t - T)..t,
      ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t) i j

/-- The weighted window observability Gramian of `ẋ = A(t)x`, `y = C(t)x` with horizon `T` and
weight `γ`: `W̄_{o,γ}(t) = ∫_{t-T}^t e^{2γ(τ - t)}Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, integrated
entrywise, with `Φ = stateTransitionMatrix A`. Defined for every real `T`, `γ` and `t`; for `γ =
    0` it is
`obsSlidingGramian`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.2. -/
@[blueprint "def:weightedObsSlidingGramian"
  (title := "Weighted window observability Gramian")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, with state transition matrix $\Phi$
    (\cref{def:stateTransitionMatrix}), and let $T, \gamma,
        t \in \mathbb{R}$. The \emph{weighted window
    observability Gramian} is
    \[
    \bar W_{o,\gamma}(t) = \int_{t-T}^{t}e^{2\gamma(\tau - t)}\,\Phi(\tau, t)^{\mathsf{T}}
    C(\tau)^{\mathsf{T}} C(\tau)\Phi(\tau, t)\,d\tau \in \mathbb{R}^{n\times n} ,
    \]
    the integral taken entrywise. For $\gamma = 0$ it is the window observability Gramian
    $\bar W_o(t)$ (\cref{def:obsSlidingGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.2.
  -/)]
noncomputable def weightedObsSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T γ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in (t - T)..t,
    Real.exp (2 * γ * (τ - t)) *
        ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t) i j

end S19

/-! ## From `Estimation/Observers.lean` -/

section S28

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsStateObserver sys obs`: the linear time-invariant system `obs`, `x̂' = Fx̂ + G(u, y)` (input
`(u, y) ∈ ℝ^{m+p}`, `Sum.elim`, state `x̂ ∈ ℝⁿ`), is a state observer for `sys`, `ẋ = Ax + Bu`,
`y = Cx + Du`: for every piecewise-continuous input `u`, every plant trajectory `x` on `[0, ∞)` and
every observer trajectory `x̂` on `[0, ∞)` driven by `u` and `y`
(`ContinuousSystem.IsTrajectoryOn`), `‖x̂(t) - x(t)‖₂ → 0` as `t → ∞`. The book allows any
dynamical system as observer; the chapter only uses linear time-invariant ones. "Every `x(0)`,
every `x̂(0)`" is every trajectory, one for each initial state.
The signal `e(t) = x̂(t) - x(t)` is the estimation error.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.1. -/
@[blueprint "def:isStateObserver"
  (title := "State observer")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $F \in \mathbb{R}^{n\times n}$ and $G \in \mathbb{R}^{n\times(m + p)}$. The system
    \[
    \dot{\hat x} = F\hat x + G\begin{bmatrix} u \\ y \end{bmatrix}
    \]
    is a \emph{state observer} for $\dot x = Ax + Bu$, $y = Cx + Du$ if for every input
    $u : \mathbb{R} \to \mathbb{R}^m$ piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}), every solution $x$ of $\dot x = Ax + Bu$ on
    $[0, \infty)$ and every solution $\hat x$ of the observer equation with $y = Cx + Du$ on
    $[0, \infty)$ (\cref{def:continuousLTV-forcedBy}),
    \[
    \lim_{t\to\infty}\left\lVert \hat x(t) - x(t)\right\rVert_{2} = 0 .
    \]
    The signal $e(t) = \hat x(t) - x(t)$ is the \emph{estimation error}. Since every initial
    state gives a solution, this is the book's condition for every initial state $x(0)$ of the
    plant, every initial state $\hat x(0)$ of the observer and every input; the book allows any
    dynamical system as observer, the chapter only uses linear time-invariant ones.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.1.
  -/)]
def IsStateObserver {Y : Type*} [Fintype Y] (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (obs : ContinuousLTI (Fin n) (Fin m ⊕ Fin p) Y ℝ) : Prop :=
  ∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
    (sys.forcedBy u).IsTrajectoryOn x (Set.Ici 0) →
    (obs.forcedBy fun t => Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn xh
      (Set.Ici 0) →
      Tendsto (fun t => lpNorm ℝ 2 (xh t - x t)) atTop (𝓝 0)

/-- Helper (l18:pro:error): `F` is Hurwitz iff `e^{Ft}v → 0` for every `v`. -/
lemma isHurwitz_iff_tendsto_expm_mulVec (F : Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitz F ↔ ∀ v : Fin n → ℝ, Tendsto (fun t => NormedSpace.exp ((t : ℝ) • F) *ᵥ v) atTop (𝓝
        0) := by
  refine ⟨fun hF v => ?_, isHurwitz_of_tendsto_exp_mulVec F⟩
  have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X *ᵥ v :=
    Continuous.matrix_mulVec continuous_id continuous_const
  simpa [Function.comp_def] using (hc.tendsto 0).comp ((isHurwitz_iff_tendsto_exp F).1 hF)

/-- Helper (l18:pro:dterror): `M` is Schur iff `Mᵏv → 0` for every `v`. -/
lemma isSchur_iff_tendsto_pow_mulVec (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSchur M ↔ ∀ v : Fin n → ℝ, Tendsto (fun k : ℕ => (M ^ k) *ᵥ v) atTop (𝓝 0) := by
  rw [isSchur_iff_tendsto_pow M]
  constructor
  · intro h v
    have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X *ᵥ v :=
      Continuous.matrix_mulVec continuous_id continuous_const
    simpa [Function.comp_def] using (hc.tendsto 0).comp h
  · intro h
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := ((continuous_apply i).tendsto 0).comp (h (Pi.single j 1))
    simpa [Function.comp_def, mulVec_single_one] using this

/-- Helper: a sequence obeying `e(k + 1) = Me(k)` is `e(k) = Mᵏe(0)`. -/
lemma eq_pow_mulVec_of_rec {M : Matrix (Fin n) (Fin n) ℝ} {e : ℕ → Fin n → ℝ}
    (he : ∀ k, e (k + 1) = M *ᵥ e k) : ∀ k, e k = (M ^ k) *ᵥ e 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [he, ih, mulVec_mulVec, pow_succ']

/-- Every sequence obeying `e(k + 1) = Me(k)` tends to `0`, whatever `e(0)` is, iff `M` is Schur
(`IsSchur`). For the error matrices `M = A - LC` of the prediction observer and `M = A - LCA` of
the current observer this is the convergence statement of Proposition 18.3.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.3. -/
@[blueprint "thm:tendsto-of-rec-iff-isSchur"
  (title := "Discrete-time observer errors vanish iff the error matrix is Schur")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{n\times n}$. Every $e : \mathbb{N} \to \mathbb{R}^n$
    with
    \[
    e(k + 1) = M\,e(k) \qquad\text{for all } k \in \mathbb{N}
    \]
    satisfies $e(k) \to 0$ as $k \to \infty$ if and only if $M$ is Schur
    (\cref{def:stability-isSchur}), that is, every eigenvalue of $M$ lies in the open unit disk.
    In particular, the errors of the prediction observer
    (\cref{thm:predictionObserver-error-succ}, $M = A - LC$) and of the current observer
    (\cref{thm:currentObserver-error-succ}, $M = A - LCA$) tend to $0$ for every $e(0)$ if and
    only if the error matrix is Schur.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.3.
  -/)
  (proof := /-- By induction $e(k) = M^ke(0)$, and every $v \in \mathbb{R}^n$ is $e(0)$ for the
    sequence $e(k) = M^kv$. So the condition says $M^kv \to 0$ for every $v$. That forces $M$ to
    be Schur (\cref{thm:isSchur-of-tendsto-pow-mulVec}); conversely, a Schur $M$ has
    $M^k \to 0$ (\cref{thm:isSchur-iff-tendsto-pow}), hence $M^kv \to 0$. -/)]
lemma tendsto_of_rec_iff_isSchur (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = M *ᵥ e k) → Tendsto e atTop (𝓝 0)) ↔ IsSchur M := by
  rw [isSchur_iff_tendsto_pow_mulVec]
  constructor
  · intro h v
    exact h (fun k => (M ^ k) *ᵥ v) fun k => by rw [mulVec_mulVec, pow_succ']
  · intro h e he
    have : e = fun k => (M ^ k) *ᵥ e 0 := funext (eq_pow_mulVec_of_rec he)
    rw [this]; exact h _

/-- Helper: the zero input is piecewise continuous. -/
lemma isPiecewiseContinuous_zero {ι : Type*} (t₀ : ℝ) :
    IsPiecewiseContinuous t₀ (fun _ : ℝ => (0 : ι → ℝ)) :=
  fun _ => ⟨∅, fun _ _ _ => continuousWithinAt_const, by simp⟩

/-- The estimation error `x̂ - x` of the Luenberger observer `sys.observer L`, driven by `u` and the
output `y = Cx + Du`, is a trajectory of the observer under zero input, `ė = (A - LC)e`, on any set
`I` on which `x` is a trajectory of the plant under `u` and `x̂` one of the observer. Nothing is
asked of the input `u`. -/
@[blueprint "lem:isTrajectoryOn-luenberger-error"
  (title := "The estimation error is a trajectory of the error dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and
    $L \in \mathbb{R}^{n\times p}$, let
    $u : \mathbb{R} \to \mathbb{R}^m$ and let $I \subseteq \mathbb{R}$. If $x$ is a trajectory
    (\cref{def:continuousLTV-forcedBy}) of $\dot x = Ax + Bu$ on $I$ and $\hat x$ one of
    the Luenberger observer $\dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du)$, $y = Cx + Du$, on
    $I$, then $e = \hat x - x$ is a trajectory of $\dot e = (A - LC)e$
    (\cref{def:continuousLTI-toContinuousSystem}) on $I$. -/)
  (proof := /-- Along $x$, $y - Cx - Du = 0$, so $x$ is itself a trajectory of the observer equation
    under the same input $(u, y)$
    (\cref{lem:continuousSystem-isTrajectoryOn-congr-vectorField}). By superposition
    (\cref{lem:continuousLTV-isTrajectoryOn-add},
    \cref{lem:continuousLTV-isTrajectoryOn-const-smul}) $\hat x - x$ is a trajectory under zero
    input. -/)]
theorem isTrajectoryOn_luenberger_error {sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ}
    {L : Matrix (Fin n) (Fin p) ℝ}
    {u : ℝ → Fin m → ℝ} {x xh : ℝ → Fin n → ℝ} {I : Set ℝ}
    (hx : (sys.forcedBy u).IsTrajectoryOn x I)
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn xh I) :
    ((sys.observer L).forcedBy 0).IsTrajectoryOn (fun t => xh t - x t) I := by
  -- the plant trajectory solves the observer equation too
  have hx' : ((sys.observer L).forcedBy fun t =>
      Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn x I :=
    ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => by
      simpa using (ContinuousLTI.vectorField_observer sys L u (fun t => sys.outputMap u t (x t)) t
        (x t)).symm
  have he := ContinuousLTV.IsTrajectoryOn.add hxh
    (ContinuousLTV.IsTrajectoryOn.const_smul hx' (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at he
  exact ContinuousSystem.IsTrajectoryOn.congr_vectorField he fun t _ => by simp

/-- For the Luenberger observer `sys.observer L` driven by an input `u` and the
output `y = Cx + Du` of a plant trajectory `x` (both trajectories on `[0, ∞)`,
`ContinuousSystem.IsTrajectoryOn`), the estimation error is `x̂(t) - x(t) = e^{(A - LC)t}(x̂(0) -
x(0))` for every `t ≥ 0`, whatever `u` and `x` are.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.1. -/
@[blueprint "thm:luenberger-error-eq-expm"
  (title := "Estimation error of the Luenberger observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and
    $L \in \mathbb{R}^{n\times p}$. Let
    $u : \mathbb{R} \to \mathbb{R}^m$, let $x$ solve $\dot x = Ax + Bu$ on $[0, \infty)$, and let
    $\hat x$ solve the Luenberger observer
    \[
    \dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du) , \qquad y = Cx + Du ,
    \]
    on $[0, \infty)$ (\cref{def:continuousLTV-forcedBy}). Then for every $t \ge 0$
    \[
    \hat x(t) - x(t) = e^{(A - LC)t}\bigl(\hat x(0) - x(0)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.1.
  -/)
  (proof := /-- The error $e = \hat x - x$ solves
    \[
    \dot e = A\hat x + Bu + L(Cx - C\hat x) - Ax - Bu = (A - LC)e
    \]
    on $[0, \infty)$ (\cref{lem:isTrajectoryOn-luenberger-error}), and the trajectories of this
    equation are $e^{(A - LC)t}e(0)$ (\cref{thm:continuousLTI-eq-exp-of-isTrajectoryOn}). -/)]
lemma luenberger_error_eq_expm {sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ}
    {L : Matrix (Fin n) (Fin p) ℝ} {u : ℝ → Fin m → ℝ}
    {x xh : ℝ → Fin n → ℝ}
    (hx : (sys.forcedBy u).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn xh (Set.Ici 0)) :
    ∀ t, 0 ≤ t → xh t - x t = NormedSpace.exp ((t : ℝ) • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0) :=
  fun t ht => by
    simpa using ContinuousLTI.eq_exp_of_isTrajectoryOn _ Set.ordConnected_Ici
      (isTrajectoryOn_luenberger_error hx hxh) Set.self_mem_Ici (Set.mem_Ici.2 ht)

/-- The Luenberger observer with gain `L` is `x̂' = Ax̂ + Bu + L(y - ŷ)`, `ŷ = Cx̂ + Du`. For every
input `u`, every output signal `y` and every `x̂`, `x̂` solves this equation on `[0, ∞)` (the system
`inj` with matrices `A` and `[B L]` under the input `(u, y - ŷ)`, `ContinuousSystem.IsTrajectoryOn`)
iff it is a trajectory of `sys.observer L` under the input `(u, y)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.2. -/
@[blueprint "thm:isTrajectoryOn-luenberger-iff"
  (title := "Luenberger observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and
    $L \in \mathbb{R}^{n\times p}$ (the \emph{observer gain}), and let
    $u : \mathbb{R} \to \mathbb{R}^m$, $y : \mathbb{R} \to \mathbb{R}^p$ and
    $\hat x : \mathbb{R} \to \mathbb{R}^n$. Then $\hat x$ solves the \emph{Luenberger observer}
    \[
    \dot{\hat x} = A\hat x + Bu + L(y - \hat y), \qquad \hat y = C\hat x + Du ,
    \]
    on $[0, \infty)$ (\cref{def:continuousLTV-forcedBy}, input $(u, y - \hat y)$ through
    $[B\ L]$) if and only if $\hat x$ solves
    \[
    \dot{\hat x} = (A - LC)\hat x + \begin{bmatrix} B - LD & L \end{bmatrix}
    \begin{bmatrix} u \\ y \end{bmatrix}
    \]
    on $[0, \infty)$. The initial state $\hat x(0)$ is arbitrary.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.2.
  -/)
  (proof := /-- At every $t$,
    \[
    A\hat x + Bu + L(y - C\hat x - Du) = (A - LC)\hat x + (B - LD)u + Ly :
    \]
    the two right-hand sides agree along $\hat x$
    (\cref{lem:continuousSystem-isTrajectoryOn-congr-vectorField}). -/)]
theorem isTrajectoryOn_luenberger_iff {Y : Type*} [Fintype Y]
    {sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ}
    {L : Matrix (Fin n) (Fin p) ℝ} {inj : ContinuousLTI (Fin n) (Fin m ⊕ Fin p) Y ℝ}
    (hA : inj.A = sys.A) (hB : inj.B = Matrix.fromCols sys.B L) (u : ℝ → Fin m → ℝ)
    (y : ℝ → Fin p → ℝ) (xh : ℝ → Fin n → ℝ) :
    (inj.forcedBy fun t => Sum.elim (u t) (y t - sys.outputMap u t (xh t))).IsTrajectoryOn xh
        (Set.Ici 0) ↔
      ((sys.observer L).forcedBy fun t => Sum.elim (u t) (y t)).IsTrajectoryOn xh (Set.Ici 0) := by
  have h : ∀ t,
      (inj.forcedBy fun t => Sum.elim (u t) (y t - sys.outputMap u t (xh t))).vectorField t (xh t) =
        ((sys.observer L).forcedBy fun t => Sum.elim (u t) (y t)).vectorField t (xh t) :=
    fun t => by
    rw [ContinuousLTI.vectorField_observer]
    simp [hA, hB, add_assoc]
  exact ⟨fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => h t,
    fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => (h t).symm⟩

/-- `l18:pro:error` For the Luenberger observer the estimation error `e = x̂ - x` satisfies
`ė = (A - LC)e`, independently of `u` and `x`; hence `e(t) = e^{(A - LC)t}e(0)`, and the observer
is a state observer iff `A - LC` is Hurwitz.
DECISION: `ė = (A - LC)e` holds at every `t ≥ 0` (one-sided at `0`), also where `u` jumps;
"independently of `u` and `x`" is the form of the claim (any input, any plant solution). -/
private theorem luenberger_error_dynamics (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ),
      (sys.forcedBy u).IsTrajectoryOn x (Set.Ici 0) →
      ((sys.observer L).forcedBy fun t =>
        Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn xh (Set.Ici 0) →
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => xh s - x s) ((sys.A - L * sys.C) *ᵥ (xh t - x t))
        (Set.Ici 0) t) ∧
      ∀ t, 0 ≤ t → xh t - x t = NormedSpace.exp ((t : ℝ) • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0)) ∧
    (IsStateObserver sys (sys.observer L) ↔ IsHurwitz (sys.A - L * sys.C)) := by
  refine ⟨fun u x xh hx hxh => ⟨fun t ht => ?_, luenberger_error_eq_expm hx hxh⟩, ?_⟩
  · simpa using ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt
      (isTrajectoryOn_luenberger_error hx hxh) Set.ordConnected_Ici ht continuousWithinAt_const
  · rw [isHurwitz_iff_tendsto_expm_mulVec]
    constructor
    · intro hobs v
      have hx : (sys.forcedBy fun _ => 0).IsTrajectoryOn
          (fun _ => (0 : Fin n → ℝ)) (Set.Ici 0) :=
        ContinuousSystem.isTrajectoryOn_const fun t => by simp
      have hxh : ((sys.observer L).forcedBy fun t => Sum.elim ((fun _ => (0 : Fin m → ℝ)) t)
            (sys.outputMap (fun _ => 0) t ((fun _ => (0 : Fin n → ℝ)) t))).IsTrajectoryOn
          (fun t => NormedSpace.exp ((t : ℝ) • (sys.A - L * sys.C)) *ᵥ v) (Set.Ici 0) :=
        (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt (by simpa using continuousOn_const)
          Set.ordConnected_Ici).2 fun t _ =>
            (((expm_deriv (sys.A - L * sys.C)).2.2.2.2 v).1 t).hasDerivWithinAt.congr_deriv
            (by simp)
      have := hobs _ _ _ (isPiecewiseContinuous_zero 0) hx hxh
      exact (lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.1 (by simpa only [sub_zero] using this)
    · intro h u x xh _ hx hxh
      have he := luenberger_error_eq_expm hx hxh
      refine (lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.2 ((h (xh 0 - x 0)).congr' ?_)
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (he t ht).symm

/-- Helper (l18:cor:ackermann): `A - Lc = (Aᵀ + cᵀ(-Lᵀ))ᵀ`. -/
theorem obsk_dual (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) : A - L * c = (Aᵀ + cᵀ * (-Lᵀ))ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_neg, transpose_transpose,
    transpose_transpose, Matrix.neg_mul, ← sub_eq_add_neg]

/-- Helper (l18:thm:placement): observable `(A, C)` is controllable `(Aᵀ, Cᵀ)` (l14:thm:duality). -/
theorem obsp_obs_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T, 0 < T → ObservableOn A C T) ↔ ∀ T, 0 < T → ControllableOn Aᵀ Cᵀ T :=
  forall_congr' fun _ => forall_congr' fun hT => observableOn_iff_controllableOn A C hT

/-- Helper (l18:thm:placement): a matrix whose characteristic polynomial is `(X + c)ⁿ`, `n ≥ 1`,
has complex spectrum `{-c}`. -/
theorem obsp_spectrum (F : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hn : n ≠ 0)
    (hF : F.charpoly = (X + Polynomial.C c) ^ n) : spectrum ℂ (complexify F) = {-(c : ℂ)} := by
  ext s
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complexify_eq_map, hF,
      Set.mem_singleton_iff]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, pow_eq_zero_iff hn]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    simp

/-- Helper (l18:thm:placement): `χ(A - LC) = χd` for some `L` iff `χ(Aᵀ + CᵀK) = χd` for some `K`;
over `ℂ` likewise. -/
theorem obsp_exists_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ → Prop) (hP : ∀ M, P Mᵀ ↔ P M) :
    (∃ L : Matrix (Fin n) (Fin p) ℝ, P (A - L * C)) ↔
      ∃ K : Matrix (Fin p) (Fin n) ℝ, P (Aᵀ + Cᵀ * K) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨-Lᵀ, (hP _).1 (by rwa [← obsk_dual])⟩
  · rintro ⟨K, hK⟩
    refine ⟨-Kᵀ, ?_⟩
    rw [obsk_dual, transpose_neg, transpose_transpose, neg_neg, hP]
    exact hK

open Polynomial (X) in
/-- `l18:thm:placement` For `A ∈ ℝ^{n×n}`, `C ∈ ℝ^{p×n}` the following are equivalent: (i) `(A, C)`
is observable; (ii) for every monic real `χ_d` of degree `n` there is `L ∈ ℝ^{n×p}` with
`det(λI - A + LC) = χ_d(λ)`; (iii) for every conjugate-closed set of `n` complex numbers there is
`L` with exactly that spectrum of `A - LC`, counted with multiplicity. In particular, if `(A, C)` is
observable, then for every `μ > 0` there is an observer whose error satisfies
`‖e(t)‖₂ ≤ Me^{-μt}‖e(0)‖₂` for some constant `M`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii) (Ch. 17's form); "an observer" is a Luenberger
observer, whose error is `e(t) = e^{(A - LC)t}e(0)` (l18:pro:error); "for some constant `M`" is one
`M` for all `e(0)` and `t ≥ 0`. -/
private theorem observer_eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd) ∧
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ L : Matrix (Fin n) (Fin p) ℝ,
        (complexify (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ObservableOn A C T) → ∀ μ : ℝ, 0 < μ →
      ∃ (L : Matrix (Fin n) (Fin p) ℝ) (M : ℝ), ∀ (e₀ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
        lpNorm ℝ 2 (NormedSpace.exp ((t : ℝ) • (A - L * C)) *ᵥ e₀) ≤
          M * Real.exp (-μ * t) * lpNorm ℝ 2 e₀) := by
  have hct : ∀ M : Matrix (Fin n) (Fin n) ℝ, (complexify Mᵀ).charpoly = (complexify M).charpoly :=
      fun M => by
    rw [complexify_transpose, charpoly_transpose]
  have h1 : (∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd := by
    rw [obsp_obs_iff, controllableOn_iff_forall_monic_exists_charpoly_eq Aᵀ Cᵀ]
    refine forall_congr' fun χd => forall_congr' fun _ => forall_congr' fun _ => ?_
    exact (obsp_exists_iff A C (fun M => M.charpoly = χd) fun M => by
      rw [charpoly_transpose]).symm
  refine ⟨h1, ?_, ?_⟩
  · rw [obsp_obs_iff, controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod Aᵀ Cᵀ]
    refine forall_congr' fun μ => forall_congr' fun _ => ?_
    exact (obsp_exists_iff A C (fun M => (complexify M).charpoly = ∏ i, (X - Polynomial.C (μ i)))
      fun M => by simp only [hct]).symm
  · intro ho μ hμ
    have hm : ((X + Polynomial.C (μ + 1)) ^ n : ℝ[X]).Monic := (monic_X_add_C _).pow n
    have hd : ((X + Polynomial.C (μ + 1)) ^ n : ℝ[X]).natDegree = n := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    obtain ⟨L, hL⟩ := h1.1 ho _ hm hd
    refine ⟨L, ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨0, fun e₀ t _ => ?_⟩
      simp
    have hspec := obsp_spectrum (A - L * C) (μ + 1) hn.ne' hL
    have hg : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify (A - L * C))) (-(μ +
        1)) := by
      rw [hspec, Set.image_singleton]
      refine ⟨by simp, fun x hx => ?_⟩
      rw [Set.mem_singleton_iff.1 hx]
      simp
    obtain ⟨q, -, hq0, hq⟩ := exists_poly_opNorm_two_exp_smul_le (A - L * C) _ hg
    obtain ⟨M, hM⟩ := exists_eval_mul_exp_le q hq0 (-(μ + 1)) (-μ) (by linarith)
    exact ⟨M, fun e₀ t ht => lpNorm_two_expm_mulVec_le (A - L * C) (fun t => M * Real.exp (-μ * t))
      (fun t ht => (hq t ht).trans (hM t ht)) e₀ t ht⟩

open Polynomial (X) in
/-- `l18:cor:ackermann` Let `p = 1`, `(A, cᵀ)` observable with observability matrix `𝒪`, and `χ_d`
monic real of degree `n`. The unique gain `L ∈ ℝⁿ` with `det(λI - A + Lcᵀ) = χ_d(λ)` is
`L = χ_d(A)𝒪⁻¹e_n`.
DECISION: "the unique gain … is" is: this gain achieves `χ_d`, and every gain achieving `χ_d`
equals it (Ch. 17's form). -/
private theorem observer_ackermann (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒪 := (observabilityMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    (A - L * c).charpoly = χd ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * c).charpoly = χd → L' = L := by
  intro 𝒪 L
  have hc : ∀ T, 0 < T → ControllableOn Aᵀ cᵀ T := fun T hT =>
    (observableOn_iff_controllableOn A c hT).1 (ho T hT)
  have hk := ackermann_charpoly_eq Aᵀ cᵀ hc χd hm hd
  have huniq := ackermann_unique Aᵀ cᵀ hc χd hm hd
  set 𝒞 := (controllabilityMatrix Aᵀ cᵀ).submatrix id (fun j : Fin n => (j, (0 : Fin 1))) with h𝒞
  have h𝒪 : 𝒞 = 𝒪ᵀ := by
    rw [h𝒞, ← obsMatrix_transpose]
    rfl
  have hL : -(-((ccfB 1 : Matrix (Fin n) (Fin 1) ℝ)ᵀ * 𝒞⁻¹ * Polynomial.aeval Aᵀ χd :
      Matrix (Fin 1) (Fin n) ℝ))ᵀ = L := by
    rw [transpose_neg, neg_neg, h𝒪, aeval_transpose A χd, transpose_mul,
      transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  have hdual : ∀ L' : Matrix (Fin n) (Fin 1) ℝ,
      (A - L' * c).charpoly = (Aᵀ + cᵀ * (-L'ᵀ)).charpoly := fun L' => by
    rw [obsk_dual, charpoly_transpose]
  refine ⟨?_, fun L' hL' => ?_⟩
  · rw [← hL, hdual, transpose_neg, transpose_transpose, neg_neg]
    exact hk
  · have := huniq (-L'ᵀ) (by rw [← hdual]; exact hL')
    have h2 : L' = -(-L'ᵀ)ᵀ := by rw [transpose_neg, transpose_transpose, neg_neg]
    rw [h2, this]
    exact hL

/-- In the coordinates of an observability decomposition (`IsObsvBasis`, `r = rank 𝒪`, `A₁₁`
and `A₂₂` the diagonal blocks of `P⁻¹AP` on the index ranges `0, …, r - 1` and `r, …, n - 1`,
`C₁` the first `r` columns of `CP`), for every `L ∈ ℝ^{n×p}`, with `L₁` the first `r` rows of
`P⁻¹L`: `σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)` (complex spectra, `complexify`). It holds for
every `0 ≤ r ≤ n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.2. -/
@[blueprint "thm:obsd-spectrum"
  (title := "Detectability: the observer spectrum splits")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $r = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - r$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}). With $I = \{0, \dots, r-1\}$ and
    $J = \{r, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$,
    $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}) and $C_1 = (CP)_{:,I}$ (\cref{def:colsOf}).
    Then for every $L \in \mathbb{R}^{n\times p}$, with $L_1 = (P^{-1}L)_{I,:}$
    (\cref{def:rowsOf}),
    \[
    \sigma(A - LC) = \sigma(A_{11} - L_1C_1) \cup \sigma(A_{22}) ,
    \]
    the spectra taken over $\mathbb{C}$ (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.2.
  -/)
  (proof := /-- Similarity does not change the spectrum, and
    $P^{-1}(A - LC)P = P^{-1}AP - (P^{-1}L)(CP)$. In $P^{-1}AP$ the block in rows $I$ and
    columns $J$ vanishes, and the columns $J$ of $CP$ vanish (Theorem~15.2, in the form valid
    for every $0 \le r \le n$), hence so do the columns $J$ of $(P^{-1}L)(CP)$. So
    $P^{-1}(A - LC)P$ is block lower triangular with diagonal blocks $A_{11} - L_1C_1$ and
    $A_{22}$; its characteristic polynomial is the product of theirs, and its eigenvalues are
    the union of theirs. -/)]
theorem obsd_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) (L : Matrix (Fin n) (Fin p) ℝ) :
    spectrum ℂ (complexify (A - L * C)) =
      spectrum ℂ (complexify (blk (idxSet 0 (observabilityMatrix A C).rank) (idxSet 0
          (observabilityMatrix A C).rank)
          (P⁻¹ * A * P) - rowsOf (idxSet 0 (observabilityMatrix A C).rank) (P⁻¹ * L) *
            colsOf (idxSet 0 (observabilityMatrix A C).rank) (C * P))) ∪
        spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n) (idxSet
            (observabilityMatrix A C).rank n)
          (P⁻¹ * A * P))) := by
  set r := (observabilityMatrix A C).rank
  have hrn : r ≤ n := (Matrix.rank_le_card_width (observabilityMatrix A C)).trans_eq
      (Fintype.card_fin n)
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition_of_le Aᵀ Cᵀ r hfin hrn _ hQ
  rw [hQA] at hA21
  rw [hQC] at hB2
  have hPu := hP.1
  have hF : P⁻¹ * (A - L * C) * P = P⁻¹ * A * P - P⁻¹ * L * (C * P) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hLC : ∀ i j : Fin n, r ≤ (j : ℕ) → (P⁻¹ * L * (C * P)) i j = 0 := fun i j hj => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [show (C * P) l j = 0 from hB2 j l hj, mul_zero]
  have hU : ∀ i j : Fin n, r ≤ (i : ℕ) → (j : ℕ) < r →
      (P⁻¹ * A * P - P⁻¹ * L * (C * P))ᵀ i j = 0 := fun i j hi hj => by
    rw [transpose_apply, Matrix.sub_apply, show (P⁻¹ * A * P) j i = 0 from hA21 i j hi hj,
      hLC j i hi, sub_zero]
  have h11 : blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P - P⁻¹ * L * (C * P)) =
      blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) -
        rowsOf (idxSet 0 r) (P⁻¹ * L) * colsOf (idxSet 0 r) (C * P) := by
    ext a b
    simp only [blk, rowsOf, colsOf, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      id]
  have h22 : blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P - P⁻¹ * L * (C * P)) =
      blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P) := by
    ext a b
    simp only [blk, Matrix.submatrix_apply, Matrix.sub_apply]
    rw [hLC _ _ (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ b)).1, sub_zero]
  have hT : ∀ (lo hi : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      blk (idxSet lo hi) (idxSet lo hi) Mᵀ = (blk (idxSet lo hi) (idxSet lo hi) M)ᵀ :=
    fun _ _ _ => rfl
  have hcp := charpoly_eq_mul_blk_of_blockTriangular r _ hU
  rw [hT, hT, charpoly_transpose, charpoly_transpose, charpoly_transpose, h11, h22] at hcp
  rw [← spectrum_complexify_conj_inv _ P hPu, hF]
  ext μ
  simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complexify_eq_map]
  rw [hcp, Polynomial.map_mul, Polynomial.root_mul]

open Polynomial (X) in
/-- `l18:thm:detectable` Let `(A, C)` have the observability decomposition
`Â = P⁻¹AP = [A₁₁, 0; A₂₁, A₂₂]`, `Ĉ = CP = [C₁, 0]` of l15:thm:obsv (`(A₁₁, C₁)` observable,
`σ(A₂₂)` the unobservable modes). Then (i) for every `L`,
`σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)`, where `[L₁; L₂] = P⁻¹L`; (ii) the first set can be placed
arbitrarily by the choice of `L₁`, while the second is the same for every `L`; (iii) some `L` makes
`A - LC` Hurwitz iff `(A, C)` is detectable.
DECISION: `P` is any basis matrix of the decomposition (approved `IsObsvBasis`; it includes the
book's edge cases `P = I`, observable (`A = A₁₁`) and `C = 0` (`A = A₂₂`)), as Ch. 17's
l17:thm:stab; `L₁` is the first `rank 𝒪` rows of `P⁻¹L`; "placed arbitrarily" is any
conjugate-closed list of length `rank 𝒪`, with multiplicity; "the same for every `L`" is
`σ(A₂₂) ⊆ σ(A - LC)` for every `L`; detectable is the approved `IsDetectable`. -/
private theorem observer_detectable_decomposition (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      let r := (observabilityMatrix A C).rank
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let C₁ := colsOf (idxSet 0 r) (C * P)
      (∀ L : Matrix (Fin n) (Fin p) ℝ,
        spectrum ℂ (complexify (A - L * C)) =
          spectrum ℂ (complexify (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)) ∪
            spectrum ℂ (complexify A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ L : Matrix (Fin n) (Fin p) ℝ,
          (complexify (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ L : Matrix (Fin n) (Fin p) ℝ, spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A - L *
          C))) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsHurwitz (A - L * C)) ↔ IsDetectable A C) := by
  have hblock : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      let r := (observabilityMatrix A C).rank
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let C₁ := colsOf (idxSet 0 r) (C * P)
      (∀ L : Matrix (Fin n) (Fin p) ℝ,
        spectrum ℂ (complexify (A - L * C)) =
          spectrum ℂ (complexify (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)) ∪
            spectrum ℂ (complexify A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ L : Matrix (Fin n) (Fin p) ℝ,
          (complexify (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ L : Matrix (Fin n) (Fin p) ℝ, spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A - L *
          C)) := by
    intro P hP r A₁₁ A₂₂ C₁
    have hrn : r ≤ n := (Matrix.rank_le_card_width (observabilityMatrix A C)).trans_eq
        (Fintype.card_fin n)
    obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
    obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
    obtain ⟨-, -, -, -, -, -, hctrl⟩ := ctrb_decomposition_of_le Aᵀ Cᵀ r hfin hrn _ hQ
    rw [hQA, hQC] at hctrl
    refine ⟨fun L => obsd_spectrum A C P hP L, fun μ hμ => ?_, fun L => ?_⟩
    · obtain ⟨K, hK⟩ := (controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod
        A₁₁ᵀ C₁ᵀ).1 hctrl μ hμ
      set E : Matrix (Fin (idxSet (n := n) 0 r).card) (Fin n) ℝ :=
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix ((idxSet (n := n) 0 r).orderEmbOfFin rfl) id
      refine ⟨P * (Eᵀ * -Kᵀ), ?_⟩
      have hE : rowsOf (idxSet 0 r) (P⁻¹ * (P * (Eᵀ * -Kᵀ))) = -Kᵀ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hP.1, Matrix.one_mul]
        ext i b
        simp [rowsOf, E, Matrix.mul_apply, Matrix.one_apply]
      have hT : A₁₁ - -Kᵀ * C₁ = (A₁₁ᵀ + C₁ᵀ * K)ᵀ := by
        rw [transpose_add, transpose_transpose, transpose_mul, transpose_transpose,
          Matrix.neg_mul, sub_neg_eq_add]
      rw [hE, hT, complexify_transpose, charpoly_transpose, hK]
    · rw [obsd_spectrum A C P hP L]
      exact Set.subset_union_right
  refine ⟨hblock, fun ⟨L, hL⟩ => ?_, fun hdet => ?_⟩
  · rw [isDetectable_iff_forall_eigenvector A C]
    intro η hη μ hre hηA hηC
    have hsplit : complexify (A - L * C) = complexify A - complexify L * complexify C := by
      ext i j
      simp [complexify, Matrix.mul_apply]
    have hmem : μ ∈ spectrum ℂ (complexify (A - L * C)) := by
      refine (mem_spectrum_iff_exists_eigenpair _ μ).2 ⟨η, hη, ?_⟩
      rw [hsplit, sub_mulVec, ← mulVec_mulVec, hηA, hηC, mulVec_zero, sub_zero]
    exact absurd ((isHurwitz_iff_forall_mem_spectrum _).1 hL μ hmem) (not_lt.2 hre)
  · obtain ⟨P, hP⟩ := exists_isObsvBasis A C
    obtain ⟨-, hplace, -⟩ := hblock P hP
    obtain ⟨L, hcp⟩ := hplace (fun _ => (-1 : ℂ)) (by simp [IsConjClosed])
    refine ⟨L, (isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
    rw [obsd_spectrum A C P hP L] at hμ
    rcases hμ with hμ | hμ
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Finset.prod_const, IsRoot, eval_pow,
        eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hμ
      rw [hμ.1]
      norm_num
    · exact hdet P hP μ hμ

/-- Helper (l18:thm:gramian): `vᵀ(FᵀW + WF)v = 2vᵀWFv` for symmetric `W`. -/
theorem obsg_quad_lyap (F W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Fᵀ * W + W * F) *ᵥ v) = 2 * (v ⬝ᵥ (W *ᵥ (F *ᵥ v))) :=
  TruncErrorEx.trb_quad_lyap F W hW v

/-- Helper (l18:thm:gramian): `vᵀWw = wᵀWv` for symmetric `W`. -/
theorem obsg_dot_symm (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v w : Fin n → ℝ) :
    v ⬝ᵥ (W *ᵥ w) = w ⬝ᵥ (W *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]

/-- Helper (l18:thm:gramian): `vᵀXᵀXv = ‖Xv‖₂²`. -/
theorem obsg_quad_gram {k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Helper (l18:thm:gramian): if `(A - LC)ᵀW + W(A - LC) = -Q` with `W ≥ 0`, `Q ≥ CᵀC` and
`(A, C)` observable, then `A - LC` is Hurwitz. -/
theorem obsg_isHurwitz_of_lyap (A W Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hWs : Wᵀ = W) (hWn : ∀ v, 0 ≤ v ⬝ᵥ (W *ᵥ v))
    (hQ : ∀ v, (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v))
    (hL : (A - L * C)ᵀ * W + W * (A - L * C) = -Q) (T : ℝ) (hT : 0 < T)
    (ho : ObservableOn A C T) : IsHurwitz (A - L * C) := by
  have hAC : IsDetectable A C := isDetectable_of_observableOn A C fun T' hT' =>
    (observableOn_iff_rank A C hT').2 ((observableOn_iff_rank A C hT).1 ho)
  have hQs : Qᵀ = Q := by
    rw [← neg_eq_iff_eq_neg.2 hL]
    simp only [transpose_neg, transpose_add, transpose_mul, transpose_transpose, hWs, add_comm]
  have hpsd : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, Mᵀ = M → (∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)) →
      M.PosSemidef := fun hMs hMn => posSemidef_iff_dotProduct_mulVec.2
    ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hMs], by simpa using hMn⟩
  refine isHurwitz_of_lyapunov_of_isDetectable hAC (hpsd hWs hWn)
    (hpsd hQs fun v => (dotProduct_self_nonneg' _).trans (hQ v))
    ((add_comm _ _).trans hL) fun x hx => ?_
  have hCx : C *ᵥ x = 0 := dotProduct_self_eq_zero.1
    (le_antisymm (by simpa [hx] using hQ x) (dotProduct_self_nonneg' _))
  exact ⟨hCx, by rw [sub_mulVec, ← mulVec_mulVec, hCx, mulVec_zero, sub_zero]⟩

/-- Helper (l18:thm:gramian): `e^{-As} = e^{A(-s)}`. -/
theorem obsg_expm_neg (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : NormedSpace.exp ((s : ℝ) • (-A)) =
    NormedSpace.exp (((-s) : ℝ) • A) := by
  simp only [smul_neg, neg_smul]

/-- `l18:thm:gramian` Let `(A, C)` be observable, `T > 0`, and
`W̄_{o,T} = ∫_0^T e^{-Aᵀτ}CᵀCe^{-Aτ} dτ = e^{-AᵀT}W_o(0, T)e^{-AT}`. Then `W̄_{o,T}` is symmetric
positive definite, `AᵀW̄_{o,T} + W̄_{o,T}A = CᵀC - e^{-AᵀT}CᵀCe^{-AT}`, and `L = W̄_{o,T}⁻¹Cᵀ`
makes `A - LC` Hurwitz. Moreover `V(e) = eᵀW̄_{o,T}e` is a Lyapunov function for the error
dynamics, with `V̇ = -eᵀ(CᵀC + e^{-AᵀT}CᵀCe^{-AT})e ≤ 0` along `ė = (A - LC)e`.
DECISION: `W̄_{o,T}` is the approved `obsGramian (-A) C T` and `W_o(0, T)` the approved
`obsGramian A C T`; `e^{-AᵀT}` is `(NormedSpace.exp ((T : ℝ) • (-A)))ᵀ`; error trajectories
solve `ė = (A - LC)e` at every time; "Lyapunov function" is `W̄_{o,T}`
positive definite together with the derivative formula and its sign. -/
private theorem observer_gramian_gain (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ) (hT : 0 < T) :
    let W := obsGramian (-A) C T
    let E := (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ * Cᵀ * C * NormedSpace.exp ((T : ℝ) • (-A))
    let L := W⁻¹ * Cᵀ
    W = (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ * obsGramian A C T * NormedSpace.exp ((T : ℝ) • (-A)) ∧
    W.PosDef ∧
    Aᵀ * W + W * A = Cᵀ * C - E ∧
    IsHurwitz (A - L * C) ∧
    ∀ e : ℝ → Fin n → ℝ, (∀ t, HasDerivAt e ((A - L * C) *ᵥ e t) t) → ∀ t,
      HasDerivAt (fun s => e s ⬝ᵥ (W *ᵥ e s)) (-(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t))) t ∧
      -(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t)) ≤ 0 := by
  intro W E L
  have hT' : ObservableOn A C T := ho T hT
  set M := NormedSpace.exp ((T : ℝ) • (-A)) with hM
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (NormedSpace.exp ((s : ℝ) • (-A)))ᵀ * Cᵀ * C *
      NormedSpace.exp ((s : ℝ) • (-A))
  have hfc : Continuous f :=
    (((continuous_expm (-A)).matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul (continuous_expm (-A))
  -- part 1
  have h1 : W = Mᵀ * obsGramian A C T * M := by
    have hg : Continuous fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C * NormedSpace.exp ((t :
        ℝ) • A) :=
      (((continuous_expm A).matrix_transpose.matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul (continuous_expm A)
    rw [show obsGramian A C T =
        Matrix.of (fun i j => ∫ t in (0)..T, ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C *
            NormedSpace.exp ((t : ℝ) • A)) i j) from rfl,
      ← intervalIntegral_conj Mᵀ M _ hg 0 T]
    ext i j
    simp only [W, obsGramian, of_apply]
    have h := intervalIntegral.integral_comp_sub_left (fun s => f s i j) (a := 0) (b := T) T
    simp only [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : NormedSpace.exp (((T - t) : ℝ) • (-A)) = NormedSpace.exp ((t : ℝ) • A) * M := by
      rw [hM, obsg_expm_neg, obsg_expm_neg, ← expm_add]
      ring_nf
    simp only [f, he, transpose_mul, Matrix.mul_assoc]
  -- part 2
  have hWo : (obsGramian A C T).PosDef := (observableOn_iff_obsGramian_posDef A C T hT).1 hT'
  have hinj : Function.Injective M.mulVec := fun x y h => expm_mulVec_injective (-A) T h
  have hPD : W.PosDef := by
    rw [h1]
    simpa [conjTranspose_eq_transpose_of_trivial] using hWo.conjTranspose_mul_mul_same hinj
  -- part 3
  have hEf : E = f T := rfl
  have h3 : Aᵀ * W + W * A = Cᵀ * C - E := by
    ext i j
    have hd1 := hasDerivAt_obsGramian (-A) C T i j
    have hd2 : HasDerivAt (fun S => obsGramian (-A) C S i j) (f T i j) T := by
      simp only [obsGramian, of_apply]
      exact ((hfc.matrix_elem i j).integral_hasStrictDerivAt 0 T).hasDerivAt
    have h := hd1.unique hd2
    rw [← hEf] at h
    simp only [transpose_neg, neg_mul, mul_neg, Matrix.add_apply, Matrix.neg_apply] at h
    simp only [Matrix.add_apply, Matrix.sub_apply]
    linarith
  have hWs : Wᵀ = W := obsGramian_transpose (-A) C T
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hPD.det_pos.ne'
  have hWL : W * L = Cᵀ := by
    simp only [L]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hLW : Lᵀ * W = C := by
    simp only [L]
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hWs, Matrix.mul_assoc,
      nonsing_inv_mul _ hWu, Matrix.mul_one]
  have hFL : (A - L * C)ᵀ * W + W * (A - L * C) = -(Cᵀ * C + E) := by
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Cᵀ, hLW,
      ← Matrix.mul_assoc W, hWL]
    calc Aᵀ * W - Cᵀ * C + (W * A - Cᵀ * C) = (Aᵀ * W + W * A) - Cᵀ * C - Cᵀ * C := by abel
      _ = -(Cᵀ * C + E) := by rw [h3]; abel
  have hEq : E = (C * M)ᵀ * (C * M) := by
    simp only [E, hM, transpose_mul, Matrix.mul_assoc]
  have hQ : ∀ v, (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ ((Cᵀ * C + E) *ᵥ v) := fun v => by
    rw [add_mulVec, dotProduct_add, obsg_quad_gram, hEq, obsg_quad_gram]
    linarith [dotProduct_self_nonneg' ((C * M) *ᵥ v)]
  have hWn : ∀ v, 0 ≤ v ⬝ᵥ (W *ᵥ v) := fun v => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hPD.posSemidef).2 v
  refine ⟨h1, hPD, h3, obsg_isHurwitz_of_lyap A W _ L C hWs hWn hQ hFL T hT hT',
    fun e he t => ⟨?_, ?_⟩⟩
  · convert hasDerivAt_dotProduct_mulVec_self W hWs (he t) using 1
    rw [← obsg_quad_lyap _ W hWs, hFL, neg_mulVec, dotProduct_neg]
  · have := hQ (e t)
    linarith [dotProduct_self_nonneg' (C *ᵥ e t)]

/-- Helper (l18:thm:ltv): `t ↦ Φ(t, τ)` is continuous for continuous `A`. -/
theorem obsl_continuous_stateTransitionMatrix
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (τ : ℝ) :
    Continuous fun u => stateTransitionMatrix A u τ :=
  continuousOn_univ.1
      (continuousOn_stateTransitionMatrix Set.ordConnected_univ
          ((isPiecewiseContinuousOn_of_continuousOn hA.continuousOn).locallyIntegrableOn
              Set.ordConnected_univ) (Set.mem_univ τ))

/-- Helper (l18:thm:ltv): `Φ(τ, s) = Φ(τ, r)Φ(r, s)` for continuous `A`. -/
theorem obsl_stateTransitionMatrix_split
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (τ r s : ℝ) :
    stateTransitionMatrix A τ s = stateTransitionMatrix A τ r * stateTransitionMatrix A r s :=
  (stateTransitionMatrix_mul
      ((isPiecewiseContinuousOn_of_continuousOn hA.continuousOn).intervalIntegrable
          (Set.ordConnected_univ.uIcc_subset (Set.mem_univ s) (Set.mem_univ r)))
              ((isPiecewiseContinuousOn_of_continuousOn hA.continuousOn).intervalIntegrable
                  (Set.ordConnected_univ.uIcc_subset (Set.mem_univ r) (Set.mem_univ τ)))).symm

/-- For continuous `A(·)`, `C(·)` and all real `T`, `t`, the window observability Gramian
(`obsSlidingGramian`) is the observability Gramian of the window carried to its right end:
`W̄_o(t) = Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)` (`ltvObsGramian`, `Φ = stateTransitionMatrix A`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:obsl-W-eq"
  (title := "The two forms of the window observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, with state transition matrix
    $\Phi$ (\cref{def:stateTransitionMatrix}), and let $T,
        t \in \mathbb{R}$. Then the window observability
    Gramian (\cref{def:obsSlidingGramian}) satisfies
    \[
    \bar W_o(t) = \Phi(t - T, t)^{\mathsf{T}}\,W_o(t - T, t)\,\Phi(t - T, t) ,
    \]
    where $W_o(t - T, t)$ is the observability Gramian on $[t - T, t]$
    (\cref{def:ltvObsGramian}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- By the composition rule $\Phi(\tau, t) = \Phi(\tau, t - T)\Phi(t - T, t)$
    (\cref{thm:stateTransitionMatrix-mul}) the integrand is
    $\Phi(t - T, t)^{\mathsf{T}}\,\Phi(\tau, t - T)^{\mathsf{T}} C(\tau)^{\mathsf{T}}
    C(\tau)\Phi(\tau, t - T)\,\Phi(t - T, t)$; the outer factors do not depend on $\tau$ and
    come out of the integral, and what remains is the integrand of $W_o(t - T, t)$. -/)]
theorem obsl_W_eq {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T t : ℝ) :
    obsSlidingGramian A C T t =
      (stateTransitionMatrix A (t - T) t)ᵀ * ltvObsGramian A C (t - T) t *
          stateTransitionMatrix A (t - T) t := by
  have hS := obsl_continuous_stateTransitionMatrix hA (t - T)
  have hM : Continuous fun τ => (stateTransitionMatrix A τ (t - T))ᵀ * (C τ)ᵀ * C τ *
      stateTransitionMatrix A τ (t - T) :=
    ((hS.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hS
  rw [ltvObsGramian, ← intervalIntegral_conj _ _ _ hM]
  ext i j
  simp only [obsSlidingGramian, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [obsl_stateTransitionMatrix_split hA τ (t - T) t, transpose_mul, Matrix.mul_assoc]

/-- The window observability Gramian `W̄_o(t)` (`obsSlidingGramian`) is symmetric, for all real
`T`, `t` and any `A(·)`, `C(·)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:obsl-W-symm"
  (title := "The window observability Gramian is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, and let $T, t \in \mathbb{R}$. Then the window
    observability Gramian (\cref{def:obsSlidingGramian}) is symmetric:
    \[
    \bar W_o(t)^{\mathsf{T}} = \bar W_o(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- Entrywise: the integrand
    $\Phi(\tau, t)^{\mathsf{T}} C(\tau)^{\mathsf{T}} C(\tau)\Phi(\tau, t)$ is symmetric for
    every $\tau$, so its $(i, j)$ and $(j, i)$ entries have the same integral. -/)]
theorem obsl_W_symm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (T t : ℝ) : (obsSlidingGramian A C T t)ᵀ = obsSlidingGramian A C T t := by
  ext i j
  simp only [obsSlidingGramian, transpose_apply, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h : ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t)ᵀ =
      (stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simpa only [transpose_apply] using congrFun (congrFun h i) j

/-- Helper (l18:thm:ltv): `W̄_o(t) ≥ 0` for `T ≥ 0`. -/
theorem obsl_W_psd {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    (obsSlidingGramian A C T t).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, obsl_W_symm],
    fun x => ?_⟩
  rw [star_trivial, obsl_W_eq hA hC, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    vecMul_transpose, dotProduct_ltvObsGramian_mulVec A C (by linarith)
      (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn)
      (isPiecewiseContinuousOn_of_continuousOn hC.continuousOn)]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => dotProduct_self_nonneg' _

/-- For continuous `A(·)`, `C(·)` and all real `T`, `t`, the window observability Gramian
`W̄_o` (`obsSlidingGramian`) is differentiable at `t`, with
`(d/dt)W̄_o(t) = C(t)ᵀC(t) - E(t) - A(t)ᵀW̄_o(t) - W̄_o(t)A(t)`, where
`E(t) = Φ(t - T, t)ᵀC(t - T)ᵀC(t - T)Φ(t - T, t)` and `Φ = stateTransitionMatrix A`; that is,
`AᵀW̄_o + W̄_oA + (d/dt)W̄_o = CᵀC - E`. The derivative is taken in the `linftyOp` norm on
matrices.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:obsl-hasDerivAt"
  (title := "Derivative of the window observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, with state transition matrix
    $\Phi$ (\cref{def:stateTransitionMatrix}), let $T, t \in \mathbb{R}$,
        and let $\bar W_o$ be the window
    observability Gramian (\cref{def:obsSlidingGramian}). Then $\bar W_o$ is differentiable at
    $t$ and
    \[
    \dot{\bar W}_o(t) = C(t)^{\mathsf{T}} C(t) - E(t) - A(t)^{\mathsf{T}}\bar W_o(t) -
    \bar W_o(t)A(t) ,
    \]
    where
    \[
    E(t) = \Phi(t - T, t)^{\mathsf{T}} C(t - T)^{\mathsf{T}} C(t - T)\Phi(t - T, t) ;
    \]
    equivalently
    $A(t)^{\mathsf{T}}\bar W_o(t) + \bar W_o(t)A(t) + \dot{\bar W}_o(t) = C(t)^{\mathsf{T}} C(t)
    - E(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- Since $\Phi(\tau, s) =
      \Phi(\tau, 0)\Phi(0, s)$ (\cref{thm:stateTransitionMatrix-mul}),
    \[
    \bar W_o(s) = \Phi(0, s)^{\mathsf{T}}\,G(s)\,\Phi(0, s), \qquad
    G(s) = \int_{s-T}^{s} h(\tau)\,d\tau, \quad
    h(\tau) = \Phi(\tau, 0)^{\mathsf{T}} C(\tau)^{\mathsf{T}} C(\tau)\Phi(\tau, 0) ,
    \]
    with $h$ continuous. Then $\dot G(t) = h(t) - h(t - T)$, and
    $\partial_s\Phi(0, s) = -\Phi(0, s)A(s)$. The product rule gives
    $\dot{\bar W}_o(t) = -A(t)^{\mathsf{T}}\bar W_o(t) - \bar W_o(t)A(t)
    + \Phi(0, t)^{\mathsf{T}}(h(t) - h(t - T))\Phi(0, t)$, and the last term is
    $C(t)^{\mathsf{T}} C(t) - E(t)$, using $\Phi(t, t) = I$. -/)]
theorem obsl_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T t : ℝ) :
    HasDerivAt (obsSlidingGramian A C T)
      ((C t)ᵀ * C t - (stateTransitionMatrix A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) *
          stateTransitionMatrix A (t - T) t -
        (A t)ᵀ * obsSlidingGramian A C T t - obsSlidingGramian A C T t * A t) t := by
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  set X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stateTransitionMatrix A τ 0 with hXd
  set Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => stateTransitionMatrix A 0 s with hYd
  have hXc : Continuous X := obsl_continuous_stateTransitionMatrix hA 0
  have hsplit : ∀ τ s, stateTransitionMatrix A τ s = X τ * Y s :=
      fun τ s => obsl_stateTransitionMatrix_split hA τ 0 s
  set h : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => (X τ)ᵀ * (C τ)ᵀ * C τ * X τ with hhd
  have hhc : Continuous h :=
    ((hXc.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hXc
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => Matrix.of fun i j => ∫ τ in (s - T)..s, h τ i j with hGd
  have hWeq : obsSlidingGramian A C T = fun s => (Y s)ᵀ * G s * Y s := by
    funext s
    rw [hGd, ← intervalIntegral_conj _ _ _ hhc]
    ext i j
    simp only [obsSlidingGramian, of_apply]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hhd, hsplit τ s, transpose_mul, Matrix.mul_assoc]
  have hG : HasDerivAt G (h t - h (t - T)) t := by
    have hent : ∀ i j, HasDerivAt (fun s => G s i j) ((h t - h (t - T)) i j) t := by
      intro i j
      have hg : Continuous fun τ => h τ i j := hhc.matrix_elem i j
      have hF : ∀ s, HasDerivAt (fun u => ∫ τ in (0)..u, h τ i j) (h s i j) s := fun s =>
        (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
      have heq : (fun s => G s i j) =
          fun s => (∫ τ in (0)..s, h τ i j) - ∫ τ in (0)..(s - T), h τ i j := by
        funext s
        simp only [hGd, of_apply]
        rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)]
      rw [heq, Matrix.sub_apply]
      exact (hF t).sub (HasDerivAt.comp_sub_const t T (hF (t - T)))
    exact hasDerivWithinAt_univ.1
      (hasDerivWithinAt_matrix_of_entries fun i j => (hent i j).hasDerivWithinAt)
  have hY : HasDerivAt Y (-(Y t * A t)) t :=
    hasDerivWithinAt_univ.1
        (hasDerivWithinAt_stateTransitionMatrix_snd Set.ordConnected_univ
            (hpc.locallyIntegrableOn Set.ordConnected_univ) (Set.mem_univ 0) (Set.mem_univ t)
                hA.continuousWithinAt)
  have hYT : HasDerivAt (fun s => (Y s)ᵀ) ((-(Y t * A t))ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hY
  have hprod := (hYT.mul hG).mul hY
  have h1 : X t * Y t = 1 := by rw [← hsplit, stateTransitionMatrix_self]
  have hh1 : (Y t)ᵀ * h t * Y t = (C t)ᵀ * C t := by
    calc (Y t)ᵀ * h t * Y t = (X t * Y t)ᵀ * (C t)ᵀ * C t * (X t * Y t) := by
          simp only [hhd, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hh2 : (Y t)ᵀ * h (t - T) * Y t =
      (stateTransitionMatrix A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) *
          stateTransitionMatrix A (t - T) t := by
    rw [hsplit (t - T) t]
    simp only [hhd, transpose_mul, Matrix.mul_assoc]
  rw [hWeq]
  refine HasDerivAt.congr_deriv hprod ?_
  simp only [Pi.mul_apply]
  rw [transpose_neg, transpose_mul, ← hh1, ← hh2]
  noncomm_ring

/-- Helper (l18:thm:ltv): with `L = W⁻¹Cᵀ`, the Lyapunov identity
`AᵀW + WA + W' = CᵀC - E` becomes `(A - LC)ᵀW + W(A - LC) + W' = -(CᵀC + E)`. -/
theorem obsl_lyap_gain (A W W' Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hWs : Wᵀ = W) (hu : IsUnit W.det) (h : Aᵀ * W + W * A + W' = Cᵀ * C - Q) :
    (A - W⁻¹ * Cᵀ * C)ᵀ * W + W * (A - W⁻¹ * Cᵀ * C) + W' = -(Cᵀ * C + Q) := by
  have hWL : W * (W⁻¹ * Cᵀ) = Cᵀ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hLW : (W⁻¹ * Cᵀ)ᵀ * W = C := by
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hWs, Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Cᵀ, hLW,
    ← Matrix.mul_assoc W, hWL]
  calc Aᵀ * W - Cᵀ * C + (W * A - Cᵀ * C) + W' = (Aᵀ * W + W * A + W') - Cᵀ * C - Cᵀ * C := by
        abel
    _ = -(Cᵀ * C + Q) := by rw [h]; abel

/-- For the gain `L = W⁻¹Cᵀ`, with `A`, `C`, `W` continuous and `W` invertible on `[t₁, ∞)`, the
error equation `ė = (A - LC)e` holds at every `t ≥ t₁`. -/
private lemma hasDerivWithinAt_of_observer_gain {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {A W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {t₁ : ℝ} {e : ℝ → Fin n → ℝ} (hA : Continuous A)
    (hC : Continuous C) (hW : Continuous W) (hWu : ∀ t, t₁ ≤ t → IsUnit (W t).det)
    {sys : ContinuousLTV (Fin n → ℝ) U Z}
    (hsys : ∀ t, sys.A t = (A t - (W t)⁻¹ * (C t)ᵀ * C t).toCLM)
    (he : (sys.forcedBy 0).IsTrajectoryOn e (Set.Ici t₁)) (t : ℝ) (ht : t₁ ≤ t) :
    HasDerivWithinAt e ((A t - (W t)⁻¹ * (C t)ᵀ * C t) *ᵥ e t) (Set.Ici t₁) t := by
  have hcl : ContinuousOn (fun t => A t - (W t)⁻¹ * (C t)ᵀ * C t) (Set.Ici t₁) := by
    have hW' : ContinuousOn (fun t => (W t)⁻¹) (Set.Ici t₁) :=
      continuousOn_matrix_inv hW.continuousOn hWu
    fun_prop
  simpa [hsys] using ContinuousLTV.IsTrajectoryOn.hasDerivWithinAt he Set.ordConnected_Ici ht
    (by
      rw [funext hsys]
      exact Matrix.continuous_toCLM.continuousAt.comp_continuousWithinAt (hcl t ht))
        (by simpa using continuousWithinAt_const)

/-- Helper (l18:thm:ltv): derivative of `x(t)ᵀP(t)x(t)` along `ẋ = Fx` (within a set). -/
theorem obsl_quad_hasDerivWithinAt {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' F : Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt P P' s t) (hx : HasDerivWithinAt x (F *ᵥ x t) s t) :
    HasDerivWithinAt (fun u => x u ⬝ᵥ (P u *ᵥ x u))
      (x t ⬝ᵥ ((Fᵀ * P t + P t * F + P') *ᵥ x t)) s t := by
  have hPx := hasDerivWithinAt_mulVec hP hx
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivWithinAt_pi.1 hx i).mul (hasDerivWithinAt_pi.1 hPx i)
  convert h using 1
  · funext u
    simp [dotProduct]
  · rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, dotProduct_add, Matrix.dotProduct_mulVec (x t) Fᵀ, Matrix.vecMul_transpose]
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- Helper (l18:thm:ltv): `W - ηI ≥ 0` gives `η‖x‖₂² ≤ xᵀWx`. -/
theorem obsl_quad_lower {W : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (h : (W - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (x : Fin n → ℝ) :
    η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x) := by
  have := (posSemidef_iff_dotProduct_mulVec.1 h).2 x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- Helper (l18:thm:ltv): `ρI - W ≥ 0` gives `xᵀWx ≤ ρ‖x‖₂²`. -/
theorem obsl_quad_upper {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (h : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W).PosSemidef) (x : Fin n → ℝ) :
    x ⬝ᵥ (W *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := by
  have := (posSemidef_iff_dotProduct_mulVec.1 h).2 x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- `l18:thm:ltv` Let the plant run from `t₀`, `Φ` the state transition matrix of `ẋ = A(t)x`,
`T > 0`, and for `t ≥ t₀ + T` let `W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, which equals
`Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)`. Then `W̄_o(t)` is symmetric, positive definite iff the
system is observable on `[t - T, t]`, and `AᵀW̄_o + W̄_oA + (d/dt)W̄_o = CᵀC - E`, with
`E(t) = Φ(t - T, t)ᵀC(t - T)ᵀC(t - T)Φ(t - T, t) ≥ 0`. If moreover `ηI ≤ W̄_o(t) ≤ ρI` for all
`t ≥ t₀ + T`, the gain `L(t) = W̄_o(t)⁻¹C(t)ᵀ` (`t ≥ t₀ + T`) makes `ė = (A(t) - L(t)C(t))e`
uniformly stable, `‖e(t)‖₂ ≤ √(ρ/η)‖e(t₁)‖₂` for all `t ≥ t₁ ≥ t₀ + T`, and
`V(t, e) = eᵀW̄_o(t)e` is nonincreasing along every error trajectory.
DECISION: `A`, `C` are continuous on `ℝ` (§18.5.1, "with `A(·)`, `B(·)`, `C(·)` continuous"; Ch.
17's
§17.6.1 also assumed boundedness, this section does not, and its example has an unbounded `C`);
`W̄_o` is the approved `obsSlidingGramian`, `W_o(t - T, t)` the approved `ltvObsGramian`, observable
on `[t - T, t]` the approved `LTVObservableOn`; the derivative is a matrix derivative in the local
`linftyOp` norm (approved `conv-ltv-coefficients`); `η > 0` (positive definite) and the sandwich is
`PosSemidef` of the differences (as `IsUniformlyControllable`); error trajectories are taken
on `[t₁, ∞)`, `t₁ ≥ t₀ + T` ("any gain on `[t₀, t₀ + T)`" plays no role);
"uniformly stable" is the displayed bound (as in Ch. 17). -/
private theorem obsSlidingGramian_observer_gain {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C)
    (t₀ T : ℝ) (hT : 0 < T) :
    let W := obsSlidingGramian A C T
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t => (stateTransitionMatrix A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) *
          stateTransitionMatrix A (t - T) t
    (∀ t, t₀ + T ≤ t →
      W t = (stateTransitionMatrix A (t - T) t)ᵀ * ltvObsGramian A C (t - T) t *
          stateTransitionMatrix A (t - T) t ∧
      (W t)ᵀ = W t ∧ ((W t).PosDef ↔ LTVObservableOn A C (t - T) t) ∧
      (∃ W' : Matrix (Fin n) (Fin n) ℝ, HasDerivAt W W' t ∧
        (A t)ᵀ * W t + W t * A t + W' = (C t)ᵀ * C t - E t) ∧
      (E t).PosSemidef) ∧
    ∀ η ρ : ℝ, 0 < η → (∀ t, t₀ + T ≤ t →
        (W t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
          (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W t).PosSemidef) →
      let L : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t => (W t)⁻¹ * (C t)ᵀ
      ∀ sys : ContinuousLTV (Fin n → ℝ) U Z, (∀ t, sys.A t = (A t - L t * C t).toCLM) →
      ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ, (sys.forcedBy 0).IsTrajectoryOn e (Set.Ici t₁) →
        (∀ t, t₁ ≤ t →
          lpNorm ℝ 2 (e t) ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (e t₁)) ∧
        AntitoneOn (fun t => e t ⬝ᵥ (W t *ᵥ e t)) (Set.Ici t₁) := by
  intro W E
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (C t)ᵀ * C t - E t - (A t)ᵀ * W t - W t * A t with hW'd
  have hW' : ∀ t, HasDerivAt W (W' t) t := fun t => obsl_hasDerivAt hA hC T t
  have hLy : ∀ t, (A t)ᵀ * W t + W t * A t + W' t = (C t)ᵀ * C t - E t := fun t => by
    simp only [hW'd]
    abel
  have hsym : ∀ t, (W t)ᵀ = W t := fun t => obsl_W_symm A C T t
  have hEq : ∀ t, E t = (C (t - T) * stateTransitionMatrix A (t - T) t)ᵀ *
      (C (t - T) * stateTransitionMatrix A (t - T) t) :=
    fun t => by simp only [E, transpose_mul, Matrix.mul_assoc]
  refine ⟨fun t ht => ⟨obsl_W_eq hA hC T t, hsym t, ?_, ⟨W' t, hW' t, hLy t⟩, ?_⟩, ?_⟩
  · -- positive definite iff observable
    have hP0 : (stateTransitionMatrix A (t - T) t).det ≠ 0 := by
      have h1 : stateTransitionMatrix A (t - T) t * stateTransitionMatrix A t (t - T) = 1 := by
        rw [← obsl_stateTransitionMatrix_split hA, stateTransitionMatrix_self]
      have h2 := congrArg Matrix.det h1
      rw [det_mul, det_one] at h2
      exact left_ne_zero_of_mul_eq_one h2
    rw [(obsl_W_psd hA hC hT.le t).posDef_iff_det_ne_zero,
      ltvObservableOn_iff_ltvObsGramian A C (by linarith)
        (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn)
        (isPiecewiseContinuousOn_of_continuousOn hC.continuousOn),
      isUnit_iff_ne_zero, obsl_W_eq hA hC, det_mul, det_mul, det_transpose]
    constructor
    · intro h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    · intro h
      exact mul_ne_zero (mul_ne_zero hP0 h) hP0
  · rw [hEq t]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (C (t - T) * stateTransitionMatrix A (t - T) t)
  · intro η ρ hη hsand L sys hsys t₁ ht₁ e he
    have hge : ∀ t, t₁ ≤ t → t₀ + T ≤ t := fun t ht => ht₁.trans ht
    have hlow : ∀ t, t₁ ≤ t → ∀ x, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W t *ᵥ x) := fun t ht =>
      obsl_quad_lower (hsand t (hge t ht)).1
    have hup : ∀ t, t₁ ≤ t → ∀ x, x ⬝ᵥ (W t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := fun t ht =>
      obsl_quad_upper (hsand t (hge t ht)).2
    have hunit : ∀ t, t₁ ≤ t → IsUnit (W t).det := by
      intro t ht
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro x y hxy
      have h0 : W t *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      have h1 := hlow t ht (x - y)
      rw [h0, dotProduct_zero] at h1
      have h2 := dotProduct_self_nonneg' (x - y)
      have h3 : (x - y) ⬝ᵥ (x - y) = 0 := by nlinarith
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
    have hneg : ∀ t, 0 ≤ e t ⬝ᵥ (((C t)ᵀ * C t + E t) *ᵥ e t) := fun t => by
      rw [add_mulVec, dotProduct_add, obsg_quad_gram, hEq t, obsg_quad_gram]
      exact add_nonneg (dotProduct_self_nonneg' _) (dotProduct_self_nonneg' _)
    have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
    have hdV : ∀ t, t₁ ≤ t → HasDerivWithinAt (fun s => e s ⬝ᵥ (W s *ᵥ e s))
        (-(e t ⬝ᵥ (((C t)ᵀ * C t + E t) *ᵥ e t))) (Set.Ici t₁) t := by
      intro t ht
      convert obsl_quad_hasDerivWithinAt (hW' t).hasDerivWithinAt
        (hasDerivWithinAt_of_observer_gain hA hC hWc hunit hsys he t ht) using 1
      rw [obsl_lyap_gain (A t) (W t) (W' t) (E t) (C t) (hsym t) (hunit t ht) (hLy t),
        neg_mulVec, dotProduct_neg]
    have hanti : AntitoneOn (fun t => e t ⬝ᵥ (W t *ᵥ e t)) (Set.Ici t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
        (fun s hs => (hdV s hs).continuousWithinAt) (fun s hs => ?_)
        (fun s _ => neg_nonpos.2 (hneg s))
      rw [interior_Ici] at hs ⊢
      exact (hdV s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
    refine ⟨fun t ht => ?_, hanti⟩
    have hV := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have h1 := hlow t ht (e t)
    have h2 := hup t₁ le_rfl (e t₁)
    have h3 : e t ⬝ᵥ e t ≤ ρ / η * (e t₁ ⬝ᵥ e t₁) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      simp only at hV
      linarith
    rw [← Real.sqrt_sq (apply_nonneg (lpNorm ℝ 2 (n := Fin n)) (e t₁)),
      ← Real.sqrt_mul' _ (sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rwa [lpNorm_two_sq_eq_dotProduct_self, lpNorm_two_sq_eq_dotProduct_self]

/-- For continuous `A(·)`, the weighted window observability Gramian `W̄_{o,γ}` of `(A, C)`
(`weightedObsSlidingGramian`) is the window observability Gramian (`obsSlidingGramian`) of
`(A + γI, C)`. The observability counterpart of `weightedSlidingGramian_eq`. -/
@[blueprint "lem:weightedObsSlidingGramian-eq"
  (title := "The weighted window observability Gramian as a shifted one")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ be continuous, let
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$, and let $T, \gamma, t \in \mathbb{R}$. Then the
    weighted window observability Gramian of $(A, C)$ (\cref{def:weightedObsSlidingGramian}) at
    $t$ equals the window observability Gramian (\cref{def:obsSlidingGramian}) of
    $(A + \gamma I, C)$ at $t$.
  -/)
  (proof := /-- The transition matrix of $A + \gamma I$ is
    $e^{\gamma(\tau - t)}\Phi(\tau, t)$, where $\Phi$ is that of $A$. The two factors
    $e^{\gamma(\tau - t)}$ in the integrand multiply to the weight $e^{2\gamma(\tau - t)}$. -/)]
theorem weightedObsSlidingGramian_eq {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T γ t : ℝ) :
    weightedObsSlidingGramian A C T γ t =
      obsSlidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) C T t := by
  ext i j
  simp only [weightedObsSlidingGramian, obsSlidingGramian, of_apply,
      stateTransitionMatrix_add_smul_one A hA]
  congr 1
  funext τ
  simp only [Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.smul_apply, smul_eq_mul]
  rw [show 2 * γ * (τ - t) = γ * (τ - t) + γ * (τ - t) by ring, Real.exp_add]
  ring

/-- Helper (l18:cor:rate):
`(d/dt)W̄_{o,γ} = CᵀC - e^{-2γT}E - AᵀW̄_{o,γ} - W̄_{o,γ}A - 2γW̄_{o,γ}`. -/
theorem obsw_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T γ t : ℝ) :
    HasDerivAt (weightedObsSlidingGramian A C T γ)
      ((C t)ᵀ * C t - Real.exp (-2 * γ * T) •
          ((stateTransitionMatrix A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) *
              stateTransitionMatrix A (t - T) t) -
        (A t)ᵀ * weightedObsSlidingGramian A C T γ t -
        weightedObsSlidingGramian A C T γ t * A t -
        (2 * γ) • weightedObsSlidingGramian A C T γ t) t := by
  have hAγ : Continuous fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    hA.add continuous_const
  have h := obsl_hasDerivAt hAγ hC T t
  rw [← funext fun s => weightedObsSlidingGramian_eq hA C T γ s] at h
  refine h.congr_deriv ?_
  have he : Real.exp (γ * (t - T - t)) * Real.exp (γ * (t - T - t)) = Real.exp (-2 * γ * T) := by
    rw [← Real.exp_add]
    ring_nf
  simp only [stateTransitionMatrix_add_smul_one A hA, transpose_smul, transpose_add, transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one]
  module

/-- Helper (l18:cor:rate): `W̄_{o,γ}(t)` is symmetric. -/
theorem obsw_W_symm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (T γ t : ℝ) :
    (weightedObsSlidingGramian A C T γ t)ᵀ = weightedObsSlidingGramian A C T γ t := by
  ext i j
  simp only [weightedObsSlidingGramian, transpose_apply, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h : ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t)ᵀ =
      (stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [show ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t) j i =
    ((stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t)ᵀ i j from rfl, h]

/-- Helper (l18:cor:rate): the quadratic form of an entrywise interval integral. -/
theorem obsw_quad {f : ℝ → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.of (fun i j => ∫ τ in a..b, f τ i j) *ᵥ x) = ∫ τ in a..b, x ⬝ᵥ (f τ *ᵥ x) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact dotProduct_mulVec_integral
    (fun i j => (hf.matrix_elem i j).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) x

/-- Helper (l18:cor:rate): `e^{-2γT}xᵀW̄_ox ≤ xᵀW̄_{o,γ}x ≤ xᵀW̄_ox` for `T, γ ≥ 0`. -/
theorem obsw_quad_bounds {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (t : ℝ)
    (x : Fin n → ℝ) :
    Real.exp (-2 * γ * T) * (x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x)) ≤
        x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) ∧
      x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) ≤
        x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x) := by
  set M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun τ => (stateTransitionMatrix A τ t)ᵀ * (C τ)ᵀ * C τ * stateTransitionMatrix A τ t with hMd
  have hS := obsl_continuous_stateTransitionMatrix hA t
  have hMc : Continuous M :=
    ((hS.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hS
  have hwc : Continuous fun τ => Real.exp (2 * γ * (τ - t)) • M τ :=
    (by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).smul hMc
  have hab : t - T ≤ t := by linarith
  have hq : ∀ τ, 0 ≤ x ⬝ᵥ (M τ *ᵥ x) := fun τ => by
    have : M τ = (C τ * stateTransitionMatrix A τ t)ᵀ * (C τ * stateTransitionMatrix A τ t) := by
      simp only [hMd, transpose_mul, Matrix.mul_assoc]
    rw [this, obsg_quad_gram]
    exact dotProduct_self_nonneg' _
  have h1 : x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x) = ∫ τ in (t - T)..t, x ⬝ᵥ (M τ *ᵥ x) :=
    obsw_quad hMc hab x
  have h2 : x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) =
      ∫ τ in (t - T)..t, Real.exp (2 * γ * (τ - t)) * (x ⬝ᵥ (M τ *ᵥ x)) := by
    have hWd : weightedObsSlidingGramian A C T γ t =
        Matrix.of fun i j => ∫ τ in (t - T)..t, (Real.exp (2 * γ * (τ - t)) • M τ) i j := by
      ext i j
      simp only [weightedObsSlidingGramian, of_apply, Matrix.smul_apply, smul_eq_mul, hMd]
    rw [hWd, obsw_quad hwc hab x]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hqc : Continuous fun τ => x ⬝ᵥ (M τ *ᵥ x) := by fun_prop
  rw [h1, h2]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((continuous_const.mul hqc).intervalIntegrable _ _)
      (((by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).mul hqc).intervalIntegrable
        _ _) fun τ hτ => mul_le_mul_of_nonneg_right ?_ (hq τ)
    exact Real.exp_le_exp.2 (by nlinarith [hτ.1])
  · refine intervalIntegral.integral_mono_on hab
      (((by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).mul hqc).intervalIntegrable
        _ _) (hqc.intervalIntegrable _ _) fun τ hτ => ?_
    have : Real.exp (2 * γ * (τ - t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.2])
    nlinarith [hq τ]

/-- Let `A(·)`, `C(·)` be continuous, `T > 0`, and `ηI ≤ W̄_o(t) ≤ ρI` for all `t ≥ t₀ + T`
with `η > 0` (`obsSlidingGramian`; `PosSemidef` of the differences), and let `γ > 0`. With the
gain `L_γ(t) = W̄_{o,γ}(t)⁻¹C(t)ᵀ` (`weightedObsSlidingGramian`), every solution `e` of the error
dynamics `ė = (A(t) - L_γ(t)C(t))e` on `[t₁, ∞)` (`ContinuousSystem.IsTrajectoryOn`), for any
`t₁ ≥ t₀ + T`, satisfies `‖e(t)‖₂ ≤ e^{γT}√(ρ/η)e^{-γ(t - t₁)}‖e(t₁)‖₂` for all `t ≥ t₁`: the
error decays exponentially with rate `γ`, uniformly in `t₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.2. -/
@[blueprint "thm:weightedObsSlidingGramian-observer-gain"
  (title := "Observer with a prescribed rate")
  (latexEnv := "corollary")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, let $t_0 \in \mathbb{R}$,
    $T > 0$, and let $\bar W_o$ be the window observability Gramian
    (\cref{def:obsSlidingGramian}). Let $\eta > 0$ and $\rho$ satisfy
    \[
    \eta I \le \bar W_o(t) \le \rho I \qquad \text{for all } t \ge t_0 + T ,
    \]
    that is, $\bar W_o(t) - \eta I$ and $\rho I - \bar W_o(t)$ are positive semidefinite, let
    $\gamma > 0$, and let
    \[
    L_\gamma(t) = \bar W_{o,\gamma}(t)^{-1}C(t)^{\mathsf{T}}
    \]
    (\cref{def:weightedObsSlidingGramian}). Then for every $t_1 \ge t_0 + T$, every solution
    $e$ of the error dynamics $\dot e = \bigl(A(t) - L_\gamma(t)C(t)\bigr)e$ on
    $[t_1, \infty)$ (\cref{def:continuousLTV-forcedBy}, \cref{def:continuousLTV-observer})
    satisfies
    \[
    \lVert e(t)\rVert_2 \le e^{\gamma T}\sqrt{\rho/\eta}\;e^{-\gamma(t - t_1)}
    \lVert e(t_1)\rVert_2 \qquad\text{for all } t \ge t_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.2.
  -/)
  (proof := /-- The state transition matrix of $\dot z = (A(t) + \gamma I)z$ is
    $e^{\gamma(\tau - t)}\Phi(\tau, t)$, so $\bar W_{o,\gamma}(t)$ is the window observability
    Gramian of the pair $(A + \gamma I, C)$. On the window $t - T \le \tau \le t$ the weight
    satisfies $e^{-2\gamma T} \le e^{2\gamma(\tau - t)} \le 1$, and the integrand is positive
    semidefinite, so $e^{-2\gamma T}\eta I \le \bar W_{o,\gamma}(t) \le \rho I$ for
    $t \ge t_0 + T$. If $\dot e = (A(t) - L_\gamma(t)C(t))e$, then
    $z(t) = e^{\gamma(t - t_1)}e(t)$ solves $\dot z = (A(t) + \gamma I - L_\gamma(t)C(t))z$
    with $z(t_1) = e(t_1)$. Applied to the shifted pair,
    \cref{thm:lpNorm-two-ltvSolution-le-obsSlidingGramian-observer} gives
    $\lVert z(t)\rVert_2 \le \sqrt{\rho/(e^{-2\gamma T}\eta)}\,\lVert z(t_1)\rVert_2
    = e^{\gamma T}\sqrt{\rho/\eta}\,\lVert e(t_1)\rVert_2$, and
    $\lVert e(t)\rVert_2 = e^{-\gamma(t - t_1)}\lVert z(t)\rVert_2$. -/)]
theorem weightedObsSlidingGramian_observer_gain
    (sys : ContinuousLTV (Fin n → ℝ) U (Fin p → ℝ)) (hA : Continuous sys.A) (hC : Continuous sys.C)
    (t₀ T : ℝ) (hT : 0 < T) (η ρ : ℝ) (hη : 0 < η)
    (hW : ∀ t, t₀ + T ≤ t →
      (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t -
        η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        obsSlidingGramian sys.stateMatrix sys.outputMatrix T t).PosSemidef)
    (γ : ℝ) (hγ : 0 < γ) :
    let L : ℝ → Matrix (Fin n) (Fin p) ℝ :=
      fun t => (weightedObsSlidingGramian sys.stateMatrix sys.outputMatrix T γ t)⁻¹ *
        (sys.outputMatrix t)ᵀ
    ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
      ((sys.observer fun t => (L t).toCLM).forcedBy 0).IsTrajectoryOn e (Set.Ici t₁) →
      ∀ t, t₁ ≤ t → lpNorm ℝ 2 (e t) ≤
        Real.exp (γ * T) * Real.sqrt (ρ / η) * Real.exp (-γ * (t - t₁)) *
          lpNorm ℝ 2 (e t₁) := by
  intro L t₁ ht₁ e he
  have hsys := sys.observer_A_eq_toCLM L
  replace hA : Continuous sys.stateMatrix := LinearMap.continuous_toMatrix'_coe.comp hA
  replace hC : Continuous sys.outputMatrix := LinearMap.continuous_toMatrix'_coe.comp hC
  set A := sys.stateMatrix
  set C := sys.outputMatrix
  set W := weightedObsSlidingGramian A C T γ with hWd
  set c := Real.exp (-2 * γ * T) with hcd
  have hc : 0 < c := Real.exp_pos _
  set E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (stateTransitionMatrix A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) *
        stateTransitionMatrix A (t - T) t with hEd
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (C t)ᵀ * C t - c • E t - (A t)ᵀ * W t - W t * A t - (2 * γ) • W t with hW'd
  have hW' : ∀ t, HasDerivAt W (W' t) t := fun t => obsw_hasDerivAt hA hC T γ t
  have hLy : ∀ t, (A t)ᵀ * W t + W t * A t + W' t =
      (C t)ᵀ * C t - ((2 * γ) • W t + c • E t) := fun t => by
    simp only [hW'd]
    abel
  have hge : ∀ t, t₁ ≤ t → t₀ + T ≤ t := fun t ht => ht₁.trans ht
  have hlow : ∀ t, t₁ ≤ t → ∀ x, c * η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W t *ᵥ x) := fun t ht x => by
    have h1 := obsl_quad_lower (hW t (hge t ht)).1 x
    have h2 := (obsw_quad_bounds hA hC hT.le hγ.le t x).1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans h2
  have hup : ∀ t, t₁ ≤ t → ∀ x, x ⬝ᵥ (W t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := fun t ht x =>
    (obsw_quad_bounds hA hC hT.le hγ.le t x).2.trans (obsl_quad_upper (hW t (hge t ht)).2 x)
  have hunit : ∀ t, t₁ ≤ t → IsUnit (W t).det := by
    intro t ht
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : W t *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h1 := hlow t ht (x - y)
    rw [h0, dotProduct_zero] at h1
    have h2 := dotProduct_self_nonneg' (x - y)
    have h3 : (x - y) ⬝ᵥ (x - y) = 0 := by nlinarith [mul_pos hc hη]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
  have hEq : ∀ t, E t = (C (t - T) * stateTransitionMatrix A (t - T) t)ᵀ *
      (C (t - T) * stateTransitionMatrix A (t - T) t) :=
    fun t => by simp only [hEd, transpose_mul, Matrix.mul_assoc]
  have hneg : ∀ t, 2 * γ * (e t ⬝ᵥ (W t *ᵥ e t)) ≤
      e t ⬝ᵥ (((C t)ᵀ * C t + ((2 * γ) • W t + c • E t)) *ᵥ e t) := fun t => by
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, obsg_quad_gram, hEq t,
      obsg_quad_gram]
    nlinarith [dotProduct_self_nonneg' (C t *ᵥ e t),
      dotProduct_self_nonneg' ((C (t - T) * stateTransitionMatrix A (t - T) t) *ᵥ e t)]
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
  have hdV : ∀ t, t₁ ≤ t → HasDerivWithinAt (fun s => e s ⬝ᵥ (W s *ᵥ e s))
      (-(e t ⬝ᵥ (((C t)ᵀ * C t + ((2 * γ) • W t + c • E t)) *ᵥ e t))) (Set.Ici t₁) t := by
    intro t ht
    convert obsl_quad_hasDerivWithinAt (hW' t).hasDerivWithinAt
      (hasDerivWithinAt_of_observer_gain hA hC hWc hunit hsys he t ht) using 1
    rw [obsl_lyap_gain (A t) (W t) (W' t) _ (C t) (obsw_W_symm A C T γ t) (hunit t ht)
      (hLy t), neg_mulVec, dotProduct_neg]
  have hdec := le_exp_mul_of_deriv_le_off (S := ∅) (k := 2 * γ) (by simp)
    (fun t ht => (hdV t ht).continuousWithinAt) (fun t ht _ => hdV t ht)
    (fun t _ _ => by linarith [hneg t])
  intro t ht
  have hV := hdec t ht
  have h1 := hlow t ht (e t)
  have h2 := hup t₁ le_rfl (e t₁)
  have hd' := Real.exp_pos (-(2 * γ) * (t - t₁))
  have hkey : e t ⬝ᵥ e t ≤
      Real.exp (2 * γ * T) * (ρ / η) * Real.exp (-(2 * γ) * (t - t₁)) * (e t₁ ⬝ᵥ e t₁) := by
    have hcc : Real.exp (2 * γ * T) * c = 1 := by
      rw [hcd, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : c * η * (e t ⬝ᵥ e t) ≤ Real.exp (-(2 * γ) * (t - t₁)) * (ρ * (e t₁ ⬝ᵥ e t₁)) :=
      h1.trans (hV.trans (mul_le_mul_of_nonneg_left h2 hd'.le))
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * γ * T)).le
    rw [show Real.exp (2 * γ * T) * (ρ / η) * Real.exp (-(2 * γ) * (t - t₁)) *
        (e t₁ ⬝ᵥ e t₁) = Real.exp (2 * γ * T) * (Real.exp (-(2 * γ) * (t - t₁)) *
          (ρ * (e t₁ ⬝ᵥ e t₁))) / η by ring, le_div_iff₀ hη]
    calc e t ⬝ᵥ e t * η = Real.exp (2 * γ * T) * (c * η * (e t ⬝ᵥ e t)) := by
          rw [← mul_assoc, ← mul_assoc, hcc]; ring
      _ ≤ _ := h4
  have hsq : ∀ a : ℝ, Real.sqrt (Real.exp (2 * a)) = Real.exp a := fun a => by
    rw [show 2 * a = a + a by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos a).le]
  calc lpNorm ℝ 2 (e t) ≤ Real.sqrt (Real.exp (2 * γ * T) * (ρ / η) *
        Real.exp (-(2 * γ) * (t - t₁)) * lpNorm ℝ 2 (e t₁) ^ 2) :=
        Real.le_sqrt_of_sq_le (by rwa [lpNorm_two_sq_eq_dotProduct_self,
            lpNorm_two_sq_eq_dotProduct_self])
    _ = _ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (apply_nonneg _ _),
            Real.sqrt_mul' _ hd'.le,
          Real.sqrt_mul (Real.exp_pos _).le, show 2 * γ * T = 2 * (γ * T) by ring,
          show -(2 * γ) * (t - t₁) = 2 * (-γ * (t - t₁)) by ring, hsq, hsq]

/-- `l18:def:dt` For `x(k + 1) = Ax(k) + Bu(k)`, `y(k) = Cx(k)` and `L ∈ ℝ^{n×p}`: (i) the
prediction observer `x̂(k + 1) = Ax̂(k) + Bu(k) + L(y(k) - Cx̂(k))`; (ii) the current observer
`x̄(k + 1) = Ax̂(k) + Bu(k)`, `x̂(k + 1) = x̄(k + 1) + L(y(k + 1) - Cx̄(k + 1))`, `x̄(k + 1)` the
one-step prediction and `x̂(k + 1)` its correction by the newest measurement.
DECISION: the definition (a naming) is given content by writing each observer's update as a linear
map of `(x̂(k), u(k), y)`: `(A - LC)x̂ + Bu + Ly(k)` and `(A - LCA)x̂ + (B - LCB)u + Ly(k + 1)`. -/
private theorem dt_observer_updates (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y : Fin p → ℝ),
      A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh) = (A - L * C) *ᵥ xh + B *ᵥ u + L *ᵥ y) ∧
    ∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y' : Fin p → ℝ),
      (A *ᵥ xh + B *ᵥ u) + L *ᵥ (y' - C *ᵥ (A *ᵥ xh + B *ᵥ u)) =
        (A - L * C * A) *ᵥ xh + (B - L * C * B) *ᵥ u + L *ᵥ y' := by
  refine ⟨fun xh u y => ?_, fun xh u y' => ?_⟩
  · simp only [mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel
  · simp only [mulVec_sub, sub_mulVec, mulVec_add, ← mulVec_mulVec]; abel

/-- `l18:pro:dterror` With `e(k) = x̂(k) - x(k)`, the prediction observer has
`e(k + 1) = (A - LC)e(k)` and the current observer `e(k + 1) = (I - LC)Ae(k) = (A - LCA)e(k)`. In
both cases the error is independent of `u` and `x`, and `e(k) → 0` for all `e(0)` iff the error
matrix has all its eigenvalues in the open unit disk.
DECISION: plant and observer sequences are indexed by `ℕ`; "for all `e(0)`" is every sequence
obeying the error recursion; "eigenvalues in the open unit disk" is the approved `IsSchur`. -/
private theorem dt_observer_error_dynamics (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = A *ᵥ xh k + B *ᵥ u k + L *ᵥ (C *ᵥ x k - C *ᵥ xh k)) →
      ∀ k, xh (k + 1) - x (k + 1) = (A - L * C) *ᵥ (xh k - x k)) ∧
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = (A *ᵥ xh k + B *ᵥ u k) +
        L *ᵥ (C *ᵥ x (k + 1) - C *ᵥ (A *ᵥ xh k + B *ᵥ u k))) →
      ∀ k, xh (k + 1) - x (k + 1) = ((1 - L * C) * A) *ᵥ (xh k - x k) ∧
        xh (k + 1) - x (k + 1) = (A - L * C * A) *ᵥ (xh k - x k)) ∧
    (1 - L * C) * A = A - L * C * A ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → Tendsto e atTop (𝓝 0)) ↔
      IsSchur (A - L * C)) ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C * A) *ᵥ e k) →
        Tendsto e atTop (𝓝 0)) ↔ IsSchur (A - L * C * A)) := by
  refine ⟨fun u x xh hx hxh k => ?_, fun u x xh hx hxh k => ?_, ?_,
    tendsto_of_rec_iff_isSchur _, tendsto_of_rec_iff_isSchur _⟩
  · rw [hxh, hx]
    simp only [mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel
  · have h1 : (1 - L * C) * A = A - L * C * A := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1]
    refine ⟨?_, ?_⟩ <;>
    · rw [hxh, hx]
      simp only [mulVec_sub, sub_mulVec, mulVec_add, ← mulVec_mulVec]; abel
  · rw [Matrix.sub_mul, Matrix.one_mul]

/-- Helper (l18:pro:deadbeat): `A - (-Kᵀ)C = (Aᵀ + CᵀK)ᵀ`. -/
theorem obsd_dual (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ) : A - (-Kᵀ) * C = (Aᵀ + Cᵀ * K)ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_transpose, Matrix.neg_mul,
    sub_neg_eq_add]

/-- `l18:pro:deadbeat` If the prediction observer's gain makes `A - LC` nilpotent, then `e(k) = 0`
for every `k ≥ n` and every `e(0)`: the estimate is exact after `n` steps. Such a gain exists iff
every unobservable mode of `(A, C)` is zero, in particular whenever `(A, C)` is observable.
DECISION: an unobservable mode is an `s ∈ ℂ` where `rank [sI - A; C] < n` (approved
`pbh-matrix-obs`); discrete-time observable is `rank 𝒪(A, C) = n`; errors are sequences obeying
`e(k + 1) = (A - LC)e(k)`. -/
private theorem deadbeat_observer (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C) →
      ∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → ∀ k, n ≤ k → e k = 0) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) ↔
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
          C)).rank < n →
        s = 0) ∧
    ((observabilityMatrix A C).rank = n → ∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C))
        := by
  have hnil : ∀ F : Matrix (Fin n) (Fin n) ℝ,
      IsNilpotent F ↔ ∀ μ ∈ spectrum ℂ (complexify F), μ = 0 := fun F => by
    simpa using isNilpotent_iff_spectrum_zero F (0 : Matrix (Fin n) (Fin 0) ℝ) 0
  have hrk : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank ≤ n :=
    fun s => (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  have hU := unobservable_modes_iff_pbh_rank A C (fun μ => μ = 0)
    fun k hk hk0 hkn P hP s =>
      rank_fromRows_lt_iff_mem_spectrum_of_isObsvBasis A C k hk hk0 hkn P hP s
  have hiff : (∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n → s =
          0) ↔
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
        ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n)
          (idxSet (observabilityMatrix A C).rank n) (P⁻¹ * A * P))), μ = 0 := by
    rw [hU]
    constructor
    · intro H s hs
      by_contra hne
      exact hs (H s (lt_of_le_of_ne (hrk s) hne))
    · intro H s hs
      by_contra hne
      have := H s hne
      omega
  obtain ⟨hdec, -⟩ := observer_detectable_decomposition A C
  refine ⟨fun L hL e he k hk => ?_, ?_, fun hr => ?_⟩
  · have hn : (A - L * C) ^ n = 0 := by
      have := Matrix.aeval_self_charpoly (A - L * C)
      rwa [(isNilpotent_iff_charpoly_eq_X_pow _).1 hL, map_pow, aeval_X] at this
    have hpow : ∀ j, e j = (A - L * C) ^ j *ᵥ e 0 := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mulVec]
      | succ j ih => rw [he, ih, pow_succ', ← mulVec_mulVec]
    rw [hpow, ← Nat.add_sub_cancel' hk, pow_add, hn, Matrix.zero_mul, zero_mulVec]
  · rw [hiff]
    constructor
    · rintro ⟨L, hL⟩ P hP μ hμ
      exact (hnil _).1 hL μ ((hdec P hP).2.2 L hμ)
    · intro H
      obtain ⟨P, hP⟩ := exists_isObsvBasis A C
      obtain ⟨hsp, hplace, -⟩ := hdec P hP
      obtain ⟨L, hcp⟩ := hplace (fun _ => (0 : ℂ)) (by simp [IsConjClosed])
      refine ⟨L, (hnil _).2 fun μ hμ => ?_⟩
      rw [hsp L] at hμ
      rcases hμ with hμ | hμ
      · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hμ
        simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff'] at hμ
        exact hμ.1
      · exact H P hP μ hμ
  · obtain ⟨K, hK⟩ := exists_isNilpotent_add_mul_of_rank_eq Aᵀ Cᵀ
      (by rw [← obsMatrix_transpose, rank_transpose]; exact hr)
    refine ⟨-Kᵀ, ?_⟩
    rw [obsd_dual, Matrix.isNilpotent_transpose_iff]
    exact hK

/-- Single-output deadbeat observer. For an observable pair with one output, `c ∈ ℝ^{1×n}` and
`rank 𝒪(A, c) = n` (`observabilityMatrix`), let `𝒪` be the square observability matrix with rows
`c, cA, …, cA^{n-1}` and `e_n = ccfB 1`. The deadbeat gain is unique and equals
`L = Aⁿ𝒪⁻¹e_n`: for every `L ∈ ℝ^{n×1}`, `A - Lc` is nilpotent iff `L = Aⁿ𝒪⁻¹e_n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.4. -/
@[blueprint "thm:deadbeat-observer-single-output"
  (title := "The single-output deadbeat observer gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $c \in \mathbb{R}^{1\times n}$ with
    $\operatorname{rank}\mathcal O(A, c) = n$ (\cref{def:observabilityMatrix}), let
    \[
    \mathcal O = \begin{bmatrix} c \\ cA \\ \vdots \\ cA^{n-1} \end{bmatrix}
    \in \mathbb{R}^{n\times n} ,
    \]
    and let $e_n = (0, \dots, 0, 1)^{\mathsf{T}}$ (\cref{def:ccfB} with $\beta_0 = 1$). Then for
    every $L \in \mathbb{R}^{n\times 1}$,
    \[
    A - Lc \text{ is nilpotent} \iff L = A^n\mathcal O^{-1}e_n .
    \]
    So the deadbeat observer gain (\cref{thm:exists-isNilpotent-sub-mul-of-rank-eq}) is unique
    and given by this formula.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.4.
  -/)
  (proof := /-- By duality, $A - Lc = (A^{\mathsf{T}} +
      c^{\mathsf{T}}(-L^{\mathsf{T}}))^{\mathsf{T}}$,
    and a matrix is nilpotent if and only if its transpose is. The controllability matrix
    $\mathcal C(A^{\mathsf{T}}, c^{\mathsf{T}}) = \mathcal O(A, c)^{\mathsf{T}}$ has rank $n$, and
    its square form is $\mathcal O^{\mathsf{T}}$. By the single-input deadbeat gain
    (\cref{thm:deadbeat-single}), $A^{\mathsf{T}} + c^{\mathsf{T}}(-L^{\mathsf{T}})$ is nilpotent
    if and only if
    $-L^{\mathsf{T}} = -e_n^{\mathsf{T}}(\mathcal O^{\mathsf{T}})^{-1}(A^{\mathsf{T}})^n$;
    transposing,
    $L = A^n\mathcal O^{-1}e_n$. -/)]
theorem deadbeat_observer_single_output (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Matrix (Fin 1) (Fin n) ℝ)
    (hr : (observabilityMatrix A c).rank = n) :
    let 𝒪 := (observabilityMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    ∀ L : Matrix (Fin n) (Fin 1) ℝ, IsNilpotent (A - L * c) ↔ L = A ^ n * 𝒪⁻¹ * ccfB 1 := by
  intro 𝒪 L
  have hr' : (controllabilityMatrix Aᵀ cᵀ).rank = n := by
    rw [← obsMatrix_transpose, rank_transpose]
    exact hr
  have h := deadbeat_single Aᵀ cᵀ hr' (-Lᵀ)
  have h𝒞 : (controllabilityMatrix Aᵀ cᵀ).submatrix id (fun j : Fin n => (j, (0 : Fin 1))) = 𝒪ᵀ :=
      by
    rw [← obsMatrix_transpose]
    rfl
  have hX : ((ccfB 1 : Matrix (Fin n) (Fin 1) ℝ)ᵀ * (𝒪ᵀ)⁻¹ * Aᵀ ^ n :
      Matrix (Fin 1) (Fin n) ℝ)ᵀ = A ^ n * 𝒪⁻¹ * ccfB 1 := by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      transpose_transpose, ← transpose_pow, transpose_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  have hL : A - L * c = (Aᵀ + cᵀ * -Lᵀ)ᵀ := by
    rw [← obsd_dual, transpose_neg, transpose_transpose, neg_neg]
  rw [hL, Matrix.isNilpotent_transpose_iff]
  refine h.trans ?_
  rw [h𝒞, neg_inj]
  constructor
  · intro h1
    calc L = Lᵀᵀ := (transpose_transpose L).symm
      _ = _ := by rw [h1]; exact hX
  · intro h1
    rw [h1, ← hX]
    exact transpose_transpose _

end S28

/-! ## From `Feedback/OutputFeedback.lean` -/

section S29

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsStabilizingObserverController sys K L`: the observer-based controller with feedback gain
`K` and observer gain `L`, `x̂' = Ax̂ + Bu + L(y - Cx̂ - Du)`, `u = Kx̂`, stabilizes the plant
`sys`, `ẋ = Ax + Bu`, `y = Cx + Du`. For every closed-loop solution pair on `[0, ∞)`
(`ContinuousSystem.IsTrajectoryOn`): `x` solving the plant driven by `u = Kx̂`, and `x̂` solving the
observer `sys.observer L` driven by `u = Kx̂` and the output `y` of the plant, both
`‖x(t)‖₂ → 0` (state stabilization) and `‖x̂(t) - x(t)‖₂ → 0` (state estimation). "For every `x(0)`
and every `x̂(0)`" is "for every solution pair".

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.4. -/
@[blueprint "def:isStabilizingObserverController"
  (title := "Stabilization by estimated state")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$ and $L \in \mathbb{R}^{n\times p}$. The observer-based
    controller with gains $K$ and $L$ \emph{stabilizes} the plant $\dot x = Ax + Bu$,
    $y = Cx + Du$ if for all $x, \hat x : \mathbb{R} \to \mathbb{R}^n$ such that
    $x$ is a solution of $\dot x = Ax + Bu$ on $[0, \infty)$ with input $u(t) = K\hat x(t)$
    and $\hat x$ is a solution of the Luenberger observer (\cref{def:continuousLTI-observer})
    \[
    \dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du)
    \]
    on $[0, \infty)$ with the same $u$ and $y = Cx + Du$
    (\cref{def:continuousLTV-forcedBy}),
    \[
    \lim_{t\to\infty}\lVert x(t)\rVert_2 = 0 \quad\text{(state stabilization)}
    \qquad\text{and}\qquad
    \lim_{t\to\infty}\lVert \hat x(t) - x(t)\rVert_2 = 0 \quad\text{(state estimation)} .
    \]
    Ranging over all solution pairs is ranging over all initial states $x(0)$ and
    $\hat x(0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.4.
  -/)]
def IsStabilizingObserverController (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ x xh : ℝ → Fin n → ℝ,
    (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0) →
    ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0) →
      Tendsto (fun t => lpNorm ℝ 2 (x t)) atTop (𝓝 0) ∧
        Tendsto (fun t => lpNorm ℝ 2 (xh t - x t)) atTop (𝓝 0)

/-- The observer-based controller (state estimate feedback) `x̂' = Ax̂ + Bu + L(y - Cx̂ - Du)`,
`u = Kx̂`, with `u` eliminated, is the observer of the state-feedback closed loop: for every `y`,
a signal `x̂` is a trajectory of `sys.observer L` driven by `(Kx̂, y)` iff it is one of
`(sys.stateFeedback K).observer L` driven by `(0, y)`, `x̂' = (A + BK - L(C + DK))x̂ + Ly`
(`ContinuousSystem.IsTrajectory`, for all time). It is a dynamic
output feedback of order `n`, with input `y`, output `u = Kx̂` and state `x̂ ∈ ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.3. -/
@[blueprint "thm:isTrajectory-observer-controller-iff"
  (title := "The observer-based controller")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$,
    $L \in \mathbb{R}^{n\times p}$, $y : \mathbb{R} \to \mathbb{R}^p$ and
    $\hat x : \mathbb{R} \to \mathbb{R}^n$. Then $\hat x$ solves, for all time, the
    observer-based controller
    \[
    \dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du), \qquad u = K\hat x
    \]
    (\cref{def:continuousLTI-observer}, \cref{def:continuousLTV-forcedBy}), if and only if
    $\hat x$ solves, for all time,
    \[
    \dot{\hat x} = \bigl(A + BK - L(C + DK)\bigr)\hat x + Ly ,
    \]
    the observer, with $y$ as its only input, of the closed loop under $u = Kx$
    (\cref{def:continuousLTI-stateFeedback}).
    So the controller is a dynamic output feedback of order $n$, with input $y$, output
    $u = K\hat x$ and state $\hat x \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.3.
  -/)
  (proof := /-- For every $t$,
    $A\hat x(t) + BK\hat x(t) + L\bigl(y(t) - C\hat x(t) - DK\hat x(t)\bigr)
    = \bigl(A + BK - L(C + DK)\bigr)\hat x(t) + Ly(t)$: the two right-hand sides agree along $\hat
    x$ (\cref{lem:continuousSystem-isTrajectoryOn-congr-vectorField}). -/)]
theorem isTrajectory_observer_controller_iff (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin p → ℝ)
    (xh : ℝ → Fin n → ℝ) :
    ((sys.observer L).forcedBy fun t => Sum.elim (K *ᵥ xh t) (y t)).IsTrajectory xh ↔
      (((sys.stateFeedback K).observer L).forcedBy fun t => Sum.elim 0 (y t)).IsTrajectory xh := by
  have key : ∀ t,
      ((sys.observer L).forcedBy fun t => Sum.elim (K *ᵥ xh t) (y t)).vectorField t (xh t) =
        (((sys.stateFeedback K).observer L).forcedBy fun t =>
          Sum.elim 0 (y t)).vectorField t (xh t) :=
    fun t => by
      rw [ContinuousLTI.vectorField_observer, ContinuousLTI.vectorField_observer]
      simp [add_mulVec]
  exact ⟨fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => key t,
    fun hx => ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => (key t).symm⟩

/-- Helper (l18:thm:separation): `z` with `ż = Nz` on `[0, ∞)` is `z(t) = e^{Nt}z(0)` there. -/
theorem sep_eq_expm_mulVec {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ} {z : ℝ → Fin k → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt z (N *ᵥ z t) (Set.Ici 0) t) :
    ∀ t, 0 ≤ t → z t = NormedSpace.exp ((t : ℝ) • N) *ᵥ z 0 := fun t ht => by
  let sys : ContinuousLTI (Fin k) (Fin 0) (Fin 0) ℝ := ⟨N, 0, 0, 0⟩
  have hz : (sys.forcedBy 0).IsTrajectoryOn z (Set.Ici 0) :=
    (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt continuousOn_const
      Set.ordConnected_Ici).2 fun t ht => by simpa using hd t ht
  simpa using ContinuousLTI.eq_exp_of_isTrajectoryOn _ Set.ordConnected_Ici hz Set.self_mem_Ici
    (Set.mem_Ici.2 ht)

/-- Helper (l18:thm:separation): derivative of a `Sum.elim`-valued signal. -/
theorem sep_hasDerivWithinAt_sumElim {f g : ℝ → Fin n → ℝ} {f' g' : Fin n → ℝ} {s : Set ℝ}
    {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r => Sum.elim (f r) (g r)) (Sum.elim f' g') s t := by
  refine hasDerivWithinAt_pi.2 ?_
  rintro (i | i)
  · simpa using hasDerivWithinAt_pi.1 hf i
  · simpa using hasDerivWithinAt_pi.1 hg i

/-- Helper (l18:thm:separation): `A_cl(v, w) = ((A + BK)v + BKw, (A - LC)w)`. -/
theorem sep_fromBlocks_mulVec (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    Matrix.fromBlocks M₁ M₂ 0 M₃ *ᵥ Sum.elim v w = Sum.elim (M₁ *ᵥ v + M₂ *ᵥ w) (M₃ *ᵥ w) := by
  rw [fromBlocks_mulVec]
  simp [Function.comp_def]

/-- Helper (l18:thm:separation): the re-indexed matrix acts by re-indexing. -/
theorem sep_reindex_mulVec (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv N *ᵥ (v ∘ finSumFinEquiv.symm) =
      (N *ᵥ v) ∘ finSumFinEquiv.symm := by
  rw [Matrix.reindex_apply, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Helper (l18:thm:separation): the complex spectrum is the root set of the mapped
characteristic polynomial. -/
theorem sep_mem_spectrum_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (complexify M) ↔ (M.charpoly.map Complex.ofRealHom).IsRoot μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmap : (complexify M).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  rw [hmap]

/-- Helper (l18:thm:separation): along a closed-loop solution pair, `x` is a trajectory of
`ẋ = (A + BK)x + BKe` under the input `e = x̂ - x`, and `e` one of `ė = (A - LC)e`. -/
private lemma sep_closed_loop_isTrajectoryOn {sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ} {x xh : ℝ → Fin n → ℝ}
    (hx : (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0)) :
    ((sys.stateFeedback K).forcedBy fun t => K *ᵥ (xh t - x t)).IsTrajectoryOn x (Set.Ici 0) ∧
      ((sys.observer L).forcedBy 0).IsTrajectoryOn (fun t => xh t - x t) (Set.Ici 0) := by
  refine ⟨ContinuousLTI.isTrajectoryOn_stateFeedback_iff.2 ?_,
    isTrajectoryOn_luenberger_error hx hxh⟩
  simpa only [← mulVec_add, add_sub_cancel] using hx

/-- Helper (l18:thm:separation): along a closed-loop solution, `ẋ = (A + BK)x + BKe` and
`ė = (A - LC)e` at every `t ≥ 0`. -/
theorem sep_closed_loop_deriv (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (x xh : ℝ → Fin n → ℝ)
    (hx : (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0))
      (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt x ((sys.A + sys.B * K) *ᵥ x t + (sys.B * K) *ᵥ (xh t - x t)) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s => xh s - x s) ((sys.A - L * sys.C) *ᵥ (xh t - x t)) (Set.Ici 0) t :=
        by
  obtain ⟨h1, h2⟩ := sep_closed_loop_isTrajectoryOn hx hxh
  have hec := ContinuousSystem.IsTrajectoryOn.continuousOn h2 Set.ordConnected_Ici
  exact ⟨by
      simpa [mulVec_mulVec] using ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt h1
        Set.ordConnected_Ici ht
        ((K.toCLM.continuous.comp_continuousOn hec) t ht), by
      simpa using ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt h2
        Set.ordConnected_Ici
        ht continuousWithinAt_const⟩

/-- `l18:thm:separation` The closed loop of the plant with the observer-based controller is, in the
coordinates `(x, e)`, `(ẋ, ė) = A_cl(x, e)` with `A_cl = [A + BK, BK; 0, A - LC]`. Its
characteristic polynomial is `det(λI - A - BK)det(λI - A + LC)`, so
`σ(A_cl) = σ(A + BK) ∪ σ(A - LC)` with multiplicity. Consequently the controller stabilizes the
plant iff `A + BK` and `A - LC` are both Hurwitz, and in that case
`x(t) = e^{(A + BK)t}x(0) + ∫_0^t e^{(A + BK)(t - τ)}BKe^{(A - LC)τ}e(0) dτ` and
`e(t) = e^{(A - LC)t}e(0)`.
DECISION: `A_cl` is `Matrix.fromBlocks` on `Fin n ⊕ Fin n`, re-indexed to `Fin (n + n)` for the
spectrum; `(x, e)` is `Sum.elim x e`, and the closed-loop equation holds at every `t ≥ 0` (one-sided
at `0`); "with multiplicity" is the factorization of the characteristic polynomial; "stabilizes" is
the approved `IsStabilizingObserverController`; the response formulas are stated, as printed, when
both matrices are Hurwitz. -/
private theorem separation_principle (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    let Acl := Matrix.fromBlocks (sys.A + sys.B * K) (sys.B * K) 0 (sys.A - L * sys.C)
    (∀ x xh : ℝ → Fin n → ℝ,
      (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0) →
      ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
        (Acl *ᵥ Sum.elim (x t) (xh t - x t)) (Set.Ici 0) t) ∧
    Acl.charpoly = (sys.A + sys.B * K).charpoly * (sys.A - L * sys.C).charpoly ∧
    spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv Acl)) =
      spectrum ℂ (complexify (sys.A + sys.B * K)) ∪ spectrum ℂ (complexify (sys.A - L * sys.C)) ∧
    (IsStabilizingObserverController sys K L ↔ IsHurwitz (sys.A + sys.B * K) ∧ IsHurwitz
    (sys.A - L * sys.C)) ∧
    (IsHurwitz (sys.A + sys.B * K) → IsHurwitz (sys.A - L * sys.C) →
      ∀ x xh : ℝ → Fin n → ℝ,
        (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0) →
        ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0) →
      ∀ t, 0 ≤ t →
          x t = NormedSpace.exp ((t : ℝ) • (sys.A + sys.B * K)) *ᵥ x 0 + ∫ τ in (0)..t,
            NormedSpace.exp (((t - τ) : ℝ) • (sys.A + sys.B * K)) *ᵥ
              ((sys.B * K) *ᵥ (NormedSpace.exp ((τ : ℝ)
                • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0))) ∧
          xh t - x t = NormedSpace.exp ((t : ℝ) • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0)) := by
  intro Acl
  set N := Matrix.reindex finSumFinEquiv finSumFinEquiv Acl with hN
  -- closed-loop derivative
  have hcl : ∀ x xh : ℝ → Fin n → ℝ,
      (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0) →
      ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
        (Acl *ᵥ Sum.elim (x t) (xh t - x t)) (Set.Ici 0) t := by
    intro x xh hx hxh t ht
    obtain ⟨h1, h2⟩ := sep_closed_loop_deriv sys K L x xh hx hxh t ht
    rw [sep_fromBlocks_mulVec]
    exact sep_hasDerivWithinAt_sumElim h1 h2
  have hchar : Acl.charpoly = (sys.A + sys.B * K).charpoly * (sys.A - L * sys.C).charpoly :=
    Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  have hspec : spectrum ℂ (complexify N) =
      spectrum ℂ (complexify (sys.A + sys.B * K)) ∪ spectrum ℂ (complexify (sys.A - L * sys.C)) :=
        by
    ext μ
    rw [Set.mem_union, sep_mem_spectrum_iff, sep_mem_spectrum_iff, sep_mem_spectrum_iff, hN,
      Matrix.charpoly_reindex, hchar, Polynomial.map_mul, Polynomial.root_mul]
  have hHN : IsHurwitz N ↔ IsHurwitz (sys.A + sys.B * K) ∧ IsHurwitz (sys.A - L * sys.C) := by
    simp only [isHurwitz_iff_forall_mem_spectrum, hspec, Set.mem_union]
    exact ⟨fun h => ⟨fun μ hμ => h μ (Or.inl hμ), fun μ hμ => h μ (Or.inr hμ)⟩,
      fun h μ hμ => hμ.elim (h.1 μ) (h.2 μ)⟩
  refine ⟨hcl, hchar, hspec, ⟨fun hst => ?_, fun hH => ?_⟩, fun _ _ x xh hx hxh t ht => ?_⟩
  · -- stabilizing ⇒ both Hurwitz
    refine hHN.1 ((isHurwitz_iff_tendsto_expm_mulVec N).2 fun w => ?_)
    set Z : ℝ → Fin n ⊕ Fin n → ℝ := fun t => (NormedSpace.exp ((t : ℝ) • N) *ᵥ w) ∘ finSumFinEquiv
    have hZd : ∀ t, HasDerivAt Z (Acl *ᵥ Z t) t := by
      intro t
      have h := ((expm_deriv N).2.2.2.2 w).1 t
      have hZ : HasDerivAt Z ((N *ᵥ (NormedSpace.exp ((t : ℝ) • N) *ᵥ w)) ∘ finSumFinEquiv) t :=
        hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 h (finSumFinEquiv j)
      convert hZ using 1
      have := sep_reindex_mulVec Acl (Z t)
      rw [← hN] at this
      have he : Z t ∘ finSumFinEquiv.symm = NormedSpace.exp ((t : ℝ) • N) *ᵥ w := by
        funext j; simp [Z]
      rw [he] at this
      rw [this]
      funext j; simp
    set x : ℝ → Fin n → ℝ := fun t => Z t ∘ Sum.inl
    set e : ℝ → Fin n → ℝ := fun t => Z t ∘ Sum.inr
    have hZe : ∀ t, Z t = Sum.elim (x t) (e t) := fun t => by
      funext j; cases j <;> rfl
    have hxd : ∀ t, HasDerivAt x ((sys.A + sys.B * K) *ᵥ x t + (sys.B * K) *ᵥ e t) t := fun t => by
      have h := hasDerivAt_pi.1 (hZd t)
      refine hasDerivAt_pi.2 fun i => ?_
      have := h (Sum.inl i)
      rw [hZe t, sep_fromBlocks_mulVec, Sum.elim_inl] at this
      exact this
    have hed : ∀ t, HasDerivAt e ((sys.A - L * sys.C) *ᵥ e t) t := fun t => by
      have h := hasDerivAt_pi.1 (hZd t)
      refine hasDerivAt_pi.2 fun i => ?_
      have := h (Sum.inr i)
      rw [hZe t, sep_fromBlocks_mulVec, Sum.elim_inr] at this
      exact this
    have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
    have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (hed t).continuousAt
    have hxec : Continuous fun t => x t + e t := hxc.add hec
    have hsx : (sys.forcedBy fun t => K *ᵥ (x t + e t)).IsTrajectoryOn x
        (Set.Ici 0) := by
      refine (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt
        (continuous_const.matrix_mulVec hxec).continuousOn Set.ordConnected_Ici).2
        fun t _ => (hxd t).hasDerivWithinAt.congr_deriv ?_
      simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
      abel
    have hsxh : ((sys.observer L).forcedBy fun t => Sum.elim (K *ᵥ (x t + e t))
        (sys.outputMap (fun s => K *ᵥ (x s + e s)) t (x t))).IsTrajectoryOn (fun t => x t + e t)
        (Set.Ici 0) := by
      have hc : Continuous fun t => Sum.elim (K *ᵥ (x t + e t))
          (sys.outputMap (fun s => K *ᵥ (x s + e s)) t (x t)) := by
        refine continuous_pi ?_
        rintro (i | i)
        · exact (continuous_apply i).comp (continuous_const.matrix_mulVec hxec)
        · exact (continuous_apply i).comp ((sys.C.toCLM.continuous.comp hxc).add
            (sys.D.toCLM.continuous.comp (continuous_const.matrix_mulVec hxec)))
      refine (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt hc.continuousOn
        Set.ordConnected_Ici).2
        fun t _ => ((hxd t).add (hed t)).hasDerivWithinAt.congr_deriv ?_
      simp only [ContinuousLTI.observer_A, ContinuousLTI.observer_B, fromCols_mulVec_sumElim,
        ContinuousLTV.outputMap_apply, ContinuousLTI.toLTV_C, ContinuousLTI.toLTV_D, toCLM_apply,
        add_mulVec, sub_mulVec, mulVec_add, ← mulVec_mulVec]
      abel
    obtain ⟨h1, h2⟩ := hst x (fun t => x t + e t) hsx hsxh
    simp only [add_sub_cancel_left] at h2
    have hx0 := (lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.1 h1
    have he0 := (lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.1 h2
    have hZ0 : Tendsto Z atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 ?_
      rintro (i | i)
      · exact (continuous_apply i).tendsto 0 |>.comp hx0
      · exact (continuous_apply i).tendsto 0 |>.comp he0
    have := tendsto_pi_nhds.1 hZ0
    refine tendsto_pi_nhds.2 fun j => ?_
    have h := this (finSumFinEquiv.symm j)
    simpa [Z] using h
  · -- both Hurwitz ⇒ stabilizing
    intro x xh hx hxh
    set z : ℝ → Fin (n + n) → ℝ :=
      fun t => Sum.elim (x t) (xh t - x t) ∘ finSumFinEquiv.symm
    have hzd : ∀ t, 0 ≤ t → HasDerivWithinAt z (N *ᵥ z t) (Set.Ici 0) t := by
      intro t ht
      have h := hcl x xh hx hxh t ht
      rw [hN, sep_reindex_mulVec]
      exact hasDerivWithinAt_pi.2 fun j => hasDerivWithinAt_pi.1 h (finSumFinEquiv.symm j)
    have hz := sep_eq_expm_mulVec hzd
    have hlim : Tendsto z atTop (𝓝 0) := by
      refine ((isHurwitz_iff_tendsto_expm_mulVec N).1 (hHN.2 hH) (z 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hz t ht).symm
    have hcomp := tendsto_pi_nhds.1 hlim
    have hx0 : Tendsto x atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have := hcomp (finSumFinEquiv (Sum.inl i))
      simp only [z, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] at this
      exact this
    have he0 : Tendsto (fun t => xh t - x t) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have := hcomp (finSumFinEquiv (Sum.inr i))
      simp only [z, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] at this
      exact this
    exact ⟨(lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.2 hx0,
      (lpNorm ℝ 2 (n := Fin n)).tendsto_zero_iff.2 he0⟩
  · -- response formulas
    have he := sep_eq_expm_mulVec fun s hs => (sep_closed_loop_deriv sys K L x xh hx hxh s hs).2
    refine ⟨?_, he t ht⟩
    have h := (sys.stateFeedback K).toLTV.eq_forcedResponse_of_isTrajectoryOn Set.ordConnected_Ici
      (locallyIntegrableOn_const _) (sep_closed_loop_isTrajectoryOn hx hxh).1 Set.self_mem_Ici
      (Set.mem_Ici.2 ht)
    rw [ContinuousLTI.forcedResponse_toLTV, sub_zero] at h
    refine h.trans (congrArg _ (intervalIntegral.integral_congr fun τ hτ => ?_))
    rw [Set.uIcc_of_le ht] at hτ
    simp only [ContinuousLTI.stateFeedback_A, ContinuousLTI.stateFeedback_B, he τ hτ.1,
      mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l18:cor:existence): a matrix is Hurwitz iff its transpose is. -/
theorem obse_isHurwitz_transpose (M : Matrix (Fin n) (Fin n) ℝ) : IsHurwitz Mᵀ ↔ IsHurwitz M := by
  simp only [isHurwitz_iff_forall_mem_spectrum, spectrum_complexify_transpose]

open Polynomial (X) in
/-- `l18:cor:existence` If `(A, B)` is stabilizable and `(A, C)` is detectable, some observer-based
controller stabilizes the plant. If `(A, B)` is controllable and `(A, C)` observable, the `2n`
closed-loop eigenvalues can be placed arbitrarily, `n` of them by `K` and `n` by `L`.
DECISION: "placed arbitrarily, `n` by `K` and `n` by `L`" is: for every two conjugate-closed lists
`μ`, `ν` of length `n` there are `K`, `L` with the eigenvalues of `A + BK` (resp. `A - LC`), counted
with multiplicity, `μ` (resp. `ν`), hence those of `A_cl` the concatenation. -/
private theorem exists_stabilizing_observer_controller
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ) :
    (IsStabilizable sys.A sys.B → IsDetectable sys.A sys.C →
      ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
        IsStabilizingObserverController sys K L) ∧
    ((∀ T, 0 < T → ControllableOn sys.A sys.B T) → (∀ T, 0 < T → ObservableOn sys.A sys.C T) →
      ∀ μ ν : Fin n → ℂ, IsConjClosed μ → IsConjClosed ν →
        ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
          (complexify (sys.A + sys.B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i)) ∧
          (complexify (sys.A - L * sys.C)).charpoly = ∏ i, (X - Polynomial.C (ν i)) ∧
          (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (sys.A + sys.B * K) (sys.B * K) 0 (sys.A - L * sys.C)))).charpoly =
              (∏ i, (X - Polynomial.C (μ i))) * ∏ i, (X - Polynomial.C (ν i))) := by
  refine ⟨fun hs hd => ?_, fun hc ho μ ν hμ hν => ?_⟩
  · obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_isHurwitz_add_mul sys.A sys.B).1 hs
    obtain ⟨K', hK'⟩ := (isStabilizable_iff_exists_isHurwitz_add_mul sys.Aᵀ sys.Cᵀ).1
      ((detectable_iff_stabilizable_transpose sys.A sys.C).1 hd)
    refine ⟨K, -K'ᵀ, (separation_principle sys K (-K'ᵀ)).2.2.2.1.2 ⟨hK, ?_⟩⟩
    rw [obsd_dual, obse_isHurwitz_transpose]
    exact hK'
  · obtain ⟨K, hK⟩ :=
      (controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod sys.A sys.B).1 hc μ hμ
    obtain ⟨K', hK'⟩ :=
      (controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod sys.Aᵀ sys.Cᵀ).1
      (fun T hT => (observableOn_iff_controllableOn sys.A sys.C hT).1 (ho T hT)) ν hν
    have hL : (complexify (sys.A - (-K'ᵀ) * sys.C)).charpoly = ∏ i, (X - Polynomial.C (ν i)) := by
      rw [obsd_dual, complexify_transpose, charpoly_transpose, hK']
    refine ⟨K, -K'ᵀ, hK, hL, ?_⟩
    rw [charpoly_complexify_eq_map, charpoly_reindex,
      (separation_principle sys K (-K'ᵀ)).2.1,
      Polynomial.map_mul, ← charpoly_complexify_eq_map, ← charpoly_complexify_eq_map, hK, hL]

/-- Helper (l18:pro:hidden): the complex spectrum of a re-indexed real matrix is that of its
complexification before re-indexing. -/
theorem obsh_spectrum_reindex {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin k)
    (M : Matrix ι ι ℝ) :
    spectrum ℂ (complexify (Matrix.reindex e e M)) = spectrum ℂ (M.map fun x => (x : ℂ)) := by
  have h : complexify (Matrix.reindex e e M) =
      Matrix.reindexAlgEquiv ℂ ℂ e (M.map fun x => (x : ℂ)) := by
    ext i j
    rfl
  rw [h, AlgEquiv.spectrum_eq]

/-- Helper (l18:pro:hidden): `toℂ` of the closed-loop blocks. -/
theorem obsh_map_fromBlocks {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) :
    (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F).map (fun x => (x : ℂ)) =
      Matrix.fromBlocks (complexify A + complexify B * complexify J * complexify C) (complexify B *
          complexify H) (complexify G * complexify C)
        (complexify F) := by
  rw [Matrix.fromBlocks_map]
  simp only [← complexify_mul]
  congr 1
  ext i j
  simp [complexify]

/-- Helper (l18:pro:hidden): a left eigenvector `ηᵀA = sηᵀ` with `ηᵀB = 0` gives an eigenvalue
`s` of the closed loop. -/
theorem obsh_left {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) {η : Fin n → ℂ} {s : ℂ}
    (hη : η ≠ 0) (hA : η ᵥ* complexify A = s • η) (hB : η ᵥ* complexify B = 0) :
    s ∈ spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) := by
  rw [obsh_spectrum_reindex, obsh_map_fromBlocks]
  refine mem_spectrum_of_left_eigvec (η := Sum.elim η 0) (fun h => hη ?_) ?_
  · funext i
    simpa using congrFun h (Sum.inl i)
  · have h1 : η ᵥ* (complexify A + complexify B * complexify J * complexify C) = s • η := by
      rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hB, zero_vecMul, zero_vecMul, add_zero,
        hA]
    rw [vecMul_fromBlocks]
    funext x
    rcases x with i | i
    · simp [h1]
    · simp [← vecMul_vecMul, hB]

/-- Helper (l18:pro:hidden): an eigenvector `Aη = sη` with `Cη = 0` gives an eigenvalue `s` of the
closed loop. -/
theorem obsh_right {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) {η : Fin n → ℂ} {s : ℂ}
    (hη : η ≠ 0) (hA : complexify A *ᵥ η = s • η) (hC : complexify C *ᵥ η = 0) :
    s ∈ spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) := by
  rw [obsh_spectrum_reindex, obsh_map_fromBlocks]
  refine (mem_spectrum_iff_exists_eigenpair _ s).2 ⟨Sum.elim η 0, fun h => hη ?_, ?_⟩
  · funext i
    simpa using congrFun h (Sum.inl i)
  · have h1 : (complexify A + complexify B * complexify J * complexify C) *ᵥ η = s • η := by
      rw [add_mulVec, ← mulVec_mulVec, hC, mulVec_zero, add_zero, hA]
    rw [fromBlocks_mulVec]
    funext x
    rcases x with i | i
    · simp [h1]
    · simp [← mulVec_mulVec, hC]

/-- `l18:pro:hidden` Connect the plant to an arbitrary linear time-invariant controller
`ż = Fz + Gy`, `u = Hz + Jy`, `z ∈ ℝ^q`, `q ≥ 0`. Every uncontrollable mode of `(A, B)` and every
unobservable mode of `(A, C)` is an eigenvalue of the closed-loop matrix. In particular the plant
can
be stabilized by some LTI output feedback (closed-loop matrix Hurwitz) iff `(A, B)` is stabilizable
and `(A, C)` is detectable.
DECISION: the closed loop `ẋ = (A + BJC)x + BHz`, `ż = GCx + Fz` has matrix
`[A + BJC, BH; GC, F]` (`Matrix.fromBlocks`, re-indexed to `Fin (n + q)`); an uncontrollable
(unobservable) mode is an `s ∈ ℂ` at which the PBH rank test fails, `rank [sI - A, B] < n`
(`rank [sI - A; C] < n`) (approved `pbh-matrix`, `pbh-matrix-obs`; l15:cor:ctrbmodes,
l15:cor:obsvmodes). -/
private theorem hidden_modes_closed_loop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
      (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
      let Acl := Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F)
      (∀ s : ℂ, (Matrix.fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
          B)).rank < n →
        s ∈ spectrum ℂ (complexify Acl)) ∧
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
          C)).rank < n →
        s ∈ spectrum ℂ (complexify Acl)) ∧
    ((∃ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
        (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
        IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) ↔
      IsStabilizable A B ∧ IsDetectable A C) := by
  refine ⟨fun q F G H J => ⟨fun s hs => ?_, fun s hs => ?_⟩, ⟨?_, ?_⟩⟩
  · have h := mt (rank_pbh_iff A B s).2 hs.ne
    push Not at h
    obtain ⟨η, hA, hB, hη⟩ := h
    exact obsh_left A B C F G H J hη hA hB
  · rw [rank_fromRows_eq] at hs
    have h := mt (rank_pbh_iff Aᵀ Cᵀ s).2 hs.ne
    push Not at h
    obtain ⟨η, hA, hC, hη⟩ := h
    rw [complexify_transpose, vecMul_transpose] at hA hC
    exact obsh_right A B C F G H J hη hA hC
  · rintro ⟨q, F, G, H, J, hH⟩
    refine ⟨(isStabilizable_iff_forall_left_eigenvector A B).2 ?_,
      (isDetectable_iff_forall_eigenvector A C).2 ?_⟩
    · intro η hη μ hre hA hB
      exact absurd ((isHurwitz_iff_forall_mem_spectrum _).1 hH μ (obsh_left A B C F G H J hη hA
          hB)) (not_lt.2 hre)
    · intro η hη μ hre hA hC
      exact absurd ((isHurwitz_iff_forall_mem_spectrum _).1 hH μ (obsh_right A B C F G H J hη hA
          hC)) (not_lt.2 hre)
  · rintro ⟨hs, hd⟩
    obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_isHurwitz_add_mul A B).1 hs
    obtain ⟨K', hK'⟩ := (isStabilizable_iff_exists_isHurwitz_add_mul Aᵀ Cᵀ).1
      ((detectable_iff_stabilizable_transpose A C).1 hd)
    set L : Matrix (Fin n) (Fin p) ℝ := -K'ᵀ with hLd
    have hL : IsHurwitz (A - L * C) := by
      have h : A - L * C = (Aᵀ + Cᵀ * K')ᵀ := by
        rw [hLd, transpose_add, transpose_transpose, transpose_mul, transpose_transpose,
          Matrix.neg_mul, sub_neg_eq_add]
      rw [isHurwitz_iff_forall_mem_spectrum]
      intro μ hμ
      rw [h, spectrum_complexify_transpose] at hμ
      exact (isHurwitz_iff_forall_mem_spectrum _).1 hK' μ hμ
    refine ⟨n, A + B * K - L * C, L, K, 0, ?_⟩
    set M := Matrix.fromBlocks (A + B * (0 : Matrix (Fin m) (Fin p) ℝ) * C) (B * K) (L * C)
      (A + B * K - L * C) with hMd
    set N := Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C) with hNd
    set T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 1 1 with hTd
    set Ti : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-1) 1 with hTid
    have hTT : T * Ti = 1 := by
      rw [hTd, hTid, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1 <;> simp
    have hconj : Ti * M * T = N := by
      rw [hTd, hTid, hMd, hNd, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1 <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.neg_mul, add_zero, zero_add] <;> abel
    have hcp : M.charpoly = N.charpoly := by
      rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTT,
        Matrix.one_mul]
    have hspec : spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv M)) =
        spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv N)) := by
      ext μ
      simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complexify_eq_map,
          charpoly_reindex,
        hcp]
    rw [isHurwitz_iff_forall_mem_spectrum]
    intro μ hμ
    rw [hspec, (separation_principle ⟨A, B, C, 0⟩ K L).2.2.1] at hμ
    rcases hμ with hμ | hμ
    · exact (isHurwitz_iff_forall_mem_spectrum _).1 hK μ hμ
    · exact (isHurwitz_iff_forall_mem_spectrum _).1 hL μ hμ

end S29

/-! ## From `LinearSystemsBook/Ch18.lean` (the chapter file's own proofs) -/

section PartsA

open Matrix intervalIntegral Filter Topology
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 18 results, one theorem per part (observers, error dynamics, observer
eigenvalue placement, Ackermann's formula for observers)

Each theorem below is one part of one of George's results above (the error dynamics of the
Luenberger observer, Proposition 18.1; observer eigenvalue placement, Theorem 18.1; Ackermann's
formula for observers, Corollary 18.1), stated as he states it and proved from it. The state
observer (Definition 18.1, George's `observer_spec`) is the unfolding of `IsStateObserver` and
gets no theorem here; the Luenberger observer (Definition 18.2) is the single statement
`isTrajectoryOn_luenberger_iff`, and the error formula `e(t) = e^{(A - LC)t}e(0)` of
Proposition 18.1 is George's `luenberger_error_eq_expm`.

Conventions: "observable" without a horizon is `∀ T, 0 < T → ObservableOn A C T`; the
Luenberger observer with gain `L` is the system `x̂' = (A - LC)x̂ + [B L](u, y)`
(`Matrix.fromCols B L`, input `Sum.elim (u t) (y t)`); the Euclidean norm `‖v‖₂` is
`lpNorm ℝ 2 v`; a single output `cᵀ` is the row `c : Matrix (Fin 1) (Fin n) ℝ`, and `e_n` is
`ccfB 1`. -/

/-! ### Error dynamics of the Luenberger observer (Proposition 18.1) -/

-- The estimation error obeys ė = (A - LC)e
/-- For the Luenberger observer `sys.observer L` driven by an input `u` and the
output `y = Cx + Du` of a plant trajectory `x` (both trajectories on `[0, ∞)`,
`ContinuousSystem.IsTrajectoryOn`), the estimation error `e = x̂ - x` satisfies
`ė(t) = (A - LC)e(t)` at every `t ≥ 0` (a right derivative at `0`), whatever `u` and `x` are.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.1. -/
@[blueprint "thm:luenberger-error-hasDerivWithinAt"
  (title := "Error dynamics of the Luenberger observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and
    $L \in \mathbb{R}^{n\times p}$. Let
    $u : \mathbb{R} \to \mathbb{R}^m$, let $x$ solve $\dot x = Ax + Bu$ on $[0, \infty)$, and let
    $\hat x$ solve the Luenberger observer
    \[
    \dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du) , \qquad y = Cx + Du ,
    \]
    on $[0, \infty)$ (\cref{def:continuousLTV-forcedBy}). Then the estimation error
    $e = \hat x - x$ satisfies, at every $t \ge 0$ (a right derivative at $t = 0$),
    \[
    \dot e(t) = (A - LC)\,e(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.1.
  -/)
  (proof := /-- Subtracting the plant equation from the observer equation gives
    $\dot{\hat x} - \dot x = A\hat x + Bu + LC(x - \hat x) - Ax - Bu = (A - LC)(\hat x - x)$, so $e$
    is a trajectory of $\dot e = (A - LC)e$ (\cref{lem:isTrajectoryOn-luenberger-error}). The input
    $u$ no longer appears, and the right-hand side is continuous along $e$, so the equation holds
    at every $t \ge 0$, also where $u$ jumps
    (\cref{lem:continuousLTI-isTrajectoryOn-hasDerivWithinAt}). -/)]
theorem luenberger_error_hasDerivWithinAt {sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ}
    {L : Matrix (Fin n) (Fin p) ℝ}
    {u : ℝ → Fin m → ℝ} {x xh : ℝ → Fin n → ℝ}
    (hx : (sys.forcedBy u).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (u t) (sys.outputMap u t (x t))).IsTrajectoryOn xh (Set.Ici 0)) :
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => xh s - x s) ((sys.A - L * sys.C) *ᵥ (xh t - x t))
      (Set.Ici 0) t :=
  ((luenberger_error_dynamics sys L).1 u x xh hx hxh).1

-- The Luenberger observer is a state observer iff A - LC is Hurwitz
/-- The Luenberger observer `sys.observer L`, `x̂' = (A - LC)x̂ + (B - LD)u + Ly`, is a state
observer for `sys`, `ẋ = Ax + Bu`, `y = Cx + Du` (`IsStateObserver`), iff `A - LC` is Hurwitz.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.1. -/
@[blueprint "thm:isStateObserver-luenberger-iff-isHurwitz"
  (title := "The Luenberger observer converges iff $A - LC$ is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and
    $L \in \mathbb{R}^{n\times p}$. The Luenberger observer
    \[
    \dot{\hat x} = (A - LC)\hat x + \begin{bmatrix} B - LD & L \end{bmatrix}
    \begin{bmatrix} u \\ y \end{bmatrix}
    \]
    is a state observer for $\dot x = Ax + Bu$, $y = Cx + Du$ (\cref{def:isStateObserver}) if and
    only if $A - LC$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.1.
  -/)
  (proof := /-- By \cref{thm:luenberger-error-eq-expm} every estimation error is
    $e(t) = e^{(A - LC)t}e(0)$, $t \ge 0$. If $A - LC$ is Hurwitz, $e^{(A - LC)t} \to 0$
    (\cref{thm:isHurwitz-iff-tendsto-exp}), so $e(t) \to 0$ for every $e(0)$, and
    $\lVert e(t)\rVert_2 \to 0$. Conversely, take $u = 0$, $x = 0$ and, for any $v \in
    \mathbb{R}^n$, $\hat x(t) = e^{(A - LC)t}v$, which solves the observer equation with $y = 0$.
    The observer property gives $e^{(A - LC)t}v \to 0$ for every $v$; applied to the standard
    basis vectors this is $e^{(A - LC)t} \to 0$, so $A - LC$ is Hurwitz
    (\cref{thm:isHurwitz-iff-tendsto-exp}). -/)]
theorem isStateObserver_luenberger_iff_isHurwitz
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    IsStateObserver sys (sys.observer L) ↔ IsHurwitz (sys.A - L * sys.C) :=
  (luenberger_error_dynamics sys L).2

/-! ### Observer eigenvalue placement (Theorem 18.1) -/

-- Observable iff every monic real degree-n polynomial is an observer characteristic polynomial
/-- `(A, C)` is observable (`ObservableOn` on `[0, T]` for every `T > 0`) iff for every monic
real polynomial `χ_d` of degree `n` some real gain `L` has `det(λI - A + LC) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.1. -/
@[blueprint "thm:observableOn-iff-forall-monic-exists-charpoly-sub-mul-eq"
  (title := "Observer eigenvalue placement: characteristic polynomials")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. The
    system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ for every $T > 0$
    (\cref{def:observableOn}) if and only if for every monic polynomial $\chi_d$ of degree $n$
    with real coefficients there is a real gain $L \in \mathbb{R}^{n\times p}$ with
    \[
    \det(\lambda I - A + LC) = \chi_d(\lambda) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.1, (i) $\Leftrightarrow$ (ii).
  -/)
  (proof := /-- By duality (\cref{thm:observableOn-iff-controllableOn}), $(A, C)$ is observable
    on every $[0, T]$ iff $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is controllable on every $[0, T]$,
    which by \cref{thm:controllableOn-iff-forall-monic-exists-charpoly-eq} holds iff every monic
    real $\chi_d$ of degree $n$ is $\det(\lambda I - A^{\mathsf{T}} - C^{\mathsf{T}}K)$ for some
    $K \in \mathbb{R}^{p\times n}$. The substitution $L = -K^{\mathsf{T}}$ is a bijection between
    gains, and $(A^{\mathsf{T}} + C^{\mathsf{T}}K)^{\mathsf{T}} = A + K^{\mathsf{T}}C = A - LC$;
    a matrix and its transpose have the same characteristic polynomial. -/)]
theorem observableOn_iff_forall_monic_exists_charpoly_sub_mul_eq
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd :=
  (observer_eigenvalue_placement A C).1

-- Observable iff every conjugate-closed eigenvalue list is placeable for A - LC
/-- `(A, C)` is observable (`ObservableOn` on `[0, T]` for every `T > 0`) iff for every
conjugate-closed list `μ₁, …, μₙ` of complex numbers (`IsConjClosed`) some real gain `L` gives
`A - LC` exactly these eigenvalues, counted with multiplicity: the characteristic polynomial of
`A - LC`, read over `ℂ` (`complexify`), is `∏ᵢ (λ - μᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.1. -/
@[blueprint "thm:observableOn-iff-forall-isConjClosed-exists-charpoly-sub-mul-eq-prod"
  (title := "Observer eigenvalue placement: eigenvalue lists")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. The
    system $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ for every $T > 0$
    (\cref{def:observableOn}) if and only if for every conjugate-closed list
    $\mu_1, \dots, \mu_n \in \mathbb{C}$ (\cref{def:isConjClosed}) there is a real gain
    $L \in \mathbb{R}^{n\times p}$ with
    \[
    \det\bigl(\lambda I - (A - LC)\bigr) = \prod_{i=1}^n (\lambda - \mu_i) ,
    \]
    $A - LC$ read as a complex matrix (\cref{def:matrix-complexify}); that is, the eigenvalues of
    $A - LC$, counted with multiplicity, are $\mu_1, \dots, \mu_n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.1, (i) $\Leftrightarrow$ (iii).
  -/)
  (proof := /-- By duality (\cref{thm:observableOn-iff-controllableOn}), $(A, C)$ is observable
    on every $[0, T]$ iff $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is controllable on every $[0, T]$,
    which by \cref{thm:controllableOn-iff-forall-isConjClosed-exists-charpoly-eq-prod} holds iff
    every conjugate-closed list is the spectrum, with multiplicity, of
    $A^{\mathsf{T}} + C^{\mathsf{T}}K$ for some $K$. With $L = -K^{\mathsf{T}}$,
    $A - LC = (A^{\mathsf{T}} + C^{\mathsf{T}}K)^{\mathsf{T}}$, and transposition commutes with
    reading a real matrix over $\mathbb{C}$ and preserves the characteristic polynomial. -/)]
theorem observableOn_iff_forall_isConjClosed_exists_charpoly_sub_mul_eq_prod
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ L : Matrix (Fin n) (Fin p) ℝ,
        (complexify (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (μ i)) :=
  (observer_eigenvalue_placement A C).2.1

-- An observable pair has observers with any exponential error decay rate
/-- If `(A, C)` is observable (`ObservableOn` on `[0, T]` for every `T > 0`), then for every
`μ > 0` there are a gain `L` and a constant `M` with `‖e^{(A - LC)t}e₀‖₂ ≤ Me^{-μt}‖e₀‖₂` for all
`e₀` and `t ≥ 0`: by Proposition 18.1 this bounds the estimation error `e(t) = e^{(A - LC)t}e(0)`
of the Luenberger observer with gain `L`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.1. -/
@[blueprint "thm:exists-lpNorm-two-exp-sub-mul-mulVec-le-of-observableOn"
  (title := "Observers with prescribed error decay rate")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, with
    $\dot x = Ax$, $y = Cx$ observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}).
    Then for every $\mu > 0$ there are $L \in \mathbb{R}^{n\times p}$ and $M \in \mathbb{R}$ such
    that
    \[
    \bigl\lVert e^{(A - LC)t}e_0\bigr\rVert_2 \le M e^{-\mu t}\lVert e_0\rVert_2
    \qquad \text{for all } e_0 \in \mathbb{R}^n,\ t \ge 0 .
    \]
    By \cref{thm:luenberger-error-eq-expm}, the estimation error of the Luenberger observer with
    gain $L$ thus satisfies $\lVert e(t)\rVert_2 \le Me^{-\mu t}\lVert e(0)\rVert_2$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.1 (final claim).
  -/)
  (proof := /-- By \cref{thm:observableOn-iff-forall-monic-exists-charpoly-sub-mul-eq} some $L$
    has $\det(\lambda I - A + LC) = (\lambda + \mu + 1)^n$. If $n = 0$ the bound holds with
    $M = 0$. Otherwise the spectrum of $A - LC$ is $\{-(\mu + 1)\}$, so the largest real part of
    an eigenvalue is $-(\mu + 1)$, and \cref{thm:exists-poly-opNorm-two-exp-smul-le} gives a
    polynomial $q$ with $\lVert e^{(A - LC)t}\rVert_2 \le q(t)e^{-(\mu + 1)t}$ for $t \ge 0$.
    Since $q(t)e^{-t}$ is bounded on $[0, \infty)$, say by $M$,
    $\lVert e^{(A - LC)t}\rVert_2 \le Me^{-\mu t}$, and
    $\lVert e^{(A - LC)t}e_0\rVert_2 \le \lVert e^{(A - LC)t}\rVert_2\lVert e_0\rVert_2$. -/)]
theorem exists_lpNorm_two_exp_sub_mul_mulVec_le_of_observableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ho : ∀ T, 0 < T → ObservableOn A C T) (μ : ℝ) (hμ : 0 < μ) :
    ∃ (L : Matrix (Fin n) (Fin p) ℝ) (M : ℝ), ∀ (e₀ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
      lpNorm ℝ 2 (NormedSpace.exp ((t : ℝ) • (A - L * C)) *ᵥ e₀) ≤
        M * Real.exp (-μ * t) * lpNorm ℝ 2 e₀ :=
  (observer_eigenvalue_placement A C).2.2 ho μ hμ

/-! ### Ackermann's formula for observers (Corollary 18.1) -/

-- Ackermann's formula places the observer eigenvalues
/-- Let `(A, c)` be observable on every `[0, T]`, with a single output (`c` a row,
`Matrix (Fin 1) (Fin n) ℝ`, the book's `cᵀ`), and `χ_d` monic of degree `n`. The gain
`L = χ_d(A)𝒪⁻¹e_n`, with `𝒪` the observability matrix of `(A, c)` and `e_n = ccfB 1`, gives
`det(λI - A + Lc) = χ_d(λ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.1. -/
@[blueprint "thm:observer-ackermann-charpoly-eq"
  (title := "Ackermann's formula for observers")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $c \in \mathbb{R}^{1\times n}$, with
    $\dot x = Ax$, $y = cx$ observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}),
    and let $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$. Let
    $\mathcal{O} = \begin{bmatrix} c \\ cA \\ \vdots \\ cA^{n-1} \end{bmatrix}$
    (\cref{def:observabilityMatrix}), $e_n = (0, \dots, 0, 1)^{\mathsf{T}}$
    (\cref{def:ccfB} with $\beta_0 = 1$), and
    \[
    L = \chi_d(A)\,\mathcal{O}^{-1}e_n \in \mathbb{R}^{n\times 1} .
    \]
    Then $\det(\lambda I - A + Lc) = \chi_d(\lambda)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.1 (the book's $c^{\mathsf{T}}$ is $c$ here).
  -/)
  (proof := /-- By duality (\cref{thm:observableOn-iff-controllableOn}),
    $(A^{\mathsf{T}}, c^{\mathsf{T}})$ is controllable on every $[0, T]$, and its
    controllability matrix is $\mathcal{C} = \mathcal{O}^{\mathsf{T}}$. Ackermann's formula
    (\cref{thm:ackermann-charpoly-eq}) gives $k = -e_n^{\mathsf{T}}\mathcal{C}^{-1}
    \chi_d(A^{\mathsf{T}})$ with $\det(\lambda I - A^{\mathsf{T}} - c^{\mathsf{T}}k) =
    \chi_d(\lambda)$. Since $\chi_d(A^{\mathsf{T}}) = \chi_d(A)^{\mathsf{T}}$ and
    $(\mathcal{O}^{\mathsf{T}})^{-1} = (\mathcal{O}^{-1})^{\mathsf{T}}$,
    $-k^{\mathsf{T}} = \chi_d(A)\mathcal{O}^{-1}e_n = L$, and
    $A - Lc = (A^{\mathsf{T}} + c^{\mathsf{T}}k)^{\mathsf{T}}$ has the same characteristic
    polynomial. -/)]
theorem observer_ackermann_charpoly_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Matrix (Fin 1) (Fin n) ℝ) (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X])
    (hm : χd.Monic) (hd : χd.natDegree = n) :
    let 𝒪 := (observabilityMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    (A - L * c).charpoly = χd :=
  (observer_ackermann A c ho χd hm hd).1

-- Ackermann's observer gain is the only one
/-- In the setting of `observer_ackermann_charpoly_eq`, every gain `L'` with
`det(λI - A + L'c) = χ_d(λ)` is Ackermann's observer gain `L = χ_d(A)𝒪⁻¹e_n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.1. -/
@[blueprint "thm:observer-ackermann-unique"
  (title := "Ackermann's observer gain is unique")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $c \in \mathbb{R}^{1\times n}$, with
    $\dot x = Ax$, $y = cx$ observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}),
    and let $\chi_d \in \mathbb{R}[\lambda]$ be monic of degree $n$. Let
    $\mathcal{O} = \begin{bmatrix} c \\ cA \\ \vdots \\ cA^{n-1} \end{bmatrix}$
    (\cref{def:observabilityMatrix}), $e_n = (0, \dots, 0, 1)^{\mathsf{T}}$
    (\cref{def:ccfB} with $\beta_0 = 1$) and $L = \chi_d(A)\,\mathcal{O}^{-1}e_n$. If
    $L' \in \mathbb{R}^{n\times 1}$ satisfies $\det(\lambda I - A + L'c) = \chi_d(\lambda)$, then
    $L' = L$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.1 (the book's $c^{\mathsf{T}}$ is $c$ here).
  -/)
  (proof := /-- Since $A - L'c = (A^{\mathsf{T}} + c^{\mathsf{T}}(-L'^{\mathsf{T}}))^{\mathsf{T}}$,
    the row $-L'^{\mathsf{T}}$ places $\chi_d$ for the controllable pair
    $(A^{\mathsf{T}}, c^{\mathsf{T}})$ (\cref{thm:observableOn-iff-controllableOn}). By
    \cref{thm:ackermann-unique} it is Ackermann's gain $k$ of that pair, and
    $L' = -k^{\mathsf{T}} = L$ as in \cref{thm:observer-ackermann-charpoly-eq}. -/)]
theorem observer_ackermann_unique (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Matrix (Fin 1) (Fin n) ℝ) (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X])
    (hm : χd.Monic) (hd : χd.natDegree = n) :
    let 𝒪 := (observabilityMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * c).charpoly = χd → L' = L :=
  (observer_ackermann A c ho χd hm hd).2

/-- **A characteristic polynomial determines the single-output observer gain.** If `(A, c)` is
observable (`rank [c; cA; ⋯; cAⁿ⁻¹] = n`) and `det(λI - A + L'c) = det(λI - A + Lc)`, then
`L' = L`: a single-output observer gain is fixed by the eigenvalues (with multiplicity) it places.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.5. -/
@[blueprint "thm:eq-of-charpoly-sub-mul-eq"
  (title := "A characteristic polynomial determines the observer gain")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $c \in \mathbb{R}^{1\times n}$ with
    $\operatorname{rank}[c;\ cA;\ \cdots;\ cA^{n-1}] = n$ (\cref{def:observabilityMatrix}), and
    let $L, L' \in \mathbb{R}^{n\times 1}$. If $\det(\lambda I - A + L'c) =
    \det(\lambda I - A + Lc)$, then $L' = L$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.5.
  -/)
  (proof := /-- The rank condition is observability on every interval. With
    $\chi_d = \det(\lambda I - A + Lc)$, monic of degree $n$, both $L$ and $L'$ equal Ackermann's
    observer gain (\cref{thm:observer-ackermann-unique}). -/)]
theorem eq_of_charpoly_sub_mul_eq (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (ho : (observabilityMatrix A c).rank = n) {L L' : Matrix (Fin n) (Fin 1) ℝ}
    (h : (A - L' * c).charpoly = (A - L * c).charpoly) : L' = L := by
  have hu := observer_ackermann_unique A c (fun T hT => (observableOn_iff_rank A c hT).2 ho)
    (A - L * c).charpoly (charpoly_monic _) (charpoly_natDegree_eq_dim _ |>.trans (by simp))
  exact (hu L' h).trans (hu L rfl).symm

end PartsA

end PartsA

section PartsB

open Matrix intervalIntegral Filter Topology
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsB

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 18 results, one theorem per part (observers and detectability, Gramian
observer gains)

Each theorem below is one part of one of George's results above (observers and detectability,
Theorem 18.2; the Gramian observer gain, Theorem 18.3; the Gramian observer gain for
time-varying systems, Theorem 18.4), stated as he states it and proved from it. Parts that
George's helpers already state at least as generally get no theorem here: the spectrum
splitting `σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)` of Theorem 18.2 is `obsd_spectrum`; the two
forms of `W̄_o(t)`, its symmetry and its derivative in Theorem 18.4 are `obsl_W_eq`,
`obsl_W_symm` and `obsl_hasDerivAt` (stated for every `t`). Parts that are instances of Mathlib
facts get no theorem either: `E ≥ 0` in Theorem 18.4 is `Matrix.posSemidef_conjTranspose_mul_self`
(for `C(t - T)Φ(t - T, t)`), and `-eᵀ(CᵀC + E)e ≤ 0` in Theorem 18.3 is
`Matrix.PosSemidef.dotProduct_mulVec_nonneg` for `CᵀC + E`, positive semidefinite by
`Matrix.posSemidef_conjTranspose_mul_self` (for `C` and `Ce^{-AT}`) and `Matrix.PosSemidef.add`.
Corollary 18.2 (`weightedObsSlidingGramian_observer_gain`) is a single statement.

Conventions: "observable" without a horizon is `∀ T, 0 < T → ObservableOn A C T`; `P` is a
basis matrix of the observability decomposition (`IsObsvBasis`; `x = Pz`), `r = rank 𝒪`,
`A₁₁` and `A₂₂` are the diagonal blocks of `P⁻¹AP` on the index ranges `0, …, r - 1` and
`r, …, n - 1` (`blk`, `idxSet`), `C₁` the first `r` columns of `CP` (`colsOf`) and `L₁` the
first `r` rows of `P⁻¹L` (`rowsOf`); spectra are complex (`complexify`); the Euclidean norm
`‖v‖₂` is `lpNorm ℝ 2 v`. -/

/-! ### Observers and detectability (Theorem 18.2) -/

-- The observable block can be given any conjugate-closed spectrum
/-- In the coordinates of an observability decomposition (`IsObsvBasis`, `r = rank 𝒪`,
`A₁₁`, `C₁` as above), every conjugate-closed list `μ` of `r` complex numbers (`IsConjClosed`)
is placed, with multiplicity, as the eigenvalues of `A₁₁ - L₁C₁` by some output injection gain
`L ∈ ℝ^{n×p}`: `det(λI - (A₁₁ - L₁C₁)) = ∏ᵢ (λ - μᵢ)`, `L₁` the first `r` rows of `P⁻¹L`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.2. -/
@[blueprint "thm:exists-charpoly-A11-sub-mul-C1-eq-prod-of-isObsvBasis"
  (title := "Detectability: placing the eigenvalues of the observable block")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $r = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - r$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}). With $I = \{0, \dots, r-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $C_1 = (CP)_{:,I}$ (\cref{def:colsOf}). Then for every conjugate-closed list
    $\mu_1, \dots, \mu_r \in \mathbb{C}$ (\cref{def:isConjClosed}) there is
    $L \in \mathbb{R}^{n\times p}$ such that, with $L_1 = (P^{-1}L)_{I,:}$ (\cref{def:rowsOf}),
    \[
    \det\bigl(\lambda I - (A_{11} - L_1C_1)\bigr) = \prod_{i=1}^{r} (\lambda - \mu_i) ,
    \]
    the characteristic polynomial taken over $\mathbb{C}$ (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.2.
  -/)
  (proof := /-- The pair $(A_{11}, C_1)$ is observable (Theorem~15.2, in the form valid for
    every $0 \le r \le n$), so $(A_{11}^{\mathsf{T}}, C_1^{\mathsf{T}})$ is controllable.
    Eigenvalue placement for controllable pairs
    (\cref{thm:controllableOn-iff-forall-isConjClosed-exists-charpoly-eq-prod}) gives
    $K \in \mathbb{R}^{p\times r}$ with
    $\det(\lambda I - (A_{11}^{\mathsf{T}} + C_1^{\mathsf{T}} K)) = \prod_i (\lambda - \mu_i)$.
    Let $L = P\begin{bmatrix}-K^{\mathsf{T}} \\ 0\end{bmatrix}$; then $L_1 = -K^{\mathsf{T}}$
    and $A_{11} - L_1C_1 = (A_{11}^{\mathsf{T}} + C_1^{\mathsf{T}} K)^{\mathsf{T}}$, which has
    the same characteristic polynomial. -/)]
theorem exists_charpoly_A₁₁_sub_mul_C₁_eq_prod_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let r := (observabilityMatrix A C).rank
    let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
    let C₁ := colsOf (idxSet 0 r) (C * P)
    ∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
      ∃ L : Matrix (Fin n) (Fin p) ℝ,
        (complexify (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
          ∏ i, (X - Polynomial.C (μ i)) :=
  ((observer_detectable_decomposition A C).1 P hP).2.1

-- Output injection cannot move the unobservable modes
/-- In the coordinates of an observability decomposition (`IsObsvBasis`, `r = rank 𝒪`, `A₂₂`
as above), for every `L ∈ ℝ^{n×p}` the unobservable modes are eigenvalues of `A - LC`:
`σ(A₂₂) ⊆ σ(A - LC)`. Unlike `spectrum_blk_subset_spectrum_injection` (Ch. 15), it holds for
every `0 ≤ r ≤ n`, with no hypothesis `0 < r < n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.2. -/
@[blueprint "thm:spectrum-blk-subset-spectrum-sub-mul-of-isObsvBasis"
  (title := "Detectability: the unobservable modes are the same for every gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $r = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}), and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - r$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}). With $J = \{r, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Then for every
    $L \in \mathbb{R}^{n\times p}$, the spectra taken over $\mathbb{C}$
    (\cref{def:matrix-complexify}),
    \[
    \sigma(A_{22}) \subseteq \sigma(A - LC) .
    \]
    This holds for every $0 \le r \le n$; compare \cref{thm:spectrum-blk-subset-spectrum-injection}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.2.
  -/)
  (proof := /-- By \cref{thm:obsd-spectrum},
    $\sigma(A - LC) = \sigma(A_{11} - L_1C_1) \cup \sigma(A_{22})$, which contains
    $\sigma(A_{22})$. -/)]
theorem spectrum_blk_subset_spectrum_sub_mul_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let r := (observabilityMatrix A C).rank
    let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
    ∀ L : Matrix (Fin n) (Fin p) ℝ,
      spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A - L * C)) :=
  ((observer_detectable_decomposition A C).1 P hP).2.2

-- Some output injection is stabilizing iff the pair is detectable
/-- Some gain `L ∈ ℝ^{n×p}` makes `A - LC` Hurwitz (`IsHurwitz`) iff `(A, C)` is detectable
(`IsDetectable`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.2. -/
@[blueprint "thm:exists-isHurwitz-sub-mul-iff-isDetectable"
  (title := "Observers and detectability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$.
    There is a gain $L \in \mathbb{R}^{n\times p}$ such that
    \[
    A - LC \quad\text{is Hurwitz (\cref{def:stability-isHurwitz})}
    \]
    if and only if $(A, C)$ is detectable (\cref{def:isDetectable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.2.
  -/)
  (proof := /-- ($\Rightarrow$) Let $A - LC$ be Hurwitz. If $\eta \ne 0$ satisfied
    $A\eta = \mu\eta$ and $C\eta = 0$ with $\operatorname{Re}\mu \ge 0$, then
    $(A - LC)\eta = \mu\eta$, so $\mu$ would be an eigenvalue of $A - LC$ with
    $\operatorname{Re}\mu \ge 0$ (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). Hence $(A, C)$
    is detectable by the eigenvector test \cref{thm:isDetectable-iff-forall-eigenvector}.

    ($\Leftarrow$) Take a basis matrix $P$ of the observability decomposition
    (\cref{def:isObsvBasis}). By
    \cref{thm:exists-charpoly-A11-sub-mul-C1-eq-prod-of-isObsvBasis} there is $L$ with every
    eigenvalue of $A_{11} - L_1C_1$ equal to $-1$. By \cref{thm:obsd-spectrum},
    $\sigma(A - LC) = \sigma(A_{11} - L_1C_1) \cup \sigma(A_{22})$, and every eigenvalue of
    $A_{22}$ has negative real part because $(A, C)$ is detectable. So $A - LC$ is Hurwitz
    (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). -/)]
theorem exists_isHurwitz_sub_mul_iff_isDetectable (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∃ L : Matrix (Fin n) (Fin p) ℝ, IsHurwitz (A - L * C)) ↔ IsDetectable A C :=
  (observer_detectable_decomposition A C).2

/-! ### The Gramian observer gain (Theorem 18.3) -/

-- The two forms of the Gramian of (-A, C)
/-- If `(A, C)` is observable on every horizon (`ObservableOn`) and `T > 0`, the Gramian
`W̄_{o,T} = ∫₀ᵀ e^{-Aᵀτ}CᵀCe^{-Aτ} dτ`, the observability Gramian of `(-A, C)`
(`obsGramian (-A) C T`), equals `e^{-AᵀT}W_o(0, T)e^{-AT}`, with `W_o(0, T) = obsGramian A C T`.
(The identity does not use observability.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.3. -/
@[blueprint "thm:obsGramian-neg-eq-transpose-mul-obsGramian-mul"
  (title := "The two forms of the Gramian of the time-reversed pair")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $(A, C)$ be observable on $[0, T']$ for every $T' > 0$ (\cref{def:observableOn}), and let
    $T > 0$. Then the observability Gramian of $(-A, C)$ on $[0, T]$ (\cref{def:obsGramian}),
    \[
    \bar W_{o,T} = \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau ,
    \]
    satisfies
    \[
    \bar W_{o,T} = \bigl(e^{-AT}\bigr)^{\mathsf{T}}\,W_o(0, T)\,e^{-AT} ,
    \]
    where $W_o(0, T)$ is the observability Gramian of $(A, C)$ on $[0, T]$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.3.
  -/)
  (proof := /-- Substituting $\tau = T - t$,
    \[
    \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau
    = \int_0^T e^{-A^{\mathsf{T}}(T - t)}C^{\mathsf{T}} Ce^{-A(T - t)}\,dt
    = e^{-A^{\mathsf{T}} T}\Bigl[\int_0^T e^{A^{\mathsf{T}} t}C^{\mathsf{T}} Ce^{At}\,dt\Bigr]
    e^{-AT} ,
    \]
    since $e^{-A(T - t)} = e^{At}e^{-AT}$ (the exponents commute) and the constant factors
    come out of the integral. -/)]
theorem obsGramian_neg_eq_transpose_mul_obsGramian_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ)
    (hT : 0 < T) :
    obsGramian (-A) C T =
      (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ * obsGramian A C T *
        NormedSpace.exp ((T : ℝ) • (-A)) :=
  (observer_gramian_gain A C ho T hT).1

-- The Gramian of (-A, C) is positive definite
/-- If `(A, C)` is observable on every horizon (`ObservableOn`) and `T > 0`, the Gramian
`W̄_{o,T} = ∫₀ᵀ e^{-Aᵀτ}CᵀCe^{-Aτ} dτ`, the observability Gramian of `(-A, C)`
(`obsGramian (-A) C T`), is symmetric positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.3. -/
@[blueprint "thm:posDef-obsGramian-neg"
  (title := "The observability Gramian of the time-reversed pair is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $(A, C)$ be observable on $[0, T']$ for every $T' > 0$ (\cref{def:observableOn}), and let
    $T > 0$. Then
    \[
    \bar W_{o,T} = \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau ,
    \]
    the observability Gramian of $(-A, C)$ on $[0, T]$ (\cref{def:obsGramian}), is symmetric
    positive definite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.3.
  -/)
  (proof := /-- By \cref{thm:obsGramian-neg-eq-transpose-mul-obsGramian-mul},
    $\bar W_{o,T} = S^{\mathsf{T}} W_o(0, T)S$ with $S = e^{-AT}$, invertible with inverse
    $e^{AT}$. $W_o(0, T)$ is positive definite because $(A, C)$ is observable on $[0, T]$
    (\cref{thm:observableOn-iff-obsGramian-posDef}), and for $x \ne 0$,
    $x^{\mathsf{T}} S^{\mathsf{T}} W_o(0, T)Sx = (Sx)^{\mathsf{T}} W_o(0, T)(Sx) > 0$. -/)]
theorem posDef_obsGramian_neg (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ) (hT : 0 < T) :
    (obsGramian (-A) C T).PosDef :=
  (observer_gramian_gain A C ho T hT).2.1

-- The Lyapunov identity of the Gramian of (-A, C)
/-- If `(A, C)` is observable on every horizon and `T > 0`, the Gramian
`W̄_{o,T} = ∫₀ᵀ e^{-Aᵀτ}CᵀCe^{-Aτ} dτ` (`obsGramian (-A) C T`) satisfies
`AᵀW̄_{o,T} + W̄_{o,T}A = CᵀC - e^{-AᵀT}CᵀCe^{-AT}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.3. -/
@[blueprint "thm:lyap-obsGramian-neg"
  (title := "The Lyapunov identity of the observability Gramian of the time-reversed pair")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $(A, C)$ be observable on $[0, T']$ for every $T' > 0$ (\cref{def:observableOn}), let
    $T > 0$, and let
    $\bar W_{o,T} = \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau$ be the
    observability Gramian of $(-A, C)$ on $[0, T]$ (\cref{def:obsGramian}). Then
    \[
    A^{\mathsf{T}}\bar W_{o,T} + \bar W_{o,T}A = C^{\mathsf{T}} C -
    \bigl(e^{-AT}\bigr)^{\mathsf{T}} C^{\mathsf{T}} Ce^{-AT} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.3.
  -/)
  (proof := /-- Put $F(\tau) = e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}$. Then
    $F'(\tau) = -A^{\mathsf{T}} F(\tau) - F(\tau)A$, so integrating from $0$ to $T$ gives
    $F(T) - F(0) = -A^{\mathsf{T}}\bar W_{o,T} - \bar W_{o,T}A$. Since $F(0) = C^{\mathsf{T}} C$
    and $F(T) = e^{-A^{\mathsf{T}} T}C^{\mathsf{T}} Ce^{-AT}$, this rearranges to the
    identity. -/)]
theorem lyap_obsGramian_neg (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ) (hT : 0 < T) :
    let W := obsGramian (-A) C T
    Aᵀ * W + W * A =
      Cᵀ * C - (NormedSpace.exp ((T : ℝ) • (-A)))ᵀ * Cᵀ * C * NormedSpace.exp ((T : ℝ) • (-A)) := by
  intro W
  exact (observer_gramian_gain A C ho T hT).2.2.1

-- The Gramian observer gain makes A - LC Hurwitz
/-- If `(A, C)` is observable on every horizon and `T > 0`, the observer gain
`L = W̄_{o,T}⁻¹Cᵀ`, where `W̄_{o,T} = ∫₀ᵀ e^{-Aᵀτ}CᵀCe^{-Aτ} dτ` (`obsGramian (-A) C T`), makes
`A - LC` Hurwitz (`IsHurwitz`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.3. -/
@[blueprint "thm:isHurwitz-obsGramian-observer"
  (title := "Gramian observer gain")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $(A, C)$ be observable on $[0, T']$ for every $T' > 0$ (\cref{def:observableOn}), let
    $T > 0$, and let
    $\bar W_{o,T} = \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau$ be the
    observability Gramian of $(-A, C)$ on $[0, T]$ (\cref{def:obsGramian}). Then the observer
    gain
    \[
    L = \bar W_{o,T}^{-1}C^{\mathsf{T}}
    \]
    makes $A - LC$ Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.3.
  -/)
  (proof := /-- Put $E = e^{-A^{\mathsf{T}} T}C^{\mathsf{T}} Ce^{-AT} \ge 0$. Since
    $\bar W_{o,T}$ is symmetric and invertible (\cref{thm:posDef-obsGramian-neg}),
    $\bar W_{o,T}L = C^{\mathsf{T}}$ and $L^{\mathsf{T}}\bar W_{o,T} = C$, so
    \cref{thm:lyap-obsGramian-neg} becomes
    \[
    (A - LC)^{\mathsf{T}}\bar W_{o,T} + \bar W_{o,T}(A - LC) = -(C^{\mathsf{T}} C + E) .
    \]
    Let $(A - LC)v = \lambda v$ with $v \in \mathbb{C}^n$ nonzero. Taking the form of both
    sides at $v$ gives
    $2\operatorname{Re}(\lambda)\,v^*\bar W_{o,T}v = -\lVert Cv\rVert_2^2
    - \lVert Ce^{-AT}v\rVert_2^2 \le 0$, and $v^*\bar W_{o,T}v > 0$, so
    $\operatorname{Re}\lambda \le 0$. If $\operatorname{Re}\lambda = 0$, then $Cv = 0$, so
    $Av = (A - LC)v = \lambda v$ with $Cv = 0$: by the eigenvector test
    (\cref{thm:not-observableOn-iff-exists-eigenvector}) $(A, C)$ would not be observable. So
    every eigenvalue of $A - LC$ has negative real part. -/)]
theorem isHurwitz_obsGramian_observer (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ)
    (hT : 0 < T) :
    let L := (obsGramian (-A) C T)⁻¹ * Cᵀ
    IsHurwitz (A - L * C) := by
  intro L
  exact (observer_gramian_gain A C ho T hT).2.2.2.1

-- The Gramian Lyapunov function along the error dynamics
/-- If `(A, C)` is observable on every horizon and `T > 0`, let `W̄_{o,T}` be the Gramian of
`(-A, C)` (`obsGramian (-A) C T`), `E = e^{-AᵀT}CᵀCe^{-AT}` and `L = W̄_{o,T}⁻¹Cᵀ`. Along every
trajectory `e` of `ė = (A - LC)e` for all time (`ContinuousSystem.IsTrajectory`),
`V(e) = eᵀW̄_{o,T}e` has derivative `V̇(t) = -e(t)ᵀ(CᵀC + E)e(t)` at every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.3. -/
@[blueprint "thm:hasDerivAt-quadForm-obsGramian-neg"
  (title := "The Gramian Lyapunov function along the error dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $(A, C)$ be observable on $[0, T']$ for every $T' > 0$ (\cref{def:observableOn}), let
    $T > 0$, let
    $\bar W_{o,T} = \int_0^T e^{-A^{\mathsf{T}}\tau}C^{\mathsf{T}} Ce^{-A\tau}\,d\tau$ be the
    observability Gramian of $(-A, C)$ on $[0, T]$ (\cref{def:obsGramian}), and put
    \[
    E = \bigl(e^{-AT}\bigr)^{\mathsf{T}} C^{\mathsf{T}} Ce^{-AT}, \qquad
    L = \bar W_{o,T}^{-1}C^{\mathsf{T}} .
    \]
    Let $e : \mathbb{R} \to \mathbb{R}^n$ be a trajectory for all time
    (\cref{def:continuousLTV-forcedBy}) of $\dot e = (A - LC)e$
    (\cref{def:continuousLTI-toContinuousSystem}). Then $V(t) = e(t)^{\mathsf{T}}\bar W_{o,T}e(t)$
    is differentiable at every $t$, with
    \[
    \dot V(t) = -e(t)^{\mathsf{T}}\bigl(C^{\mathsf{T}} C + E\bigr)e(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.3.
  -/)
  (proof := /-- By the product rule and the symmetry of $\bar W_{o,T}$,
    $\dot V = e^{\mathsf{T}}\bigl[(A - LC)^{\mathsf{T}}\bar W_{o,T} + \bar W_{o,T}(A - LC)\bigr]e$,
    and the bracket is $-(C^{\mathsf{T}} C + E)$ by \cref{thm:lyap-obsGramian-neg} together
    with $\bar W_{o,T}L = C^{\mathsf{T}}$ and $L^{\mathsf{T}}\bar W_{o,T} = C$. -/)]
theorem hasDerivAt_quadForm_obsGramian_neg {U : Type*} [Fintype U] [DecidableEq U]
    (sys : ContinuousLTI (Fin n) U (Fin p) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn sys.A sys.C T) (T : ℝ) (hT : 0 < T) :
    let W := obsGramian (-sys.A) sys.C T
    let E := (NormedSpace.exp ((T : ℝ) • (-sys.A)))ᵀ * sys.Cᵀ * sys.C *
      NormedSpace.exp ((T : ℝ) • (-sys.A))
    let L := W⁻¹ * sys.Cᵀ
    ∀ e : ℝ → Fin n → ℝ, ((sys.observer L).forcedBy 0).IsTrajectory e → ∀ t,
      HasDerivAt (fun s => e s ⬝ᵥ (W *ᵥ e s)) (-(e t ⬝ᵥ ((sys.Cᵀ * sys.C + E) *ᵥ e t))) t := by
  intro W E L e he t
  refine ((observer_gramian_gain sys.A sys.C ho T hT).2.2.2.2 e (fun t => ?_) t).1
  simpa using ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt he
    Set.ordConnected_univ (Set.mem_univ t) continuousWithinAt_const

/-! ### The Gramian observer gain for time-varying systems (Theorem 18.4) -/

-- The window Gramian is positive definite iff the window is observable
/-- For continuous `A(·)`, `C(·)` and `T > 0`, at every `t` the window Gramian
`W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ` (`obsSlidingGramian`) is positive definite iff
`ẋ = A(t)x`, `y = C(t)x` is observable on `[t - T, t]` (`LTVObservableOn`). George states it for
`t ≥ t₀ + T` with an arbitrary `t₀`, that is, for every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:posDef-obsSlidingGramian-iff-ltvObservableOn"
  (title := "The window observability Gramian is positive definite iff the window is observable")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, let $T > 0$ and
    $t \in \mathbb{R}$, and let $\bar W_o$ be the window observability Gramian
    (\cref{def:obsSlidingGramian}). Then $\bar W_o(t)$ is positive definite if and only if the
    system $\dot x = A(t)x$, $y = C(t)x$ is observable on $[t - T, t]$
    (\cref{def:ltvObservableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- By \cref{thm:obsl-W-eq},
    $\bar W_o(t) = \Phi(t - T, t)^{\mathsf{T}}\,W_o(t - T, t)\,\Phi(t - T, t)$
    (\cref{def:ltvObsGramian}),
        and $\Phi(t - T, t)$ is invertible (\cref{thm:stateTransitionMatrix-mul}).
    So $\bar W_o(t)$ is positive definite exactly when $W_o(t - T, t)$ is, which by
    \cref{thm:ltvObservableOn-iff-ltvObsGramian} is observability on $[t - T, t]$ ($W_o$ is
    positive semidefinite, so it is positive definite iff it is invertible). -/)]
theorem posDef_obsSlidingGramian_iff_ltvObservableOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C) (T : ℝ)
    (hT : 0 < T) (t : ℝ) :
    (obsSlidingGramian A C T t).PosDef ↔ LTVObservableOn A C (t - T) t :=
  ((obsSlidingGramian_observer_gain (U := ℝ) (Z := ℝ) A C hA hC (t - T) T hT).1 t
    (le_of_eq (sub_add_cancel t T))).2.2.1

-- The window Gramian observer gain bounds the error
/-- Let `A(·)`, `C(·)` be continuous, `T > 0`, and `ηI ≤ W̄_o(t) ≤ ρI` for all `t ≥ t₀ + T`
with `η > 0` (`obsSlidingGramian`; `PosSemidef` of the differences). With the gain
`L(t) = W̄_o(t)⁻¹C(t)ᵀ`, every solution `e` of the error dynamics `ė = (A(t) - L(t)C(t))e` on
`[t₁, ∞)` (`ContinuousSystem.IsTrajectoryOn`), for any `t₁ ≥ t₀ + T`, satisfies
`‖e(t)‖₂ ≤ √(ρ/η)‖e(t₁)‖₂` for all `t ≥ t₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:lpNorm-two-ltvSolution-le-obsSlidingGramian-observer"
  (title := "Gramian observer gain, time-varying case")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, let $t_0 \in \mathbb{R}$,
    $T > 0$, and let $\bar W_o$ be the window observability Gramian
    (\cref{def:obsSlidingGramian}). Let $\eta > 0$ and $\rho$ satisfy
    \[
    \eta I \le \bar W_o(t) \le \rho I \qquad \text{for all } t \ge t_0 + T ,
    \]
    that is, $\bar W_o(t) - \eta I$ and $\rho I - \bar W_o(t)$ are positive semidefinite, and
    let
    \[
    L(t) = \bar W_o(t)^{-1}C(t)^{\mathsf{T}} .
    \]
    Then for every $t_1 \ge t_0 + T$, every solution $e$ of the error dynamics
    $\dot e = \bigl(A(t) - L(t)C(t)\bigr)e$ on $[t_1, \infty)$
    (\cref{def:continuousLTV-forcedBy}, \cref{def:continuousLTV-observer}) satisfies
    \[
    \lVert e(t)\rVert_2 \le \sqrt{\rho/\eta}\;\lVert e(t_1)\rVert_2 \qquad
    \text{for all } t \ge t_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- Put $V(t) = e(t)^{\mathsf{T}}\bar W_o(t)e(t)$. By \cref{thm:obsl-hasDerivAt},
    $A^{\mathsf{T}}\bar W_o + \bar W_oA + \dot{\bar W}_o = C^{\mathsf{T}} C - E$ with
    $E(t) = \Phi(t - T, t)^{\mathsf{T}} C(t - T)^{\mathsf{T}} C(t - T)\Phi(t - T, t) \ge 0$.
    For $t \ge t_0 + T$, $\bar W_o(t) \ge \eta I$ is invertible and symmetric
    (\cref{thm:obsl-W-symm}), so $\bar W_oL = C^{\mathsf{T}}$, $L^{\mathsf{T}}\bar W_o = C$ and
    \[
    (A - LC)^{\mathsf{T}}\bar W_o + \bar W_o(A - LC) + \dot{\bar W}_o = -(C^{\mathsf{T}} C + E)
    \le 0 .
    \]
    Hence $\dot V = -e^{\mathsf{T}}(C^{\mathsf{T}} C + E)e \le 0$ on $[t_1, \infty)$, so $V$ is
    nonincreasing there, and
    $\eta\lVert e(t)\rVert_2^2 \le V(t) \le V(t_1) \le \rho\lVert e(t_1)\rVert_2^2$. -/)]
theorem lpNorm_two_ltvSolution_le_obsSlidingGramian_observer
    (sys : ContinuousLTV (Fin n → ℝ) U (Fin p → ℝ)) (hA : Continuous sys.A) (hC : Continuous sys.C)
    (t₀ T : ℝ) (hT : 0 < T) (η ρ : ℝ) (hη : 0 < η)
    (hW : ∀ t, t₀ + T ≤ t →
      (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t -
        η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        obsSlidingGramian sys.stateMatrix sys.outputMatrix T t).PosSemidef) :
    let L : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t =>
      (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t)⁻¹ * (sys.outputMatrix t)ᵀ
    ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
      ((sys.observer fun t => (L t).toCLM).forcedBy 0).IsTrajectoryOn e (Set.Ici t₁) →
      ∀ t, t₁ ≤ t →
        lpNorm ℝ 2 (e t) ≤ Real.sqrt (ρ / η) * lpNorm ℝ 2 (e t₁) := by
  intro L t₁ ht₁ e he
  exact ((obsSlidingGramian_observer_gain _ _ (LinearMap.continuous_toMatrix'_coe.comp hA)
    (LinearMap.continuous_toMatrix'_coe.comp hC) t₀ T hT).2 η ρ hη hW
      _ (sys.observer_A_eq_toCLM L) t₁ ht₁ e he).1

-- The window Gramian Lyapunov function is nonincreasing along the error
/-- Under the hypotheses of `lpNorm_two_ltvSolution_le_obsSlidingGramian_observer`, with the gain
`L(t) = W̄_o(t)⁻¹C(t)ᵀ` (`obsSlidingGramian`), `V(t) = e(t)ᵀW̄_o(t)e(t)` is nonincreasing on
`[t₁, ∞)` along every solution `e` of `ė = (A(t) - L(t)C(t))e` on `[t₁, ∞)`
(`ContinuousSystem.IsTrajectoryOn`), for any `t₁ ≥ t₀ + T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.4. -/
@[blueprint "thm:antitoneOn-quadForm-obsSlidingGramian-observer"
  (title := "The window Gramian Lyapunov function along the error dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ be continuous, let $t_0 \in \mathbb{R}$,
    $T > 0$, and let $\bar W_o$ be the window observability Gramian
    (\cref{def:obsSlidingGramian}). Let $\eta > 0$ and $\rho$ satisfy
    $\eta I \le \bar W_o(t) \le \rho I$ for all $t \ge t_0 + T$ (positive semidefinite
    differences), and let $L(t) = \bar W_o(t)^{-1}C(t)^{\mathsf{T}}$. Then for every
    $t_1 \ge t_0 + T$ and every solution $e$ of $\dot e = \bigl(A(t) - L(t)C(t)\bigr)e$ on
    $[t_1, \infty)$ (\cref{def:continuousLTV-forcedBy}, \cref{def:continuousLTV-observer}),
    the function
    \[
    V(t) = e(t)^{\mathsf{T}}\bar W_o(t)e(t)
    \]
    is nonincreasing on $[t_1, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.4.
  -/)
  (proof := /-- As in the proof of \cref{thm:lpNorm-two-ltvSolution-le-obsSlidingGramian-observer},
    $\dot V = -e^{\mathsf{T}}(C^{\mathsf{T}} C + E)e \le 0$ on $[t_1, \infty)$, where the
    derivative is one-sided at $t_1$ and $V$ is continuous; so $V$ is nonincreasing there. -/)]
theorem antitoneOn_quadForm_obsSlidingGramian_observer
    (sys : ContinuousLTV (Fin n → ℝ) U (Fin p → ℝ)) (hA : Continuous sys.A) (hC : Continuous sys.C)
    (t₀ T : ℝ) (hT : 0 < T) (η ρ : ℝ) (hη : 0 < η)
    (hW : ∀ t, t₀ + T ≤ t →
      (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t -
        η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        obsSlidingGramian sys.stateMatrix sys.outputMatrix T t).PosSemidef) :
    let L : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t =>
      (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t)⁻¹ * (sys.outputMatrix t)ᵀ
    ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
      ((sys.observer fun t => (L t).toCLM).forcedBy 0).IsTrajectoryOn e (Set.Ici t₁) →
      AntitoneOn (fun t => e t ⬝ᵥ (obsSlidingGramian sys.stateMatrix sys.outputMatrix T t *ᵥ e t))
        (Set.Ici t₁) := by
  intro L t₁ ht₁ e he
  exact ((obsSlidingGramian_observer_gain _ _ (LinearMap.continuous_toMatrix'_coe.comp hA)
    (LinearMap.continuous_toMatrix'_coe.comp hC) t₀ T hT).2 η ρ hη hW
      _ (sys.observer_A_eq_toCLM L) t₁ ht₁ e he).2

end PartsB

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

/-! ## The chapter 18 results, one theorem per part (the separation principle and output feedback)

Each theorem below is one part of one of George's results above (the separation principle,
Theorem 18.5; existence of stabilizing observer-based controllers, Corollary 18.3; hidden modes,
Proposition 18.2), stated as he states it and proved from it. Definition 18.3 (the
observer-based controller) is `isTrajectory_observer_controller_iff` and Definition 18.4 is
`IsStabilizingObserverController`. The characteristic polynomial of the closed loop in the
separation principle, `det(λI - A_cl) = det(λI - A - BK) det(λI - A + LC)`, gets no theorem
here: it is Mathlib's `Matrix.charpoly_fromBlocks_zero₂₁`.

Conventions: the closed loop of the plant `sys`, `ẋ = Ax + Bu`, `y = Cx + Du`, with the
observer-based controller is a pair `(x, x̂)` of solutions on `[0, ∞)`
(`ContinuousSystem.IsTrajectoryOn`), `x` of the plant driven by `u = Kx̂` and `x̂` of the observer
`sys.observer L` driven by `u = Kx̂` and the output `y` of the plant;
`e = x̂ - x` is the estimation error. `A_cl = [A + BK, BK; 0, A - LC]` is `Matrix.fromBlocks` on
`Fin n ⊕ Fin n`, re-indexed to `Fin (n + n)` for its spectrum; the closed loop with an LTI
controller `ż = Fz + Gy`, `u = Hz + Jy` has matrix `[A + BJC, BH; GC, F]`, re-indexed to
`Fin (n + q)`. Spectra are complex (`complexify`), and an uncontrollable (unobservable) mode is
an `s ∈ ℂ` with `rank [sI - A, B] < n` (`rank [sI - A; C] < n`). -/

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The separation principle (Theorem 18.5) -/

-- The closed loop in the coordinates (x, e)
/-- Along every closed-loop solution pair `(x, x̂)` of the plant and the observer-based
controller, the state and the estimation error `e = x̂ - x` obey
`(ẋ, ė) = A_cl(x, e)` with `A_cl = [A + BK, BK; 0, A - LC]` at every `t ≥ 0` (a one-sided
derivative within `[0, ∞)`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.5. -/
@[blueprint "thm:hasDerivWithinAt-observerController-closedLoop"
  (title := "Separation principle: the closed loop")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$ and $L \in \mathbb{R}^{n\times p}$. Let $x$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ with input $u(t) = K\hat x(t)$, and $\hat x$ a solution of
    $\dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du)$ on $[0, \infty)$ with the same $u$ and
    $y = Cx + Du$ (\cref{def:continuousLTV-forcedBy}), and let $e = \hat x - x$. Then for
    every $t \ge 0$
    \[
    \begin{bmatrix}\dot x(t)\\ \dot e(t)\end{bmatrix}
    = A_{\mathrm{cl}}\begin{bmatrix}x(t)\\ e(t)\end{bmatrix},
    \qquad
    A_{\mathrm{cl}} = \begin{bmatrix}A + BK & BK\\ 0 & A - LC\end{bmatrix} ,
    \]
    the derivative taken within $[0, \infty)$ (one-sided at $t = 0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.5.
  -/)
  (proof := /-- The inputs $K\hat x$ and $Cx + DK\hat x$ are continuous on $[0, \infty)$, since $x$
  and
    $\hat x$ are, so both solutions are differentiable within $[0, \infty)$ at every $t \ge 0$.
    Substituting $\hat x = x + e$,
    \[
    \dot x = Ax + BK(x + e) = (A + BK)x + BKe ,
    \]
    and
    \[
    \dot e = \dot{\hat x} - \dot x = A\hat x + BK\hat x + LC(x - \hat x) - Ax - BK\hat x
    = (A - LC)(\hat x - x) = (A - LC)e .
    \]
    Stacking the two equations gives the block equation. -/)]
theorem hasDerivWithinAt_observerController_closedLoop
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (x xh : ℝ → Fin n → ℝ)
    (hx : (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0))
      (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
      (Matrix.fromBlocks (sys.A + sys.B * K) (sys.B * K) 0 (sys.A - L * sys.C) *ᵥ Sum.elim (x t)
      (xh t - x t))
      (Set.Ici 0) t :=
  (separation_principle sys K L).1 x xh hx hxh t ht

-- The closed-loop spectrum is the union of the two spectra
/-- The spectrum of the closed-loop matrix `A_cl = [A + BK, BK; 0, A - LC]` (re-indexed to
`Fin (n + n)`) is `σ(A_cl) = σ(A + BK) ∪ σ(A - LC)`, all read over `ℂ` (`complexify`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.5. -/
@[blueprint "thm:spectrum-observerController-closedLoop"
  (title := "Separation principle: the closed-loop spectrum")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $K \in \mathbb{R}^{m\times n}$ and
    $L \in \mathbb{R}^{n\times p}$, and let
    \[
    A_{\mathrm{cl}} = \begin{bmatrix}A + BK & BK\\ 0 & A - LC\end{bmatrix}
    \in \mathbb{R}^{2n\times 2n} .
    \]
    Reading the real matrices as complex ones (\cref{def:matrix-complexify}),
    \[
    \sigma(A_{\mathrm{cl}}) = \sigma(A + BK) \cup \sigma(A - LC) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.5.
  -/)
  (proof := /-- The determinant of a block upper-triangular matrix is the product of the
    determinants of its diagonal blocks, so
    \[
    \det(\lambda I - A_{\mathrm{cl}}) = \det(\lambda I - A - BK)\det(\lambda I - A + LC) ;
    \]
    numbering the indices of $A_{\mathrm{cl}}$ by $1, \dots, 2n$ does not change its
    characteristic polynomial, and the characteristic polynomial of a real matrix read over
    $\mathbb{C}$ is its real one with the coefficients read in $\mathbb{C}$. The spectrum of a
    complex matrix is the set of roots of its characteristic polynomial, and the roots of a
    product are the roots of its factors. -/)]
theorem spectrum_observerController_closedLoop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)))) =
      spectrum ℂ (complexify (A + B * K)) ∪ spectrum ℂ (complexify (A - L * C)) :=
  (separation_principle ⟨A, B, C, 0⟩ K L).2.2.1

-- The controller stabilizes iff both A + BK and A - LC are Hurwitz
/-- The observer-based controller stabilizes the plant (`IsStabilizingObserverController`) iff
`A + BK` and `A - LC` are both Hurwitz (`IsHurwitz`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.5. -/
@[blueprint "thm:isStabilizingObserverController-iff-isHurwitz"
  (title := "Separation principle: stabilization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$ and
    $L \in \mathbb{R}^{n\times p}$. The observer-based controller with gains $K$ and $L$
    stabilizes the plant $\dot x = Ax + Bu$, $y = Cx + Du$
    (\cref{def:isStabilizingObserverController}) if and only if
    \[
    A + BK \text{ and } A - LC \text{ are both Hurwitz (\cref{def:stability-isHurwitz}).}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.5.
  -/)
  (proof := /-- By \cref{thm:spectrum-observerController-closedLoop} and
    \cref{thm:isHurwitz-iff-forall-mem-spectrum}, $A_{\mathrm{cl}}$ is Hurwitz if and only if
    $A + BK$ and $A - LC$ both are; and $A_{\mathrm{cl}}$ is Hurwitz if and only if
    $e^{A_{\mathrm{cl}}t}w \to 0$ for every $w \in \mathbb{R}^{2n}$
    (\cref{thm:isHurwitz-iff-tendsto-exp}).

    ($\Leftarrow$) Let $(x, \hat x)$ be a closed-loop solution pair and $e = \hat x - x$. By
    \cref{thm:hasDerivWithinAt-observerController-closedLoop}, $z = (x, e)$ is continuous on
    $[0, \infty)$ and solves $\dot z = A_{\mathrm{cl}}z$ there, so
    $z(t) = e^{A_{\mathrm{cl}}t}z(0)$ for $t \ge 0$, which tends to $0$. Hence $x(t) \to 0$
    and $e(t) \to 0$.

    ($\Rightarrow$) Let $w \in \mathbb{R}^{2n}$ and $z(t) = e^{A_{\mathrm{cl}}t}w$, split as
    $z = (x, e)$, and put $\hat x = x + e$. From $\dot x = (A + BK)x + BKe$ and
    $\dot e = (A - LC)e$, $x$ solves the plant with $u = K\hat x$ and $\hat x$ solves the
    observer with $y = Cx + Du$, on all of $\mathbb{R}$. Since the controller stabilizes,
    $x(t) \to 0$ and $e(t) = \hat x(t) - x(t) \to 0$, so $e^{A_{\mathrm{cl}}t}w \to 0$. -/)]
theorem isStabilizingObserverController_iff_isHurwitz
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    IsStabilizingObserverController sys K L ↔ IsHurwitz (sys.A + sys.B * K) ∧
      IsHurwitz (sys.A - L * sys.C) :=
  (separation_principle sys K L).2.2.2.1

-- The closed-loop state response
/-- When `A + BK` and `A - LC` are Hurwitz, every closed-loop solution pair `(x, x̂)` has, for
every `t ≥ 0`,
`x(t) = e^{(A + BK)t}x(0) + ∫_0^t e^{(A + BK)(t - τ)}BKe^{(A - LC)τ}e(0) dτ`, with
`e(0) = x̂(0) - x(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.5. -/
@[blueprint "thm:observerController-state-eq-exp-add-integral"
  (title := "Separation principle: the state response")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$ and $L \in \mathbb{R}^{n\times p}$ with $A + BK$ and $A - LC$
    Hurwitz (\cref{def:stability-isHurwitz}). Let $x$ be a solution of $\dot x = Ax + Bu$ on
    $[0, \infty)$ with input $u(t) = K\hat x(t)$, and $\hat x$ a solution of
    $\dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du)$ on $[0, \infty)$ with the same $u$ and
    $y = Cx + Du$ (\cref{def:continuousLTV-forcedBy}), and let $e(0) = \hat x(0) - x(0)$. Then
    for every $t \ge 0$
    \[
    x(t) = e^{(A + BK)t}x(0)
    + \int_0^t e^{(A + BK)(t - \tau)}BK\,e^{(A - LC)\tau}e(0)\,d\tau .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.5.
  -/)
  (proof := /-- The Hurwitz hypotheses are not used. By
    \cref{thm:observerController-error-eq-exp-mulVec}, $e(t) = e^{(A - LC)t}e(0)$ for
    $t \ge 0$, and by \cref{thm:hasDerivWithinAt-observerController-closedLoop}
    $\dot x = (A + BK)x + BKe(t)$ on $[0, \infty)$. So $x$ solves
    $\dot x = (A + BK)x + BKv$ on $[0, \infty)$ with the continuous input
    $v(\tau) = e^{(A - LC)\tau}e(0)$, and the formula is the response formula
    \cref{thm:eq-forcedResponse-of-isTrajectoryOn} with $t_0 = 0$. -/)]
theorem observerController_state_eq_exp_add_integral (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (hK : IsHurwitz (sys.A + sys.B * K)) (hL : IsHurwitz (sys.A - L * sys.C)) (x xh : ℝ → Fin n → ℝ)
    (hx : (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0))
      (t : ℝ) (ht : 0 ≤ t) :
    x t = NormedSpace.exp ((t : ℝ) • (sys.A + sys.B * K)) *ᵥ x 0 + ∫ τ in (0)..t,
      NormedSpace.exp (((t - τ) : ℝ) • (sys.A + sys.B * K)) *ᵥ
        ((sys.B * K) *ᵥ (NormedSpace.exp ((τ : ℝ) • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0))) :=
  ((separation_principle sys K L).2.2.2.2 hK hL x xh hx hxh t ht).1

-- The closed-loop estimation error
/-- When `A + BK` and `A - LC` are Hurwitz, every closed-loop solution pair `(x, x̂)` has
estimation error `e(t) = x̂(t) - x(t) = e^{(A - LC)t}e(0)` for every `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 18.5. -/
@[blueprint "thm:observerController-error-eq-exp-mulVec"
  (title := "Separation principle: the error response")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$,
    $K \in \mathbb{R}^{m\times n}$ and $L \in \mathbb{R}^{n\times p}$ with $A + BK$ and $A - LC$
    Hurwitz (\cref{def:stability-isHurwitz}). Let $x$ be a solution of $\dot x = Ax + Bu$ on
    $[0, \infty)$ with input $u(t) = K\hat x(t)$, and $\hat x$ a solution of
    $\dot{\hat x} = A\hat x + Bu + L(y - C\hat x - Du)$ on $[0, \infty)$ with the same $u$ and
    $y = Cx + Du$ (\cref{def:continuousLTV-forcedBy}). Then the estimation error
    $e = \hat x - x$ satisfies, for every $t \ge 0$,
    \[
    e(t) = e^{(A - LC)t}e(0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~18.5.
  -/)
  (proof := /-- The Hurwitz hypotheses are not used. By
    \cref{thm:hasDerivWithinAt-observerController-closedLoop}, $e$ solves $\dot e = (A - LC)e$ on
    $[0, \infty)$, and the trajectories of this equation are $e^{(A - LC)t}e(0)$
    (\cref{thm:continuousLTI-eq-exp-of-isTrajectoryOn}). -/)]
theorem observerController_error_eq_exp_mulVec (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (hK : IsHurwitz (sys.A + sys.B * K)) (hL : IsHurwitz (sys.A - L * sys.C)) (x xh : ℝ → Fin n → ℝ)
    (hx : (sys.forcedBy fun t => K *ᵥ xh t).IsTrajectoryOn x (Set.Ici 0))
    (hxh : ((sys.observer L).forcedBy fun t =>
      Sum.elim (K *ᵥ xh t) (sys.outputMap (fun s => K *ᵥ xh s) t (x t))).IsTrajectoryOn xh
        (Set.Ici 0))
      (t : ℝ) (ht : 0 ≤ t) :
    xh t - x t = NormedSpace.exp ((t : ℝ) • (sys.A - L * sys.C)) *ᵥ (xh 0 - x 0) :=
  ((separation_principle sys K L).2.2.2.2 hK hL x xh hx hxh t ht).2

/-! ### Existence of stabilizing observer-based controllers (Corollary 18.3) -/

-- Stabilizable and detectable: some observer-based controller stabilizes
/-- If `(A, B)` is stabilizable (`IsStabilizable`) and `(A, C)` is detectable (`IsDetectable`),
some observer-based controller stabilizes the plant: there are gains `K`, `L` with
`IsStabilizingObserverController sys K L`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.3. -/
@[blueprint "thm:exists-isStabilizingObserverController"
  (title := "Existence of a stabilizing observer-based controller")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizable}) and $(A, C)$ detectable (\cref{def:isDetectable}). Then there are
    gains
    $K \in \mathbb{R}^{m\times n}$ and $L \in \mathbb{R}^{n\times p}$ such that the
    observer-based controller with gains $K$ and $L$ stabilizes the plant
    $\dot x = Ax + Bu$, $y = Cx + Du$ (\cref{def:isStabilizingObserverController}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.3.
  -/)
  (proof := /-- By \cref{thm:isStabilizable-iff-exists-isHurwitz-add-mul} some $K$ makes
    $A + BK$ Hurwitz. By \cref{thm:detectable-iff-stabilizable-transpose}
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is stabilizable, so by the same theorem some $K'$ makes
    $A^{\mathsf{T}} + C^{\mathsf{T}}K'$ Hurwitz. With $L = -K'^{\mathsf{T}}$,
    $A - LC = (A^{\mathsf{T}} + C^{\mathsf{T}}K')^{\mathsf{T}}$, which has the same spectrum
    and so is Hurwitz (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). Conclude by
    \cref{thm:isStabilizingObserverController-iff-isHurwitz}. -/)]
theorem exists_isStabilizingObserverController (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (hs : IsStabilizable sys.A sys.B) (hd : IsDetectable sys.A sys.C) :
    ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
      IsStabilizingObserverController sys K L :=
  (exists_stabilizing_observer_controller sys).1 hs hd

-- Controllable and observable: the 2n closed-loop eigenvalues are placed by K and L
/-- If `(A, B)` is controllable and `(A, C)` observable (`ControllableOn`, `ObservableOn` on
`[0, T]` for every `T > 0`), then for every two conjugate-closed lists `μ`, `ν` of `n` complex
numbers (`IsConjClosed`) some gains `K`, `L` place them: the characteristic polynomials of
`A + BK`, of `A - LC` and of the closed-loop matrix `A_cl = [A + BK, BK; 0, A - LC]`, read over
`ℂ` (`complexify`), are `∏ᵢ (λ - μᵢ)`, `∏ᵢ (λ - νᵢ)` and their product. The three equations are
stated as one equation of triples.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 18.3. -/
@[blueprint "thm:exists-observerController-charpoly-eq-prod"
  (title := "Separate placement of the closed-loop eigenvalues")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, with $\dot x = Ax + Bu$ controllable on $[0, T]$ for every
    $T > 0$ (\cref{def:controllableOn}) and $\dot x = Ax$, $y = Cx$ observable on $[0, T]$ for
    every $T > 0$ (\cref{def:observableOn}). Let $\mu_1, \dots, \mu_n$ and
    $\nu_1, \dots, \nu_n$ be conjugate-closed lists of complex numbers
    (\cref{def:isConjClosed}). Then there are $K \in \mathbb{R}^{m\times n}$ and
    $L \in \mathbb{R}^{n\times p}$ such that, reading the real matrices as complex ones
    (\cref{def:matrix-complexify}),
    \[
    \det(\lambda I - A - BK) = \prod_{i=1}^n (\lambda - \mu_i), \qquad
    \det(\lambda I - A + LC) = \prod_{i=1}^n (\lambda - \nu_i),
    \]
    and
    \[
    \det(\lambda I - A_{\mathrm{cl}})
    = \prod_{i=1}^n (\lambda - \mu_i)\prod_{i=1}^n (\lambda - \nu_i), \qquad
    A_{\mathrm{cl}} = \begin{bmatrix}A + BK & BK\\ 0 & A - LC\end{bmatrix} .
    \]
    So the $2n$ closed-loop eigenvalues are placed arbitrarily, $n$ of them by $K$ and $n$ by
    $L$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~18.3.
  -/)
  (proof := /-- By \cref{thm:controllableOn-iff-forall-isConjClosed-exists-charpoly-eq-prod}
    some $K$ gives $\det(\lambda I - A - BK) = \prod_i (\lambda - \mu_i)$. By duality
    (\cref{thm:observableOn-iff-controllableOn}) $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is
    controllable on every $[0, T]$, so the same theorem gives $K'$ with
    $\det(\lambda I - A^{\mathsf{T}} - C^{\mathsf{T}}K') = \prod_i (\lambda - \nu_i)$. With
    $L = -K'^{\mathsf{T}}$, $A - LC = (A^{\mathsf{T}} + C^{\mathsf{T}}K')^{\mathsf{T}}$ has
    the same characteristic polynomial. Finally, the characteristic polynomial of the block
    upper-triangular $A_{\mathrm{cl}}$ is the product of those of its diagonal blocks, as in
    \cref{thm:spectrum-observerController-closedLoop}. -/)]
theorem exists_observerController_charpoly_eq_prod (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (ho : ∀ T, 0 < T → ObservableOn A C T)
    (μ ν : Fin n → ℂ) (hμ : IsConjClosed μ) (hν : IsConjClosed ν) :
    ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
      ((complexify (A + B * K)).charpoly, (complexify (A - L * C)).charpoly,
        (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)))).charpoly) =
      (∏ i, (X - Polynomial.C (μ i)), ∏ i, (X - Polynomial.C (ν i)),
        (∏ i, (X - Polynomial.C (μ i))) * ∏ i, (X - Polynomial.C (ν i))) := by
  obtain ⟨K, L, h₁, h₂, h₃⟩ := (exists_stabilizing_observer_controller ⟨A, B, C, 0⟩).2
    hc ho μ ν hμ hν
  exact ⟨K, L, by rw [h₁, h₂, h₃]⟩

/-! ### Hidden modes survive feedback (Proposition 18.2) -/

-- Every uncontrollable mode is a closed-loop eigenvalue
/-- For every LTI controller `ż = Fz + Gy`, `u = Hz + Jy` of any order `q`, every uncontrollable
mode `s` of `(A, B)` (`rank [sI - A, B] < n` over `ℂ`) is an eigenvalue of the closed-loop
matrix `[A + BJC, BH; GC, F]` (re-indexed to `Fin (n + q)`, read over `ℂ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.2. -/
@[blueprint "thm:mem-spectrum-dynamicOutputFeedback-of-rank-fromCols-lt"
  (title := "Uncontrollable modes survive output feedback")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, and connect the plant $\dot x = Ax + Bu$, $y = Cx$ to a
    linear time-invariant controller $\dot z = Fz + Gy$, $u = Hz + Jy$ with $q \ge 0$,
    $F \in \mathbb{R}^{q\times q}$, $G \in \mathbb{R}^{q\times p}$,
    $H \in \mathbb{R}^{m\times q}$ and $J \in \mathbb{R}^{m\times p}$, so that the closed-loop
    matrix is
    \[
    A_{\mathrm{cl}} = \begin{bmatrix}A + BJC & BH\\ GC & F\end{bmatrix}
    \in \mathbb{R}^{(n+q)\times(n+q)} .
    \]
    Reading the real matrices as complex ones (\cref{def:matrix-complexify}), if
    $s \in \mathbb{C}$ is an uncontrollable mode of $(A, B)$,
    \[
    \operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix} < n
    \]
    (\cref{def:hautusControllabilityMatrix}), then $s \in \sigma(A_{\mathrm{cl}})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.2.
  -/)
  (proof := /-- The rank is below $n$, so some $\eta \in \mathbb{C}^n$, $\eta \ne 0$, has
    $\eta^{\mathsf{T}}\begin{bmatrix} sI - A & B \end{bmatrix} = 0$, that is,
    $\eta^{\mathsf{T}}A = s\eta^{\mathsf{T}}$ and $\eta^{\mathsf{T}}B = 0$. Then
    \[
    \begin{bmatrix}\eta^{\mathsf{T}} & 0\end{bmatrix}A_{\mathrm{cl}}
    = \begin{bmatrix}\eta^{\mathsf{T}}A + (\eta^{\mathsf{T}}B)JC & (\eta^{\mathsf{T}}B)H
    \end{bmatrix} = s\begin{bmatrix}\eta^{\mathsf{T}} & 0\end{bmatrix} ,
    \]
    so $(\eta, 0) \ne 0$ is a left eigenvector of $A_{\mathrm{cl}}$ for $s$, and
    $sI - A_{\mathrm{cl}}$ is singular. -/)]
theorem mem_spectrum_dynamicOutputFeedback_of_rank_fromCols_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (q : ℕ)
    (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) (s : ℂ)
    (hs : (Matrix.fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
      (complexify B)).rank < n) :
    s ∈ spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) :=
  ((hidden_modes_closed_loop A B C).1 q F G H J).1 s hs

-- Every unobservable mode is a closed-loop eigenvalue
/-- For every LTI controller `ż = Fz + Gy`, `u = Hz + Jy` of any order `q`, every unobservable
mode `s` of `(A, C)` (`rank [sI - A; C] < n` over `ℂ`) is an eigenvalue of the closed-loop
matrix `[A + BJC, BH; GC, F]` (re-indexed to `Fin (n + q)`, read over `ℂ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.2. -/
@[blueprint "thm:mem-spectrum-dynamicOutputFeedback-of-rank-fromRows-lt"
  (title := "Unobservable modes survive output feedback")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, and connect the plant $\dot x = Ax + Bu$, $y = Cx$ to a
    linear time-invariant controller $\dot z = Fz + Gy$, $u = Hz + Jy$ with $q \ge 0$,
    $F \in \mathbb{R}^{q\times q}$, $G \in \mathbb{R}^{q\times p}$,
    $H \in \mathbb{R}^{m\times q}$ and $J \in \mathbb{R}^{m\times p}$, so that the closed-loop
    matrix is
    \[
    A_{\mathrm{cl}} = \begin{bmatrix}A + BJC & BH\\ GC & F\end{bmatrix}
    \in \mathbb{R}^{(n+q)\times(n+q)} .
    \]
    Reading the real matrices as complex ones (\cref{def:matrix-complexify}), if
    $s \in \mathbb{C}$ is an unobservable mode of $(A, C)$,
    \[
    \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix} < n
    \]
    (\cref{def:hautusObservabilityMatrix}), then $s \in \sigma(A_{\mathrm{cl}})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.2.
  -/)
  (proof := /-- The rank is below $n$, so some $\xi \in \mathbb{C}^n$, $\xi \ne 0$, has
    $\left[\begin{smallmatrix} sI - A \\ C \end{smallmatrix}\right]\xi = 0$, that is,
    $A\xi = s\xi$ and $C\xi = 0$ (read off from the transposed matrix
    $\begin{bmatrix} sI - A^{\mathsf{T}} & C^{\mathsf{T}} \end{bmatrix}$, which has the same
    rank). Then
    \[
    A_{\mathrm{cl}}\begin{bmatrix}\xi\\ 0\end{bmatrix}
    = \begin{bmatrix}A\xi + BJ(C\xi)\\ G(C\xi)\end{bmatrix}
    = s\begin{bmatrix}\xi\\ 0\end{bmatrix} ,
    \]
    so $(\xi, 0) \ne 0$ is an eigenvector of $A_{\mathrm{cl}}$ for $s$. -/)]
theorem mem_spectrum_dynamicOutputFeedback_of_rank_fromRows_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (q : ℕ)
    (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) (s : ℂ)
    (hs : (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
      (complexify C)).rank < n) :
    s ∈ spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) :=
  ((hidden_modes_closed_loop A B C).1 q F G H J).2 s hs

-- Some LTI output feedback stabilizes iff stabilizable and detectable
/-- Some LTI output feedback `ż = Fz + Gy`, `u = Hz + Jy`, of some order `q`, makes the
closed-loop matrix `[A + BJC, BH; GC, F]` (re-indexed to `Fin (n + q)`) Hurwitz iff `(A, B)` is
stabilizable (`IsStabilizable`) and `(A, C)` is detectable (`IsDetectable`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.2. -/
@[blueprint "thm:exists-isHurwitz-dynamicOutputFeedback-iff"
  (title := "Stabilization by output feedback")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. There are $q \ge 0$, $F \in \mathbb{R}^{q\times q}$,
    $G \in \mathbb{R}^{q\times p}$, $H \in \mathbb{R}^{m\times q}$ and
    $J \in \mathbb{R}^{m\times p}$ such that the closed loop of $\dot x = Ax + Bu$, $y = Cx$
    with the controller $\dot z = Fz + Gy$, $u = Hz + Jy$ has a Hurwitz matrix
    (\cref{def:stability-isHurwitz})
    \[
    \begin{bmatrix}A + BJC & BH\\ GC & F\end{bmatrix} \in \mathbb{R}^{(n+q)\times(n+q)}
    \]
    if and only if $(A, B)$ is stabilizable (\cref{def:isStabilizable}) and $(A, C)$ is
    detectable (\cref{def:isDetectable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.2.
  -/)
  (proof := /-- ($\Rightarrow$) Let the closed-loop matrix $A_{\mathrm{cl}}$ be Hurwitz. If
    $\eta \ne 0$ had $\eta^{\mathsf{T}}A = \lambda\eta^{\mathsf{T}}$, $\eta^{\mathsf{T}}B = 0$
    and $\operatorname{Re}\lambda \ge 0$, then, as in
    \cref{thm:mem-spectrum-dynamicOutputFeedback-of-rank-fromCols-lt}, $(\eta, 0)$ would be a
    left eigenvector of $A_{\mathrm{cl}}$ for $\lambda$, contradicting
    \cref{thm:isHurwitz-iff-forall-mem-spectrum}; so $(A, B)$ is stabilizable by
    \cref{thm:isStabilizable-iff-forall-left-eigenvector}. Dually, with right eigenvectors
    $A\xi = \lambda\xi$, $C\xi = 0$ as in
    \cref{thm:mem-spectrum-dynamicOutputFeedback-of-rank-fromRows-lt}, $(A, C)$ is detectable
    by \cref{thm:isDetectable-iff-forall-eigenvector}.

    ($\Leftarrow$) As in \cref{thm:exists-isStabilizingObserverController}, take $K$ and $L$
    with $A + BK$ and $A - LC$ Hurwitz, and the observer-based controller as output feedback:
    $q = n$, $F = A + BK - LC$, $G = L$, $H = K$, $J = 0$. Its closed-loop matrix
    $M = \left[\begin{smallmatrix}A & BK\\ LC & A + BK - LC\end{smallmatrix}\right]$ satisfies
    $T^{-1}MT = \left[\begin{smallmatrix}A + BK & BK\\ 0 & A - LC\end{smallmatrix}\right]$
    with $T = \left[\begin{smallmatrix}I & 0\\ I & I\end{smallmatrix}\right]$, so it has the
    same characteristic polynomial, hence by
    \cref{thm:spectrum-observerController-closedLoop} the spectrum
    $\sigma(A + BK) \cup \sigma(A - LC)$, and it is Hurwitz
    (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). -/)]
theorem exists_isHurwitz_dynamicOutputFeedback_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∃ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
        (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
        IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) ↔
      IsStabilizable A B ∧ IsDetectable A C :=
  (hidden_modes_closed_loop A B C).2

end PartsC

end PartsC

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 18 results, one theorem per part (discrete-time observers)

Each theorem below is one part of one of George's results above (discrete-time observers,
Definition 18.5; discrete-time error dynamics, Proposition 18.3; the deadbeat observer,
Proposition 18.4), stated as he states it and proved from it. The matrix identity
`(I - LC)A = A - LCA` of Proposition 18.3 is Mathlib's `one_sub_mul`, and its convergence
statement (every error sequence `e(k + 1) = Me(k)` tends to `0` iff `M` is Schur, for
`M = A - LC` and `M = A - LCA`) is George's helper `tendsto_of_rec_iff_isSchur`, stated for
every `M`; neither gets a theorem here. The single-output part of Proposition 18.4 is
`deadbeat_observer_single_output`, a single statement.

Conventions: plant and observer signals are sequences indexed by `ℕ`; `x̂` is written `xh`; the
measurement is `y(k) = Cx(k)`; an unobservable mode of `(A, C)` is an `s ∈ ℂ` with
`rank [sI - A; C] < n` (`Matrix.fromRows`, real matrices read as complex ones by
`complexify`); observable is `rank 𝒪(A, C) = n` (`observabilityMatrix`). -/

/-! ### Discrete-time observers (Definition 18.5) -/

-- The prediction observer is linear in the estimate, the input and the measurement
/-- The prediction observer `x̂(k + 1) = Ax̂(k) + Bu(k) + L(y(k) - Cx̂(k))` updates by a linear
map of `(x̂(k), u(k), y(k))`: for all `x̂ ∈ ℝⁿ`, `u ∈ ℝᵐ`, `y ∈ ℝᵖ`,
`Ax̂ + Bu + L(y - Cx̂) = (A - LC)x̂ + Bu + Ly`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.5. -/
@[blueprint "thm:predictionObserver-update-eq"
  (title := "The prediction observer")
  (latexEnv := "lemma")
  (statement := /-- For $x(k + 1) = Ax(k) + Bu(k)$, $y(k) = Cx(k)$ and a gain $L$, the
    \emph{prediction observer} is
    $\hat x(k + 1) = A\hat x(k) + Bu(k) + L\bigl(y(k) - C\hat x(k)\bigr)$. Let
    $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $L \in \mathbb{R}^{n\times p}$. Then for all
    $\hat x \in \mathbb{R}^n$, $u \in \mathbb{R}^m$ and $y \in \mathbb{R}^p$,
    \[
    A\hat x + Bu + L(y - C\hat x) = (A - LC)\hat x + Bu + Ly ,
    \]
    so the prediction observer is $\hat x(k + 1) = (A - LC)\hat x(k) + Bu(k) + Ly(k)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.5.
  -/)
  (proof := /-- Expand $L(y - C\hat x) = Ly - LC\hat x$ and collect the terms in $\hat x$. -/)]
theorem predictionObserver_update_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (xh : Fin n → ℝ) (u : Fin m → ℝ) (y : Fin p → ℝ) :
    A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh) = (A - L * C) *ᵥ xh + B *ᵥ u + L *ᵥ y :=
  (dt_observer_updates A B C L).1 xh u y

-- The current observer is linear in the estimate, the input and the newest measurement
/-- The current observer predicts `x̄(k + 1) = Ax̂(k) + Bu(k)` and corrects it by the newest
measurement, `x̂(k + 1) = x̄(k + 1) + L(y(k + 1) - Cx̄(k + 1))`. This is a linear map of
`(x̂(k), u(k), y(k + 1))`: for all `x̂ ∈ ℝⁿ`, `u ∈ ℝᵐ`, `y' ∈ ℝᵖ`,
`(Ax̂ + Bu) + L(y' - C(Ax̂ + Bu)) = (A - LCA)x̂ + (B - LCB)u + Ly'`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 18.5. -/
@[blueprint "thm:currentObserver-update-eq"
  (title := "The current observer")
  (latexEnv := "lemma")
  (statement := /-- For $x(k + 1) = Ax(k) + Bu(k)$, $y(k) = Cx(k)$ and a gain $L$, the
    \emph{current observer} is
    \[
    \begin{aligned}
    \bar x(k + 1) &= A\hat x(k) + Bu(k),\\
    \hat x(k + 1) &= \bar x(k + 1) + L\bigl(y(k + 1) - C\bar x(k + 1)\bigr) ,
    \end{aligned}
    \]
    where $\bar x(k + 1)$ is the one-step prediction and $\hat x(k + 1)$ its correction by the
    newest measurement. Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $L \in \mathbb{R}^{n\times p}$. Then for all
    $\hat x \in \mathbb{R}^n$, $u \in \mathbb{R}^m$ and $y' \in \mathbb{R}^p$,
    \[
    (A\hat x + Bu) + L\bigl(y' - C(A\hat x + Bu)\bigr)
    = (A - LCA)\hat x + (B - LCB)u + Ly' ,
    \]
    so the current observer is
    $\hat x(k + 1) = (A - LCA)\hat x(k) + (B - LCB)u(k) + Ly(k + 1)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~18.5.
  -/)
  (proof := /-- Expand $L\bigl(y' - C(A\hat x + Bu)\bigr) = Ly' - LCA\hat x - LCBu$ and collect
    the terms in $\hat x$ and in $u$. -/)]
theorem currentObserver_update_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (xh : Fin n → ℝ) (u : Fin m → ℝ) (y' : Fin p → ℝ) :
    (A *ᵥ xh + B *ᵥ u) + L *ᵥ (y' - C *ᵥ (A *ᵥ xh + B *ᵥ u)) =
      (A - L * C * A) *ᵥ xh + (B - L * C * B) *ᵥ u + L *ᵥ y' :=
  (dt_observer_updates A B C L).2 xh u y'

/-! ### Discrete-time error dynamics (Proposition 18.3) -/

-- The prediction observer's error obeys e(k + 1) = (A - LC)e(k)
/-- Let `x` solve `x(k + 1) = Ax(k) + Bu(k)` and let `x̂` be the prediction observer driven by
`u` and `y = Cx`, `x̂(k + 1) = Ax̂(k) + Bu(k) + L(Cx(k) - Cx̂(k))`. Then the error
`e(k) = x̂(k) - x(k)` satisfies `e(k + 1) = (A - LC)e(k)` for every `k`, whatever `u` and `x`
are.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.3. -/
@[blueprint "thm:predictionObserver-error-succ"
  (title := "Error dynamics of the prediction observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $L \in \mathbb{R}^{n\times p}$, let
    $u : \mathbb{N} \to \mathbb{R}^m$, and let $x, \hat x : \mathbb{N} \to \mathbb{R}^n$ satisfy,
    for all $k \in \mathbb{N}$,
    \[
    x(k + 1) = Ax(k) + Bu(k), \qquad
    \hat x(k + 1) = A\hat x(k) + Bu(k) + L\bigl(Cx(k) - C\hat x(k)\bigr)
    \]
    (the prediction observer, \cref{thm:predictionObserver-update-eq}, driven by
    $y(k) = Cx(k)$). Then for every $k$ the error $e(k) = \hat x(k) - x(k)$ satisfies
    \[
    e(k + 1) = (A - LC)\,e(k) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.3.
  -/)
  (proof := /-- Subtracting $x(k + 1) = Ax(k) + Bu(k)$,
    \[
    e(k + 1) = A\hat x(k) + Bu(k) - LC\hat x(k) + LCx(k) - Ax(k) - Bu(k) = (A - LC)e(k) .
    \] -/)]
theorem predictionObserver_error_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ) (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hxh : ∀ k, xh (k + 1) = A *ᵥ xh k + B *ᵥ u k + L *ᵥ (C *ᵥ x k - C *ᵥ xh k)) (k : ℕ) :
    xh (k + 1) - x (k + 1) = (A - L * C) *ᵥ (xh k - x k) :=
  (dt_observer_error_dynamics A B C L).1 u x xh hx hxh k

-- The current observer's error obeys e(k + 1) = (I - LC)Ae(k) = (A - LCA)e(k)
/-- Let `x` solve `x(k + 1) = Ax(k) + Bu(k)` and let `x̂` be the current observer driven by `u`
and `y = Cx`, `x̂(k + 1) = (Ax̂(k) + Bu(k)) + L(Cx(k + 1) - C(Ax̂(k) + Bu(k)))`. Then the error
`e(k) = x̂(k) - x(k)` satisfies `e(k + 1) = (I - LC)Ae(k)` and `e(k + 1) = (A - LCA)e(k)` for
every `k`, whatever `u` and `x` are.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.3. -/
@[blueprint "thm:currentObserver-error-succ"
  (title := "Error dynamics of the current observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $L \in \mathbb{R}^{n\times p}$, let
    $u : \mathbb{N} \to \mathbb{R}^m$, and let $x, \hat x : \mathbb{N} \to \mathbb{R}^n$ satisfy,
    for all $k \in \mathbb{N}$,
    \[
    x(k + 1) = Ax(k) + Bu(k), \qquad
    \hat x(k + 1) = \bigl(A\hat x(k) + Bu(k)\bigr)
      + L\Bigl(Cx(k + 1) - C\bigl(A\hat x(k) + Bu(k)\bigr)\Bigr)
    \]
    (the current observer, \cref{thm:currentObserver-update-eq}, driven by $y(k) = Cx(k)$).
    Then for every $k$ the error $e(k) = \hat x(k) - x(k)$ satisfies
    \[
    e(k + 1) = (I - LC)A\,e(k) \quad\text{and}\quad e(k + 1) = (A - LCA)\,e(k) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.3.
  -/)
  (proof := /-- With $\bar x(k + 1) = A\hat x(k) + Bu(k)$,
    $\bar x(k + 1) - x(k + 1) = A\hat x(k) + Bu(k) - Ax(k) - Bu(k) = Ae(k)$, and then
    \[
    e(k + 1) = \bar x(k + 1) - x(k + 1) - LC\bigl(\bar x(k + 1) - x(k + 1)\bigr)
    = (I - LC)Ae(k) .
    \]
    Finally $(I - LC)A = A - LCA$. -/)]
theorem currentObserver_error_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ) (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hxh : ∀ k, xh (k + 1) = (A *ᵥ xh k + B *ᵥ u k) +
      L *ᵥ (C *ᵥ x (k + 1) - C *ᵥ (A *ᵥ xh k + B *ᵥ u k))) (k : ℕ) :
    xh (k + 1) - x (k + 1) = ((1 - L * C) * A) *ᵥ (xh k - x k) ∧
      xh (k + 1) - x (k + 1) = (A - L * C * A) *ᵥ (xh k - x k) :=
  (dt_observer_error_dynamics A B C L).2.1 u x xh hx hxh k

/-! ### The deadbeat observer (Proposition 18.4) -/

-- A deadbeat observer is exact after n steps
/-- If the prediction observer's gain `L` makes `A - LC` nilpotent (`IsNilpotent`), every error
sequence `e(k + 1) = (A - LC)e(k)` satisfies `e(k) = 0` for every `k ≥ n`, whatever `e(0)` is:
the estimate is exact after `n` steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.4. -/
@[blueprint "thm:eq-zero-of-isNilpotent-sub-mul-of-le"
  (title := "The deadbeat observer is exact after n steps")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $L \in \mathbb{R}^{n\times p}$ with $A - LC$ nilpotent, and let
    $e : \mathbb{N} \to \mathbb{R}^n$ satisfy
    \[
    e(k + 1) = (A - LC)\,e(k) \qquad\text{for all } k \in \mathbb{N}
    \]
    (the error of the prediction observer, \cref{thm:predictionObserver-error-succ}). Then
    $e(k) = 0$ for every $k \ge n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.4.
  -/)
  (proof := /-- A nilpotent $n \times n$ matrix over a field has characteristic polynomial
    $\lambda^n$, so the Cayley--Hamilton theorem gives $(A - LC)^n = 0$. By induction
    $e(k) = (A - LC)^ke(0)$, and for $k \ge n$,
    $e(k) = (A - LC)^{k-n}(A - LC)^ne(0) = 0$. -/)]
theorem eq_zero_of_isNilpotent_sub_mul_of_le (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (hL : IsNilpotent (A - L * C))
    (e : ℕ → Fin n → ℝ) (he : ∀ k, e (k + 1) = (A - L * C) *ᵥ e k) (k : ℕ) (hk : n ≤ k) :
    e k = 0 :=
  (deadbeat_observer A C).1 L hL e he k hk

-- A deadbeat observer gain exists iff every unobservable mode is zero
/-- Some gain `L ∈ ℝ^{n×p}` makes `A - LC` nilpotent (`IsNilpotent`) iff every unobservable mode
of `(A, C)` is zero: every `s ∈ ℂ` with `rank [sI - A; C] < n` is `s = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.4. -/
@[blueprint "thm:exists-isNilpotent-sub-mul-iff-forall-rank-fromRows-lt"
  (title := "A deadbeat observer exists iff every unobservable mode is zero")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$.
    Reading the real matrices as complex ones (\cref{def:matrix-complexify}), there is
    $L \in \mathbb{R}^{n\times p}$ with $A - LC$ nilpotent if and only if
    \[
    \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix} < n \implies s = 0
    \qquad\text{for every } s \in \mathbb{C} ,
    \]
    that is, every unobservable mode of $(A, C)$ is zero.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.4.
  -/)
  (proof := /-- Take a basis matrix $P$ of the observability decomposition
    (\cref{def:isObsvBasis}) and let $A_{22}$ be the unobservable block of $P^{-1}AP$
    (\cref{def:blk}); the unobservable modes are exactly the eigenvalues of $A_{22}$
    (Corollary~15.2, \cref{thm:rank-fromRows-lt-iff-mem-spectrum-of-isObsvBasis}). Theorem~18.2
    holds word for word in discrete time: $\sigma(A_{22}) \subseteq \sigma(A - LC)$ for every
    $L$, and for the gains $L = P\begin{bmatrix} L_1 \\ 0 \end{bmatrix}$,
    $\sigma(A - LC) = \sigma(A_{11} - L_1C_1) \cup \sigma(A_{22})$, where the observable pair
    $(A_{11}, C_1)$ admits any conjugate-closed spectrum for $A_{11} - L_1C_1$.
    ($\Rightarrow$) If $A - LC$ is nilpotent, every eigenvalue of $A - LC$ is zero (as in
    \cref{thm:isNilpotent-iff-spectrum-zero}), in particular every unobservable mode.
    ($\Leftarrow$) If $\sigma(A_{22}) \subseteq \{0\}$, choose $L_1$ with every eigenvalue of
    $A_{11} - L_1C_1$ equal to $0$; then $\sigma(A - LC) \subseteq \{0\}$, so $A - LC$ is
    nilpotent. -/)]
theorem exists_isNilpotent_sub_mul_iff_forall_rank_fromRows_lt (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) ↔
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
        (complexify C)).rank < n → s = 0 :=
  (deadbeat_observer A C).2.1

-- An observable pair has a deadbeat observer gain
/-- If `(A, C)` is observable, `rank 𝒪(A, C) = n` (`observabilityMatrix`), some gain
`L ∈ ℝ^{n×p}` makes `A - LC` nilpotent (`IsNilpotent`): the prediction observer can be made
deadbeat.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 18.4. -/
@[blueprint "thm:exists-isNilpotent-sub-mul-of-rank-eq"
  (title := "An observable pair has a deadbeat observer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$ with
    $\operatorname{rank}\mathcal O(A, C) = n$ (\cref{def:observabilityMatrix}). Then there is
    $L \in \mathbb{R}^{n\times p}$ such that
    \[
    A - LC \quad\text{is nilpotent,}
    \]
    so the prediction observer with gain $L$ is exact after $n$ steps
    (\cref{thm:eq-zero-of-isNilpotent-sub-mul-of-le}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~18.4.
  -/)
  (proof := /-- By duality, $\mathcal C(A^{\mathsf{T}}, C^{\mathsf{T}}) = \mathcal O(A,
      C)^{\mathsf{T}}$
    has rank $n$, so \cref{thm:exists-isNilpotent-add-mul-of-rank-eq} gives $K$ with
    $A^{\mathsf{T}} + C^{\mathsf{T}}K$ nilpotent. With $L = -K^{\mathsf{T}}$,
    $A - LC = (A^{\mathsf{T}} + C^{\mathsf{T}}K)^{\mathsf{T}}$, and the transpose of a nilpotent
    matrix is nilpotent. -/)]
theorem exists_isNilpotent_sub_mul_of_rank_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hr : (observabilityMatrix A C).rank = n) :
    ∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C) :=
  (deadbeat_observer A C).2.2 hr

end PartsD

end PartsD

end LinearSystems
