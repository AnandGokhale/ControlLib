/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Observers
public import ControlLib.LinearSystems.Stability.Continuous.LyapunovLTI
public import Architect

/-!
# Output regulation

Chapter 19 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
output regulation of constant references and disturbances; the regulator equations and the
regulator matrix; feedforward and offset-free tracking; integral action and the augmented
system, with observer-based integral control; disturbance observers and disturbance rejection;
integral action in discrete time; exosystems, the Francis equations and the internal model
principle.

George Pappas's statements and proofs, copied from LinearSystems.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/MatrixExp.lean` -/

section S5

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l06:def:expm` (part: e^{At}) For real `A`, `e^{At} = ∑ Aᵏtᵏ/k!` is the approved `expm A t`. -/
theorem expm_series (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp ((t : ℝ) • A) = NormedSpace.exp (t • A) ∧
    HasSum (fun k => (t ^ k / k.factorial) • A ^ k) (NormedSpace.exp ((t : ℝ) • A)) := by
  refine ⟨rfl, ?_⟩
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have e : (fun k : ℕ => (t ^ k / k.factorial) • A ^ k) =
      fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • A) ^ k := by
    funext k
    rw [smul_pow, smul_smul, div_eq_inv_mul]
  rw [e]
  exact h

end S5

/-! ## From `Model/LTI.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l07:ex:step` (part: general) At a constant input the state tends to the equilibrium of
`ẋ = Ax + Bū`, `-A⁻¹Bū`, provided the modes decay.
DECISION: "the modes decay" is `IsHurwitz A` (which makes `A` invertible, stated); any `x₀`. -/
theorem step_example_general (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x₀ : Fin n → ℝ) (ubar : Fin m → ℝ) :
    IsUnit A.det ∧ A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ ubar))) + B *ᵥ ubar = 0 ∧
    Tendsto (fun t => finalState A B t x₀ (fun _ => ubar)) atTop
      (𝓝 (-(A⁻¹ *ᵥ (B *ᵥ ubar)))) := by
  have hdet : IsUnit A.det := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ (complexify A) := fun h => (lt_irrefl _)
        ((isHurwitz_iff_forall_mem_spectrum _).1 hA 0 h)
    rw [spectrum.zero_mem_iff, not_not, Matrix.isUnit_iff_isUnit_det] at h0
    have hd : (complexify A).det = ((A.det : ℝ) : ℂ) := by
      change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
      exact (RingHom.map_det _ _).symm
    rw [hd, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at h0
    exact isUnit_iff_ne_zero.2 h0
  set w := B *ᵥ ubar
  refine ⟨hdet, ?_, ?_⟩
  · rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, neg_add_cancel]
  have hE := (isHurwitz_iff_tendsto_expm_mulVec A).1 hA
  have hint : ∀ t : ℝ, (∫ τ in (0)..t, NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ w) =
      A⁻¹ *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ w) + -(A⁻¹ *ᵥ w) := by
    intro t
    have hd : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun τ => -(A⁻¹ *ᵥ (NormedSpace.exp (((t - τ) : ℝ) •
        A) *ᵥ w)))
        (NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ w) τ := by
      intro τ _
      have h1 := (((expm_deriv A).2.2.2.2 w).1 (t - τ)).comp_const_sub t τ
      have h2 := (hasDerivAt_const_mulVec A⁻¹ h1).neg
      refine h2.congr_deriv ?_
      rw [mulVec_neg, neg_neg, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
    have hc : Continuous fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ w :=
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
    simp only [sub_self, sub_zero, expm_zero, one_mulVec]
    abel
  have hfs : (fun t => finalState A B t x₀ (fun _ => ubar)) =
      fun t => NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀ + (A⁻¹ *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ w) +
          -(A⁻¹ *ᵥ w)) := by
    funext t
    simp only [finalState]
    rw [hint t]
  rw [hfs]
  have hc : Continuous fun v : Fin n → ℝ => A⁻¹ *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have := (hE x₀).add (((hc.tendsto 0).comp (hE w)).add
    (tendsto_const_nhds (x := -(A⁻¹ *ᵥ w))))
  simpa [Function.comp_def] using this

end S10

/-! ## From `Stability/LTI.lean` -/

section S15

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l10:thm:main` For `A ∈ ℝⁿˣⁿ` the following are equivalent: (i) the origin of `ẋ = Ax` is
asymptotically stable; (ii) it is globally exponentially stable; (iii) `‖e^{At}‖₂ → 0`; (iv) every
eigenvalue has `Re λ < 0`; (v) for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with
`AᵀP + PA = -Q`, and `P > 0`; (vi) there exist `P = Pᵀ > 0`, `Q = Qᵀ > 0` with `AᵀP + PA = -Q`.
Global exponential stability bounds the trajectories and does not assert that they exist for all
time; for a linear system they do, by `ContinuousLTV.isForwardCompleteOn`. The equivalence of (i),
(iv), (v) and (vi) for abstract index types is `ContinuousLTI.lyapunovStability_tfae`.
DECISION: `List.TFAE`; (v) as in `l10:thm:lyapunov`. -/
theorem locallyAsymptoticallyStable_homogeneous_tfae (sys : ContinuousLTI (Fin n) U Y ℝ) :
    List.TFAE
      [sys.toContinuousSystem.zeroInput.LocallyAsymptoticallyStable 0,
        sys.toContinuousSystem.zeroInput.GloballyExponentiallyStable 0,
        Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • sys.A))) atTop (𝓝 0),
        ∀ lam ∈ spectrum ℂ (complexify sys.A), lam.re < 0,
        ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
          ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ sys.Aᵀ * P + P * sys.A = -Q) ∧ P.PosDef ∧
            ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → sys.Aᵀ * P' + P' * sys.A = -Q → P' = P,
        ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Q.PosDef ∧ sys.Aᵀ * P + P * sys.A = -Q] := by
  rw [← isHurwitz_iff_forall_mem_spectrum]
  tfae_have 1 ↔ 4 := ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz _
  tfae_have 2 ↔ 4 := (locallyExponentiallyStable_iff_globallyExponentiallyStable _
    (locallyIntegrableOn_const _)).symm.trans
      (ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz _)
  tfae_have 3 ↔ 4 := by
    rw [isHurwitz_iff_tendsto_exp]
    refine ⟨fun h => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      squeeze_zero_norm (fun t => norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j) h, fun h => ?_⟩
    simpa only [Function.comp_def, opNorm_zero] using
      ((lpNorm ℝ 2).continuous_opNorm.tendsto 0).comp h
  tfae_have 4 → 5 := fun hA Q hQ => by
    obtain ⟨P, hP, hPQ, huniq⟩ := hA.exists_posDef_unique_solution_continuous_lyapunov Q hQ
    exact ⟨P, ⟨transpose_eq_of_posSemidef hP.posSemidef, (add_comm _ _).trans hPQ⟩, hP,
      fun P' _ hP' => huniq P' ((add_comm _ _).trans hP')⟩
  tfae_have 5 → 6 := fun h => by
    obtain ⟨P, ⟨-, hPQ⟩, hP, -⟩ := h 1 Matrix.PosDef.one
    exact ⟨P, 1, hP, Matrix.PosDef.one, hPQ⟩
  tfae_have 6 → 4 := fun ⟨_, _, hP, hQ, hPQ⟩ =>
    isHurwitz_of_continuousLyapunovEquation hP hQ ((add_comm _ _).trans hPQ)
  tfae_finish

end S15

/-! ## From `Feedback/OutputRegulation.lean` -/

section S29

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
open Polynomial
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `regMatrix A B C`: the regulator matrix `Π = [A B; C 0] ∈ ℝ^{(n+p)×(n+m)}` of the plant
`ẋ = Ax + Bu`, `y = Cx` (`Matrix.fromBlocks`, rows indexed by `Fin n ⊕ Fin p`, columns by
`Fin n ⊕ Fin m`), so that `Π(x, u) = (Ax + Bu, Cx)` with the pair `(x, u)` written
`Sum.elim x u`. For a constant `r`, the regulator equations `Ax_ss + Bu_ss = 0`, `Cx_ss = r`
read `Π(x_ss, u_ss) = (0, r)` (`regMatrix_eq_iff`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.2. -/
@[blueprint "def:regMatrix"
  (title := "Regulator matrix")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. The \emph{regulator matrix} of the plant
    $\dot x = Ax + Bu$, $y = Cx$ is
    \[
    \Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix} \in \mathbb{R}^{(n + p)\times(n + m)} ,
    \]
    so that $\Pi\left[\begin{smallmatrix}x\\ u\end{smallmatrix}\right] =
    \left[\begin{smallmatrix}Ax + Bu\\ Cx\end{smallmatrix}\right]$. For a constant
    $r \in \mathbb{R}^p$, the \emph{regulator equations}
    $Ax_{ss} + Bu_{ss} = 0$, $Cx_{ss} = r$ in the unknowns $x_{ss} \in \mathbb{R}^n$,
    $u_{ss} \in \mathbb{R}^m$ are, in block form,
    $\Pi\left[\begin{smallmatrix}x_{ss}\\ u_{ss}\end{smallmatrix}\right] =
    \left[\begin{smallmatrix}0\\ r\end{smallmatrix}\right]$ (\cref{thm:regMatrix-eq-iff}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.2.
  -/)]
def regMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks A B C 0

/-- `SolvesOutputRegulation sys E M ctrl S_r S_d`: the linear time-invariant controller `ctrl`,
`ż = Fz + G(w, r)`, `u = Hz + J(w, r)`, of order `k`, driven by the measurement `w = Mx`
(`M = C` for output feedback, `M = I` when the state is measured) and the reference `r`,
solves the output regulation problem for the plant `sys` with a disturbance entering through `E`
(`ContinuousLTI.withDisturbance`), `ẋ = Ax + Bu + Ed`, `y = Cx`, with reference
class `S_r` and disturbance class `S_d`:
(R1) with `r = 0` and `d = 0`, every closed-loop solution `(x, z)` tends to `0`;
(R2) for every piecewise-continuous `r ∈ S_r` and `d ∈ S_d` and every closed-loop solution,
the tracking error `e(t) = y(t) - r(t)` tends to `0`.
Solutions are the trajectories on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`), with plant input
`(u, d)` through `[B E]` (`Matrix.fromCols B E`); every solution stands for every initial
condition. A static controller is the case `k = 0`. For the linear closed loop, "asymptotically
stable" in (R1) is read as "every solution tends to `0`".

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.1. -/
@[blueprint "def:solvesOutputRegulation"
  (title := "Output regulation problem")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$ (the plant
    $\dot x = Ax + Bu + Ed$, $y = Cx$), $M \in \mathbb{R}^{l\times n}$,
    $F \in \mathbb{R}^{k\times k}$, $G \in \mathbb{R}^{k\times(l + p)}$,
    $H \in \mathbb{R}^{m\times k}$, $J \in \mathbb{R}^{m\times(l + p)}$, and let
    $\mathcal S_r$, $\mathcal S_d$ be sets of signals $\mathbb{R} \to \mathbb{R}^p$ and
    $\mathbb{R} \to \mathbb{R}^q$. The controller
    \[
    \dot z = Fz + G\begin{bmatrix}w\\ r\end{bmatrix} , \qquad
    u = Hz + J\begin{bmatrix}w\\ r\end{bmatrix} , \qquad w = Mx ,
    \]
    \emph{solves the output regulation problem} (with reference class $\mathcal S_r$ and
    disturbance class $\mathcal S_d$) if
    \begin{enumerate}[label=(R\arabic*),leftmargin=3em]
    \item for all $x : \mathbb{R} \to \mathbb{R}^n$ and $z : \mathbb{R} \to \mathbb{R}^k$ such
      that $x$ solves $\dot x = Ax + Bu$ with $u = Hz + JMx$ (that is, $r = 0$, $d = 0$) and $z$
      solves $\dot z = Fz + G\left[\begin{smallmatrix}Mx\\ 0\end{smallmatrix}\right]$, both on
      $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}), $x(t) \to 0$ and $z(t) \to 0$ as
      $t \to \infty$ \hfill (internal stability);
    \item for every $r \in \mathcal S_r$ and $d \in \mathcal S_d$, both piecewise continuous on
      $[0, \infty)$ (\cref{def:isPiecewiseContinuous}), and all $x$, $z$ such that $x$ solves
      $\dot x = Ax + Bu + Ed$ with
      $u = Hz + J\left[\begin{smallmatrix}Mx\\ r\end{smallmatrix}\right]$ and $z$ solves
      $\dot z = Fz + G\left[\begin{smallmatrix}Mx\\ r\end{smallmatrix}\right]$, both on
      $[0, \infty)$, the tracking error satisfies
      $e(t) = Cx(t) - r(t) \to 0$ as $t \to \infty$ \hfill (asymptotic regulation).
    \end{enumerate}
    Here $M = C$ is output feedback and $M = I$ state feedback; $k = 0$ is a static
    controller. Since every initial condition gives a solution, ``every solution'' is the book's
    ``every initial condition''; for the linear closed loop, the book's asymptotic stability in
    (R1) is read as every solution tending to $0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.1.
  -/)]
def SolvesOutputRegulation {q k l : ℕ} (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (M : Matrix (Fin l) (Fin n) ℝ)
    (ctrl : ContinuousLTI (Fin k) (Fin l ⊕ Fin p) (Fin m) ℝ) (Sr : Set (ℝ → Fin p → ℝ))
    (Sd : Set (ℝ → Fin q → ℝ)) : Prop :=
  (∀ (x : ℝ → Fin n → ℝ) (z : ℝ → Fin k → ℝ),
      (sys.withDisturbance E).IsTrajectoryOn (fun t =>
        Sum.elim (ctrl.C *ᵥ z t + ctrl.D *ᵥ Sum.elim (M *ᵥ x t) 0) 0) x (Set.Ici 0) →
      ctrl.IsTrajectoryOn (fun t => Sum.elim (M *ᵥ x t) 0) z
        (Set.Ici 0) →
      Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0)) ∧
  ∀ r ∈ Sr, ∀ d ∈ Sd, IsPiecewiseContinuous 0 r → IsPiecewiseContinuous 0 d →
    ∀ (x : ℝ → Fin n → ℝ) (z : ℝ → Fin k → ℝ),
    (sys.withDisturbance E).IsTrajectoryOn (fun t =>
      Sum.elim (ctrl.C *ᵥ z t + ctrl.D *ᵥ Sum.elim (M *ᵥ x t) (r t)) (d t)) x (Set.Ici 0) →
    ctrl.IsTrajectoryOn (fun t => Sum.elim (M *ᵥ x t) (r t)) z
      (Set.Ici 0) →
    Tendsto (fun t => sys.C *ᵥ x t - r t) atTop (𝓝 0)

/-- `exoClass S Q`: the class of signals `r(t) = Qw(t)` generated by the exosystem `ẇ = Sw`,
`w ∈ ℝˢ`, as the initial state `w(0) = w₀` ranges over `ℝˢ`, with the exosystem's solutions
`w(t) = e^{St}w₀` for all real `t` (`NormedSpace.exp (t • S)`). With the reference output `Q` it is
the book's reference class `S_r = exoClass S Q`; with the disturbance output `F ∈ ℝ^{q×s}` it is the
disturbance class `S_d = exoClass S F`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.6. -/
@[blueprint "def:exoClass"
  (title := "Exosystem")
  (statement := /-- Let $S \in \mathbb{R}^{s\times s}$ and $Q \in \mathbb{R}^{p\times s}$. The
    \emph{exosystem} $\dot w = Sw$, $w \in \mathbb{R}^s$, with output $r = Qw$ generates the
    class of signals
    \[
    \mathcal S(S, Q) = \bigl\{\, r : \mathbb{R} \to \mathbb{R}^p \bigm|
    \exists w_0 \in \mathbb{R}^s,\ \forall t \in \mathbb{R},\ r(t) = Qe^{St}w_0 \,\bigr\} ,
    \]
    the outputs $Qw(t)$ of the exosystem's solutions $w(t) = e^{St}w(0)$ as $w(0)$ ranges over
    $\mathbb{R}^s$. For an exosystem with reference output $Q \in \mathbb{R}^{p\times s}$ and
    disturbance output $F \in \mathbb{R}^{q\times s}$, $r = Qw$ and $d = Fw$, the reference and
    disturbance classes $\mathcal S_r$, $\mathcal S_d$ of the output regulation problem
    (\cref{def:solvesOutputRegulation}) are $\mathcal S(S, Q)$ and $\mathcal S(S, F)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.6.
  -/)]
def exoClass {s : ℕ} (S : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin p) (Fin s) ℝ) :
    Set (ℝ → Fin p → ℝ) :=
  {r | ∃ w₀ : Fin s → ℝ, ∀ t, r t = Q *ᵥ (NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀)}

/-- Helper (no book label, l19:thm:feedforward): for Hurwitz `M`, `‖e^{Mt}c‖₂` decays exponentially.
-/
lemma expm_mulVec_exp_bound {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : IsHurwitz M)
    (c : Fin k → ℝ) : ∃ K α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
      lpNorm ℝ 2 (NormedSpace.exp ((t : ℝ) • M) *ᵥ c) ≤ K
          * Real.exp (-α * t) := by
  obtain ⟨K, -, α, hα, hK⟩ := hM.exists_norm_toEuclideanCLM_exp_le
  refine ⟨K * lpNorm ℝ 2 c, α, hα, fun t ht => ?_⟩
  calc lpNorm ℝ 2 (NormedSpace.exp (t • M) *ᵥ c)
      ≤ ‖toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))‖ * lpNorm ℝ 2 c :=
        (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M))).le_opNorm (WithLp.toLp 2 c)
    _ ≤ K * Real.exp (-α * t) * lpNorm ℝ 2 c :=
        mul_le_mul_of_nonneg_right (hK t ht) (apply_nonneg _ _)
    _ = K * lpNorm ℝ 2 c * Real.exp (-α * t) := by ring

/-- Helper (no book label, l19:def:integral): `Fin.append x y` is `Sum.elim x y` read through
`finSumFinEquiv`. -/
lemma append_eq_elim_comp {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    Fin.append x y = Sum.elim x y ∘ finSumFinEquiv.symm := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- Helper (no book label, l19:def:integral): a block matrix re-indexed to `Fin (a + b)` acting on
`Fin.append x y`. -/
lemma reindex_mulVec_append {a b c d : ℕ} (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) ℝ)
    (x : Fin c → ℝ) (y : Fin d → ℝ) :
    reindex finSumFinEquiv finSumFinEquiv M *ᵥ Fin.append x y =
      (M *ᵥ Sum.elim x y) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv, append_eq_elim_comp]
  simp [Function.comp_assoc]

/-- Helper (no book label, l19:def:integral): a matrix with re-indexed rows acting on a vector. -/
lemma reindex_left_mulVec {a b c : ℕ} (M : Matrix (Fin a ⊕ Fin b) (Fin c) ℝ) (v : Fin c → ℝ) :
    reindex finSumFinEquiv (Equiv.refl _) M *ᵥ v = (M *ᵥ v) ∘ finSumFinEquiv.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv]
  rfl

/-- Helper (no book label, l19:def:integral): a matrix with re-indexed columns acting on `Fin.append
x y`. -/
lemma reindex_right_mulVec_append {a c d : ℕ} (M : Matrix (Fin a) (Fin c ⊕ Fin d) ℝ)
    (x : Fin c → ℝ) (y : Fin d → ℝ) :
    reindex (Equiv.refl _) finSumFinEquiv M *ᵥ Fin.append x y = M *ᵥ Sum.elim x y := by
  rw [reindex_apply, submatrix_mulVec_equiv, append_eq_elim_comp]
  simp [Function.comp_assoc]

/-- Helper (no book label, l19:thm:feedforward): a Hurwitz matrix is invertible. -/
lemma isUnit_det_of_isHurwitz {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsHurwitz M) :
    IsUnit M.det :=
  (step_example_general M (1 : Matrix (Fin k) (Fin k) ℝ) hM 0 0).1

/-- Helper (no book label, l19:thm:feedforward): with a constant input, `x(t) - x_ss = e^{Mt}(x(0) -
x_ss)`, `x_ss = -M⁻¹Bv`. -/
lemma isTrajectoryOn_const_eq {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ContinuousLTI (Fin k) ι Y ℝ) (hM : IsUnit sys.A.det) (v : ι → ℝ)
    (x : ℝ → Fin k → ℝ)
    (hx : sys.IsTrajectoryOn (fun _ => v) x (Set.Ici 0)) :
    ∀ t, 0 ≤ t → x t - -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)) =
      NormedSpace.exp ((t : ℝ) • sys.A) *ᵥ (x 0 - -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v))) := by
  set xs := -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)) with hxs
  have hMxs : sys.A *ᵥ xs = -(sys.B *ᵥ v) := by
    rw [hxs, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  have he : sys.IsTrajectoryOn 0 (fun t => -xs + x t) (Set.Ici 0) :=
    ContinuousSystem.IsTrajectoryOn.semiconj (.id ℝ _) (-xs)
      (fun _ y => by simp [mulVec_add, mulVec_neg, hMxs, add_comm]) hx
  intro t ht
  simpa [neg_add_eq_sub] using
    ContinuousLTI.eq_exp_of_isTrajectoryOn _ Set.ordConnected_Ici he Set.self_mem_Ici ht

/-- If `M` is Hurwitz and `x` solves `ẋ = Mx + Bv` on `[0, ∞)` with a constant input `v`, then
`C(x(t) - x_ss)` decays exponentially for every matrix `C`, where `x_ss = -M⁻¹Bv`:
`‖C(x(t) - x_ss)‖₂ ≤ K e^{-αt}` for some `K` and `α > 0`. With `C = I`, `M = A + BK` and
`v = Nr` this is the state part of setpoint tracking by feedforward:
`x(t) → x_ss = -(A + BK)⁻¹BNr` exponentially.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.1. -/
@[blueprint "thm:isTrajectoryOn-const-exp-bound"
  (title := "Exponential convergence under a constant input")
  (statement := /-- Let $M \in \mathbb{R}^{k\times k}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{k\times m}$ (the columns indexed by a
    finite set), $v \in \mathbb{R}^m$ and $C \in \mathbb{R}^{a\times k}$, and let $x$ solve
    $\dot x = Mx + Bv$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}, constant input
    $v$). Put $x_{ss} = -M^{-1}Bv$. Then there are $K \in \mathbb{R}$ and $\alpha > 0$ with
    \[
    \bigl\lVert C\bigl(x(t) - x_{ss}\bigr)\bigr\rVert_2 \le K e^{-\alpha t} \qquad (t \ge 0) .
    \]
    In particular (\emph{setpoint tracking by feedforward, the state part}): if $A + BK$ is
    Hurwitz and $x$ solves the closed loop $\dot x = (A + BK)x + BNr$ on $[0, \infty)$, then
    $x(t) \to x_{ss} = -(A + BK)^{-1}BNr$ exponentially ($C = I$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.1 (the state part; the output part is \cref{thm:feedforward-output-tendsto-exp}).
  -/)
  (proof := /-- A Hurwitz matrix has no eigenvalue $0$, so $M$ is invertible and
    $Mx_{ss} = -Bv$. Hence $x - x_{ss}$ is a trajectory of $\dot e = Me$, so
    $x(t) - x_{ss} = e^{Mt}\bigl(x(0) - x_{ss}\bigr)$ for $t \ge 0$. Since $M$ is Hurwitz,
    $e^{Mt}$ decays exponentially (\cref{thm:isHurwitz-exists-norm-toEuclideanCLM-exp-le}),
    so $\lVert e^{Mt}(x(0) - x_{ss})\rVert_2 \le K_0 e^{-\alpha t}$, and
    $\lVert Cw\rVert_2 \le \lVert C\rVert_2\lVert w\rVert_2$
    (\cref{lem:vectorNorm-le-opNormFromTo}) gives the bound with
    $K = \lVert C\rVert_2K_0$. -/)]
lemma isTrajectoryOn_const_exp_bound {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ContinuousLTI (Fin k) ι Y ℝ) (hM : IsHurwitz sys.A) (v : ι → ℝ)
    (x : ℝ → Fin k → ℝ)
    (hx : sys.IsTrajectoryOn (fun _ => v) x (Set.Ici 0)) {a : ℕ}
    (C : Matrix (Fin a) (Fin k) ℝ) :
    ∃ K α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
      lpNorm ℝ 2 (C *ᵥ (x t - -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)))) ≤
        K * Real.exp (-α * t) := by
  obtain ⟨K, α, hα, hK⟩ := expm_mulVec_exp_bound sys.A hM (x 0 - -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)))
  refine ⟨opNormFromTo (lpNorm ℝ 2) (lpNorm ℝ 2) C * K, α, hα, fun t ht => ?_⟩
  rw [isTrajectoryOn_const_eq sys (isUnit_det_of_isHurwitz hM) v x hx t ht]
  refine (le_opNormFromTo (lpNorm ℝ 2) _ C _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK t ht) (opNormFromTo_nonneg _ _ C)

/-- Helper (no book label, l19:thm:feedforward): if a trajectory and its input converge, the limits
are an equilibrium. -/
lemma isTrajectoryOn_limit_eq_zero (sys : ContinuousLTI (Fin n) (Fin m) Y ℝ)
    (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : sys.IsTrajectoryOn u x (Set.Ici 0)) (xb : Fin n → ℝ)
    (ub : Fin m → ℝ)
    (hxl : Tendsto x atTop (𝓝 xb)) (hul : Tendsto u atTop (𝓝 ub)) :
    sys.A *ᵥ xb + sys.B *ᵥ ub = 0 := by
  by_contra hL
  set L := sys.A *ᵥ xb + sys.B *ᵥ ub
  set f' : ℝ → Fin n → ℝ := fun s => sys.A *ᵥ x s + sys.B *ᵥ u s
  have hf'l : Tendsto f' atTop (𝓝 L) :=
    (((continuous_const.matrix_mulVec continuous_id).tendsto xb).comp hxl).add
      (((continuous_const.matrix_mulVec continuous_id).tendsto ub).comp hul)
  let φ : (Fin n → ℝ) →L[ℝ] ℝ := ∑ j, L j • ContinuousLinearMap.proj j
  have hφ : ∀ v, φ v = L ⬝ᵥ v := fun v => by
    simp [φ, dotProduct]
  set ℓ := L ⬝ᵥ L
  have hℓ : 0 < ℓ := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hL))
  have h1 : ∀ᶠ s in atTop, ℓ / 2 < φ (f' s) := by
    have := (φ.continuous.tendsto L).comp hf'l
    rw [Function.comp_def, hφ] at this
    exact this.eventually (lt_mem_nhds (half_lt_self hℓ))
  have h2 : ∀ᶠ s in atTop, dist (φ (x s)) (φ xb) < 1 :=
    Metric.tendsto_nhds.1 ((φ.continuous.tendsto xb).comp hxl) 1 one_pos
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 0)))
  set t := T0 + 4 / ℓ + 1
  have hle : T0 ≤ t := by
    have : 0 < 4 / ℓ := by positivity
    linarith
  have hT0' : 0 ≤ T0 := (hT0 T0 le_rfl).2.2
  obtain ⟨Hi, hFTC⟩ : IntervalIntegrable f' MeasureTheory.volume T0 t ∧
      x t - x T0 = ∫ s in T0..t, f' s := hx T0 t hle fun _ hs => hT0'.trans hs.1
  have hφint : IntervalIntegrable (fun s => φ (f' s)) MeasureTheory.volume T0 t :=
    ⟨φ.integrable_comp Hi.1, φ.integrable_comp Hi.2⟩
  have hmono := intervalIntegral.integral_mono_on hle intervalIntegrable_const hφint
    (fun s hs => (hT0 s hs.1).1.le)
  rw [intervalIntegral.integral_const, φ.intervalIntegral_comp_comm Hi, ← hFTC, map_sub,
    smul_eq_mul] at hmono
  have ha := (hT0 t hle).2.1
  have hb := (hT0 T0 le_rfl).2.1
  rw [Real.dist_eq, abs_lt] at ha hb
  have : (t - T0) * (ℓ / 2) = 2 + ℓ / 2 := by
    simp only [t]; field_simp; ring
  linarith

/-- Helper (no book label, l19:pro:regmatrix): for invertible `M`, `Mv = w ↔ v = M⁻¹w`. -/
lemma mulVec_eq_iff_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (v w : ι → ℝ) :
    M *ᵥ v = w ↔ v = M⁻¹ *ᵥ w := by
  constructor
  · rintro rfl; rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  · rintro rfl; rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

/-- The regulator equations `Ax_ss + Bu_ss = 0`, `Cx_ss = r` hold iff, in block form,
`Π(x_ss, u_ss) = (0, r)` with the regulator matrix `Π = [A B; C 0]` (`regMatrix`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.2. -/
@[blueprint "thm:regMatrix-eq-iff"
  (title := "The regulator equations in block form")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $r \in \mathbb{R}^p$, $x_{ss} \in \mathbb{R}^n$ and
    $u_{ss} \in \mathbb{R}^m$, and let $\Pi$ be the regulator matrix (\cref{def:regMatrix}).
    Then
    \[
    Ax_{ss} + Bu_{ss} = 0 \ \text{and}\ Cx_{ss} = r
    \iff
    \Pi\begin{bmatrix}x_{ss}\\ u_{ss}\end{bmatrix} = \begin{bmatrix}0\\ r\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.2.
  -/)
  (proof := /-- By block multiplication,
    $\Pi\left[\begin{smallmatrix}x_{ss}\\ u_{ss}\end{smallmatrix}\right] =
    \left[\begin{smallmatrix}Ax_{ss} + Bu_{ss}\\ Cx_{ss}\end{smallmatrix}\right]$, and two
    block vectors are equal if and only if their blocks are. -/)]
lemma regMatrix_eq_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r : Fin p → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ) :
    (A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
      regMatrix A B C *ᵥ Sum.elim xss uss = Sum.elim (0 : Fin n → ℝ) r := by
  rw [regMatrix, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]
  · intro h
    exact ⟨by simpa using congrArg (· ∘ Sum.inl) h, by simpa using congrArg (· ∘ Sum.inr) h⟩

/-- For `p = m` and a gain `K` with `A + BK` invertible, the regulator matrix
`Π = [A B; C 0]` is invertible iff the `m × m` matrix `C(A + BK)⁻¹B` is.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.1. -/
@[blueprint "thm:isUnit-det-regMatrix-iff"
  (title := "The regulator matrix is invertible iff $C(A + BK)^{-1}B$ is")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$ and $K \in \mathbb{R}^{m\times n}$ with $A + BK$ invertible.
    Then the regulator matrix $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$
    (\cref{def:regMatrix}) is invertible if and only if the $m\times m$ matrix
    \[
    C(A + BK)^{-1}B
    \]
    is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.1, (i) $\Leftrightarrow$ (ii).
  -/)
  (proof := /-- By \cref{thm:fromBlocks-add-mul-eq-regMatrix-mul},
    $\begin{bmatrix}A + BK & B\\ C & 0\end{bmatrix} = \Pi\begin{bmatrix}I & 0\\ K & I\end{bmatrix}$,
    and the second factor is block triangular with identity diagonal blocks, of determinant
    $1$; so $\det\Pi = \det\begin{bmatrix}A + BK & B\\ C & 0\end{bmatrix}$. Block elimination
    with the invertible block $A + BK$ (the Schur complement) gives
    $\det\begin{bmatrix}A + BK & B\\ C & 0\end{bmatrix} =
    \det(A + BK)\det\bigl(-C(A + BK)^{-1}B\bigr) =
    (-1)^m\det(A + BK)\det\bigl(C(A + BK)^{-1}B\bigr)$. Since $\det(A + BK) \ne 0$, this is
    nonzero if and only if $\det\bigl(C(A + BK)^{-1}B\bigr) \ne 0$. -/)]
lemma isUnit_det_regMatrix_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsUnit (A + B * K).det) :
    IsUnit (regMatrix A B C).det ↔ IsUnit (C * (A + B * K)⁻¹ * B).det := by
  have h1 : Matrix.fromBlocks (A + B * K) B C 0 =
      regMatrix A B C * (Matrix.fromBlocks 1 0 K 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) := by
    rw [regMatrix, fromBlocks_multiply]; simp
  have h2 : (regMatrix A B C).det = (Matrix.fromBlocks (A + B * K) B C 0).det := by
    rw [h1, det_mul, det_fromBlocks_zero₁₂]; simp
  let _ := invertibleOfIsUnitDet _ hK
  rw [h2, det_fromBlocks₁₁, invOf_eq_nonsing_inv, zero_sub, det_neg]
  simp only [isUnit_iff_ne_zero, ne_eq, mul_eq_zero, not_or, Fintype.card_fin, pow_eq_zero_iff',
    neg_eq_zero, one_ne_zero, false_and, not_false_eq_true, true_and]
  exact ⟨fun h => h.2, fun h => ⟨isUnit_iff_ne_zero.1 hK, h⟩⟩

/-- Helper (no book label, l19:thm:feedforward): for stabilizable `(A, B)`, `ηᵀ[A, B] = 0` forces `η
= 0`. -/
lemma vecMul_eq_zero_of_isStabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hs : IsStabilizable A B) (η : Fin n → ℝ) (hA : η ᵥ* A = 0) (hB : η ᵥ* B = 0) : η = 0 := by
  by_contra hη
  refine (isStabilizable_iff_forall_left_eigenvector A B).1 hs (fun i => (η i : ℂ)) ?_ 0 le_rfl
    ?_ ?_
  · intro h; apply hη; ext i; have := congrFun h i; simpa using this
  · rw [ofReal_vecMul_toℂ, hA, zero_smul]; ext; simp
  · rw [ofReal_vecMul_toℂ, hB]; ext; simp

/-- For `p = m` and `(A, B)` stabilizable: if the regulator equations `Ax̄ + Bū = 0`, `Cx̄ = r`
have a solution for every `r`, the regulator matrix `Π = [A B; C 0]` is invertible.
Contrapositively, a singular `Π` leaves some `r` for which no constant pair `(x̄, ū)` satisfies
the regulator equations: the first half of the converse of setpoint tracking by feedforward.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.1. -/
@[blueprint "thm:isUnit-det-regMatrix-of-forall"
  (title := "Solvable regulator equations make the regulator matrix invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{m\times n}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}).
    If for every $r \in \mathbb{R}^m$ there are $\bar x \in \mathbb{R}^n$ and
    $\bar u \in \mathbb{R}^m$ with
    \[
    A\bar x + B\bar u = 0 , \qquad C\bar x = r ,
    \]
    then the regulator matrix $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$
    (\cref{def:regMatrix}) is invertible. Equivalently: if $\Pi$ is singular, some $r$ admits no
    such pair $(\bar x, \bar u)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.1 (the converse, first half).
  -/)
  (proof := /-- It suffices that $\eta^{\mathsf{T}}\Pi = 0$ forces $\eta = 0$. Write
    $\eta = (\eta_1, \eta_2)$; then $\eta_1^{\mathsf{T}}A + \eta_2^{\mathsf{T}}C = 0$ and
    $\eta_1^{\mathsf{T}}B = 0$. For the $j$-th unit vector $e_j$ pick $(\bar x, \bar u)$ with
    $A\bar x + B\bar u = 0$ and $C\bar x = e_j$; then
    $(\eta_2)_j = \eta_2^{\mathsf{T}}C\bar x = -\eta_1^{\mathsf{T}}A\bar x =
    \eta_1^{\mathsf{T}}B\bar u = 0$. So $\eta_2 = 0$, hence $\eta_1^{\mathsf{T}}A = 0 =
    0\cdot\eta_1^{\mathsf{T}}$ and $\eta_1^{\mathsf{T}}B = 0$; as $(A, B)$ is stabilizable and
    $\operatorname{Re} 0 \ge 0$, the eigenvector test
    (\cref{thm:isStabilizable-iff-forall-left-eigenvector}) gives $\eta_1 = 0$. -/)]
lemma isUnit_det_regMatrix_of_forall (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (hs : IsStabilizable A B)
    (h : ∀ r : Fin m → ℝ, ∃ (xb : Fin n → ℝ) (ub : Fin m → ℝ),
      A *ᵥ xb + B *ᵥ ub = 0 ∧ C *ᵥ xb = r) :
    IsUnit (regMatrix A B C).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  suffices H : ∀ η, η ᵥ* regMatrix A B C = 0 → η = 0 by
    intro a b hab
    exact sub_eq_zero.1 (H (a - b) (by rw [sub_vecMul]; exact sub_eq_zero.2 hab))
  intro η hη
  rw [regMatrix, vecMul_fromBlocks] at hη
  set η1 : Fin n → ℝ := fun i => η (Sum.inl i)
  set η2 : Fin m → ℝ := fun i => η (Sum.inr i)
  have h1 : η1 ᵥ* A + η2 ᵥ* C = 0 := by
    ext i; have := congrFun hη (Sum.inl i); simpa [η1, η2, Function.comp_def] using this
  have h2 : η1 ᵥ* B = 0 := by
    ext i; have := congrFun hη (Sum.inr i); simpa [η1, η2, Function.comp_def] using this
  have hη2 : η2 = 0 := by
    ext j
    obtain ⟨xb, ub, he, hc⟩ := h (Pi.single j 1)
    have := congrArg (η1 ⬝ᵥ ·) he
    simp only [dotProduct_add, dotProduct_mulVec, h2, zero_dotProduct, add_zero,
      dotProduct_zero] at this
    rw [eq_neg_of_add_eq_zero_left h1, neg_dotProduct, ← dotProduct_mulVec, hc] at this
    simpa using this
  have hη1 : η1 = 0 := vecMul_eq_zero_of_isStabilizable A B hs η1
    (by rw [hη2, zero_vecMul, add_zero] at h1; exact h1) h2
  ext (i | i)
  · exact congrFun hη1 i
  · exact congrFun hη2 i

/-- Helper (no book label, l19:pro:offset): with `M` Hurwitz and a constant input, `x(t) → -M⁻¹Bv`.
-/
lemma tendsto_isTrajectoryOn_const {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ContinuousLTI (Fin k) ι Y ℝ) (hM : IsHurwitz sys.A) (v : ι → ℝ)
    (x : ℝ → Fin k → ℝ)
    (hx : sys.IsTrajectoryOn (fun _ => v) x (Set.Ici 0)) :
    Tendsto x atTop (𝓝 (-(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)))) := by
  have h := isTrajectoryOn_const_eq sys (isUnit_det_of_isHurwitz hM) v x hx
  have := (tendsto_const_nhds (x := -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v)))).add
    ((isHurwitz_iff_tendsto_expm_mulVec sys.A).1 hM (x 0 - -(sys.A⁻¹ *ᵥ (sys.B *ᵥ v))))
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← h t ht]; abel

/-- Helper (no book label, l19:pro:offset): a static state feedback turns a plant solution into a
closed-loop solution with constant input. -/
lemma isTrajectoryOn_closedLoop {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sys : ContinuousLTI (Fin k) ι Y ℝ) (F : (Fin k → ℝ) → ι → ℝ)
    (Mcl : Matrix (Fin k) (Fin k) ℝ) (w : Fin k → ℝ)
    (hrel : ∀ v, sys.A *ᵥ v + sys.B *ᵥ F v = Mcl *ᵥ v + w) (x : ℝ → Fin k → ℝ)
    (hx : sys.IsTrajectoryOn (fun t => F (x t)) x (Set.Ici 0)) :
    (⟨Mcl, 1, 1, 0⟩ : ContinuousLTI (Fin k) (Fin k) (Fin k) ℝ).IsTrajectoryOn
      (fun _ => w) x (Set.Ici 0) :=
  ContinuousSystem.IsTrajectoryOn.congr_vectorField hx fun t _ => by simpa using hrel (x t)

/-- Helper (no book label, l19:pro:offset): matrices agreeing on every vector are equal. -/
lemma ext_of_mulVec {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) ℝ) (h : ∀ v, X *ᵥ v = Y *ᵥ v) :
    X = Y := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

/-- `l19:pro:regmatrix` For `p = m` and any `K` with `A + BK` invertible:
`[A + BK, B; C, 0] = Π[I, 0; K, I]`; `Π` is invertible iff `C(A + BK)⁻¹B` is; then the regulator
equations have, for every `r`, the unique solution `(x_ss, u_ss) = Π⁻¹(0, r)`, and the feedforward
gain is `N = -(C(A + BK)⁻¹B)⁻¹`.
DECISION: "the feedforward gain is `N`" is read through its definition in §19.2,
`Nr = u_ss - Kx_ss` for every `r`; invertibility is `IsUnit det`, guarding every `⁻¹`. -/
private theorem regMatrix_feedforward_gain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsUnit (A + B * K).det) :
    Matrix.fromBlocks (A + B * K) B C 0 =
      regMatrix A B C * (Matrix.fromBlocks 1 0 K 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) ∧
    (IsUnit (regMatrix A B C).det ↔ IsUnit (C * (A + B * K)⁻¹ * B).det) ∧
    (IsUnit (regMatrix A B C).det → ∀ (r : Fin m → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ),
      (A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
        Sum.elim xss uss = (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r) ∧
    (IsUnit (regMatrix A B C).det → ∀ r : Fin m → ℝ,
      let xu := (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r
      (-(C * (A + B * K)⁻¹ * B)⁻¹) *ᵥ r =
        (fun i => xu (Sum.inr i)) - K *ᵥ (fun i => xu (Sum.inl i))) := by
  have h3 : IsUnit (regMatrix A B C).det → ∀ (r : Fin m → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ),
      (A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
        Sum.elim xss uss = (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r := fun hP r xss uss =>
    (regMatrix_eq_iff A B C r xss uss).trans (mulVec_eq_iff_eq_inv_mulVec _ hP _ _)
  refine ⟨by rw [regMatrix, fromBlocks_multiply]; simp, isUnit_det_regMatrix_iff A B C K hK, h3,
    fun hP r => ?_⟩
  intro xu
  set M := A + B * K
  set G := C * M⁻¹ * B
  have hG : IsUnit G.det := (isUnit_det_regMatrix_iff A B C K hK).1 hP
  set xss : Fin n → ℝ := fun i => xu (Sum.inl i)
  set uss : Fin m → ℝ := fun i => xu (Sum.inr i)
  have hxu : Sum.elim xss uss = xu := by ext (i | i) <;> rfl
  obtain ⟨he1, he2⟩ := (h3 hP r xss uss).2 hxu
  set v := uss - K *ᵥ xss
  have hMv : M *ᵥ xss + B *ᵥ v = 0 := by
    simp only [M, v, add_mulVec, mulVec_sub, ← mulVec_mulVec]
    rw [← he1]; abel
  have hx : xss = -(M⁻¹ *ᵥ (B *ᵥ v)) := by
    have : M *ᵥ xss = -(B *ᵥ v) := eq_neg_of_add_eq_zero_left hMv
    rw [(mulVec_eq_iff_eq_inv_mulVec M hK _ _).1 this, mulVec_neg]
  have hr : r = -(G *ᵥ v) := by
    rw [← he2, hx, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  change -G⁻¹ *ᵥ r = v
  rw [hr, neg_mulVec, mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]

/-- `l19:thm:feedforward` Setpoint tracking by feedforward: for `p = m`, `(A, B)` stabilizable and
`Π` invertible, every `K` with `A + BK` Hurwitz and `N = -(C(A + BK)⁻¹B)⁻¹` give, for every constant
`r` and every initial state, `x(t) → x_ss = -(A + BK)⁻¹BNr` and `y(t) → r` exponentially.
Conversely, if `Π` is singular, some `r` cannot be held: no constants `(x̄, ū)` satisfy `Ax̄ + Bū =
0`,
`Cx̄ = r`, and no input brings the state and the input to rest with output `r`.
DECISION: the closed loop is `ẋ = (A + BK)x + B(Nr)` with constant input; "no controller of any kind
brings the state and the input to rest with output `r`": no trajectory of `ẋ = Ax + Bu`, under any
input `u`, has `x(t) → x̄`, `u(t) → ū` with `Cx̄ = r`; the converse keeps the theorem's standing
hypotheses `p = m` and `(A, B)` stabilizable (without them it is false: `A = 0`, `B = 0`). -/
private theorem feedforward_regulation (sys : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ)
    (hs : IsStabilizable sys.A sys.B) :
    (IsUnit (regMatrix sys.A sys.B sys.C).det → ∀ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz
    (sys.A + sys.B * K) →
      let N := -(sys.C * (sys.A + sys.B * K)⁻¹ * sys.B)⁻¹
      ∀ (r : Fin m → ℝ) (x : ℝ → Fin n → ℝ),
        (sys.stateFeedback K).IsTrajectoryOn (fun _ => N *ᵥ r) x
          (Set.Ici 0) →
        let xss := -((sys.A + sys.B * K)⁻¹ * sys.B * N) *ᵥ r
        (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          lpNorm ℝ 2 (x t - xss) ≤ c * Real.exp (-α * t)) ∧
        ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          lpNorm ℝ 2 (sys.C *ᵥ x t - r) ≤ c * Real.exp (-α * t)) ∧
    (¬ IsUnit (regMatrix sys.A sys.B sys.C).det → ∃ r : Fin m → ℝ,
      (¬ ∃ (xb : Fin n → ℝ) (ub : Fin m → ℝ), sys.A *ᵥ xb + sys.B *ᵥ ub = 0 ∧ sys.C *ᵥ xb = r) ∧
      ¬ ∃ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (xb : Fin n → ℝ) (ub : Fin m → ℝ),
        sys.IsTrajectoryOn u x (Set.Ici 0) ∧
          Tendsto x atTop (𝓝 xb) ∧
          Tendsto u atTop (𝓝 ub) ∧
          sys.C *ᵥ xb = r) := by
  refine ⟨fun hP K hH => ?_, fun hP => ?_⟩
  · intro N r x hx xss
    have hK := isUnit_det_of_isHurwitz hH
    have hG : IsUnit (sys.C * (sys.A + sys.B * K)⁻¹ * sys.B).det :=
      (isUnit_det_regMatrix_iff sys.A sys.B sys.C K hK).1 hP
    have hxss : xss = -((sys.A + sys.B * K)⁻¹ *ᵥ (sys.B *ᵥ (N *ᵥ r))) := by
      simp only [xss, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hCx : sys.C *ᵥ xss = r := by
      rw [hxss, mulVec_neg, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [N, Matrix.mul_neg, mul_nonsing_inv _ hG, neg_mulVec, one_mulVec, neg_neg]
    obtain ⟨c1, α1, hα1, h1⟩ := isTrajectoryOn_const_exp_bound (sys.stateFeedback K) hH (N *ᵥ r)
      x hx
      (1 : Matrix (Fin n) (Fin n) ℝ)
    obtain ⟨c2, α2, hα2, h2⟩ := isTrajectoryOn_const_exp_bound (sys.stateFeedback K) hH (N *ᵥ r)
      x hx sys.C
    refine ⟨⟨c1, α1, hα1, fun t ht => ?_⟩, c2, α2, hα2, fun t ht => ?_⟩
    · have := h1 t ht
      rwa [one_mulVec, ContinuousLTI.stateFeedback_A, ContinuousLTI.stateFeedback_B, ← hxss] at this
    · have := h2 t ht
      rwa [ContinuousLTI.stateFeedback_A, ContinuousLTI.stateFeedback_B, ← hxss, mulVec_sub,
        hCx] at this
  · have hr : ∃ r : Fin m → ℝ,
        ¬ ∃ (xb : Fin n → ℝ) (ub : Fin m → ℝ), sys.A *ᵥ xb + sys.B *ᵥ ub = 0 ∧ sys.C *ᵥ xb = r := by
      by_contra h
      push Not at h
      exact hP (isUnit_det_regMatrix_of_forall sys.A sys.B sys.C hs fun r => by
        obtain ⟨xb, ub, h1, h2⟩ := h r; exact ⟨xb, ub, h1, h2⟩)
    obtain ⟨r, hr⟩ := hr
    refine ⟨r, hr, ?_⟩
    rintro ⟨u, x, xb, ub, hx, hxl, hul, hC⟩
    exact hr ⟨xb, ub, isTrajectoryOn_limit_eq_zero sys u x hx xb ub hxl hul, hC⟩

/-- `l19:pro:offset` Steady-state offset: with `u = Kx + Nr`, `N = -(C(A + BK)⁻¹B)⁻¹` from the
nominal `(A, B, C)`, applied to `ẋ = A'x + B'u + Ed`, `y = C'x` with `A' + B'K` Hurwitz and constant
`r`, `d`: `y(t) → y_ss = -C'(A' + B'K)⁻¹B'Nr - C'(A' + B'K)⁻¹Ed`, and `y_ss = r` for every `r`, `d`
iff `C'(A' + B'K)⁻¹B'N = -I` and `C'(A' + B'K)⁻¹E = 0`.
DECISION: `p = m`; the nominal `C(A + BK)⁻¹B` is assumed invertible (`IsUnit det`), the case in
which Theorem l19:thm:feedforward defines `N`; `y_ss` is written as a function of `(r, d)`. -/
private theorem feedforward_offset (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m)
    ℝ)
    (C C' : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : IsUnit (C * (A + B * K)⁻¹ * B).det)
    (hH : IsHurwitz (A' + B' * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C' * (A' + B' * K)⁻¹ * B' * N) *ᵥ r - (C' * (A' + B' * K)⁻¹ * E) *ᵥ d
    (∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ),
      ((⟨A', B', C', 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ).withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ x t + N *ᵥ r) d) x (Set.Ici 0) →
      Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 (yss r d))) ∧
    ((∀ r d, yss r d = r) ↔ C' * (A' + B' * K)⁻¹ * B' * N = -1 ∧ C' * (A' + B' * K)⁻¹ * E = 0) := by
  intro N yss
  have _ := hN
  refine ⟨fun r d x hx => ?_, ?_⟩
  · have hcl := isTrajectoryOn_closedLoop
      ((⟨A', B', C', 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ).withDisturbance E)
      (fun v => Sum.elim (K *ᵥ v + N *ᵥ r) d) (A' + B' * K) (B' *ᵥ (N *ᵥ r) + E *ᵥ d) (fun v => by
        simp only [ContinuousLTI.withDisturbance_A, ContinuousLTI.withDisturbance_B,
          fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, mulVec_add,
          ← mulVec_mulVec]
        abel) x hx
    have hc : Continuous fun v : Fin n → ℝ => C' *ᵥ v :=
      continuous_const.matrix_mulVec continuous_id
    have ht : Tendsto (fun t => C' *ᵥ x t) atTop _ :=
      (hc.tendsto _).comp (tendsto_isTrajectoryOn_const _ hH _ x hcl)
    convert ht using 2
    change -(C' * (A' + B' * K)⁻¹ * B' * N) *ᵥ r - (C' * (A' + B' * K)⁻¹ * E) *ᵥ d = _
    simp only [mulVec_neg, mulVec_add, sub_eq_add_neg, neg_add, neg_mulVec,
      mulVec_mulVec, Matrix.mul_assoc, Matrix.one_mul]
  · constructor
    · intro h
      refine ⟨ext_of_mulVec _ _ fun r => ?_, ext_of_mulVec _ _ fun d => ?_⟩
      · have := h r 0
        simp only [yss, mulVec_zero, sub_zero, neg_mulVec] at this
        rw [neg_mulVec, one_mulVec]
        exact neg_eq_iff_eq_neg.1 this
      · have := h 0 d
        simp only [yss, mulVec_zero, zero_sub, neg_eq_zero] at this
        rw [this, zero_mulVec]
    · rintro ⟨h1, h2⟩ r d
      simp only [yss, h1, h2, zero_mulVec, sub_zero, one_mulVec, neg_neg]

/-- `l19:pro:offset` (part: nominal) For the nominal plant (`A' = A`, `B' = B`, `C' = C`) the
offset is `y_ss - r = -C(A + BK)⁻¹Ed`, nonzero for some `d` unless `C(A + BK)⁻¹E = 0`.
DECISION: as `offset`; the nominal loop is assumed Hurwitz (the hypothesis of the main part). -/
private theorem feedforward_offset_nominal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : IsUnit (C * (A + B * K)⁻¹ * B).det)
    (hH : IsHurwitz (A + B * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C * (A + B * K)⁻¹ * B * N) *ᵥ r - (C * (A + B * K)⁻¹ * E) *ᵥ d
    (∀ r d, yss r d - r = -(C * (A + B * K)⁻¹ * E) *ᵥ d) ∧
    ((∃ d, ∀ r, yss r d - r ≠ 0) ↔ C * (A + B * K)⁻¹ * E ≠ 0) := by
  intro N yss
  have _ := hH
  have h1 : ∀ r d, yss r d - r = -(C * (A + B * K)⁻¹ * E) *ᵥ d := by
    intro r d
    simp only [yss, N, Matrix.mul_neg, mul_nonsing_inv _ hN, neg_neg, one_mulVec, neg_mulVec]
    abel
  refine ⟨h1, ?_⟩
  simp only [h1, ne_eq, neg_mulVec, neg_eq_zero]
  constructor
  · rintro ⟨d, hd⟩ h0
    exact hd 0 (by rw [h0, zero_mulVec])
  · intro h
    by_contra hc
    push Not at hc
    exact h (ext_of_mulVec _ _ fun d => by
      obtain ⟨r, hr⟩ := hc d
      rw [hr, zero_mulVec])

/-- `l19:def:integral` Integrator-augmented plant: state `x̄ = (x, σ) ∈ ℝ^{n+p}`, dynamics
`x̄' = Āx̄ + B̄u + Ēd + R̄r` with `Ā = [A, 0; C, 0]`, `B̄ = [B; 0]`, `Ē = [E; 0]`, `R̄ = [0; -I]`,
i.e.
`ẋ = Ax + Bu + Ed`, `σ̇ = Cx - r`; integral state feedback `u = Kx + K_σσ = K̄x̄`, `K̄ = [K, K_σ]`;
the
closed loop `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r`.
DECISION: named objects; the content is the block identities (augmented matrices re-indexed to
`Fin (n + p)`, `x̄ = Fin.append x σ`). -/
private theorem integral_controller_closed_loop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Kσ : Matrix (Fin m) (Fin p) ℝ) (x : Fin n → ℝ) (σ : Fin p → ℝ) (u : Fin m → ℝ)
    (d : Fin q → ℝ) (r : Fin p → ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    Ab *ᵥ Fin.append x σ + Bb *ᵥ u + Eb *ᵥ d + Rb *ᵥ r =
      Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) (C *ᵥ x - r) ∧
    Kb *ᵥ Fin.append x σ = K *ᵥ x + Kσ *ᵥ σ ∧
    (Ab + Bb * Kb) *ᵥ Fin.append x σ + Eb *ᵥ d + Rb *ᵥ r =
      Ab *ᵥ Fin.append x σ + Bb *ᵥ (Kb *ᵥ Fin.append x σ) + Eb *ᵥ d + Rb *ᵥ r := by
  intro Ab Bb Eb Rb Kb
  refine ⟨?_, ?_, ?_⟩
  · rw [reindex_mulVec_append, reindex_left_mulVec, reindex_left_mulVec, reindex_left_mulVec,
      append_eq_elim_comp]
    ext i
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [fromBlocks_mulVec, fromRows_mulVec, sub_eq_add_neg, neg_mulVec]
  · simp only [Kb, reindex_right_mulVec_append, fromCols_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
  · rw [add_mulVec, ← mulVec_mulVec]

/-- Helper (no book label, l19:thm:augctrb): a function on `Fin (a + b)` vanishes iff its two
halves do. -/
lemma fin_add_eq_zero_iff {a b : ℕ} {R : Type*} [Zero R] (f : Fin (a + b) → R) :
    f = 0 ↔ (fun i => f (Fin.castAdd b i)) = 0 ∧ (fun j => f (Fin.natAdd a j)) = 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact congrFun h1 i
    · exact congrFun h2 j

/-- Helper (no book label, l19:thm:augctrb): left multiplication by the augmented pair, in halves:
`ηᵀĀ = (η₁ᵀA + η₂ᵀC, 0)` and `ηᵀB̄ = η₁ᵀB`. -/
lemma vecMul_aug_split (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (η : Fin (n + p) → ℂ) :
    (∀ i, (η ᵥ* complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C
        0)))
        (Fin.castAdd p i) =
        ((fun i => η (Fin.castAdd p i)) ᵥ* complexify A + (fun j => η (Fin.natAdd n j)) ᵥ*
            complexify C) i) ∧
    (∀ j : Fin p,
      (η ᵥ* complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)))
        (Fin.natAdd n j) = 0) ∧
    η ᵥ* complexify (Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)) =
      (fun i => η (Fin.castAdd p i)) ᵥ* complexify B := by
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · simp [vecMul, dotProduct, complexify, Fin.sum_univ_add, finSumFinEquiv_symm_apply_castAdd]
  · simp [vecMul, dotProduct, complexify, Fin.sum_univ_add, finSumFinEquiv_symm_apply_castAdd]
  · ext j
    simp [vecMul, dotProduct, complexify, Fin.sum_univ_add, finSumFinEquiv_symm_apply_castAdd]

/-- Helper (no book label, l19:thm:augctrb): the left eigenvectors of the augmented pair that
annihilate `B̄`, for eigenvalues satisfying a property `P` that holds at `0`, are those of `(A, B)`
or come from a rank defect of `Π`. -/
lemma aug_bad_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : ℂ → Prop) (hP : P 0) :
    (∃ (η : Fin (n + p) → ℂ) (μ : ℂ), η ≠ 0 ∧
      η ᵥ* complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)) =
        μ • η ∧ P μ ∧
      η ᵥ* complexify (Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)) = 0) ↔
    (∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ P μ ∧ η ᵥ* complexify B = 0) ∨
      (regMatrix A B C).rank ≠ n + p := by
  have hcard : Fintype.card (Fin n ⊕ Fin p) = n + p := by simp
  constructor
  · rintro ⟨η, μ, hη, hA, hPμ, hB⟩
    obtain ⟨h1, h2, h3⟩ := vecMul_aug_split A B C η
    set η1 : Fin n → ℂ := fun i => η (Fin.castAdd p i)
    set η2 : Fin p → ℂ := fun j => η (Fin.natAdd n j)
    have e1 : η1 ᵥ* complexify A + η2 ᵥ* complexify C = μ • η1 := by
      ext i; rw [← h1 i, hA]; rfl
    have e2 : μ • η2 = 0 := by
      ext j; have := congrFun hA (Fin.natAdd n j); rw [h2 j] at this
      simpa [η2] using this.symm
    have e3 : η1 ᵥ* complexify B = 0 := by rw [← h3, hB]
    by_cases hμ : μ = 0
    · right
      subst hμ
      rw [zero_smul] at e1
      intro hr
      rw [← hcard, rank_eq_card_iff_vecMul] at hr
      have key : ∀ (f : ℂ → ℝ), (∀ z w : ℂ, f (z + w) = f z + f w) →
          (∀ (k l : ℕ) (v : Fin k → ℂ) (M : Matrix (Fin k) (Fin l) ℝ),
            (fun j => f ((v ᵥ* complexify M) j)) = (fun i => f (v i)) ᵥ* M) → f 0 = 0 →
          Sum.elim (fun i => f (η1 i)) (fun j => f (η2 j)) = 0 := by
        intro f hadd hvm hf0
        apply hr
        rw [regMatrix, vecMul_fromBlocks]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_zero, add_zero]
        ext (i | i)
        · simp only [Sum.elim_inl, Pi.add_apply, Pi.zero_apply]
          rw [← congrFun (hvm _ _ η1 A) i, ← congrFun (hvm _ _ η2 C) i, ← hadd]
          rw [show (η1 ᵥ* complexify A) i + (η2 ᵥ* complexify C) i = 0 from congrFun e1 i, hf0]
        · simp only [Sum.elim_inr, Pi.zero_apply]
          rw [← congrFun (hvm _ _ η1 B) i, congrFun e3 i, Pi.zero_apply, hf0]
      have hre := key Complex.re Complex.add_re (fun _ _ v M => re_vecMul_toℂ v M) rfl
      have him := key Complex.im Complex.add_im (fun _ _ v M => im_vecMul_toℂ v M) rfl
      apply hη
      rw [fin_add_eq_zero_iff]
      constructor
      · ext i; apply Complex.ext
        · simpa using congrFun hre (Sum.inl i)
        · simpa using congrFun him (Sum.inl i)
      · ext j; apply Complex.ext
        · simpa using congrFun hre (Sum.inr j)
        · simpa using congrFun him (Sum.inr j)
    · left
      have hη2 : η2 = 0 := by
        ext j; have := congrFun e2 j; simpa [hμ] using this
      rw [hη2, zero_vecMul, add_zero] at e1
      refine ⟨η1, μ, ?_, e1, hPμ, e3⟩
      intro h0; apply hη
      rw [fin_add_eq_zero_iff]; exact ⟨h0, hη2⟩
  · rintro (⟨η1, μ, hη, hA, hPμ, hB⟩ | hr)
    · let η : Fin (n + p) → ℂ := fun k => Fin.addCases η1 (fun _ => 0) k
      have hη1 : (fun i => η (Fin.castAdd p i)) = η1 := by ext i; simp [η]
      have hη2 : (fun j => η (Fin.natAdd n j)) = 0 := by ext j; simp [η]
      obtain ⟨h1, h2, h3⟩ := vecMul_aug_split A B C η
      refine ⟨η, μ, ?_, ?_, hPμ, ?_⟩
      · intro h0; apply hη; rw [← hη1, (fin_add_eq_zero_iff η).1 h0 |>.1]
      · ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [h1 i, hη1, hη2, zero_vecMul, add_zero, hA]
          simp [η]
        · rw [h2 j]; simp [η]
      · rw [h3, hη1, hB]
    · rw [← hcard, ne_eq, rank_eq_card_iff_vecMul] at hr
      push Not at hr
      obtain ⟨x, hx, hx0⟩ := hr
      rw [regMatrix, vecMul_fromBlocks] at hx
      simp only [vecMul_zero, add_zero] at hx
      let x1 : Fin n → ℝ := fun i => x (Sum.inl i)
      let x2 : Fin p → ℝ := fun j => x (Sum.inr j)
      have hx1 : x1 ᵥ* A + x2 ᵥ* C = 0 := by
        ext i; have := congrFun hx (Sum.inl i)
        simpa [x1, x2, Function.comp_def] using this
      have hx2 : x1 ᵥ* B = 0 := by
        ext i; have := congrFun hx (Sum.inr i)
        simpa [x1, x2, Function.comp_def] using this
      let η : Fin (n + p) → ℂ := fun k => (x (finSumFinEquiv.symm k) : ℂ)
      have hη1 : (fun i => η (Fin.castAdd p i)) = fun i => (x1 i : ℂ) := by
        ext i; simp [η, x1, finSumFinEquiv_symm_apply_castAdd]
      have hη2 : (fun j => η (Fin.natAdd n j)) = fun j => (x2 j : ℂ) := by
        ext j; simp [η, x2]
      obtain ⟨h1, h2, h3⟩ := vecMul_aug_split A B C η
      refine ⟨η, 0, ?_, ?_, hP, ?_⟩
      · intro h0; apply hx0
        ext (i | j)
        · have := congrFun h0 (Fin.castAdd p i)
          simpa [η, finSumFinEquiv_symm_apply_castAdd] using this
        · have := congrFun h0 (Fin.natAdd n j)
          simpa [η] using this
      · rw [zero_smul]
        ext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [h1 i, hη1, hη2, ofReal_vecMul_toℂ, ofReal_vecMul_toℂ]
          have := congrFun hx1 i
          simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
          rw [← Complex.ofReal_add, this, Complex.ofReal_zero]
        · rw [h2 j]; rfl
      · rw [h3, hη1, ofReal_vecMul_toℂ, hx2]; ext; simp

/-- Helper (no book label, l19:thm:augctrb): controllability for every horizon is the absence of
a left eigenvector annihilating `B`. -/
lemma forall_controllableOn_iff_not_exists (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T, 0 < T → ControllableOn A B T) ↔
      ¬ ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ True ∧ η ᵥ* complexify B = 0
          := by
  constructor
  · rintro h ⟨η, μ, hη, hA, -, hB⟩
    exact (not_controllableOn_iff_exists_left_eigenvector A B one_pos).2 ⟨η, hη, μ, hA, hB⟩
      (h 1 one_pos)
  · intro h T hT
    by_contra hc
    obtain ⟨η, hη, μ, hA, hB⟩ := (not_controllableOn_iff_exists_left_eigenvector A B hT).1 hc
    exact h ⟨η, μ, hη, hA, trivial, hB⟩

/-- `l19:thm:augctrb` Controllability of the augmented pair: (i) `(Ā, B̄)` is controllable iff
`(A, B)` is controllable and `rank Π = n + p`; (ii) `(Ā, B̄)` is stabilizable iff `(A, B)` is
stabilizable and `rank Π = n + p`. In either case `m ≥ p` is necessary.
DECISION: `Ā`, `B̄` re-indexed to `Fin (n + p)`; "necessary" is an implication from (i)'s and (ii)'s
left-hand sides. -/
private theorem integral_augmented_controllable_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    ((∀ T, 0 < T → ControllableOn Ab Bb T) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p) ∧
    (IsStabilizable Ab Bb ↔ IsStabilizable A B ∧ (regMatrix A B C).rank = n + p) ∧
    ((∀ T, 0 < T → ControllableOn Ab Bb T) → p ≤ m) ∧ (IsStabilizable Ab Bb → p ≤ m) := by
  intro Ab Bb
  have hi : (∀ T, 0 < T → ControllableOn Ab Bb T) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p := by
    rw [forall_controllableOn_iff_not_exists, forall_controllableOn_iff_not_exists,
      aug_bad_iff A B C (fun _ => True) trivial, not_or, ne_eq, not_not]
  have hii : IsStabilizable Ab Bb ↔ IsStabilizable A B ∧ (regMatrix A B C).rank = n + p := by
    have htest : ∀ {k : ℕ} (F : Matrix (Fin k) (Fin k) ℝ) (G : Matrix (Fin k) (Fin m) ℝ),
        IsStabilizable F G ↔ ¬ ∃ (η : Fin k → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify F = μ • η ∧
          0 ≤ μ.re ∧ η ᵥ* complexify G = 0 := fun F G =>
      (isStabilizable_iff_forall_left_eigenvector F G).trans
        ⟨fun h ⟨η, μ, hη, hF, hre, hG⟩ => h η hη μ hre hF hG,
          fun h η hη μ hre hF hG => h ⟨η, μ, hη, hF, hre, hG⟩⟩
    rw [htest Ab Bb, htest A B,
      aug_bad_iff A B C (fun μ => 0 ≤ μ.re) le_rfl, not_or, ne_eq, not_not]
  have hpm : (regMatrix A B C).rank = n + p → p ≤ m := fun h => by
    have := (regMatrix A B C).rank_le_card_width
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  exact ⟨hi, hii, fun h => hpm (hi.1 h).2, fun h => hpm (hii.1 h).2⟩

/-- Helper (no book label, l19:thm:integral): the rows `natAdd a j` of a re-indexed block matrix
acting on a vector. -/
lemma reindex_mulVec_natAdd {a b c d : ℕ} (M : Matrix (Fin a ⊕ Fin b) (Fin c ⊕ Fin d) ℝ)
    (v : Fin (c + d) → ℝ) (j : Fin b) :
    (reindex finSumFinEquiv finSumFinEquiv M *ᵥ v) (Fin.natAdd a j) =
      (M *ᵥ (v ∘ finSumFinEquiv)) (Sum.inr j) := by
  rw [reindex_apply, submatrix_mulVec_equiv]
  simp

/-- Helper (no book label, l19:thm:integral): at an equilibrium of the integral-action closed loop
the output equals the reference (the integrator rows `σ̇ = Cx - r` vanish). -/
lemma integral_equilibrium_output {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) (v : Fin (n + p) → ℝ) (d : Fin q → ℝ) (r : Fin p → ℝ)
    (h : (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 C 0) +
        reindex finSumFinEquiv (Equiv.refl _) (fromRows B 0) * Kb) *ᵥ v +
      reindex finSumFinEquiv (Equiv.refl _) (fromRows E 0) *ᵥ d +
      reindex finSumFinEquiv (Equiv.refl (Fin p))
        (fromRows (0 : Matrix (Fin n) (Fin p) ℝ) (-1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ r = 0) :
    C *ᵥ (fun i => v (Fin.castAdd p i)) = r := by
  ext j
  have := congrFun h (Fin.natAdd n j)
  rw [Pi.add_apply, Pi.add_apply, add_mulVec, Pi.add_apply, ← mulVec_mulVec,
    reindex_mulVec_natAdd, reindex_left_mulVec, reindex_left_mulVec, reindex_left_mulVec] at this
  simp only [fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inr, mulVec_mulVec, fromRows_mul,
    Matrix.zero_mul, fromRows_mulVec, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
    Pi.zero_apply, neg_mulVec, one_mulVec, Pi.neg_apply] at this
  rw [← sub_eq_zero, ← this]
  simp [mulVec, dotProduct, Function.comp_def, sub_eq_add_neg]

/-- Helper (no book label, l19:thm:integral): the projection onto the first `a` coordinates of
`Fin (a + b)` as a matrix. -/
lemma topProj_mulVec {a b : ℕ} (v : Fin (a + b) → ℝ) :
    (Matrix.of fun (i : Fin a) (j : Fin (a + b)) => if j = Fin.castAdd b i then (1 : ℝ) else 0)
      *ᵥ v = fun i => v (Fin.castAdd b i) := by
  ext i
  simp [mulVec, dotProduct]

open Polynomial (X) in
/-- `l19:thm:integral` Integral action: if `Ā + B̄K̄` is Hurwitz then for every constant `r`, `d`
and
every initial condition `x → x_ss`, `σ → σ_ss`, `u → u_ss`, `y → r` exponentially, `(x_ss, σ_ss)`
the
unique closed-loop equilibrium; the same holds for every plant `(A', B', C', E')` with `Ā' + B̄'K̄`
Hurwitz. Such a gain exists iff `(A, B)` is stabilizable and `rank Π = n + p`; the eigenvalues of
`Ā + B̄K̄` can be placed arbitrarily iff `(A, B)` is controllable and `rank Π = n + p`.
DECISION: the closed loop is Definition l19:def:integral's, `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r`, as a
trajectory on `[0, ∞)` with input `(d, r)`; `u = K̄x̄`; the convergence part is stated for an
arbitrary plant `(A', B', C', E')` (the nominal plant is the case `A' = A`, …); placement is
Ch. 17's (`IsConjClosed` lists of length `n + p`). -/
private theorem integral_action_regulation (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E' : Matrix (Fin n) (Fin q) ℝ) :
    let Abar : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℝ →
        Matrix (Fin (n + p)) (Fin (n + p)) ℝ := fun A C =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bbar : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin (n + p)) (Fin m) ℝ := fun B =>
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E' 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    (∀ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsHurwitz (Abar A' C' + Bbar B' * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ),
        (∃! xbss : Fin (n + p) → ℝ, (Abar A' C' + Bbar B' * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0) ∧
        ∀ xbss : Fin (n + p) → ℝ, (Abar A' C' + Bbar B' * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 →
        ∀ xb : ℝ → Fin (n + p) → ℝ,
          (⟨Abar A' C' + Bbar B' * Kb, Matrix.fromCols Eb Rb, 1, 0⟩ :
            ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ).IsTrajectoryOn
            (fun _ => Sum.elim d r) xb (Set.Ici 0) →
          (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (xb t - xbss) ≤ c * Real.exp (-α * t)) ∧
          (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (Kb *ᵥ xb t - Kb *ᵥ xbss) ≤
              c * Real.exp (-α * t)) ∧
          ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (C' *ᵥ (fun i => xb t (Fin.castAdd p i)) - r) ≤ c * Real.exp (-α * t)) ∧
    ((∃ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsHurwitz (Abar A C + Bbar B * Kb)) ↔
      IsStabilizable A B ∧ (regMatrix A B C).rank = n + p) ∧
    ((∀ μ : Fin (n + p) → ℂ, IsConjClosed μ → ∃ Kb : Matrix (Fin m) (Fin (n + p)) ℝ,
        (complexify (Abar A C + Bbar B * Kb)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p) := by
  intro Abar Bbar Eb Rb
  refine ⟨fun Kb hH r d => ?_, ?_, ?_⟩
  · set M := Abar A' C' + Bbar B' * Kb with hMdef
    have hM := isUnit_det_of_isHurwitz hH
    have hv : Matrix.fromCols Eb Rb *ᵥ Sum.elim d r = Eb *ᵥ d + Rb *ᵥ r := by
      simp [fromCols_mulVec]
    have hss : ∀ xbss, M *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 ↔
        xbss = -(M⁻¹ *ᵥ (Matrix.fromCols Eb Rb *ᵥ Sum.elim d r)) := by
      intro xbss
      rw [hv, add_assoc, add_eq_zero_iff_eq_neg, mulVec_eq_iff_eq_inv_mulVec M hM, mulVec_neg]
    refine ⟨⟨_, (hss _).2 rfl, fun y hy => (hss y).1 hy⟩, fun xbss hxbss xb hxb => ?_⟩
    have hx := (hss xbss).1 hxbss
    obtain ⟨c₁, α₁, hα₁, h₁⟩ := isTrajectoryOn_const_exp_bound
      (⟨M, Matrix.fromCols Eb Rb, 1, 0⟩ :
        ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ) hH
      (Sum.elim d r) xb hxb (1 : Matrix (Fin (n + p)) (Fin (n + p)) ℝ)
    obtain ⟨c₂, α₂, hα₂, h₂⟩ := isTrajectoryOn_const_exp_bound
      (⟨M, Matrix.fromCols Eb Rb, 1, 0⟩ :
        ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ) hH
      (Sum.elim d r) xb hxb Kb
    obtain ⟨c₃, α₃, hα₃, h₃⟩ := isTrajectoryOn_const_exp_bound
      (⟨M, Matrix.fromCols Eb Rb, 1, 0⟩ :
        ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ) hH
      (Sum.elim d r) xb hxb (C' * Matrix.of fun (i : Fin n) (j : Fin (n + p)) =>
        if j = Fin.castAdd p i then (1 : ℝ) else 0)
    rw [← hx] at h₁ h₂ h₃
    have hout := integral_equilibrium_output A' B' C' E' Kb xbss d r hxbss
    refine ⟨⟨c₁, α₁, hα₁, fun t ht => ?_⟩, ⟨c₂, α₂, hα₂, fun t ht => ?_⟩,
      ⟨c₃, α₃, hα₃, fun t ht => ?_⟩⟩
    · simpa [one_mulVec] using h₁ t ht
    · simpa [mulVec_sub] using h₂ t ht
    · have := h₃ t ht
      rw [← mulVec_mulVec, topProj_mulVec] at this
      have he : (fun i => (xb t - xbss) (Fin.castAdd p i)) =
          (fun i => xb t (Fin.castAdd p i)) - fun i => xbss (Fin.castAdd p i) := rfl
      rwa [he, mulVec_sub, hout] at this
  · rw [← (integral_augmented_controllable_iff A B C).2.1]
    exact (isStabilizable_iff_exists_isHurwitz_add_mul (Abar A C) (Bbar B)).symm
  · rw [← (integral_augmented_controllable_iff A B C).1]
    exact (controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod (Abar A C) (Bbar B)).symm

/-- `l19:def:obsintegral` Observer-based integral controller: `x̂' = Ax̂ + Bu + L(y - Cx̂)`,
`σ̇ = y - r`, `u = Kx̂ + K_σσ`, a linear system of order `n + p` with state `(x̂, σ)`, input `(y,
r)` and
output `u`.
DECISION: a name; the content is the eliminated form: state matrix
`[A + BK - LC, BK_σ; 0, 0]`, input matrix `[L, 0; I, -I]`, output matrix `[K, K_σ]` (on
`Fin n ⊕ Fin p`, input `Fin p ⊕ Fin p`). -/
private theorem observer_integral_controller_closed_loop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (xh : Fin n → ℝ) (σ : Fin p → ℝ) (y r : Fin p → ℝ) :
    let u := K *ᵥ xh + Kσ *ᵥ σ
    Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0 *ᵥ Sum.elim xh σ +
        Matrix.fromBlocks L 0 1 (-1) *ᵥ Sum.elim y r =
      Sum.elim (A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh)) (y - r) ∧
    Matrix.fromCols K Kσ *ᵥ Sum.elim xh σ = u := by
  intro u
  refine ⟨?_, by simp [u, fromCols_mulVec]⟩
  ext (i | i)
  · simp only [u, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl,
      add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec, zero_mulVec, Pi.add_apply,
      Pi.sub_apply, add_zero]
    ring
  · simp [fromBlocks_mulVec, neg_mulVec, sub_eq_add_neg]

/-- Helper (no book label, l19:pro:obsseparation): if `χ_M = χ_{M₁}χ_{M₂}` then the eigenvalues of
`M` are those of `M₁` together with those of `M₂`. -/
lemma spectrum_complexify_of_charpoly_eq_mul {k a b : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (M₁ : Matrix (Fin a) (Fin a) ℝ) (M₂ : Matrix (Fin b) (Fin b) ℝ)
    (h : M.charpoly = M₁.charpoly * M₂.charpoly) :
    spectrum ℂ (complexify M) = spectrum ℂ (complexify M₁) ∪ spectrum ℂ (complexify M₂) := by
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complexify_eq_map, h,
      Polynomial.map_mul,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, Set.mem_union]

/-- Helper (no book label, l19:pro:obsseparation): if the eigenvalues of `M` are those of two
Hurwitz matrices, `M` is Hurwitz. -/
lemma isHurwitz_of_spectrum_eq_union {k a b : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {M₁ : Matrix (Fin a) (Fin a) ℝ} {M₂ : Matrix (Fin b) (Fin b) ℝ}
    (h : spectrum ℂ (complexify M) = spectrum ℂ (complexify M₁) ∪ spectrum ℂ (complexify M₂))
    (h₁ : IsHurwitz M₁) (h₂ : IsHurwitz M₂) : IsHurwitz M := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  rw [h] at hμ
  rcases hμ with hμ | hμ
  exacts [(isHurwitz_iff_forall_mem_spectrum _).1 h₁ μ hμ, (isHurwitz_iff_forall_mem_spectrum _).1
      h₂ μ hμ]

section
open Polynomial

/-- Helper (no book label, l19:ex:msdintegral): the characteristic polynomial of a `3 × 3`
matrix. -/
lemma charpoly_fin_three_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X ^ 3 - C (M 0 0 + M 1 1 + M 2 2) * X ^ 2 +
      C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 + M 1 1 * M 2 2 -
        M 1 2 * M 2 1) * X - C M.det := by
  rw [Matrix.charpoly, det_fin_three, det_fin_three]
  simp only [charmatrix_apply, Matrix.diagonal_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_sub, map_mul, map_add,
    zero_sub]
  ring
end

/-- Helper (no book label, l19:pro:obsseparation): a signal on a finite index type with `Ṡ = MS + w`
on `[0, ∞)`, read through `e : ι ≃ Fin k`, solves the re-indexed system with constant input. -/
lemma isTrajectoryOn_reindex_of_hasDerivWithinAt {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι ≃ Fin k) (M : Matrix ι ι ℝ) (w : ι → ℝ) (S : ℝ → ι → ℝ)
    (hS : ∀ t, 0 ≤ t → HasDerivWithinAt S (M *ᵥ S t + w) (Set.Ici 0) t) :
    (⟨reindex e e M, 1, 1, 0⟩ : ContinuousLTI (Fin k) (Fin k) (Fin k) ℝ).IsTrajectoryOn
      (fun _ => w ∘ e.symm) (fun t => S t ∘ e.symm) (Set.Ici 0) := by
  refine (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt continuousOn_const
    Set.ordConnected_Ici).2 fun t ht => hasDerivWithinAt_pi.2 fun i =>
      (hasDerivWithinAt_pi.1 (hS t ht) (e.symm i)).congr_deriv ?_
  rw [one_mulVec, reindex_apply, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Helper (no book label, l19:pro:obsseparation): if `Ṡ = MS + w` on `[0, ∞)` with `M` (re-indexed)
Hurwitz, then `S` converges to an equilibrium `s`, `Ms + w = 0`. -/
lemma tendsto_of_hasDerivWithinAt_of_isHurwitz {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι ≃ Fin k) (M : Matrix ι ι ℝ) (hM : IsHurwitz (reindex e e M)) (w : ι → ℝ)
    (S : ℝ → ι → ℝ) (hS : ∀ t, 0 ≤ t → HasDerivWithinAt S (M *ᵥ S t + w) (Set.Ici 0) t) :
    ∃ s : ι → ℝ, M *ᵥ s + w = 0 ∧ Tendsto S atTop (𝓝 s) := by
  have hsol := isTrajectoryOn_reindex_of_hasDerivWithinAt e M w S hS
  have hT := tendsto_isTrajectoryOn_const _ hM _ _ hsol
  set z := -((reindex e e M)⁻¹ *ᵥ ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ (w ∘ e.symm))) with hzdef
  refine ⟨z ∘ e, ?_, ?_⟩
  · have hz : reindex e e M *ᵥ z = -(w ∘ e.symm) := by
      simp only [z, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_isHurwitz hM),
        one_mulVec]
    have h2 : reindex e e M *ᵥ z = (M *ᵥ (z ∘ e)) ∘ e.symm := by
      rw [reindex_apply, submatrix_mulVec_equiv]
      simp
    funext i
    have := congrFun (h2.symm.trans hz) (e i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.neg_apply] at this
    simp [this]
  · rw [tendsto_pi_nhds]
    intro i
    have := (tendsto_pi_nhds.1 hT) (e i)
    simpa using this

/-- Helper (no book label, l19:pro:obsseparation): the derivative of `Sum.elim f g` is `Sum.elim f'
g'`. -/
lemma hasDerivWithinAt_sum_elim {α β : Type*} [Finite α] [Finite β] {f : ℝ → α → ℝ}
    {g : ℝ → β → ℝ} {f' : α → ℝ} {g' : β → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u => Sum.elim (f u) (g u)) (Sum.elim f' g') s t := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [hasDerivWithinAt_pi]
  rintro (i | i)
  · exact hasDerivWithinAt_pi.1 hf i
  · exact hasDerivWithinAt_pi.1 hg i

/-- Helper (no book label, l19:pro:obsseparation): the derivative of `Fin.append f g` is `Fin.append
f' g'`. -/
lemma hasDerivWithinAt_fin_append {a b : ℕ} {f : ℝ → Fin a → ℝ} {g : ℝ → Fin b → ℝ}
    {f' : Fin a → ℝ} {g' : Fin b → ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u => Fin.append (f u) (g u)) (Fin.append f' g') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa using hasDerivWithinAt_pi.1 hf j
  · simpa using hasDerivWithinAt_pi.1 hg j

/-- Helper (no book label, l19:pro:obsseparation): a constant matrix times a signal continuous
within `s` at `t` is continuous within `s` at `t`. -/
lemma continuousWithinAt_mulVec' {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) {x : ℝ → Fin b → ℝ}
    {s : Set ℝ} {t : ℝ} (h : ContinuousWithinAt x s t) :
    ContinuousWithinAt (fun u => K *ᵥ x u) s t :=
  (continuous_const.matrix_mulVec continuous_id).continuousAt.comp_continuousWithinAt h

/-- Helper (no book label, l19:pro:obsseparation): a matrix `[B; D]` re-indexed to `Fin (a + b)`
rows acting on a vector. -/
lemma rows_mulVec {a b c : ℕ} (B : Matrix (Fin a) (Fin c) ℝ)
    (D : Matrix (Fin b) (Fin c) ℝ) (w : Fin c → ℝ) :
    reindex finSumFinEquiv (Equiv.refl _) (fromRows B D) *ᵥ w = Fin.append (B *ᵥ w) (D *ᵥ w) := by
  rw [reindex_left_mulVec, fromRows_mulVec, append_eq_elim_comp]

/-- Helper (no book label, l19:pro:obsseparation): a block matrix re-indexed to `Fin (a + b)` acting
on `Fin.append x y`, in block form. -/
lemma blocks_mulVec_append {a b c d : ℕ} (P : Matrix (Fin a) (Fin c) ℝ)
    (Q : Matrix (Fin a) (Fin d) ℝ) (R : Matrix (Fin b) (Fin c) ℝ) (S : Matrix (Fin b) (Fin d) ℝ)
    (x : Fin c → ℝ) (y : Fin d → ℝ) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks P Q R S) *ᵥ Fin.append x y =
      Fin.append (P *ᵥ x + Q *ᵥ y) (R *ᵥ x + S *ᵥ y) := by
  rw [reindex_mulVec_append, fromBlocks_mulVec, append_eq_elim_comp]
  rfl

/-- Integral state feedback in block form: a matrix `[K K']` whose columns are re-indexed from
`Fin c ⊕ Fin d` to `Fin (c + d)` (`finSumFinEquiv`) acts on `(x, y)` (`Fin.append x y`) as
`Kx + K'y`. With `K̄ = [K K_σ]` and `x̄ = (x, σ)` this is the feedback law `u = K̄x̄ = Kx + K_σσ`
of the integrator-augmented plant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.3. -/
@[blueprint "thm:cols-mulVec-append"
  (title := "Integral state feedback in block form")
  (latexEnv := "lemma")
  (statement := /-- Let $K \in \mathbb{R}^{a\times c}$ and $K' \in \mathbb{R}^{a\times d}$, and
    number the columns of $\begin{bmatrix}K & K'\end{bmatrix}$ by $1, \dots, c + d$. Then for all
    $x \in \mathbb{R}^c$ and $y \in \mathbb{R}^d$,
    \[
    \begin{bmatrix}K & K'\end{bmatrix}\begin{bmatrix}x\\ y\end{bmatrix} = Kx + K'y .
    \]
    In particular, for $\bar K = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]$
    and $\bar x = (x, \sigma)$, the integral state feedback is
    $u = \bar K\bar x = Kx + K_\sigma\sigma$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.3.
  -/)
  (proof := /-- Block multiplication: the first $c$ columns of
    $\left[\begin{smallmatrix}K & K'\end{smallmatrix}\right]$ meet $x$ and the last $d$ meet
    $y$. -/)]
lemma cols_mulVec_append {a c d : ℕ} (K : Matrix (Fin a) (Fin c) ℝ) (K' : Matrix (Fin a) (Fin d) ℝ)
    (x : Fin c → ℝ) (y : Fin d → ℝ) :
    reindex (Equiv.refl _) finSumFinEquiv (fromCols K K') *ᵥ Fin.append x y =
      K *ᵥ x + K' *ᵥ y := by
  rw [reindex_right_mulVec_append, fromCols_mulVec]
  rfl

/-- `l19:pro:obsseparation` Separation with integral action: in the coordinates
`(x̄, x̃) = (x, σ, x̂ - x)` the closed loop is
`[x̄; x̃]' = [Ā + B̄K̄, B̄K; 0, A - LC][x̄; x̃] + [Ē; -E]d + [R̄; 0]r`; its eigenvalues are those of
`Ā + B̄K̄` together with those of `A - LC`; if both are Hurwitz then for every constant `r`, `d` and
every initial condition `y → r` and `x̃ → x̃_ss = (A - LC)⁻¹Ed`; `y → r` holds for every plant
`(A', B', C', E')` for which the closed loop remains Hurwitz.
DECISION: the closed loop is the plant (input `u = Kx̂ + K_σσ`, `d`), the observer
`x̂' = (A - LC)x̂ + [B, L](u, y)` and the integrator `σ̇ = y - r`, all from `0`; the
coordinate claim is the derivative of `(x̄, x̃)` for `t ≥ 0`; the perturbed closed-loop matrix is
written in the coordinates `(x, x̂, σ)`; "nonzero in general" is a remark. -/
private theorem observer_integral_separation (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    let Mcl := Matrix.fromBlocks (Ab + Bb * Kb) (Bb * K) 0 (A - L * C)
    let e : Fin n ⊕ (Fin n ⊕ Fin p) ≃ Fin (n + (n + p)) :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    let Mpert : Matrix (Fin (n + (n + p))) (Fin (n + (n + p))) ℝ := Matrix.reindex e e
      (Matrix.fromBlocks A' (Matrix.fromCols (B' * K) (B' * Kσ)) (Matrix.fromRows (L * C') C')
        (Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0))
    (∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).observer L).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh (Set.Ici 0) →
      (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
        (fun t => C *ᵥ x t - r) σ (Set.Ici 0) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (Fin.append (x s) (σ s)) (xh s - x s))
        (Mcl *ᵥ Sum.elim (Fin.append (x t) (σ t)) (xh t - x t) +
          Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) + Sum.elim (Rb *ᵥ r) 0) (Set.Ici 0) t) ∧
    Mcl.charpoly = (Ab + Bb * Kb).charpoly * (A - L * C).charpoly ∧
    spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl)) =
      spectrum ℂ (complexify (Ab + Bb * Kb)) ∪ spectrum ℂ (complexify (A - L * C)) ∧
    (IsHurwitz (Ab + Bb * Kb) → IsHurwitz (A - L * C) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).withDisturbance E).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
        ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).observer L).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh (Set.Ici 0) →
        (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
          (fun t => C *ᵥ x t - r) σ (Set.Ici 0) →
        Tendsto (fun t => C *ᵥ x t) atTop (𝓝 r) ∧
          Tendsto (fun t => xh t - x t) atTop (𝓝 ((A - L * C)⁻¹ *ᵥ (E *ᵥ d)))) ∧
    (IsHurwitz Mpert →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        ((⟨A', B', C', 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).withDisturbance
        E').IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
        ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).observer L).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C' *ᵥ x t)) xh (Set.Ici 0) →
        (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
          (fun t => C' *ᵥ x t - r) σ (Set.Ici 0) →
        Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 r)) := by
  intro Ab Bb Eb Rb Kb Mcl e Mpert
  have hAb : ∀ (x : Fin n → ℝ) (σ : Fin p → ℝ),
      Ab *ᵥ Fin.append x σ = Fin.append (A *ᵥ x) (C *ᵥ x) := by
    intro x σ
    simp only [Ab]
    rw [blocks_mulVec_append]
    simp
  have hBb : ∀ w, Bb *ᵥ w = Fin.append (B *ᵥ w) 0 := by
    intro w
    simp only [Bb]
    rw [rows_mulVec]
    simp
  have hEb : ∀ d, Eb *ᵥ d = Fin.append (E *ᵥ d) 0 := by
    intro d
    simp only [Eb]
    rw [rows_mulVec]
    simp
  have hRb : ∀ r, Rb *ᵥ r = Fin.append 0 (-r) := by
    intro r
    simp only [Rb]
    rw [rows_mulVec]
    simp [neg_mulVec]
  have hKb : ∀ (x : Fin n → ℝ) (σ : Fin p → ℝ), Kb *ᵥ Fin.append x σ = K *ᵥ x + Kσ *ᵥ σ :=
    fun x σ => cols_mulVec_append _ _ _ _
  have hval : ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : Fin n → ℝ) (σ : Fin p → ℝ),
      Mcl *ᵥ Sum.elim (Fin.append x σ) (xh - x) + Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) +
          Sum.elim (Rb *ᵥ r) 0 =
        Sum.elim (Fin.append (A *ᵥ x + B *ᵥ (K *ᵥ xh + Kσ *ᵥ σ) + E *ᵥ d) (C *ᵥ x - r))
          ((A - L * C) *ᵥ xh + B *ᵥ (K *ᵥ xh + Kσ *ᵥ σ) + L *ᵥ (C *ᵥ x) -
            (A *ᵥ x + B *ᵥ (K *ᵥ xh + Kσ *ᵥ σ) + E *ᵥ d)) := by
    intro r d x xh σ
    simp only [Mcl, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec,
      ← mulVec_mulVec, hAb, hKb, hBb, hEb, hRb, zero_mulVec, zero_add]
    ext (i | i)
    · simp only [Pi.add_apply, Sum.elim_inl]
      induction i using Fin.addCases with
      | left j => simp [mulVec_add, mulVec_sub]; ring
      | right j => simp; ring
    · simp [mulVec_add, mulVec_sub, sub_mulVec]; ring
  have hderiv : ∀ (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
      (C₀ : Matrix (Fin p) (Fin n) ℝ) (E₀ : Matrix (Fin n) (Fin q) ℝ) (r : Fin p → ℝ)
      (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
      ((⟨A₀, B₀, C₀, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).withDisturbance
      E₀).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).observer L).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C₀ *ᵥ x t)) xh (Set.Ici 0) →
      (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
        (fun t => C₀ *ᵥ x t - r) σ (Set.Ici 0) →
      ∀ t, 0 ≤ t →
        HasDerivWithinAt x (A₀ *ᵥ x t + B₀ *ᵥ (K *ᵥ xh t + Kσ *ᵥ σ t) + E₀ *ᵥ d) (Set.Ici 0) t ∧
        HasDerivWithinAt xh ((A - L * C) *ᵥ xh t + B *ᵥ (K *ᵥ xh t + Kσ *ᵥ σ t) +
          L *ᵥ (C₀ *ᵥ x t)) (Set.Ici 0) t ∧
        HasDerivWithinAt σ (C₀ *ᵥ x t - r) (Set.Ici 0) t := by
    intro A₀ B₀ C₀ E₀ r d x xh σ hx hxh hσ t ht
    have cx := ContinuousSystem.IsTrajectoryOn.continuousOn hx Set.ordConnected_Ici t ht
    have cxh := ContinuousSystem.IsTrajectoryOn.continuousOn hxh Set.ordConnected_Ici t ht
    have cσ := ContinuousSystem.IsTrajectoryOn.continuousOn hσ Set.ordConnected_Ici t ht
    have cu : ContinuousWithinAt (fun s => K *ᵥ xh s + Kσ *ᵥ σ s) (Set.Ici 0) t :=
      (continuousWithinAt_mulVec' K cxh).add (continuousWithinAt_mulVec' Kσ cσ)
    have cy : ContinuousWithinAt (fun s => C₀ *ᵥ x s) (Set.Ici 0) t :=
      continuousWithinAt_mulVec' C₀ cx
    refine ⟨?_, ?_, ?_⟩
    · refine (ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt hx
        Set.ordConnected_Ici ht (continuousWithinAt_pi.2 ?_)).congr_deriv ?_
      · rintro (i | i)
        · exact continuousWithinAt_pi.1 cu i
        · exact continuousWithinAt_const
      · simp [fromCols_mulVec, add_assoc]
    · refine (ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt hxh
        Set.ordConnected_Ici ht (continuousWithinAt_pi.2 ?_)).congr_deriv ?_
      · rintro (i | i)
        · exact continuousWithinAt_pi.1 cu i
        · exact continuousWithinAt_pi.1 cy i
      · simp [fromCols_mulVec, add_assoc]
    · refine (ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt hσ
        Set.ordConnected_Ici ht (cy.sub continuousWithinAt_const)).congr_deriv ?_
      simp
  have hP1 : ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ).observer L).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh (Set.Ici 0) →
      (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
        (fun t => C *ᵥ x t - r) σ (Set.Ici 0) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (Fin.append (x s) (σ s)) (xh s - x s))
        (Mcl *ᵥ Sum.elim (Fin.append (x t) (σ t)) (xh t - x t) +
          Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) + Sum.elim (Rb *ᵥ r) 0) (Set.Ici 0) t := by
    intro r d x xh σ hx hxh hσ t ht
    obtain ⟨h1, h2, h3⟩ := hderiv A B C E r d x xh σ hx hxh hσ t ht
    rw [hval]
    exact hasDerivWithinAt_sum_elim (hasDerivWithinAt_fin_append h1 h3) (h2.sub h1)
  have hP2 : Mcl.charpoly = (Ab + Bb * Kb).charpoly * (A - L * C).charpoly :=
    charpoly_fromBlocks_zero₂₁ _ _ _
  have hP3 : spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl)) =
      spectrum ℂ (complexify (Ab + Bb * Kb)) ∪ spectrum ℂ (complexify (A - L * C)) :=
    spectrum_complexify_of_charpoly_eq_mul _ _ _ (by rw [charpoly_reindex]; exact hP2)
  refine ⟨hP1, hP2, hP3, ?_, ?_⟩
  · intro hH hL r d x xh σ hx hxh hσ
    obtain ⟨s, hs, hT⟩ := tendsto_of_hasDerivWithinAt_of_isHurwitz finSumFinEquiv Mcl
      (isHurwitz_of_spectrum_eq_union hP3 hH hL)
      (Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) + Sum.elim (Rb *ᵥ r) 0) _
      (fun t ht => by rw [← add_assoc]; exact hP1 r d x xh σ hx hxh hσ t ht)
    set a : Fin n → ℝ := fun i => s (Sum.inl (Fin.castAdd p i))
    set σ0 : Fin p → ℝ := fun i => s (Sum.inl (Fin.natAdd n i))
    set b : Fin n → ℝ := fun i => s (Sum.inr i)
    have hsdec : s = Sum.elim (Fin.append a σ0) b := by
      ext (i | i)
      · induction i using Fin.addCases <;> simp [a, σ0]
      · rfl
    have hv := hval r d a (b + a) σ0
    rw [add_sub_cancel_right, ← hsdec, add_assoc, hs] at hv
    have hCa : C *ᵥ a = r := by
      ext j
      have := congrFun hv (Sum.inl (Fin.natAdd n j))
      simp at this
      linarith
    have hb : (A - L * C) *ᵥ b = E *ᵥ d := by
      have := congrFun hv
      ext j
      have hj := this (Sum.inr j)
      simp only [Sum.elim_inr, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, mulVec_add, sub_mulVec,
        ← mulVec_mulVec] at hj ⊢
      linarith
    have hxa : Tendsto x atTop (𝓝 a) := by
      rw [tendsto_pi_nhds]
      intro i
      have := (tendsto_pi_nhds.1 hT) (Sum.inl (Fin.castAdd p i))
      simpa using this
    have hxb : Tendsto (fun t => xh t - x t) atTop (𝓝 b) := by
      rw [tendsto_pi_nhds]
      intro i
      have := (tendsto_pi_nhds.1 hT) (Sum.inr i)
      simpa using this
    refine ⟨?_, ?_⟩
    · rw [← hCa]
      exact ((continuous_const.matrix_mulVec continuous_id).tendsto a).comp hxa
    · rwa [← (mulVec_eq_iff_eq_inv_mulVec _ (isUnit_det_of_isHurwitz hL) b _).1 hb]
  · intro hH r d x xh σ hx hxh hσ
    have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (Sum.elim (xh s) (σ s)))
        (Matrix.fromBlocks A' (Matrix.fromCols (B' * K) (B' * Kσ)) (Matrix.fromRows (L * C') C')
          (Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0) *ᵥ
            Sum.elim (x t) (Sum.elim (xh t) (σ t)) + Sum.elim (E' *ᵥ d) (Sum.elim 0 (-r)))
        (Set.Ici 0) t := by
      intro t ht
      obtain ⟨h1, h2, h3⟩ := hderiv A' B' C' E' r d x xh σ hx hxh hσ t ht
      refine (hasDerivWithinAt_sum_elim h1 (hasDerivWithinAt_sum_elim h2 h3)).congr_deriv ?_
      ext (i | i | i)
      · simp [fromBlocks_mulVec, fromCols_mulVec, mulVec_add, ← mulVec_mulVec]
      · simp [fromBlocks_mulVec, fromCols_mulVec, fromRows_mulVec, mulVec_add, add_mulVec,
          sub_mulVec, ← mulVec_mulVec]; ring
      · simp [fromBlocks_mulVec, fromRows_mulVec]; ring
    obtain ⟨s, hs, hT⟩ := tendsto_of_hasDerivWithinAt_of_isHurwitz e _ hH _ _ hS
    have hCa : C' *ᵥ (fun i => s (Sum.inl i)) = r := by
      ext j
      have := congrFun hs (Sum.inr (Sum.inr j))
      simp [fromBlocks_mulVec, fromRows_mulVec] at this
      simp only [mulVec, dotProduct, Function.comp_apply] at this ⊢
      linarith
    have hxa : Tendsto x atTop (𝓝 fun i => s (Sum.inl i)) := by
      rw [tendsto_pi_nhds]
      intro i
      have := (tendsto_pi_nhds.1 hT) (Sum.inl i)
      simpa using this
    rw [← hCa]
    exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp hxa

/-- `l19:def:distobs` Disturbance-augmented plant: for constant `d`, the state `x_e = (x, d)` obeys
`x_e' = A_e x_e + B_e u`, `y = C_e x_e` with `A_e = [A, E; 0, 0]`, `B_e = [B; 0]`, `C_e = [C, 0]`; a
disturbance observer is a Luenberger observer `x̂_e' = A_e x̂_e + B_e u + L_e(y - C_e x̂_e)` with
`A_e - L_e C_e` Hurwitz.
DECISION: names; the content is the block identities (re-indexed to `Fin (n + q)`,
`x_e = Fin.append x d`). -/
private theorem disturbance_observer_closed_loop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (Le : Matrix (Fin (n + q)) (Fin p) ℝ) (x : Fin n → ℝ) (d : Fin q → ℝ) (u : Fin m → ℝ)
    (xe : Fin (n + q) → ℝ) (y : Fin p → ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    Ae *ᵥ Fin.append x d + Be *ᵥ u = Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) 0 ∧
    Ce *ᵥ Fin.append x d = C *ᵥ x ∧
    Ae *ᵥ xe + Be *ᵥ u + Le *ᵥ (y - Ce *ᵥ xe) = (Ae - Le * Ce) *ᵥ xe + Be *ᵥ u + Le *ᵥ y := by
  intro Ae Be Ce
  refine ⟨?_, ?_, ?_⟩
  · rw [reindex_mulVec_append, reindex_left_mulVec, append_eq_elim_comp]
    ext i
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [fromBlocks_mulVec, fromRows_mulVec]
    abel
  · simp only [Ce]
    rw [reindex_right_mulVec_append, fromCols_mulVec]
    simp
  · rw [sub_mulVec, mulVec_sub, ← mulVec_mulVec]; abel

/-- `l19:thm:distobsv` Observability of the augmented pair: (i) `(A_e, C_e)` is observable iff
`(A, C)` is observable and `rank [A, E; C, 0] = n + q`; (ii) detectable iff `(A, C)` is detectable
and
the same rank condition holds. In either case `q ≤ p` is necessary.
DECISION: as l19:thm:augctrb (re-indexed to `Fin (n + q)`). -/
private theorem disturbance_augmented_observable_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    ((∀ T, 0 < T → ObservableOn Ae Ce T) ↔
      (∀ T, 0 < T → ObservableOn A C T) ∧ (Matrix.fromBlocks A E C 0).rank = n + q) ∧
    (IsDetectable Ae Ce ↔ IsDetectable A C ∧ (Matrix.fromBlocks A E C 0).rank = n + q) ∧
    ((∀ T, 0 < T → ObservableOn Ae Ce T) → q ≤ p) ∧ (IsDetectable Ae Ce → q ≤ p) := by
  intro Ae Ce
  have hAe : Aeᵀ = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Aᵀ 0 Eᵀ 0) := by
    simp only [Ae, transpose_reindex, fromBlocks_transpose, transpose_zero]
  have hCe : Ceᵀ = Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows Cᵀ 0) := by
    simp only [Ce, transpose_reindex, transpose_fromCols, transpose_zero]
  have hrank : (Matrix.fromBlocks A E C 0).rank = (regMatrix Aᵀ Cᵀ Eᵀ).rank := by
    rw [regMatrix, ← rank_transpose (Matrix.fromBlocks A E C 0), fromBlocks_transpose,
      transpose_zero]
  have h := integral_augmented_controllable_iff Aᵀ Cᵀ Eᵀ
  simp only at h
  rw [obsp_obs_iff, obsp_obs_iff, detectable_iff_stabilizable_transpose,
    detectable_iff_stabilizable_transpose, hAe, hCe, hrank]
  exact h

/-- `l19:thm:distrejection` Disturbance rejection by observer: for `p = m`, `Π` invertible, `A + BK`
and `A_e - L_eC_e` Hurwitz, the controller `x̂_e' = A_e x̂_e + B_e u + L_e(y - C_e x̂_e)`,
`u = Kx̂ + K_d d̂ + Nr`, with `K_d = -(Γ₂₁ - KΓ₁₁)E`, `N = Γ₂₂ - KΓ₁₂` (`Π⁻¹ = [Γᵢⱼ]`), has as
closed-loop eigenvalues those of `A + BK` and of `A_e - L_eC_e`, and for every constant `r`, `d` and
every initial condition `x̂_e(t) - (x(t), d) → 0` and `y → r`. If `q = p`, `y → r` holds for every
plant
`(A', B', C', E')` for which the closed loop remains Hurwitz.
DECISION: `K_d`, `N` from the §19.5 prose ("as above"); the closed loop on `(x, x̂_e)` is
`[A, BK_e; L_eC, A_e + B_eK_e - L_eC_e]` with `K_e = [K, K_d]`, forcing `BNr + Ed` and `B_eNr`. -/
private theorem disturbance_rejection (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin
    m) ℝ)
    (C C' : Matrix (Fin m) (Fin n) ℝ) (E E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix A B C).det) (hK : IsHurwitz (A + B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    let Γ := (regMatrix A B C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let N : Matrix (Fin m) (Fin m) ℝ := Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    let Mcl : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ →
        Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ := fun A B C =>
      Matrix.fromBlocks A (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce)
    IsHurwitz (Ae - Le * Ce) →
    (Mcl A B C).charpoly = (A + B * K).charpoly * (Ae - Le * Ce).charpoly ∧
    spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv (Mcl A B C))) =
      spectrum ℂ (complexify (A + B * K)) ∪ spectrum ℂ (complexify (Ae - Le * Ce)) ∧
    (∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      ((⟨A, B, C, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ).withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
      ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer Le).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (C *ᵥ x t)) xe (Set.Ici 0) →
      Tendsto (fun t => xe t - Fin.append (x t) d) atTop (𝓝 0) ∧
        Tendsto (fun t => C *ᵥ x t) atTop (𝓝 r)) ∧
    (q = m → IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv (Mcl A' B' C')) →
      ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
        ((⟨A', B', C', 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ).withDisturbance
        E').IsTrajectoryOn
          (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
        ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer
        Le).IsTrajectoryOn
          (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (C' *ᵥ x t)) xe (Set.Ici 0) →
        Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 r)) := by
  intro Ae Be Ce Γ Kd N Ke Mcl hLe
  have hAe : ∀ (x : Fin n → ℝ) (d : Fin q → ℝ),
      Ae *ᵥ Fin.append x d = Fin.append (A *ᵥ x + E *ᵥ d) 0 := by
    intro x d
    simp only [Ae]
    rw [blocks_mulVec_append]
    simp
  have hBe : ∀ w, Be *ᵥ w = Fin.append (B *ᵥ w) 0 := by
    intro w
    simp only [Be]
    rw [rows_mulVec]
    simp
  have hCe : ∀ (x : Fin n → ℝ) (d : Fin q → ℝ), Ce *ᵥ Fin.append x d = C *ᵥ x := by
    intro x d
    simp only [Ce]
    rw [cols_mulVec_append]
    simp
  have hKe : ∀ (x : Fin n → ℝ) (d : Fin q → ℝ), Ke *ᵥ Fin.append x d = K *ᵥ x + Kd *ᵥ d :=
    fun x d => cols_mulVec_append _ _ _ _
  have hdec : ∀ v : Fin (n + q) → ℝ,
      Fin.append (fun i => v (Fin.castAdd q i)) (fun i => v (Fin.natAdd n i)) = v := by
    intro v
    ext i
    induction i using Fin.addCases <;> simp
  -- the regulator inverse
  have hblk : A * Γ.toBlocks₁₁ + B * Γ.toBlocks₂₁ = 1 ∧ A * Γ.toBlocks₁₂ + B * Γ.toBlocks₂₂ = 0 ∧
      C * Γ.toBlocks₁₁ = 0 ∧ C * Γ.toBlocks₁₂ = 1 := by
    have h : regMatrix A B C * Γ = 1 := mul_nonsing_inv _ hPi
    rw [← fromBlocks_toBlocks Γ, regMatrix, fromBlocks_multiply, ← fromBlocks_one] at h
    simpa using Matrix.fromBlocks_inj.1 h
  have hgam : ∀ (r : Fin m → ℝ) (xh : Fin n → ℝ) (dh : Fin q → ℝ),
      (A + B * K) *ᵥ xh + B *ᵥ (Kd *ᵥ dh) + B *ᵥ (N *ᵥ r) + E *ᵥ dh = 0 → C *ᵥ xh = r := by
    intro r xh dh h
    obtain ⟨h11, h12, h21, h22⟩ := hblk
    set xs := Γ.toBlocks₁₂ *ᵥ r - Γ.toBlocks₁₁ *ᵥ (E *ᵥ dh) with hxs_def
    have hm1 : (A + B * K) * Γ.toBlocks₁₂ + B * N = 0 := by
      calc _ = A * Γ.toBlocks₁₂ + B * Γ.toBlocks₂₂ := by
            simp only [N, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        _ = 0 := h12
    have hm2 : -((A + B * K) * Γ.toBlocks₁₁ * E) + B * Kd + E = 0 := by
      calc _ = -((A * Γ.toBlocks₁₁ + B * Γ.toBlocks₂₁) * E) + E := by
            simp only [Kd, Matrix.add_mul, Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc, neg_add]
            abel
        _ = 0 := by rw [h11, Matrix.one_mul]; abel
    have hxs : (A + B * K) *ᵥ (xh - xs) = 0 := by
      have e1 := congrArg (· *ᵥ r) hm1
      have e2 := congrArg (· *ᵥ dh) hm2
      simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, zero_mulVec] at e1 e2
      ext i
      have a1 := congrFun e1 i
      have a2 := congrFun e2 i
      have a3 := congrFun h i
      simp only [xs, mulVec_sub, add_mulVec, ← mulVec_mulVec, Pi.add_apply,
        Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at a1 a2 a3 ⊢
      linarith
    have hx : xh = xs := by
      have := (mulVec_eq_iff_eq_inv_mulVec _ (isUnit_det_of_isHurwitz hK) _ _).1 hxs
      rw [mulVec_zero, sub_eq_zero] at this
      exact this
    have e3 := congrArg (· *ᵥ r) h22
    have e4 := congrArg (· *ᵥ (E *ᵥ dh)) h21
    simp only [← mulVec_mulVec, one_mulVec, zero_mulVec] at e3 e4
    rw [hx, hxs_def, mulVec_sub, e3, e4, sub_zero]
  -- similarity to block-triangular form
  let J : Matrix (Fin (n + q)) (Fin n) ℝ :=
    Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) 0)
  have hJ : ∀ x, J *ᵥ x = Fin.append x 0 := by
    intro x
    simp only [J]
    rw [rows_mulVec]
    simp
  have hKJ : Ke * J = K := ext_of_mulVec _ _ fun v => by
    rw [← mulVec_mulVec, hJ, hKe]; simp
  have hBJ : Be = J * B := ext_of_mulVec _ _ fun v => by
    rw [← mulVec_mulVec, hJ, hBe]
  have hAJ : Ae * J = J * A := ext_of_mulVec _ _ fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hJ, hJ, hAe]; simp
  have hCJ : Ce * J = C := ext_of_mulVec _ _ fun v => by
    rw [← mulVec_mulVec, hJ, hCe]
  let T : Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ := Matrix.fromBlocks 1 0 (-J) 1
  let Ti : Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ := Matrix.fromBlocks 1 0 J 1
  let Mtri := Matrix.fromBlocks (A + B * K) (B * Ke) 0 (Ae - Le * Ce)
  have hTi : Ti * T = 1 := by
    simp [T, Ti, fromBlocks_multiply, fromBlocks_one]
  have hsim : T * Mcl A B C * Ti = Mtri := by
    simp only [T, Ti, Mcl, Mtri, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hKJ]
    · rfl
    · rw [hBJ]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hKJ, hAJ, hCJ, Matrix.neg_mul]
      abel
    · rw [hBJ]
      simp only [Matrix.mul_assoc, Matrix.neg_mul]
      abel
  have hP1 : (Mcl A B C).charpoly = (A + B * K).charpoly * (Ae - Le * Ce).charpoly := by
    rw [← charpoly_fromBlocks_zero₂₁ (A + B * K) (B * Ke) (Ae - Le * Ce)]
    change _ = Mtri.charpoly
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTi, Matrix.one_mul]
  have hP2 := spectrum_complexify_of_charpoly_eq_mul
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Mcl A B C)) (A + B * K) (Ae - Le * Ce)
    (by rw [charpoly_reindex]; exact hP1)
  have hHtri : IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv Mtri) :=
    isHurwitz_of_spectrum_eq_union (spectrum_complexify_of_charpoly_eq_mul _ (A + B * K) (Ae - Le *
        Ce)
      (by rw [charpoly_reindex]; exact charpoly_fromBlocks_zero₂₁ _ _ _)) hK hLe
  -- derivatives of the plant and of the observer
  have hderiv : ∀ (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ)
      (C₀ : Matrix (Fin m) (Fin n) ℝ) (E₀ : Matrix (Fin n) (Fin q) ℝ) (r : Fin m → ℝ)
      (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      ((⟨A₀, B₀, C₀, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ).withDisturbance
      E₀).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
      ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer Le).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (C₀ *ᵥ x t)) xe (Set.Ici 0) →
      ∀ t, 0 ≤ t →
        HasDerivWithinAt x (A₀ *ᵥ x t + B₀ *ᵥ (Ke *ᵥ xe t + N *ᵥ r) + E₀ *ᵥ d) (Set.Ici 0) t ∧
        HasDerivWithinAt xe ((Ae - Le * Ce) *ᵥ xe t + Be *ᵥ (Ke *ᵥ xe t + N *ᵥ r) +
          Le *ᵥ (C₀ *ᵥ x t)) (Set.Ici 0) t := by
    intro A₀ B₀ C₀ E₀ r d x xe hx hxe t ht
    have cu : ContinuousWithinAt (fun s => Ke *ᵥ xe s + N *ᵥ r) (Set.Ici 0) t :=
      (continuousWithinAt_mulVec' Ke
        (ContinuousSystem.IsTrajectoryOn.continuousOn hxe Set.ordConnected_Ici t ht)).add
          continuousWithinAt_const
    have cy : ContinuousWithinAt (fun s => C₀ *ᵥ x s) (Set.Ici 0) t :=
      continuousWithinAt_mulVec' C₀
        (ContinuousSystem.IsTrajectoryOn.continuousOn hx Set.ordConnected_Ici t ht)
    refine ⟨?_, ?_⟩
    · refine (ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt hx
        Set.ordConnected_Ici ht (continuousWithinAt_pi.2 ?_)).congr_deriv ?_
      · rintro (i | i)
        · exact continuousWithinAt_pi.1 cu i
        · exact continuousWithinAt_const
      · simp [fromCols_mulVec, add_assoc]
    · refine (ContinuousLTI.IsTrajectoryOn.hasDerivWithinAt hxe
        Set.ordConnected_Ici ht (continuousWithinAt_pi.2 ?_)).congr_deriv ?_
      · rintro (i | i)
        · exact continuousWithinAt_pi.1 cu i
        · exact continuousWithinAt_pi.1 cy i
      · simp [fromCols_mulVec, add_assoc]
  refine ⟨hP1, hP2, ?_, ?_⟩
  · intro r d x xe hx hxe
    have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xe s - Fin.append (x s) d))
        (Mtri *ᵥ Sum.elim (x t) (xe t - Fin.append (x t) d) +
          Sum.elim (B *ᵥ (Kd *ᵥ d) + B *ᵥ (N *ᵥ r) + E *ᵥ d) 0) (Set.Ici 0) t := by
      intro t ht
      obtain ⟨h1, h2⟩ := hderiv A B C E r d x xe hx hxe t ht
      refine (hasDerivWithinAt_sum_elim h1
        (h2.sub (hasDerivWithinAt_fin_append h1 (hasDerivWithinAt_const t _ d)))).congr_deriv ?_
      set v := xe t
      rw [← hdec v]
      set xh : Fin n → ℝ := fun i => v (Fin.castAdd q i)
      set dh : Fin q → ℝ := fun i => v (Fin.natAdd n i)
      have hsub : Fin.append xh dh - Fin.append (x t) d = Fin.append (xh - x t) (dh - d) := by
        ext i
        induction i using Fin.addCases <;> simp
      simp only [Mtri, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
        zero_add, hsub, sub_mulVec, mulVec_add, ← mulVec_mulVec, hKe, hAe, hBe, hCe, mulVec_sub]
      ext (i | i)
      · simp [add_mulVec]; ring
      · simp only [Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
        induction i using Fin.addCases with
        | left j => simp; ring
        | right j => simp; ring
    obtain ⟨s, hs, hT⟩ := tendsto_of_hasDerivWithinAt_of_isHurwitz finSumFinEquiv Mtri hHtri _ _ hS
    set xl : Fin n → ℝ := fun i => s (Sum.inl i)
    set el : Fin (n + q) → ℝ := fun i => s (Sum.inr i)
    have hsd : s = Sum.elim xl el := (Sum.elim_comp_inl_inr s).symm
    rw [hsd] at hs
    have hs1 := congrArg (fun v => fun i => v (Sum.inl i)) hs
    have hs2 := congrArg (fun v => fun i => v (Sum.inr i)) hs
    simp only [Mtri, fromBlocks_mulVec] at hs1 hs2
    have hel : el = 0 := by
      have h0 : (Ae - Le * Ce) *ᵥ el = 0 := by
        ext i
        have := congrFun hs2 i
        simpa using this
      have := (mulVec_eq_iff_eq_inv_mulVec _ (isUnit_det_of_isHurwitz hLe) _ _).1 h0
      rwa [mulVec_zero] at this
    have hxl : (A + B * K) *ᵥ xl + B *ᵥ (Kd *ᵥ d) + B *ᵥ (N *ᵥ r) + E *ᵥ d = 0 := by
      ext i
      have := congrFun hs1 i
      simp [hel] at this
      simp only [Pi.add_apply, Pi.zero_apply, mulVec_mulVec] at this ⊢
      linarith
    have hCxl := hgam r xl d hxl
    have hxT : Tendsto x atTop (𝓝 xl) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa using (tendsto_pi_nhds.1 hT) (Sum.inl i)
    have heT : Tendsto (fun t => xe t - Fin.append (x t) d) atTop (𝓝 0) := by
      rw [← hel, tendsto_pi_nhds]
      intro i
      simpa using (tendsto_pi_nhds.1 hT) (Sum.inr i)
    refine ⟨heT, ?_⟩
    rw [← hCxl]
    exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp hxT
  · intro hqm hH r d x xe hx hxe
    subst hqm
    have hS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xe s))
        (Mcl A' B' C' *ᵥ Sum.elim (x t) (xe t) +
          Sum.elim (B' *ᵥ (N *ᵥ r) + E' *ᵥ d) (Be *ᵥ (N *ᵥ r))) (Set.Ici 0) t := by
      intro t ht
      obtain ⟨h1, h2⟩ := hderiv A' B' C' E' r d x xe hx hxe t ht
      refine (hasDerivWithinAt_sum_elim h1 h2).congr_deriv ?_
      ext (i | i)
      · simp [Mcl, fromBlocks_mulVec, mulVec_add, ← mulVec_mulVec]; ring
      · simp [Mcl, fromBlocks_mulVec, mulVec_add, add_mulVec, sub_mulVec, ← mulVec_mulVec]; ring
    obtain ⟨s, hs, hT⟩ := tendsto_of_hasDerivWithinAt_of_isHurwitz finSumFinEquiv _ hH _ _ hS
    set xl : Fin n → ℝ := fun i => s (Sum.inl i)
    set el : Fin (n + q) → ℝ := fun i => s (Sum.inr i)
    have hsd : s = Sum.elim xl el := (Sum.elim_comp_inl_inr s).symm
    rw [hsd] at hs
    have h2 : Le *ᵥ (C' *ᵥ xl - Ce *ᵥ el) + (Ae *ᵥ el + Be *ᵥ (Ke *ᵥ el + N *ᵥ r)) = 0 := by
      ext i
      have := congrFun hs (Sum.inr i)
      simp [Mcl, fromBlocks_mulVec, add_mulVec, sub_mulVec,
        ← mulVec_mulVec] at this
      simp only [mulVec_sub, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
      linarith
    set xh : Fin n → ℝ := fun i => el (Fin.castAdd q i)
    set dh : Fin q → ℝ := fun i => el (Fin.natAdd n i)
    have hel : el = Fin.append xh dh := (hdec el).symm
    rw [hel, hAe, hCe, hKe, hBe] at h2
    set z := C' *ᵥ xl - C *ᵥ xh with hz_def
    let Le₂ : Matrix (Fin q) (Fin q) ℝ := Le.submatrix (Fin.natAdd n) id
    have hlow : Le₂ *ᵥ z = 0 := by
      ext j
      have := congrFun h2 (Fin.natAdd n j)
      simpa [Le₂, mulVec, dotProduct] using this
    have hinj : ∀ w : Fin q → ℝ, w ᵥ* Le₂ = 0 → w = 0 := by
      intro w hw
      set W : Fin (n + q) → ℝ := Fin.append 0 w with hW_def
      have hWL : W ᵥ* Le = 0 := by
        ext j
        have := congrFun hw j
        simp only [vecMul, dotProduct, Fin.sum_univ_add, W, Fin.append_left, Fin.append_right,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at this ⊢
        simpa [Le₂] using this
      have hWA : W ᵥ* Ae = 0 := by
        rw [← mulVec_transpose]
        simp only [Ae, transpose_reindex, fromBlocks_transpose, transpose_zero, W]
        rw [blocks_mulVec_append]
        ext i
        induction i using Fin.addCases <;> simp
      have hW : W ᵥ* (Ae - Le * Ce) = 0 := by
        rw [vecMul_sub, ← vecMul_vecMul, hWL, hWA, zero_vecMul, sub_zero]
      have hW0 : W = 0 := by
        have := congrArg (· ᵥ* (Ae - Le * Ce)⁻¹) hW
        simpa [vecMul_vecMul, mul_nonsing_inv _ (isUnit_det_of_isHurwitz hLe)] using this
      ext j
      have := congrFun hW0 (Fin.natAdd n j)
      simpa [W] using this
    have hdet : IsUnit Le₂.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
      intro a b hab
      have := hinj (a - b) (by rw [sub_vecMul]; exact sub_eq_zero.2 hab)
      exact sub_eq_zero.1 this
    have hz : z = 0 := by
      have := (mulVec_eq_iff_eq_inv_mulVec _ hdet z 0).1 hlow
      rwa [mulVec_zero] at this
    have hup : (A + B * K) *ᵥ xh + B *ᵥ (Kd *ᵥ dh) + B *ᵥ (N *ᵥ r) + E *ᵥ dh = 0 := by
      ext i
      have := congrFun h2 (Fin.castAdd q i)
      rw [hz] at this
      simp [mulVec_add, -mulVec_mulVec] at this
      simp only [Pi.add_apply, Pi.zero_apply, add_mulVec, ← mulVec_mulVec]
      linarith
    have hCx : C' *ᵥ xl = r := by
      rw [← hgam r xh dh hup]
      exact sub_eq_zero.1 hz
    have hxT : Tendsto x atTop (𝓝 xl) := by
      rw [tendsto_pi_nhds]
      intro i
      simpa using (tendsto_pi_nhds.1 hT) (Sum.inl i)
    rw [← hCx]
    exact ((continuous_const.matrix_mulVec continuous_id).tendsto _).comp hxT

/-- Helper (no book label, l19:thm:dt): a Schur matrix has no eigenvalue `1`, so `I - M` is
invertible. -/
lemma isUnit_det_one_sub_of_isSchur {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : IsSchur M) :
    IsUnit (1 - M).det := by
  by_contra h
  have h1 : (1 : ℂ) ∈ spectrum ℂ (complexify M) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have : algebraMap ℂ (Matrix (Fin k) (Fin k) ℂ) 1 - complexify M =
        (Complex.ofRealHom.mapMatrix : Matrix (Fin k) (Fin k) ℝ →+* _) (1 - M) := by
      rw [map_sub, map_one, map_one]; rfl
    rw [this, ← RingHom.map_det]
    simpa using h
  have := (isSchur_iff_forall_mem_spectrum _).1 hM 1 h1
  simp at this

/-- Helper (no book label, l19:thm:dt): at a fixed point of the discrete-time integral-action
closed loop the output equals the reference (the integrator rows `σ⁺ = Cx + σ - r`). -/
lemma dt_integral_fixedPoint_output {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) (v : Fin (n + p) → ℝ) (d : Fin q → ℝ) (r : Fin p → ℝ)
    (h : (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 C 1) +
        reindex finSumFinEquiv (Equiv.refl _) (fromRows B 0) * Kb) *ᵥ v +
      (reindex finSumFinEquiv (Equiv.refl _) (fromRows E 0) *ᵥ d +
      reindex finSumFinEquiv (Equiv.refl (Fin p))
        (fromRows (0 : Matrix (Fin n) (Fin p) ℝ) (-1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ r) = v) :
    C *ᵥ (fun i => v (Fin.castAdd p i)) = r := by
  ext j
  have := congrFun h (Fin.natAdd n j)
  rw [add_mulVec] at this
  simp only [Pi.add_apply] at this
  rw [← mulVec_mulVec, reindex_mulVec_natAdd, reindex_left_mulVec, reindex_left_mulVec,
    reindex_left_mulVec] at this
  simp [fromBlocks_mulVec, fromRows_mulVec, neg_mulVec] at this
  have h2 : (C *ᵥ fun i => v (Fin.castAdd p i)) j = (C *ᵥ (v ∘ finSumFinEquiv) ∘ Sum.inl) j := by
    simp [mulVec, dotProduct, Function.comp_def]
  rw [h2]
  linarith

/-- Helper (no book label, l19:thm:dt): `rank 𝒞(A, B) = n` iff no left eigenvector of `A`
annihilates `B`. -/
lemma rank_ctrb_iff_not_exists {k l : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin l) ℝ) :
    (controllabilityMatrix A B).rank = k ↔
      ¬ ∃ (η : Fin k → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ True ∧ η ᵥ* complexify B = 0
          :=
  (rank_ctrb_eq_iff_controllable A B).trans (forall_controllableOn_iff_not_exists A B)

/-- Helper (no book label, l19:thm:dt): shifting `A` by `I` shifts its left eigenvalues by `1`, so
the left eigenvectors annihilating `B` are the same. -/
lemma not_exists_left_eigvec_add_one {k l : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin l) ℝ) :
    (¬ ∃ (η : Fin k → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify (M + 1) = μ • η ∧ True ∧ η ᵥ* complexify
        B = 0) ↔
      ¬ ∃ (η : Fin k → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify M = μ • η ∧ True ∧ η ᵥ* complexify B = 0
          := by
  have h1 : complexify (M + 1) = complexify M + 1 := by
    ext i j
    simp only [complexify, map_apply, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> simp
  have key : ∀ (η : Fin k → ℂ) (μ : ℂ),
      η ᵥ* complexify (M + 1) = μ • η ↔ η ᵥ* complexify M = (μ - 1) • η := by
    intro η μ
    rw [h1, vecMul_add, vecMul_one, sub_smul, one_smul, eq_sub_iff_add_eq]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨η, μ, hη, hA, -, hB⟩
    exact ⟨η, μ - 1, hη, (key η μ).1 hA, trivial, hB⟩
  · rintro ⟨η, μ, hη, hA, -, hB⟩
    exact ⟨η, μ + 1, hη, (key η (μ + 1)).2 (by rwa [add_sub_cancel_right]), trivial, hB⟩

/-- `l19:thm:dt` Discrete-time integral action, `Ā_d = [A, 0; C, I]`, `B̄ = [B; 0]`: (i) `(Ā_d, B̄)`
is
reachable iff `(A, B)` is reachable and `rank [A - I, B; C, 0] = n + p`; (ii) if `Ā_d + B̄K̄` is
Schur
then for every constant `r`, `d` and every initial condition `y(k) → r`, and the same holds for
every
plant `(A', B', C', E')` for which the closed loop remains Schur.
DECISION: reachable is `rank 𝒞 = n` (Ch. 17); the closed loop is
`x̄(k + 1) = (Ā_d + B̄K̄)x̄(k) + Ēd + R̄r` from §19.6, stated for an arbitrary plant `(A', B', C',
E')`
(the nominal plant is the case `A' = A`, …). -/
private theorem dt_integral_action_regulation (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E' : Matrix (Fin n) (Fin q) ℝ) :
    let Abd : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℝ →
        Matrix (Fin (n + p)) (Fin (n + p)) ℝ := fun A C =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 1)
    let Bbar : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin (n + p)) (Fin m) ℝ := fun B =>
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E' 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    ((controllabilityMatrix (Abd A C) (Bbar B)).rank = n + p ↔
      (controllabilityMatrix A B).rank = n ∧ (Matrix.fromBlocks (A - 1) B C 0).rank = n + p) ∧
    ∀ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsSchur (Abd A' C' + Bbar B' * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xb : ℕ → Fin (n + p) → ℝ),
        (∀ k, xb (k + 1) = (Abd A' C' + Bbar B' * Kb) *ᵥ xb k + Eb *ᵥ d + Rb *ᵥ r) →
        Tendsto (fun k => C' *ᵥ (fun i => xb k (Fin.castAdd p i))) atTop (𝓝 r) := by
  intro Abd Bbar Eb Rb
  refine ⟨?_, fun Kb hS r d xb hxb => ?_⟩
  · have hAbd : Abd A C = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A - 1) 0 C 0) + 1 := by
      have : Matrix.fromBlocks A 0 C (1 : Matrix (Fin p) (Fin p) ℝ) =
          Matrix.fromBlocks (A - 1) 0 C 0 + Matrix.fromBlocks 1 0 0 1 := by
        rw [fromBlocks_add]; simp
      simp only [Abd]
      rw [this, fromBlocks_one]
      ext i j
      simp [Matrix.one_apply]
    rw [rank_ctrb_iff_not_exists, hAbd, not_exists_left_eigvec_add_one,
      aug_bad_iff (A - 1) B C (fun _ => True) trivial, not_or, ne_eq, not_not,
      rank_ctrb_iff_not_exists A B, ← sub_add_cancel A 1, not_exists_left_eigvec_add_one,
      sub_add_cancel]
    rfl
  set M := Abd A' C' + Bbar B' * Kb with hMdef
  set c := Eb *ᵥ d + Rb *ᵥ r with hc
  have hU := isUnit_det_one_sub_of_isSchur hS
  set xs := (1 - M)⁻¹ *ᵥ c with hxsdef
  have hxs : M *ᵥ xs + c = xs := by
    have h1 : (1 - M) *ᵥ xs = c := by
      rw [hxsdef, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    rw [sub_mulVec, one_mulVec] at h1
    rw [← h1]; abel
  have hk : ∀ k, xb k - xs = (M ^ k) *ᵥ (xb 0 - xs) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hxb k, pow_succ', ← mulVec_mulVec, ← ih, mulVec_sub]
      conv_lhs => rw [← hxs]
      rw [hc]; abel
  have hlim : Tendsto xb atTop (𝓝 xs) := by
    have := ((isSchur_iff_tendsto_pow_mulVec _).1 hS (xb 0 - xs)).const_add xs
    rw [add_zero] at this
    refine this.congr fun k => ?_
    rw [← hk]; abel
  have hout : C' *ᵥ (fun i => xs (Fin.castAdd p i)) = r :=
    dt_integral_fixedPoint_output A' B' C' E' Kb xs d r hxs
  have hcont : Continuous fun v : Fin (n + p) → ℝ => C' *ᵥ (fun i => v (Fin.castAdd p i)) :=
    continuous_const.matrix_mulVec (continuous_pi fun i => continuous_apply _)
  rw [← hout]
  exact (hcont.tendsto xs).comp hlim

/-- Helper (no book label, l19:def:exosystem): `e^{St}` for `S = [0, ω; -ω, 0]`. -/
lemma expm_osc (ω t : ℝ) :
    NormedSpace.exp ((t : ℝ) • (!![0, ω; -ω, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![Real.cos (ω * t), Real.sin (ω * t); -Real.sin (ω * t), Real.cos (ω * t)] := by
  have h := expm_rotation 0 (-ω) t
  rw [show (!![0, -(-ω); -ω, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![0, ω; -ω, 0] by
    rw [neg_neg]] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neg_mul, Real.cos_neg, Real.sin_neg]

/-- Helper (no book label, l19:def:exosystem): powers of the upper shift `N`,
`(Nᵏ)ᵢⱼ = [j = i + k]`. -/
lemma shift_pow_apply {s : ℕ} (k : ℕ) (i j : Fin s) :
    ((Matrix.of fun a b : Fin s => if (b : ℕ) = a + 1 then (1 : ℝ) else 0) ^ k) i j =
      if (j : ℕ) = i + k then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero]
    erw [Matrix.one_apply]
    simp [Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [pow_succ]
    erw [Matrix.mul_apply]
    simp only [ih, of_apply, ite_mul, one_mul, zero_mul]
    by_cases hj : (j : ℕ) = i + (k + 1)
    · have hl : i + k < s := by omega
      rw [Finset.sum_eq_single ⟨i + k, hl⟩]
      · simp [hj]; omega
      · intro b _ hb
        have : (b : ℕ) ≠ i + k := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · simp only [hj, ite_false]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : (b : ℕ) = i + k
      · simp [hb]; omega
      · simp [hb]

/-- Helper (no book label, l19:def:exosystem): the first row of `e^{Nt}` for the upper shift `N` is
`(tʲ/j!)ⱼ`. -/
lemma expm_shift_zero_apply {s : ℕ} (t : ℝ) (i j : Fin s) (hi : (i : ℕ) = 0) :
    NormedSpace.exp ((t : ℝ) • (Matrix.of fun a b : Fin s => if (b : ℕ) = a + 1 then (1 : ℝ) else
        0)) i j =
      t ^ (j : ℕ) / (j : ℕ).factorial := by
  have h := (expm_series (Matrix.of fun a b : Fin s => if (b : ℕ) = a + 1 then (1 : ℝ) else 0)
    t).2
  have happ : ∀ M : Matrix (Fin s) (Fin s) ℝ, entryCLM i j M = M i j := fun _ => rfl
  have h2 := (entryCLM i j).hasSum h
  simp only [happ] at h2
  have hf : (fun k : ℕ => ((t ^ k / (k.factorial : ℝ)) •
      (Matrix.of fun a b : Fin s => if (b : ℕ) = a + 1 then (1 : ℝ) else 0) ^ k) i j) =
      fun k : ℕ => if (j : ℕ) = k then t ^ k / k.factorial else 0 := by
    funext k
    erw [Matrix.smul_apply]
    rw [shift_pow_apply, hi, zero_add, smul_eq_mul]
    split_ifs <;> simp
  have h3 : HasSum (fun k : ℕ => if (j : ℕ) = k then t ^ k / k.factorial else 0)
      (t ^ (j : ℕ) / (j : ℕ).factorial) := by
    convert hasSum_ite_eq (j : ℕ) (t ^ (j : ℕ) / (j : ℕ).factorial) using 1
    funext k
    by_cases hk : k = (j : ℕ) <;> simp [hk, eq_comm]
  rw [hf] at h2
  exact h2.unique h3

/-- `l19:def:exosystem` Exosystem `ẇ = Sw`, `r = Qw`, `d = Fw`; the classes `S_r`, `S_d` are all
such
`r`, `d` as `w(0)` ranges over `ℝˢ`. Constant signals are the case `S = 0`; sinusoids of frequency
`ω`
the case `S = [0, ω; -ω, 0]`; polynomials of degree less than `s` the case of a single nilpotent
Jordan block.
DECISION: the classes are the approved `exoClass S Q`, `exoClass S F`; the three cases are read with
the output reading the exosystem state directly: `S = 0` with `s = p`, `Q = I` gives exactly the
constant signals; `S = [0, ω; -ω, 0]` with `Q = [1, 0]` gives exactly `a cos ωt + b sin ωt`;
the `s × s` block with ones on the superdiagonal and `Q = e₁ᵀ` gives exactly the polynomials of
degree `< s`. -/
private theorem exoClass_examples {s : ℕ} (S : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin p) (Fin
    s) ℝ)
    (F : Matrix (Fin q) (Fin s) ℝ) (ω : ℝ) :
    exoClass S Q = {r | ∃ w₀ : Fin s → ℝ, ∀ t, r t = Q *ᵥ (NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀)} ∧
    exoClass S F = {d | ∃ w₀ : Fin s → ℝ, ∀ t, d t = F *ᵥ (NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀)} ∧
    exoClass (0 : Matrix (Fin p) (Fin p) ℝ) 1 = {r | ∃ c : Fin p → ℝ, ∀ t, r t = c} ∧
    exoClass (!![0, ω; -ω, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0] =
      {r | ∃ a b : ℝ, ∀ t, r t = ![a * Real.cos (ω * t) + b * Real.sin (ω * t)]} ∧
    exoClass (Matrix.of fun i j : Fin s => if (j : ℕ) = i + 1 then (1 : ℝ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin s) => if (j : ℕ) = 0 then (1 : ℝ) else 0) =
      {r | ∃ c : Fin s → ℝ, ∀ t, r t = ![∑ i, c i * t ^ (i : ℕ)]} := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · ext r
    simp [exoClass]
  · ext r
    simp only [exoClass, Set.mem_ofPred_eq, expm_osc]
    constructor
    · rintro ⟨w₀, h⟩
      refine ⟨w₀ 0, w₀ 1, fun t => ?_⟩
      rw [h t]
      ext i
      fin_cases i
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · rintro ⟨a, b, h⟩
      refine ⟨![a, b], fun t => ?_⟩
      rw [h t]
      ext i
      fin_cases i
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · ext r
    simp only [exoClass, Set.mem_ofPred_eq]
    have hrow : ∀ (t : ℝ) (w₀ : Fin s → ℝ),
        (Matrix.of fun (_ : Fin 1) (j : Fin s) => if (j : ℕ) = 0 then (1 : ℝ) else 0) *ᵥ
          (NormedSpace.exp ((t : ℝ) • (Matrix.of fun a b : Fin s => if (b : ℕ) = a + 1 then (1 : ℝ)
              else 0)) *ᵥ w₀) =
        ![∑ j : Fin s, t ^ (j : ℕ) / (j : ℕ).factorial * w₀ j] := by
      intro t w₀
      ext a
      fin_cases a
      simp only [mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs; simp
      · rw [Finset.sum_eq_single ⟨0, hs⟩]
        · simp only [ite_true]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [expm_shift_zero_apply t ⟨0, hs⟩ j rfl]
        · intro b _ hb
          have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
          simp [this]
        · simp
    constructor
    · rintro ⟨w₀, h⟩
      refine ⟨fun j => w₀ j / (j : ℕ).factorial, fun t => ?_⟩
      rw [h t, hrow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · rintro ⟨c, h⟩
      refine ⟨fun j => c j * (j : ℕ).factorial, fun t => ?_⟩
      rw [h t, hrow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((j : ℕ).factorial : ℝ) ≠ 0 := by positivity
      field_simp

open Polynomial (X) in
/-- `l19:def:francis` The Francis equations `XS = AX + BU + EF`, `CX = Q`; for `S = 0`, `s = p`,
`Q = I`, `F = 0` they are the regulator equations, with `x_ss = Xr`, `u_ss = Ur`.
DECISION: "they are the regulator equations" is: `(X, U)` solves them iff `(Xr, Ur)` solves the
regulator equations for every `r`. -/
private theorem francis_equations_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (U : Matrix (Fin m) (Fin p) ℝ) :
    (X * (0 : Matrix (Fin p) (Fin p) ℝ) = A * X + B * U + E * (0 : Matrix (Fin q) (Fin p) ℝ) ∧ C * X
        = 1) ↔
      ∀ r : Fin p → ℝ, A *ᵥ (X *ᵥ r) + B *ᵥ (U *ᵥ r) = 0 ∧ C *ᵥ (X *ᵥ r) = r := by
  simp only [Matrix.mul_zero, add_zero, mulVec_mulVec, ← add_mulVec]
  constructor
  · rintro ⟨h1, h2⟩ r
    exact ⟨by rw [← h1, zero_mulVec], by rw [h2, one_mulVec]⟩
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      have := congrFun (h (Pi.single j 1)).1 i
      simpa [mulVec_single] using this.symm
    · ext i j
      rw [Matrix.one_apply]
      have := congrFun (h (Pi.single j 1)).2 i
      simpa [mulVec_single, Pi.single_apply, one_apply, eq_comm] using this

/-- Helper (no book label, l19:thm:francis): `t ↦ X e^{St}w₀` has derivative `X S e^{St}w₀`. -/
lemma hasDerivWithinAt_mulVec_expm {s a : ℕ} (X : Matrix (Fin a) (Fin s) ℝ)
    (S : Matrix (Fin s) (Fin s) ℝ) (w₀ : Fin s → ℝ) (u : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun r => X *ᵥ (NormedSpace.exp ((r : ℝ) • S) *ᵥ w₀)) (X *ᵥ (S *ᵥ
        (NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀))) u t := by
  have hw := hasDerivWithinAt_matrix_mulVec (s := u) (hasDerivAt_expm S t).hasDerivWithinAt
    (hasDerivWithinAt_const t u w₀)
  rw [mulVec_zero, add_zero, ← expm_commute, ← mulVec_mulVec] at hw
  exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin X)).hasFDerivAt.comp_hasDerivWithinAt
    t hw

/-- Helper (no book label, l19:thm:francis): if `Π(μ) = [A - μI, B; C, 0]` is invertible for every
eigenvalue `μ` of `S`, the homogeneous Francis equations `XS = AX + BU`, `CX = 0` (over `ℂ`) have
only the zero solution: `(X, U)` vanishes on every generalized eigenspace of `S`. -/
lemma francis_homog_eq_zero {s : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin n) ℂ) (S : Matrix (Fin s) (Fin s) ℂ)
    (h : ∀ μ ∈ spectrum ℂ S, IsUnit (Matrix.fromBlocks (A - μ • 1) B C 0).det)
    (X : Matrix (Fin n) (Fin s) ℂ) (U : Matrix (Fin m) (Fin s) ℂ)
    (hX : X * S = A * X + B * U) (hC : C * X = 0) : X = 0 ∧ U = 0 := by
  have step : ∀ (μ : ℂ) (k : ℕ) (v : Fin s → ℂ), (S - μ • 1) ^ k *ᵥ v = 0 →
      X *ᵥ v = 0 ∧ U *ᵥ v = 0 := by
    intro μ k
    induction k with
    | zero => intro v hv; rw [pow_zero, one_mulVec] at hv; simp [hv]
    | succ k ih =>
      intro v hv
      by_cases hμ : μ ∈ spectrum ℂ S
      · have hw := ih ((S - μ • 1) *ᵥ v) (by rw [mulVec_mulVec, ← pow_succ]; exact hv)
        have hXS : X *ᵥ (S *ᵥ v) = μ • (X *ᵥ v) := by
          have := hw.1
          rwa [sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, sub_eq_zero] at this
        have e1 : A *ᵥ (X *ᵥ v) + B *ᵥ (U *ᵥ v) = μ • (X *ᵥ v) := by
          have := congrArg (· *ᵥ v) hX
          simp only [add_mulVec, ← mulVec_mulVec] at this
          rw [← hXS, this]
        have e2 : C *ᵥ (X *ᵥ v) = 0 := by rw [mulVec_mulVec, hC, zero_mulVec]
        have hz : Matrix.fromBlocks (A - μ • 1) B C 0 *ᵥ Sum.elim (X *ᵥ v) (U *ᵥ v) = 0 := by
          rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, e2,
            sub_mulVec, smul_mulVec, one_mulVec]
          have : A *ᵥ (X *ᵥ v) - μ • (X *ᵥ v) + B *ᵥ (U *ᵥ v) = 0 := by
            rw [sub_add_eq_add_sub, e1, sub_self]
          rw [this, Sum.elim_zero_zero]
        have hinj := Matrix.mulVec_injective_iff_isUnit.2
          ((Matrix.isUnit_iff_isUnit_det _).2 (h μ hμ))
        have h0 := hinj (hz.trans (mulVec_zero _).symm)
        exact ⟨by simpa using congrArg (· ∘ Sum.inl) h0, by simpa using congrArg (· ∘ Sum.inr) h0⟩
      · rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hμ
        have hu : IsUnit ((S - μ • 1) ^ (k + 1)) := by
          refine IsUnit.pow _ ?_
          rw [← neg_sub]; exact hμ.neg
        have hv0 := Matrix.mulVec_injective_iff_isUnit.2 hu (hv.trans (mulVec_zero _).symm)
        simp [hv0]
  have hall : ∀ v, X *ᵥ v = 0 ∧ U *ᵥ v = 0 :=
    Matrix.forall_of_genEigenvector S (fun v => X *ᵥ v = 0 ∧ U *ᵥ v = 0) (by simp)
      (fun x y hx hy => by simp [mulVec_add, hx, hy]) fun μ _ w hw => step μ _ w hw
  constructor
  · ext i j; have := congrFun (hall (Pi.single j 1)).1 i; simpa [mulVec_single] using this
  · ext i j; have := congrFun (hall (Pi.single j 1)).2 i; simpa [mulVec_single] using this

/-- Helper (no book label, l19:thm:francis): real parts of products with real matrices. -/
lemma map_re_mul_toℂ {a b c : ℕ} (Z : Matrix (Fin a) (Fin b) ℂ) (M : Matrix (Fin b) (Fin c) ℝ) :
    (Z * complexify M).map Complex.re = Z.map Complex.re * M := by
  ext i j; simp [Matrix.mul_apply, complexify, Complex.re_sum]

/-- Helper (no book label, l19:thm:francis): real parts of products with real matrices. -/
lemma map_re_complexify_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (Z : Matrix (Fin b) (Fin c)
    ℂ) :
    (complexify M * Z).map Complex.re = M * Z.map Complex.re := by
  ext i j; simp [Matrix.mul_apply, complexify, Complex.re_sum]

/-- Helper (no book label, l19:thm:francis): imaginary parts of products with real matrices. -/
lemma map_im_mul_toℂ {a b c : ℕ} (Z : Matrix (Fin a) (Fin b) ℂ) (M : Matrix (Fin b) (Fin c) ℝ) :
    (Z * complexify M).map Complex.im = Z.map Complex.im * M := by
  ext i j; simp [Matrix.mul_apply, complexify, Complex.im_sum]

/-- Helper (no book label, l19:thm:francis): imaginary parts of products with real matrices. -/
lemma map_im_complexify_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (Z : Matrix (Fin b) (Fin c)
    ℂ) :
    (complexify M * Z).map Complex.im = M * Z.map Complex.im := by
  ext i j; simp [Matrix.mul_apply, complexify, Complex.im_sum]

open Polynomial (X) in
/-- `l19:thm:francis` Regulation with an exosystem: (i) if `(X, U)` solves the Francis equations and
`A + BK` is Hurwitz, `u = K(x - Xw) + Uw` gives `x(t) - Xw(t) → 0` and `e(t) = y(t) - r(t) → 0`
exponentially, for every `x(0)`, `w(0)`; (ii) for `p = m` the Francis equations have a unique
solution
for every `Q` and `F` iff `Π(λ) = [A - λI, B; C, 0]` is invertible for every eigenvalue `λ` of `S`.
DECISION: `w(t) = e^{St}w(0)`, `r = Qw`, `d = Fw`; the plant solution is a trajectory with input
`(u, d)`; `Π(λ)` over `ℂ`; "unique solution for every `Q` and `F`" is `∃!` for each `(Q, F)`. -/
private theorem francis_regulation {s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (S : Matrix (Fin s) (Fin s) ℝ) :
    (∀ (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin s) ℝ)
        (F : Matrix (Fin q) (Fin s) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
        (U : Matrix (Fin m) (Fin s) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
      X * S = A * X + B * U + E * F → C * X = Q → IsHurwitz (A + B * K) →
      ∀ (w₀ : Fin s → ℝ) (x : ℝ → Fin n → ℝ),
        let w : ℝ → Fin s → ℝ := fun t => NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀
        ((⟨A, B, 0, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin 0) ℝ).withDisturbance E).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ (x t - X *ᵥ w t) + U *ᵥ w t) (F *ᵥ w t)) x (Set.Ici 0) →
        (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          lpNorm ℝ 2 (x t - X *ᵥ w t) ≤ c * Real.exp (-α * t)) ∧
        ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          lpNorm ℝ 2 (C *ᵥ x t - Q *ᵥ w t) ≤ c * Real.exp (-α * t)) ∧
    ∀ C : Matrix (Fin m) (Fin n) ℝ,
      (∀ (Q : Matrix (Fin m) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ),
        ∃! XU : Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ,
          XU.1 * S = A * XU.1 + B * XU.2 + E * F ∧ C * XU.1 = Q) ↔
      ∀ μ ∈ spectrum ℂ (complexify S),
        IsUnit (Matrix.fromBlocks (complexify A - μ • 1) (complexify B) (complexify C) 0).det := by
  refine ⟨fun C Q F X U K hXS hCX hH w₀ x => ?_, ?_⟩
  · intro w hx
    set e : ℝ → Fin n → ℝ := fun t => x t - X *ᵥ w t with he_def
    have hwc : Continuous w := (continuous_expm S).matrix_mulVec continuous_const
    have hXw : ((⟨A, B, 0, 0⟩ : ContinuousLTI (Fin n) (Fin m) (Fin 0) ℝ).withDisturbance
      E).IsTrajectoryOn
        (fun t => Sum.elim (U *ᵥ w t) (F *ᵥ w t)) (fun t => X *ᵥ w t) (Set.Ici 0) := by
      refine (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt (Continuous.continuousOn ?_)
        Set.ordConnected_Ici).2 fun t _ => (hasDerivWithinAt_mulVec_expm X S w₀ _ t).congr_deriv ?_
      · refine continuous_pi (Sum.rec (fun i => ?_) fun i => ?_)
        exacts [(continuous_apply i).comp (continuous_const.matrix_mulVec hwc),
          (continuous_apply i).comp (continuous_const.matrix_mulVec hwc)]
      · change X *ᵥ (S *ᵥ w t) = _
        rw [mulVec_mulVec, hXS, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
          ← mulVec_mulVec, ContinuousLTI.withDisturbance_A, ContinuousLTI.withDisturbance_B,
          fromCols_mulVec, add_assoc]
        rfl
    let cl : ContinuousLTI (Fin n) (Fin n) (Fin n) ℝ := ⟨A + B * K, 1, 1, 0⟩
    have he : cl.IsTrajectoryOn (fun _ => 0) e (Set.Ici 0) := by
      have h := ContinuousLTV.IsTrajectoryOn.add hx
        (ContinuousLTV.IsTrajectoryOn.const_smul hXw (-1))
      rw [show (x + (-1 : ℝ) • fun t => X *ᵥ w t) = e by ext; simp [e, sub_eq_add_neg]] at h
      refine ContinuousSystem.IsTrajectoryOn.congr_vectorField h fun t _ => ?_
      simp [cl, fromCols_mulVec, add_mulVec, mulVec_add, mulVec_neg, e]
    have hzero : -((A + B * K)⁻¹ *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (0 : Fin n → ℝ))) = 0 := by
      simp
    obtain ⟨c₁, α₁, hα₁, h₁⟩ := isTrajectoryOn_const_exp_bound cl hH 0 e he
      (1 : Matrix (Fin n) (Fin n) ℝ)
    obtain ⟨c₂, α₂, hα₂, h₂⟩ := isTrajectoryOn_const_exp_bound cl hH 0 e he C
    rw [hzero] at h₁ h₂
    refine ⟨⟨c₁, α₁, hα₁, fun t ht => ?_⟩, ⟨c₂, α₂, hα₂, fun t ht => ?_⟩⟩
    · simpa [e] using h₁ t ht
    · have hC : C *ᵥ x t - Q *ᵥ w t = C *ᵥ e t := by
        rw [he_def, mulVec_sub, mulVec_mulVec (w t) C X, hCX]
      rw [hC]
      simpa using h₂ t ht
  · intro C
    let L : (Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ) →ₗ[ℝ]
        (Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ) :=
      { toFun := fun XU => (XU.1 * S - A * XU.1 - B * XU.2, C * XU.1)
        map_add' := fun a b => Prod.ext
          (by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add]; abel)
          (by simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add])
        map_smul' := fun c a => Prod.ext
          (by simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
            RingHom.id_apply])
          (by simp only [Prod.smul_fst, Matrix.mul_smul, RingHom.id_apply, Prod.smul_snd]) }
    have hL : ∀ XU, L XU = (XU.1 * S - A * XU.1 - B * XU.2, C * XU.1) := fun _ => rfl
    have hsol : ∀ (Q : Matrix (Fin m) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ)
        (XU : Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ),
        (XU.1 * S = A * XU.1 + B * XU.2 + E * F ∧ C * XU.1 = Q) ↔ L XU = (E * F, Q) := by
      intro Q F XU
      rw [hL, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; abel, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; abel, h2⟩
    have hker : ∀ XU, L XU = 0 ↔ XU.1 * S = A * XU.1 + B * XU.2 ∧ C * XU.1 = 0 := by
      intro XU
      have := hsol 0 0 XU
      rw [Matrix.mul_zero, add_zero, Prod.mk_zero_zero] at this
      exact this.symm
    have hinj_iff : (∀ (Q : Matrix (Fin m) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ),
        ∃! XU : Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ,
          XU.1 * S = A * XU.1 + B * XU.2 + E * F ∧ C * XU.1 = Q) ↔ Function.Injective L := by
      constructor
      · intro h
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro XU hXU
        obtain ⟨y, -, huniq⟩ := h 0 0
        have h0 := huniq 0 ((hsol 0 0 0).2 (by rw [map_zero, Matrix.mul_zero, Prod.mk_zero_zero]))
        have h1 := huniq XU ((hsol 0 0 XU).2 (by rw [hXU, Matrix.mul_zero, Prod.mk_zero_zero]))
        rw [h1, h0]
      · intro hinj Q F
        obtain ⟨XU, hXU⟩ := LinearMap.injective_iff_surjective.1 hinj (E * F, Q)
        exact ⟨XU, (hsol Q F XU).2 hXU, fun Y hY => hinj (((hsol Q F Y).1 hY).trans hXU.symm)⟩
    rw [hinj_iff]
    constructor
    · intro hinj μ hμ
      by_contra hdet
      rw [isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hdet
      obtain ⟨z, hz, hz0⟩ := hdet
      obtain ⟨w, hw, hwS⟩ := exists_left_eigenvector_of_mem_spectrum hμ
      set z1 : Fin n → ℂ := z ∘ Sum.inl
      set z2 : Fin m → ℂ := z ∘ Sum.inr
      rw [fromBlocks_mulVec, zero_mulVec, add_zero] at hz0
      have hz1 : (complexify A - μ • 1) *ᵥ z1 + complexify B *ᵥ z2 = 0 := by
        simpa using congrArg (· ∘ Sum.inl) hz0
      have hz2 : complexify C *ᵥ z1 = 0 := by simpa using congrArg (· ∘ Sum.inr) hz0
      set Xc := Matrix.vecMulVec z1 w
      set Uc := Matrix.vecMulVec z2 w
      have hXc : Xc * complexify S = complexify A * Xc + complexify B * Uc := by
        rw [vecMulVec_mul, hwS, mul_vecMulVec, mul_vecMulVec, ← add_vecMulVec, vecMulVec_smul]
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_add_eq_add_sub, sub_eq_zero] at hz1
        rw [hz1, smul_vecMulVec]
      have hCc : complexify C * Xc = 0 := by rw [mul_vecMulVec, hz2]; ext; simp
      have hreal : ∀ (f : ℂ → ℝ), (f 0 = 0) → (∀ a b, f (a + b) = f a + f b) →
          (∀ (a b c : ℕ) (Z : Matrix (Fin a) (Fin b) ℂ) (M : Matrix (Fin b) (Fin c) ℝ),
            (Z * complexify M).map f = Z.map f * M) →
          (∀ (a b c : ℕ) (M : Matrix (Fin a) (Fin b) ℝ) (Z : Matrix (Fin b) (Fin c) ℂ),
            (complexify M * Z).map f = M * Z.map f) →
          Xc.map f = 0 ∧ Uc.map f = 0 := by
        intro f hf0 hadd h1 h2
        have := hinj (a₁ := (Xc.map f, Uc.map f)) (a₂ := 0) (by
          rw [map_zero, hker]
          constructor
          · rw [← h1, hXc, Matrix.map_add _ hadd, h2, h2]
          · rw [← h2, hCc]; ext; simp [hf0])
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      obtain ⟨hr1, hr2⟩ := hreal Complex.re rfl Complex.add_re (fun _ _ _ => map_re_mul_toℂ)
        (fun _ _ _ => map_re_complexify_mul)
      obtain ⟨hi1, hi2⟩ := hreal Complex.im rfl Complex.add_im (fun _ _ _ => map_im_mul_toℂ)
        (fun _ _ _ => map_im_complexify_mul)
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra hc; push Not at hc; exact hw (funext hc)
      apply hz
      ext (i | i)
      · have h1 : Xc i j = 0 := Complex.ext (by simpa using congrFun (congrFun hr1 i) j)
          (by simpa using congrFun (congrFun hi1 i) j)
        simpa [Xc, vecMulVec_apply, hj, z1] using h1
      · have h1 : Uc i j = 0 := Complex.ext (by simpa using congrFun (congrFun hr2 i) j)
          (by simpa using congrFun (congrFun hi2 i) j)
        simpa [Uc, vecMulVec_apply, hj, z2] using h1
    · intro h
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro XU hXU
      rw [hker] at hXU
      obtain ⟨h1, h2⟩ := hXU
      obtain ⟨hX0, hU0⟩ := francis_homog_eq_zero (complexify A) (complexify B) (complexify C)
          (complexify S) h (complexify XU.1)
        (complexify XU.2) (by rw [← complexify_mul, ← complexify_mul, ← complexify_mul, ←
            complexify_add, h1])
        (by rw [← complexify_mul, h2]; ext; simp [complexify])
      ext i j
      · simpa [complexify] using congrFun (congrFun hX0 i) j
      · simpa [complexify] using congrFun (congrFun hU0 i) j

end S29

/-! ## From `LinearSystemsBook/Ch19.lean` (the chapter file's own proofs) -/

section PartsA

open Matrix intervalIntegral Filter Topology
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m q : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ## The chapter 19 results, one theorem per part (the regulator matrix, setpoint tracking by
feedforward, steady-state offset)

Each theorem below is one part of one of George's results above (the regulator matrix,
Proposition 19.1; setpoint tracking by feedforward, Theorem 19.1; steady-state offset,
Proposition 19.2), stated as he states it and proved from it. The output regulation problem
(Definition 19.1, George's `solvesOutputRegulation_iff`) is the unfolding of
`SolvesOutputRegulation`, and `Π = [A B; C 0]` (Definition 19.2) is the unfolding of
`regMatrix`: neither gets a theorem here. Neither do the parts that one of George's helpers
already states at least as generally: the block form `Π(x_ss, u_ss) = (0, r)` of the regulator
equations (Definition 19.2) is `regMatrix_eq_iff`; "`Π` is invertible iff `C(A + BK)⁻¹B` is"
(Proposition 19.1) is `isUnit_det_regMatrix_iff`; the state convergence `x(t) → x_ss`
exponentially of Theorem 19.1 is `isTrajectoryOn_const_exp_bound` with `C = I`; and the first
half of the converse of Theorem 19.1 (a singular `Π` leaves some `r` for which the regulator
equations have no solution) is the contrapositive of `isUnit_det_regMatrix_of_forall`.

Conventions: `p = m`, so that `Π` (`regMatrix A B C`) is square; "invertible" is `IsUnit det`;
the feedforward gain is `N = -(C(A + BK)⁻¹B)⁻¹`; a pair `(x, u)` is `Sum.elim x u`, and the
blocks `x_ss`, `u_ss` of `Π⁻¹(0, r)` are read off with `Sum.inl`, `Sum.inr`; solutions are
trajectories on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`); "`f(t) → f_ss` exponentially" is
`∃ c α, 0 < α ∧ ∀ t ≥ 0, ‖f(t) - f_ss‖₂ ≤ c e^{-αt}`, with `‖v‖₂` written `lpNorm ℝ 2 v`. -/

/-! ### The regulator matrix (Proposition 19.1) -/

-- The factorization [A + BK, B; C, 0] = Π[I, 0; K, I]
/-- For every gain `K`, `[A + BK, B; C, 0] = Π[I, 0; K, I]`, where `Π = [A B; C 0]` is the
regulator matrix (`regMatrix`). The book assumes `A + BK` invertible; the identity holds for
every `K`, so that hypothesis of George's `regMatrix_feedforward_gain` is dropped here.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.1. -/
@[blueprint "thm:fromBlocks-add-mul-eq-regMatrix-mul"
  (title := "The regulator matrix: a factorization")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$ and $K \in \mathbb{R}^{m\times n}$, and let
    $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$ be the regulator matrix
    (\cref{def:regMatrix}). Then
    \[
    \begin{bmatrix}A + BK & B\\ C & 0\end{bmatrix} = \Pi\begin{bmatrix}I & 0\\ K & I\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.1 (the book assumes $A + BK$ invertible; the identity holds for every $K$).
  -/)
  (proof := /-- Block multiplication:
    $\begin{bmatrix}A & B\\ C & 0\end{bmatrix}\begin{bmatrix}I & 0\\ K & I\end{bmatrix}
    = \begin{bmatrix}A + BK & B\\ C & 0\end{bmatrix}$. -/)]
theorem fromBlocks_add_mul_eq_regMatrix_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.fromBlocks (A + B * K) B C 0 =
      regMatrix A B C * (Matrix.fromBlocks 1 0 K 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) := by
  rw [regMatrix, fromBlocks_multiply]; simp

-- For invertible Π the regulator equations have the unique solution Π⁻¹(0, r)
/-- If the regulator matrix `Π = [A B; C 0]` is invertible (`p = m`), then for every `r` a pair
`(x_ss, u_ss)` solves the regulator equations `Ax_ss + Bu_ss = 0`, `Cx_ss = r` iff
`(x_ss, u_ss) = Π⁻¹(0, r)`: the regulator equations have exactly one solution. The gain `K` of
George's `regMatrix_feedforward_gain` plays no role in this part and is dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.1. -/
@[blueprint "thm:regulator-eqs-iff-eq-inv-regMatrix-mulVec"
  (title := "The regulator equations have a unique solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{m\times n}$, and let the regulator matrix
    $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$ (\cref{def:regMatrix}) be invertible. Then
    for every $r \in \mathbb{R}^m$, $x_{ss} \in \mathbb{R}^n$ and $u_{ss} \in \mathbb{R}^m$,
    \[
    Ax_{ss} + Bu_{ss} = 0 \ \text{and}\ Cx_{ss} = r
    \iff
    \begin{bmatrix}x_{ss}\\ u_{ss}\end{bmatrix} = \Pi^{-1}\begin{bmatrix}0\\ r\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.1.
  -/)
  (proof := /-- By \cref{thm:regMatrix-eq-iff} the regulator equations say
    $\Pi\left[\begin{smallmatrix}x_{ss}\\ u_{ss}\end{smallmatrix}\right] =
    \left[\begin{smallmatrix}0\\ r\end{smallmatrix}\right]$, and since $\Pi$ is invertible this
    holds if and only if $\left[\begin{smallmatrix}x_{ss}\\ u_{ss}\end{smallmatrix}\right] =
    \Pi^{-1}\left[\begin{smallmatrix}0\\ r\end{smallmatrix}\right]$. -/)]
theorem regulator_eqs_iff_eq_inv_regMatrix_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (hP : IsUnit (regMatrix A B C).det) (r : Fin m → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ) :
    (A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
      Sum.elim xss uss = (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r :=
  (regMatrix_eq_iff A B C r xss uss).trans (mulVec_eq_iff_eq_inv_mulVec _ hP _ _)

-- The feedforward gain N = -(C(A + BK)⁻¹B)⁻¹ satisfies Nr = u_ss - Kx_ss
/-- If `A + BK` and the regulator matrix `Π` are invertible (`p = m`) and
`(x_ss, u_ss) = Π⁻¹(0, r)`, then the feedforward gain `N = -(C(A + BK)⁻¹B)⁻¹` satisfies
`Nr = u_ss - Kx_ss`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.1. -/
@[blueprint "thm:feedforward-gain-mulVec-eq"
  (title := "The feedforward gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$ and $K \in \mathbb{R}^{m\times n}$ with $A + BK$ invertible,
    and let the regulator matrix $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$
    (\cref{def:regMatrix}) be invertible. For $r \in \mathbb{R}^m$ write
    $\left[\begin{smallmatrix}x_{ss}\\ u_{ss}\end{smallmatrix}\right] =
    \Pi^{-1}\left[\begin{smallmatrix}0\\ r\end{smallmatrix}\right]$. Then
    \[
    -\bigl(C(A + BK)^{-1}B\bigr)^{-1} r = u_{ss} - Kx_{ss} ;
    \]
    that is, the feedforward gain is $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.1.
  -/)
  (proof := /-- By \cref{thm:regulator-eqs-iff-eq-inv-regMatrix-mulVec}, $Ax_{ss} + Bu_{ss} = 0$
    and $Cx_{ss} = r$. Put $v = u_{ss} - Kx_{ss}$. Then $(A + BK)x_{ss} + Bv = Ax_{ss} + Bu_{ss}
    = 0$, so $x_{ss} = -(A + BK)^{-1}Bv$ and $r = Cx_{ss} = -C(A + BK)^{-1}Bv$. The matrix
    $C(A + BK)^{-1}B$ is invertible by \cref{thm:isUnit-det-regMatrix-iff}, hence
    $v = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}r$. -/)]
theorem feedforward_gain_mulVec_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsUnit (A + B * K).det)
    (hP : IsUnit (regMatrix A B C).det) (r : Fin m → ℝ) :
    let xu := (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r
    (-(C * (A + B * K)⁻¹ * B)⁻¹) *ᵥ r =
      (fun i => xu (Sum.inr i)) - K *ᵥ (fun i => xu (Sum.inl i)) :=
  (regMatrix_feedforward_gain A B C K hK).2.2.2 hP r

/-! ### Setpoint tracking by feedforward (Theorem 19.1) -/

-- Feedforward tracking: y(t) → r exponentially
/-- Setpoint tracking by feedforward: let `p = m`, `(A, B)` stabilizable, `Π` invertible, `K`
with `A + BK` Hurwitz and `N = -(C(A + BK)⁻¹B)⁻¹`. For every constant reference `r` and every
solution `x` of the closed loop `ẋ = (A + BK)x + BNr` on `[0, ∞)`, `y(t) = Cx(t) → r`
exponentially: `‖Cx(t) - r‖₂ ≤ c e^{-αt}` for some `c` and `α > 0`. (The state part,
`x(t) → x_ss = -(A + BK)⁻¹BNr`, is `isTrajectoryOn_const_exp_bound` with `C = I`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.1. -/
@[blueprint "thm:feedforward-output-tendsto-exp"
  (title := "Setpoint tracking by feedforward")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{m\times n}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and
    the regulator matrix $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$
    (\cref{def:regMatrix}) invertible. Let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Hurwitz
    (\cref{def:stability-isHurwitz}) and put $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$. Then for
    every $r \in \mathbb{R}^m$ and every solution $x$ of
    \[
    \dot x = (A + BK)x + BNr
    \]
    on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) there are $c \in \mathbb{R}$ and
    $\alpha > 0$ with
    \[
    \lVert Cx(t) - r\rVert_2 \le c\,e^{-\alpha t} \qquad (t \ge 0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.1 (the output part; the state part is \cref{thm:isTrajectoryOn-const-exp-bound}).
  -/)
  (proof := /-- A Hurwitz matrix has no eigenvalue $0$, so $A + BK$ is invertible, and
    $C(A + BK)^{-1}B$ is invertible by \cref{thm:isUnit-det-regMatrix-iff}. With
    $x_{ss} = -(A + BK)^{-1}BNr$ this gives
    $Cx_{ss} = C(A + BK)^{-1}B\bigl(C(A + BK)^{-1}B\bigr)^{-1}r = r$, so
    $Cx(t) - r = C\bigl(x(t) - x_{ss}\bigr)$, which decays exponentially by
    \cref{thm:isTrajectoryOn-const-exp-bound} (with $M = A + BK$ and the constant input
    $Nr$). -/)]
theorem feedforward_output_tendsto_exp (sys : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ)
    (hs : IsStabilizable sys.A sys.B)
    (hP : IsUnit (regMatrix sys.A sys.B sys.C).det) (K : Matrix (Fin m) (Fin n) ℝ)
    (hH : IsHurwitz (sys.A + sys.B * K)) :
    let N := -(sys.C * (sys.A + sys.B * K)⁻¹ * sys.B)⁻¹
    ∀ (r : Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      (sys.stateFeedback K).IsTrajectoryOn (fun _ => N *ᵥ r) x (Set.Ici 0) →
      ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
        lpNorm ℝ 2 (sys.C *ᵥ x t - r) ≤ c * Real.exp (-α * t) := by
  intro N r x hx
  exact ((feedforward_regulation sys hs).1 hP K hH r x hx).2

-- A singular regulator matrix leaves a setpoint that no input can hold
/-- Converse of setpoint tracking by feedforward: if `p = m`, `(A, B)` is stabilizable and the
regulator matrix `Π` is singular, then some `r` cannot be held: no input `u` and trajectory `x` of
`ẋ = Ax + Bu` on `[0, ∞)` have `x(t) → x̄`, `u(t) → ū` with `Cx̄ = r`. (That no constant pair solves
the regulator equations for some `r` is the contrapositive of `isUnit_det_regMatrix_of_forall`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.1. -/
@[blueprint "thm:exists-unreachable-setpoint-of-not-isUnit-det-regMatrix"
  (title := "A singular regulator matrix leaves a setpoint unreachable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{m\times n}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and
    the regulator matrix $\Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}$
    (\cref{def:regMatrix}) singular. Then there is $r \in \mathbb{R}^m$ such that for every
    input $u : \mathbb{R} \to \mathbb{R}^m$, every trajectory $x$ of $\dot x = Ax + Bu$ on
    $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) and all $\bar x \in \mathbb{R}^n$,
    $\bar u \in \mathbb{R}^m$ with $x(t) \to \bar x$ and $u(t) \to \bar u$ as $t \to \infty$,
    \[
    C\bar x \ne r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.1 (the converse; its first half is \cref{thm:isUnit-det-regMatrix-of-forall}).
  -/)
  (proof := /-- By \cref{thm:isUnit-det-regMatrix-of-forall} there is $r$ for which no pair
    $(\bar x, \bar u)$ satisfies $A\bar x + B\bar u = 0$ and $C\bar x = r$. Let $u$, $x$,
    $\bar x$, $\bar u$ be as in the statement. Then $Ax(t) + Bu(t)$ tends to
    $L = A\bar x + B\bar u$. If $L \ne 0$, then for large $t$ the integrand
    $L^{\mathsf{T}}(Ax(t) + Bu(t))$ exceeds $\lVert L\rVert_2^2/2$. Since $x$ is the
    integral of $Ax + Bu$, $L^{\mathsf{T}}x(t)$ grows without bound, contradicting
    $x(t) \to \bar x$. Hence $A\bar x + B\bar u = 0$, and $C\bar x = r$ would contradict the
    choice of $r$. -/)]
theorem exists_unreachable_setpoint_of_not_isUnit_det_regMatrix
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ)
    (hs : IsStabilizable sys.A sys.B)
    (hP : ¬ IsUnit (regMatrix sys.A sys.B sys.C).det) :
    ∃ r : Fin m → ℝ, ∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (xb : Fin n → ℝ)
      (ub : Fin m → ℝ), sys.IsTrajectoryOn u x (Set.Ici 0) →
        Tendsto x atTop (𝓝 xb) → Tendsto u atTop (𝓝 ub) → sys.C *ᵥ xb ≠ r := by
  obtain ⟨r, -, h⟩ := (feedforward_regulation sys hs).2 hP
  exact ⟨r, fun u x xb ub hx hxl hul hC => h ⟨u, x, xb, ub, hx, hxl, hul, hC⟩⟩

/-! ### Steady-state offset (Proposition 19.2) -/

-- Under plant mismatch and a constant disturbance, y(t) → y_ss
/-- Steady-state offset: with `u = Kx + Nr`, `N = -(C(A + BK)⁻¹B)⁻¹` computed from the nominal
plant `(A, B, C)` (`C(A + BK)⁻¹B` invertible, `p = m`), applied to the plant
`ẋ = A'x + B'u + Ed`, `y = C'x` with `A' + B'K` Hurwitz and constant `r`, `d`, every closed-loop
solution has `y(t) → y_ss = -C'(A' + B'K)⁻¹B'Nr - C'(A' + B'K)⁻¹Ed`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.2. -/
@[blueprint "thm:feedforward-offset-tendsto"
  (title := "Steady-state output under plant mismatch")
  (latexEnv := "lemma")
  (statement := /-- Let $A, A' \in \mathbb{R}^{n\times n}$, $B, B' \in \mathbb{R}^{n\times m}$,
    $C, C' \in \mathbb{R}^{m\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $K \in \mathbb{R}^{m\times n}$, with $C(A + BK)^{-1}B$ invertible and $A' + B'K$ Hurwitz
    (\cref{def:stability-isHurwitz}). Put $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$ and
    \[
    y_{ss}(r, d) = -C'(A' + B'K)^{-1}B'N\,r - C'(A' + B'K)^{-1}E\,d .
    \]
    For every $r \in \mathbb{R}^m$, $d \in \mathbb{R}^q$ and every solution $x$ on
    $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) of
    \[
    \dot x = A'x + B'u + Ed , \qquad u(t) = Kx(t) + Nr ,
    \]
    $C'x(t) \to y_{ss}(r, d)$ as $t \to \infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.2.
  -/)
  (proof := /-- The closed loop is $\dot x = (A' + B'K)x + (B'Nr + Ed)$, with a constant forcing
    term. As in \cref{thm:isTrajectoryOn-const-exp-bound},
    $x(t) - x_{ss} = e^{(A' + B'K)t}\bigl(x(0) - x_{ss}\bigr) \to 0$ for
    $x_{ss} = -(A' + B'K)^{-1}(B'Nr + Ed)$, since $A' + B'K$ is Hurwitz. Applying $C'$ gives
    $C'x(t) \to C'x_{ss} = y_{ss}(r, d)$. -/)]
theorem feedforward_offset_tendsto (sys sys' : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hN : IsUnit (sys.C * (sys.A + sys.B * K)⁻¹ * sys.B).det)
    (hH : IsHurwitz (sys'.A + sys'.B * K)) :
    let N := -(sys.C * (sys.A + sys.B * K)⁻¹ * sys.B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(sys'.C * (sys'.A + sys'.B * K)⁻¹ * sys'.B * N) *ᵥ r - (sys'.C * (sys'.A + sys'.B * K)⁻¹ * E)
        *ᵥ d
    ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ),
      (sys'.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ x t + N *ᵥ r) d) x (Set.Ici 0) →
      Tendsto (fun t => sys'.C *ᵥ x t) atTop (𝓝 (yss r d)) := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain ⟨A', B', C', D'⟩ := sys'
  exact (feedforward_offset A A' B B' C C' E K hN hH).1

-- Zero offset for every r and d iff C'(A' + B'K)⁻¹B'N = -I and C'(A' + B'K)⁻¹E = 0
/-- In the setting of `feedforward_offset_tendsto`, the steady-state output equals the
reference, `y_ss(r, d) = r`, for every `r` and every `d` iff `C'(A' + B'K)⁻¹B'N = -I` and
`C'(A' + B'K)⁻¹E = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.2. -/
@[blueprint "thm:feedforward-offset-eq-ref-iff"
  (title := "When the steady-state offset vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A, A' \in \mathbb{R}^{n\times n}$, $B, B' \in \mathbb{R}^{n\times m}$,
    $C, C' \in \mathbb{R}^{m\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $K \in \mathbb{R}^{m\times n}$, with $C(A + BK)^{-1}B$ invertible and $A' + B'K$ Hurwitz
    (\cref{def:stability-isHurwitz}). Put $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$ and
    $y_{ss}(r, d) = -C'(A' + B'K)^{-1}B'N\,r - C'(A' + B'K)^{-1}E\,d$. Then
    $y_{ss}(r, d) = r$ for every $r \in \mathbb{R}^m$ and every $d \in \mathbb{R}^q$ if and only
    if
    \[
    C'(A' + B'K)^{-1}B'N = -I \quad\text{and}\quad C'(A' + B'K)^{-1}E = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.2.
  -/)
  (proof := /-- ($\Rightarrow$) Taking $d = 0$ gives $-C'(A' + B'K)^{-1}B'N\,r = r$ for every
    $r$, so $C'(A' + B'K)^{-1}B'N = -I$; taking $r = 0$ gives $C'(A' + B'K)^{-1}E\,d = 0$ for
    every $d$, so $C'(A' + B'K)^{-1}E = 0$. ($\Leftarrow$) Substitute:
    $y_{ss}(r, d) = -(-I)r - 0\,d = r$. -/)]
theorem feedforward_offset_eq_ref_iff (A A' : Matrix (Fin n) (Fin n) ℝ)
    (B B' : Matrix (Fin n) (Fin m) ℝ) (C C' : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hN : IsUnit (C * (A + B * K)⁻¹ * B).det) (hH : IsHurwitz (A' + B' * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C' * (A' + B' * K)⁻¹ * B' * N) *ᵥ r - (C' * (A' + B' * K)⁻¹ * E) *ᵥ d
    (∀ r d, yss r d = r) ↔ C' * (A' + B' * K)⁻¹ * B' * N = -1 ∧ C' * (A' + B' * K)⁻¹ * E = 0 :=
  (feedforward_offset A A' B B' C C' E K hN hH).2

-- The nominal offset is y_ss - r = -C(A + BK)⁻¹Ed
/-- For the nominal plant (`A' = A`, `B' = B`, `C' = C`), with `C(A + BK)⁻¹B` invertible and
`A + BK` Hurwitz, the steady-state offset is `y_ss(r, d) - r = -C(A + BK)⁻¹Ed` for every `r`
and `d`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.2. -/
@[blueprint "thm:feedforward-offset-nominal-sub"
  (title := "The nominal steady-state offset")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $K \in \mathbb{R}^{m\times n}$, with $C(A + BK)^{-1}B$ invertible and $A + BK$ Hurwitz
    (\cref{def:stability-isHurwitz}). Put $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$ and
    $y_{ss}(r, d) = -C(A + BK)^{-1}BN\,r - C(A + BK)^{-1}E\,d$. Then for every
    $r \in \mathbb{R}^m$ and $d \in \mathbb{R}^q$,
    \[
    y_{ss}(r, d) - r = -C(A + BK)^{-1}E\,d .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.2 (the nominal plant $A' = A$, $B' = B$, $C' = C$).
  -/)
  (proof := /-- By the choice of $N$,
    $-C(A + BK)^{-1}BN = C(A + BK)^{-1}B\bigl(C(A + BK)^{-1}B\bigr)^{-1} = I$, so
    $y_{ss}(r, d) - r = r - C(A + BK)^{-1}E\,d - r$. -/)]
theorem feedforward_offset_nominal_sub (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hN : IsUnit (C * (A + B * K)⁻¹ * B).det) (hH : IsHurwitz (A + B * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C * (A + B * K)⁻¹ * B * N) *ᵥ r - (C * (A + B * K)⁻¹ * E) *ᵥ d
    ∀ r d, yss r d - r = -(C * (A + B * K)⁻¹ * E) *ᵥ d :=
  (feedforward_offset_nominal A B C E K hN hH).1

-- The nominal offset is nonzero for some d unless C(A + BK)⁻¹E = 0
/-- For the nominal plant, in the setting of `feedforward_offset_nominal_sub`, some constant
disturbance `d` gives a nonzero offset `y_ss(r, d) - r ≠ 0` for every `r` iff
`C(A + BK)⁻¹E ≠ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.2. -/
@[blueprint "thm:feedforward-offset-nominal-ne-zero-iff"
  (title := "A disturbance leaves a nominal offset")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $K \in \mathbb{R}^{m\times n}$, with $C(A + BK)^{-1}B$ invertible and $A + BK$ Hurwitz
    (\cref{def:stability-isHurwitz}). Put $N = -\bigl(C(A + BK)^{-1}B\bigr)^{-1}$ and
    $y_{ss}(r, d) = -C(A + BK)^{-1}BN\,r - C(A + BK)^{-1}E\,d$. Then there is
    $d \in \mathbb{R}^q$ with $y_{ss}(r, d) - r \ne 0$ for every $r \in \mathbb{R}^m$ if and
    only if
    \[
    C(A + BK)^{-1}E \ne 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.2 (the nominal plant $A' = A$, $B' = B$, $C' = C$).
  -/)
  (proof := /-- By \cref{thm:feedforward-offset-nominal-sub},
    $y_{ss}(r, d) - r = -C(A + BK)^{-1}E\,d$, independent of $r$. A matrix is nonzero if and
    only if it maps some vector to a nonzero vector, so some $d$ has
    $C(A + BK)^{-1}E\,d \ne 0$ if and only if $C(A + BK)^{-1}E \ne 0$. -/)]
theorem feedforward_offset_nominal_ne_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hN : IsUnit (C * (A + B * K)⁻¹ * B).det) (hH : IsHurwitz (A + B * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C * (A + B * K)⁻¹ * B * N) *ᵥ r - (C * (A + B * K)⁻¹ * E) *ᵥ d
    (∃ d, ∀ r, yss r d - r ≠ 0) ↔ C * (A + B * K)⁻¹ * E ≠ 0 :=
  (feedforward_offset_nominal A B C E K hN hH).2

end PartsA

end PartsA

section PartsB

open Matrix intervalIntegral Filter Topology
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

/-! ## The chapter 19 results, one theorem per part (integral action and the observer-based
integral controller)

Each theorem below is one part of one of George's results above (the integrator-augmented
plant, Definition 19.3; controllability of the augmented pair, Theorem 19.2; integral action,
Theorem 19.3; the observer-based integral controller, Definition 19.4; separation with integral
action, Proposition 19.3), stated as he states it and proved from it. Parts with no theorem here:
the feedback law `u = K̄x̄ = Kx + K_σσ` of Definition 19.3 is George's helper
`cols_mulVec_append`, and its closed loop `(Ā + B̄K̄)x̄ = Āx̄ + B̄(K̄x̄)` is Mathlib's
`Matrix.add_mulVec` with `Matrix.mulVec_mulVec`; the output `u = [K K_σ](x̂, σ)` of
Definition 19.4 is Mathlib's `Matrix.fromCols_mulVec_sumElim`. The existence part of
Theorem 19.3 (some `K̄` makes `Ā + B̄K̄` Hurwitz iff `(A, B)` is stabilizable and
`rank Π = n + p`) is `isStabilizable_iff_exists_isHurwitz_add_mul` (Theorem 17.6) for `(Ā, B̄)`
followed by `isStabilizable_integralAugmented_iff`; its placement part (the eigenvalues of
`Ā + B̄K̄` can be placed arbitrarily iff `(A, B)` is controllable and `rank Π = n + p`) is
`controllableOn_iff_forall_isConjClosed_exists_charpoly_eq_prod` (Theorem 17.1) for `(Ā, B̄)`
followed by `controllableOn_integralAugmented_iff`. The characteristic polynomial of the closed
loop of Proposition 19.3, `det(λI - M_cl) = det(λI - Ā - B̄K̄) det(λI - A + LC)`, is Mathlib's
`Matrix.charpoly_fromBlocks_zero₂₁`.

Conventions: `Ā = [A 0; C 0]`, `B̄ = [B; 0]`, `Ē = [E; 0]`, `R̄ = [0; -I]`
(`Matrix.fromBlocks`, `Matrix.fromRows`) and `K̄ = [K K_σ]` (`Matrix.fromCols`) are re-indexed
from `Fin n ⊕ Fin p` to `Fin (n + p)` (`finSumFinEquiv`), and `x̄ = (x, σ)` is
`Fin.append x σ`; `Π = [A B; C 0]` is `regMatrix A B C`. "Controllable" is `ControllableOn` on
every horizon `T > 0`. Solutions are trajectories on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`)
and `‖v‖₂ = lpNorm ℝ 2 v`. Spectra are complex (`complexify`). The convergence parts of
Theorem 19.3 are stated for an arbitrary plant `(A, B, C, E)`, so they also give the book's
robustness claim (any plant `(A', B', C', E')` with `Ā' + B̄'K̄` Hurwitz); the nominal plant plays
no role there. -/

section PartsB

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The integrator-augmented plant (Definition 19.3) -/

-- The integrator-augmented plant in block form
/-- For the plant `ẋ = Ax + Bu + Ed`, `y = Cx` and a reference `r`, the augmented right-hand
side at `x̄ = (x, σ)` is `Āx̄ + B̄u + Ēd + R̄r = (Ax + Bu + Ed, Cx - r)`: the first block row is
the plant and the second the integrator `σ̇ = Cx - r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.3. -/
@[blueprint "thm:integralAugmented-mulVec-add-eq-append"
  (title := "The integrator-augmented plant")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $E \in \mathbb{R}^{n\times q}$, and let
    \[
    \bar A = \begin{bmatrix}A & 0\\ C & 0\end{bmatrix}, \quad
    \bar B = \begin{bmatrix}B\\ 0\end{bmatrix}, \quad
    \bar E = \begin{bmatrix}E\\ 0\end{bmatrix}, \quad
    \bar R = \begin{bmatrix}0\\ -I_p\end{bmatrix} ,
    \]
    their rows (and the columns of $\bar A$) numbered $1, \dots, n + p$. Then for all
    $x \in \mathbb{R}^n$, $\sigma \in \mathbb{R}^p$, $u \in \mathbb{R}^m$,
    $d \in \mathbb{R}^q$ and $r \in \mathbb{R}^p$,
    \[
    \bar A\begin{bmatrix}x\\ \sigma\end{bmatrix} + \bar Bu + \bar Ed + \bar Rr
    = \begin{bmatrix}Ax + Bu + Ed\\ Cx - r\end{bmatrix} .
    \]
    So $\dot{\bar x} = \bar A\bar x + \bar Bu + \bar Ed + \bar Rr$, $\bar x = (x, \sigma)$, is
    the plant $\dot x = Ax + Bu + Ed$ together with the integrator $\dot\sigma = Cx - r$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.3.
  -/)
  (proof := /-- Block multiplication: $\bar A(x, \sigma) = (Ax, Cx)$, $\bar Bu = (Bu, 0)$,
    $\bar Ed = (Ed, 0)$ and $\bar Rr = (0, -r)$; add the four vectors. -/)]
theorem integralAugmented_mulVec_add_eq_append {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (x : Fin n → ℝ) (σ : Fin p → ℝ) (u : Fin m → ℝ)
    (d : Fin q → ℝ) (r : Fin p → ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    Ab *ᵥ Fin.append x σ + Bb *ᵥ u + Eb *ᵥ d + Rb *ᵥ r =
      Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) (C *ᵥ x - r) :=
  (integral_controller_closed_loop A B C E 0 0 x σ u d r).1

/-! ### Controllability of the augmented pair (Theorem 19.2) -/

-- The augmented pair is controllable iff the plant is and rank Π = n + p
/-- The augmented pair `(Ā, B̄)` is controllable (`ControllableOn` on every horizon `T > 0`) iff
`(A, B)` is controllable and the regulator matrix `Π = [A B; C 0]` (`regMatrix`) has rank
`n + p`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.2. -/
@[blueprint "thm:controllableOn-integralAugmented-iff"
  (title := "Controllability of the augmented pair")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let
    $\bar A = \left[\begin{smallmatrix}A & 0\\ C & 0\end{smallmatrix}\right]$ and
    $\bar B = \left[\begin{smallmatrix}B\\ 0\end{smallmatrix}\right]$, their rows (and the
    columns of $\bar A$) numbered $1, \dots, n + p$, and let
    $\Pi = \left[\begin{smallmatrix}A & B\\ C & 0\end{smallmatrix}\right]$
    (\cref{def:regMatrix}). Then $(\bar A, \bar B)$ is controllable on $[0, T]$ for every
    $T > 0$ (\cref{def:controllableOn}) if and only if
    \[
    (A, B) \text{ is controllable on } [0, T] \text{ for every } T > 0
    \quad\text{and}\quad \operatorname{rank}\Pi = n + p .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.2.
  -/)
  (proof := /-- We use the left-eigenvector form of the PBH test
    (\cref{thm:not-controllableOn-iff-exists-left-eigenvector},
    \cref{thm:controllableOn-iff-pbh-rank}): a pair is uncontrollable if and only if some
    nonzero $\eta$ and $\lambda \in \mathbb{C}$ have $\eta^{\mathsf{T}}A = \lambda\eta^{\mathsf{T}}$
    and $\eta^{\mathsf{T}}B = 0$. For the augmented pair write $\eta = (\eta_1, \eta_2)$; the
    equations read
    \[
    \eta_1^{\mathsf{T}}A + \eta_2^{\mathsf{T}}C = \lambda\eta_1^{\mathsf{T}}, \qquad
    0 = \lambda\eta_2^{\mathsf{T}}, \qquad \eta_1^{\mathsf{T}}B = 0 .
    \]
    If $\lambda \ne 0$, then $\eta_2 = 0$ and $\eta_1 \ne 0$ is a left eigenvector of $A$ with
    $\eta_1^{\mathsf{T}}B = 0$; conversely such an $\eta_1$ gives $(\eta_1, 0)$. If
    $\lambda = 0$, the equations say $(\eta_1, \eta_2)^{\mathsf{T}}\Pi = 0$ with a nonzero real
    or imaginary part, that is $\operatorname{rank}\Pi < n + p$; conversely a nonzero real left
    null vector of $\Pi$ is a left eigenvector of $\bar A$ for $\lambda = 0$ annihilating
    $\bar B$. Hence $(\bar A, \bar B)$ is uncontrollable if and only if $(A, B)$ is
    uncontrollable or $\operatorname{rank}\Pi \ne n + p$. -/)]
theorem controllableOn_integralAugmented_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    (∀ T, 0 < T → ControllableOn Ab Bb T) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p :=
  (integral_augmented_controllable_iff A B C).1

-- The augmented pair is stabilizable iff the plant is and rank Π = n + p
/-- The augmented pair `(Ā, B̄)` is stabilizable (`IsStabilizable`) iff `(A, B)` is stabilizable
and the regulator matrix `Π = [A B; C 0]` (`regMatrix`) has rank `n + p`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.2. -/
@[blueprint "thm:isStabilizable-integralAugmented-iff"
  (title := "Stabilizability of the augmented pair")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let
    $\bar A = \left[\begin{smallmatrix}A & 0\\ C & 0\end{smallmatrix}\right]$ and
    $\bar B = \left[\begin{smallmatrix}B\\ 0\end{smallmatrix}\right]$, their rows (and the
    columns of $\bar A$) numbered $1, \dots, n + p$, and let
    $\Pi = \left[\begin{smallmatrix}A & B\\ C & 0\end{smallmatrix}\right]$
    (\cref{def:regMatrix}). Then $(\bar A, \bar B)$ is stabilizable
    (\cref{def:isStabilizable}) if and only if
    \[
    (A, B) \text{ is stabilizable} \quad\text{and}\quad \operatorname{rank}\Pi = n + p .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.2.
  -/)
  (proof := /-- By the eigenvector test (\cref{thm:isStabilizable-iff-forall-left-eigenvector},
    equivalently the rank test \cref{thm:isStabilizable-iff-rank-fromCols}) a pair is
    stabilizable if and only if no nonzero $\eta$ and $\lambda$ with
    $\operatorname{Re}\lambda \ge 0$ have $\eta^{\mathsf{T}}A = \lambda\eta^{\mathsf{T}}$ and
    $\eta^{\mathsf{T}}B = 0$. The case analysis of
    \cref{thm:controllableOn-integralAugmented-iff} applies verbatim to the eigenvalues with
    $\operatorname{Re}\lambda \ge 0$: those with $\lambda \ne 0$ are the same for
    $(\bar A, \bar B)$ and $(A, B)$, and $\lambda = 0$, which lies in the region, occurs for
    $(\bar A, \bar B)$ exactly when $\operatorname{rank}\Pi < n + p$ (and then
    $\operatorname{rank}\Pi = n + p$ already excludes it for $(A, B)$, since the first $n$ rows
    of $\Pi$ are $\left[\begin{smallmatrix}A & B\end{smallmatrix}\right]$). -/)]
theorem isStabilizable_integralAugmented_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    IsStabilizable Ab Bb ↔ IsStabilizable A B ∧ (regMatrix A B C).rank = n + p :=
  (integral_augmented_controllable_iff A B C).2.1

-- A controllable augmented pair needs at least as many inputs as outputs
/-- If the augmented pair `(Ā, B̄)` is controllable (`ControllableOn` on every horizon `T > 0`),
then `p ≤ m`: integral action needs at least as many inputs as integrated outputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.2. -/
@[blueprint "thm:le-of-controllableOn-integralAugmented"
  (title := "Controllability of the augmented pair: enough inputs")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let
    $\bar A = \left[\begin{smallmatrix}A & 0\\ C & 0\end{smallmatrix}\right]$ and
    $\bar B = \left[\begin{smallmatrix}B\\ 0\end{smallmatrix}\right]$, their rows (and the
    columns of $\bar A$) numbered $1, \dots, n + p$. If $(\bar A, \bar B)$ is controllable on
    $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}), then
    \[
    p \le m .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.2.
  -/)
  (proof := /-- By \cref{thm:controllableOn-integralAugmented-iff},
    $\operatorname{rank}\Pi = n + p$, and $\Pi \in \mathbb{R}^{(n + p)\times(n + m)}$ has rank at
    most $n + m$; so $n + p \le n + m$. -/)]
theorem le_of_controllableOn_integralAugmented (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    (∀ T, 0 < T → ControllableOn Ab Bb T) → p ≤ m :=
  (integral_augmented_controllable_iff A B C).2.2.1

-- A stabilizable augmented pair needs at least as many inputs as outputs
/-- If the augmented pair `(Ā, B̄)` is stabilizable (`IsStabilizable`), then `p ≤ m`: integral
action needs at least as many inputs as integrated outputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.2. -/
@[blueprint "thm:le-of-isStabilizable-integralAugmented"
  (title := "Stabilizability of the augmented pair: enough inputs")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let
    $\bar A = \left[\begin{smallmatrix}A & 0\\ C & 0\end{smallmatrix}\right]$ and
    $\bar B = \left[\begin{smallmatrix}B\\ 0\end{smallmatrix}\right]$, their rows (and the
    columns of $\bar A$) numbered $1, \dots, n + p$. If $(\bar A, \bar B)$ is stabilizable
    (\cref{def:isStabilizable}), then
    \[
    p \le m .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.2.
  -/)
  (proof := /-- By \cref{thm:isStabilizable-integralAugmented-iff},
    $\operatorname{rank}\Pi = n + p$, and $\Pi \in \mathbb{R}^{(n + p)\times(n + m)}$ has rank at
    most $n + m$; so $n + p \le n + m$. -/)]
theorem le_of_isStabilizable_integralAugmented (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    IsStabilizable Ab Bb → p ≤ m :=
  (integral_augmented_controllable_iff A B C).2.2.2

/-! ### Integral action (Theorem 19.3) -/

-- A Hurwitz integral loop has a unique equilibrium
/-- If `Ā + B̄K̄` is Hurwitz (`IsHurwitz`), then for every constant reference `r` and constant
disturbance `d` the closed loop `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r` has exactly one equilibrium
`x̄_ss`. The plant `(A, B, C, E)` is arbitrary.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.3. -/
@[blueprint "thm:existsUnique-integralAction-equilibrium"
  (title := "Integral action: the equilibrium")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $\bar K \in \mathbb{R}^{m\times(n + p)}$, and let $\bar A$, $\bar B$, $\bar E$, $\bar R$ be as
    in \cref{thm:integralAugmented-mulVec-add-eq-append}. If $\bar A + \bar B\bar K$ is Hurwitz
    (\cref{def:stability-isHurwitz}), then for all $r \in \mathbb{R}^p$ and
    $d \in \mathbb{R}^q$ there is exactly one $\bar x_{ss} \in \mathbb{R}^{n + p}$ with
    \[
    (\bar A + \bar B\bar K)\bar x_{ss} + \bar Ed + \bar Rr = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.3.
  -/)
  (proof := /-- A Hurwitz matrix has no eigenvalue $0$
    (\cref{thm:isHurwitz-iff-forall-mem-spectrum}), so $M = \bar A + \bar B\bar K$ is
    invertible, and the equation holds exactly for $\bar x_{ss} = -M^{-1}(\bar Ed + \bar Rr)$. -/)]
theorem existsUnique_integralAction_equilibrium {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    IsHurwitz (Ab + Bb * Kb) → ∀ (r : Fin p → ℝ) (d : Fin q → ℝ),
      ∃! xbss : Fin (n + p) → ℝ, (Ab + Bb * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 := by
  intro Ab Bb Eb Rb hH r d
  exact ((integral_action_regulation A A B B C C E).1 Kb hH r d).1

-- Under integral action the augmented state converges exponentially
/-- If `Ā + B̄K̄` is Hurwitz (`IsHurwitz`) and `x̄_ss` is the equilibrium for the constants `r`,
`d`, then every solution `x̄ = (x, σ)` of the closed loop `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r` on `[0,
∞)` (`ContinuousLTI.IsTrajectoryOn`) converges exponentially: `‖x̄(t) - x̄_ss‖₂ ≤ ce^{-αt}` for some
`c` and `α > 0`. The plant `(A, B, C, E)` is arbitrary.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.3. -/
@[blueprint "thm:exists-exp-bound-integralAction-state"
  (title := "Integral action: the state converges")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $\bar K \in \mathbb{R}^{m\times(n + p)}$, let $\bar A$, $\bar B$, $\bar E$, $\bar R$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append}, and let $\bar A + \bar B\bar K$ be
    Hurwitz (\cref{def:stability-isHurwitz}). Let $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$ and
    $\bar x_{ss} \in \mathbb{R}^{n + p}$ with
    $(\bar A + \bar B\bar K)\bar x_{ss} + \bar Ed + \bar Rr = 0$, and let $\bar x$ be a solution
    of
    \[
    \dot{\bar x} = (\bar A + \bar B\bar K)\bar x
      + \begin{bmatrix}\bar E & \bar R\end{bmatrix}\begin{bmatrix}d\\ r\end{bmatrix}
    \]
    on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}). Then there are $c \in \mathbb{R}$
    and $\alpha > 0$ with
    \[
    \lVert \bar x(t) - \bar x_{ss}\rVert_2 \le c\,e^{-\alpha t} \qquad (t \ge 0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.3.
  -/)
  (proof := /-- Let $M = \bar A + \bar B\bar K$. The input is constant, so by the variation of
    constants formula (\cref{thm:eq-forcedResponse-of-isTrajectoryOn}) and
    $M\bar x_{ss} = -(\bar Ed + \bar Rr)$,
    \[
    \bar x(t) - \bar x_{ss} = e^{Mt}\bigl(\bar x(0) - \bar x_{ss}\bigr) \qquad (t \ge 0) .
    \]
    Since $M$ is Hurwitz, $\lVert e^{Mt}\rVert \le k e^{-\gamma t}$ with $k, \gamma > 0$
    (\cref{thm:isHurwitz-exists-norm-toEuclideanCLM-exp-le}); take
    $c = k\lVert \bar x(0) - \bar x_{ss}\rVert_2$ and $\alpha = \gamma$. -/)]
theorem exists_exp_bound_integralAction_state {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    IsHurwitz (Ab + Bb * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xbss : Fin (n + p) → ℝ),
        (Ab + Bb * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 →
        ∀ xb : ℝ → Fin (n + p) → ℝ,
          (⟨Ab + Bb * Kb, Matrix.fromCols Eb Rb, 1, 0⟩ :
            ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ).IsTrajectoryOn
            (fun _ => Sum.elim d r) xb (Set.Ici 0) →
          ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (xb t - xbss) ≤ c * Real.exp (-α * t) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro Ab Bb Eb Rb hH r d xbss hxbss xb hxb
  exact (((integral_action_regulation A A B B C C E).1 Kb hH r d).2 xbss hxbss xb hxb).1

-- Under integral action the input converges exponentially
/-- If `Ā + B̄K̄` is Hurwitz (`IsHurwitz`) and `x̄_ss` is the equilibrium for the constants `r`,
`d`, then along every solution `x̄` of the closed loop on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`)
the input `u = K̄x̄` converges exponentially to `u_ss = K̄x̄_ss`: `‖K̄x̄(t) - K̄x̄_ss‖₂ ≤ ce^{-αt}`
for some `c` and `α > 0`. The plant `(A, B, C, E)` is arbitrary.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.3. -/
@[blueprint "thm:exists-exp-bound-integralAction-input"
  (title := "Integral action: the input converges")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $\bar K \in \mathbb{R}^{m\times(n + p)}$, let $\bar A$, $\bar B$, $\bar E$, $\bar R$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append}, and let $\bar A + \bar B\bar K$ be
    Hurwitz (\cref{def:stability-isHurwitz}). Let $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$ and
    $\bar x_{ss} \in \mathbb{R}^{n + p}$ with
    $(\bar A + \bar B\bar K)\bar x_{ss} + \bar Ed + \bar Rr = 0$, and let $\bar x$ be a solution
    of
    $\dot{\bar x} = (\bar A + \bar B\bar K)\bar x
      + \left[\begin{smallmatrix}\bar E & \bar R\end{smallmatrix}\right](d, r)$
    on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}). Then there are $c \in \mathbb{R}$
    and $\alpha > 0$ with
    \[
    \lVert \bar K\bar x(t) - \bar K\bar x_{ss}\rVert_2 \le c\,e^{-\alpha t} \qquad (t \ge 0) ,
    \]
    that is, the input $u = \bar K\bar x$ converges exponentially to
    $u_{ss} = \bar K\bar x_{ss}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.3.
  -/)
  (proof := /-- As in \cref{thm:exists-exp-bound-integralAction-state},
    $\bar K\bar x(t) - \bar K\bar x_{ss} = \bar Ke^{Mt}(\bar x(0) - \bar x_{ss})$ with
    $M = \bar A + \bar B\bar K$ Hurwitz, and
    $\lVert \bar Ke^{Mt}\rVert \le \lVert \bar K\rVert k e^{-\gamma t}$. -/)]
theorem exists_exp_bound_integralAction_input {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    IsHurwitz (Ab + Bb * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xbss : Fin (n + p) → ℝ),
        (Ab + Bb * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 →
        ∀ xb : ℝ → Fin (n + p) → ℝ,
          (⟨Ab + Bb * Kb, Matrix.fromCols Eb Rb, 1, 0⟩ :
            ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ).IsTrajectoryOn
            (fun _ => Sum.elim d r) xb (Set.Ici 0) →
          ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (Kb *ᵥ xb t - Kb *ᵥ xbss) ≤
              c * Real.exp (-α * t) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro Ab Bb Eb Rb hH r d xbss hxbss xb hxb
  exact (((integral_action_regulation A A B B C C E).1 Kb hH r d).2 xbss hxbss xb hxb).2.1

-- Under integral action the output tracks the reference exponentially
/-- If `Ā + B̄K̄` is Hurwitz (`IsHurwitz`) and `x̄_ss` is the equilibrium for the constants `r`,
`d`, then along every solution `x̄ = (x, σ)` of the closed loop on `[0, ∞)`
(`ContinuousLTI.IsTrajectoryOn`) the output `y = Cx` tracks `r` exponentially: `‖Cx(t) - r‖₂ ≤
ce^{-αt}` for some `c` and `α > 0`, whatever the disturbance `d`. The plant `(A, B, C, E)` is
arbitrary, so this is also the book's robustness claim.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.3. -/
@[blueprint "thm:exists-exp-bound-integralAction-output"
  (title := "Integral action")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$ and
    $\bar K \in \mathbb{R}^{m\times(n + p)}$, let $\bar A$, $\bar B$, $\bar E$, $\bar R$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append}, and let $\bar A + \bar B\bar K$ be
    Hurwitz (\cref{def:stability-isHurwitz}). Let $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$ and
    $\bar x_{ss} \in \mathbb{R}^{n + p}$ with
    $(\bar A + \bar B\bar K)\bar x_{ss} + \bar Ed + \bar Rr = 0$, and let $\bar x$ be a solution
    of
    $\dot{\bar x} = (\bar A + \bar B\bar K)\bar x
      + \left[\begin{smallmatrix}\bar E & \bar R\end{smallmatrix}\right](d, r)$
    on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}), and $x(t) \in \mathbb{R}^n$ the
    first $n$ components of $\bar x(t)$. Then there are $c \in \mathbb{R}$ and $\alpha > 0$ with
    \[
    \lVert Cx(t) - r\rVert_2 \le c\,e^{-\alpha t} \qquad (t \ge 0) .
    \]
    Since the plant $(A, B, C, E)$ is arbitrary, this holds for every plant
    $(A', B', C', E')$ for which $\bar A' + \bar B'\bar K$ is Hurwitz.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.3.
  -/)
  (proof := /-- The last $p$ rows of the equilibrium equation are the integrator rows
    (\cref{thm:integralAugmented-mulVec-add-eq-append}): $Cx_{ss} - r = 0$, where $x_{ss}$ is the
    first $n$ components of $\bar x_{ss}$. Hence $Cx(t) - r = C(x(t) - x_{ss})$, which is the
    image of $\bar x(t) - \bar x_{ss}$ under a fixed matrix, and the bound follows as in
    \cref{thm:exists-exp-bound-integralAction-state}. -/)]
theorem exists_exp_bound_integralAction_output {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (Kb : Matrix (Fin m) (Fin (n + p)) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    IsHurwitz (Ab + Bb * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xbss : Fin (n + p) → ℝ),
        (Ab + Bb * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 →
        ∀ xb : ℝ → Fin (n + p) → ℝ,
          (⟨Ab + Bb * Kb, Matrix.fromCols Eb Rb, 1, 0⟩ :
            ContinuousLTI (Fin (n + p)) (Fin q ⊕ Fin p) (Fin (n + p)) ℝ).IsTrajectoryOn
            (fun _ => Sum.elim d r) xb (Set.Ici 0) →
          ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            lpNorm ℝ 2 (sys.C *ᵥ (fun i => xb t (Fin.castAdd p i)) - r) ≤
              c * Real.exp (-α * t) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro Ab Bb Eb Rb hH r d xbss hxbss xb hxb
  exact (((integral_action_regulation A A B B C C E).1 Kb hH r d).2 xbss hxbss xb hxb).2.2

/-! ### The observer-based integral controller (Definition 19.4) -/

-- The observer-based integral controller as a linear system
/-- The observer-based integral controller `x̂' = Ax̂ + Bu + L(y - Cx̂)`, `σ̇ = y - r`,
`u = Kx̂ + K_σσ`, with `u` eliminated, is the linear system of order `n + p` with state
`(x̂, σ)`, input `(y, r)`, state matrix `[A + BK - LC, BK_σ; 0, 0]` and input matrix
`[L, 0; I, -I]` (`Matrix.fromBlocks` on `Fin n ⊕ Fin p`); its output matrix is `[K K_σ]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.4. -/
@[blueprint "thm:obsIntegralController-fromBlocks-mulVec"
  (title := "Observer-based integral controller")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $K \in \mathbb{R}^{m\times n}$,
    $K_\sigma \in \mathbb{R}^{m\times p}$ and $L \in \mathbb{R}^{n\times p}$. For all
    $\hat x \in \mathbb{R}^n$ and $\sigma, y, r \in \mathbb{R}^p$, with
    $u = K\hat x + K_\sigma\sigma$,
    \[
    \begin{bmatrix}A + BK - LC & BK_\sigma\\ 0 & 0\end{bmatrix}
      \begin{bmatrix}\hat x\\ \sigma\end{bmatrix}
    + \begin{bmatrix}L & 0\\ I & -I\end{bmatrix}\begin{bmatrix}y\\ r\end{bmatrix}
    = \begin{bmatrix}A\hat x + Bu + L(y - C\hat x)\\ y - r\end{bmatrix} .
    \]
    So the observer-based integral controller
    $\dot{\hat x} = A\hat x + Bu + L(y - C\hat x)$, $\dot\sigma = y - r$,
    $u = K\hat x + K_\sigma\sigma = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]
    (\hat x, \sigma)$ is a linear system of order $n + p$ with input $(y, r)$ and output $u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.4.
  -/)
  (proof := /-- Block multiplication: the first block row is
    $(A + BK - LC)\hat x + BK_\sigma\sigma + Ly = A\hat x + B(K\hat x + K_\sigma\sigma)
    + L(y - C\hat x)$, and the second is $y - r$. -/)]
theorem obsIntegralController_fromBlocks_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (xh : Fin n → ℝ) (σ : Fin p → ℝ) (y r : Fin p → ℝ) :
    let u := K *ᵥ xh + Kσ *ᵥ σ
    Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0 *ᵥ Sum.elim xh σ +
        Matrix.fromBlocks L 0 1 (-1) *ᵥ Sum.elim y r =
      Sum.elim (A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh)) (y - r) :=
  (observer_integral_controller_closed_loop A B C K Kσ L xh σ y r).1

/-! ### Separation with integral action (Proposition 19.3) -/

-- The observer-based integral loop in the coordinates (x, σ, x̂ - x)
/-- Along every closed-loop solution `(x, x̂, σ)` on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`) of
the plant `ẋ = Ax + Bu + Ed`, the observer `x̂' = (A - LC)x̂ + Bu + Ly` and the integrator `σ̇ = y -
r`, with `u = Kx̂ + K_σσ`, `y = Cx` and constant `r`, `d`, the coordinates `x̄ = (x, σ)`, `x̃ = x̂ -
x` obey `(x̄, x̃)' = M_cl(x̄, x̃) + (Ēd, -Ed) + (R̄r, 0)` with `M_cl = [Ā + B̄K̄, B̄K; 0, A - LC]`
at every `t ≥ 0` (a one-sided derivative within `[0, ∞)`).
Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.3. -/
@[blueprint "thm:hasDerivWithinAt-obsIntegralController-closedLoop"
  (title := "Separation with integral action: the closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$, $K_\sigma \in \mathbb{R}^{m\times p}$ and
    $L \in \mathbb{R}^{n\times p}$; let $\bar A$, $\bar B$, $\bar E$, $\bar R$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append},
    $\bar K = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]$ (columns numbered
    $1, \dots, n + p$), and
    \[
    M_{\mathrm{cl}} = \begin{bmatrix}\bar A + \bar B\bar K & \bar BK\\ 0 & A - LC\end{bmatrix} .
    \]
    Let $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$, and let
    $x, \hat x : \mathbb{R} \to \mathbb{R}^n$ and $\sigma : \mathbb{R} \to \mathbb{R}^p$ be such
    that, with $u(t) = K\hat x(t) + K_\sigma\sigma(t)$, on $[0, \infty)$
    (\cref{def:continuousLTV-isTrajectoryOn}) $x$ solves
    $\dot x = Ax + \left[\begin{smallmatrix}B & E\end{smallmatrix}\right](u, d)$, $\hat x$ solves
    $\dot{\hat x} = (A - LC)\hat x + \left[\begin{smallmatrix}B & L\end{smallmatrix}\right]
    (u, Cx)$, and $\sigma$ solves $\dot\sigma = Cx - r$. Then with $\bar x = (x, \sigma)$ and
    $\tilde x = \hat x - x$, for every $t \ge 0$
    \[
    \frac{d}{dt}\begin{bmatrix}\bar x\\ \tilde x\end{bmatrix}(t)
    = M_{\mathrm{cl}}\begin{bmatrix}\bar x(t)\\ \tilde x(t)\end{bmatrix}
      + \begin{bmatrix}\bar Ed\\ -Ed\end{bmatrix} + \begin{bmatrix}\bar Rr\\ 0\end{bmatrix} ,
    \]
    the derivative taken within $[0, \infty)$ (one-sided at $t = 0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.3.
  -/)
  (proof := /-- The inputs $u$, $Cx$ and $Cx - r$ are continuous on $[0, \infty)$, since $x$,
    $\hat x$ and $\sigma$ are, so all three solutions are differentiable within $[0, \infty)$ at
    every $t \ge 0$. Substituting $\hat x = x + \tilde x$ in the control law,
    $u = Kx + K_\sigma\sigma + K\tilde x = \bar K\bar x + K\tilde x$, so by
    \cref{thm:integralAugmented-mulVec-add-eq-append}
    $\dot{\bar x} = \bar A\bar x + \bar B(\bar K\bar x + K\tilde x) + \bar Ed + \bar Rr$, the
    first block row. For the second,
    $\dot{\tilde x} = \dot{\hat x} - \dot x = (A - LC)\hat x + Bu + LCx - Ax - Bu - Ed
    = (A - LC)\tilde x - Ed$. -/)]
theorem hasDerivWithinAt_obsIntegralController_closedLoop {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (hD : sys.D = 0) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    let Mcl := Matrix.fromBlocks (Ab + Bb * Kb) (Bb * K) 0 (sys.A - L * sys.C)
    ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
      (sys.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
      (sys.observer L).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (sys.C *ᵥ x t)) xh (Set.Ici 0) →
      (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
        (fun t => sys.C *ᵥ x t - r) σ (Set.Ici 0) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (Fin.append (x s) (σ s)) (xh s - x s))
        (Mcl *ᵥ Sum.elim (Fin.append (x t) (σ t)) (xh t - x t) +
          Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) + Sum.elim (Rb *ᵥ r) 0) (Set.Ici 0) t := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain rfl : D = 0 := hD
  exact (observer_integral_separation A A B B C C E E K Kσ L).1

-- The spectrum of the observer-based integral loop is the union of the two spectra
/-- The spectrum of the closed-loop matrix `M_cl = [Ā + B̄K̄, B̄K; 0, A - LC]` (re-indexed to
`Fin (n + p + n)`) is `σ(M_cl) = σ(Ā + B̄K̄) ∪ σ(A - LC)`, all read over `ℂ` (`complexify`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.3. -/
@[blueprint "thm:spectrum-obsIntegralController-closedLoop"
  (title := "Separation with integral action: the closed-loop spectrum")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $K \in \mathbb{R}^{m\times n}$,
    $K_\sigma \in \mathbb{R}^{m\times p}$ and $L \in \mathbb{R}^{n\times p}$; let $\bar A$,
    $\bar B$ be as in \cref{thm:integralAugmented-mulVec-add-eq-append},
    $\bar K = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]$, and
    \[
    M_{\mathrm{cl}} = \begin{bmatrix}\bar A + \bar B\bar K & \bar BK\\ 0 & A - LC\end{bmatrix}
    \in \mathbb{R}^{(2n + p)\times(2n + p)} ,
    \]
    its indices numbered $1, \dots, 2n + p$. Reading the real matrices as complex ones
    (\cref{def:matrix-complexify}),
    \[
    \sigma(M_{\mathrm{cl}}) = \sigma(\bar A + \bar B\bar K) \cup \sigma(A - LC) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.3.
  -/)
  (proof := /-- The determinant of a block upper-triangular matrix is the product of the
    determinants of its diagonal blocks, so
    \[
    \det(\lambda I - M_{\mathrm{cl}})
    = \det(\lambda I - \bar A - \bar B\bar K)\det(\lambda I - A + LC) ;
    \]
    renumbering the indices of $M_{\mathrm{cl}}$ does not change its characteristic polynomial,
    and the characteristic polynomial of a real matrix read over $\mathbb{C}$ is its real one
    with the coefficients read in $\mathbb{C}$. The spectrum of a complex matrix is the set of
    roots of its characteristic polynomial, and the roots of a product are the roots of its
    factors. -/)]
theorem spectrum_obsIntegralController_closedLoop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    let Mcl := Matrix.fromBlocks (Ab + Bb * Kb) (Bb * K) 0 (A - L * C)
    spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl)) =
      spectrum ℂ (complexify (Ab + Bb * Kb)) ∪ spectrum ℂ (complexify (A - L * C)) :=
  (observer_integral_separation A A B B C C (0 : Matrix (Fin n) (Fin 0) ℝ)
    (0 : Matrix (Fin n) (Fin 0) ℝ) K Kσ L).2.2.1

-- With both blocks Hurwitz the observer-based integral loop tracks the reference
/-- If `Ā + B̄K̄` and `A - LC` are both Hurwitz (`IsHurwitz`), then along every closed-loop solution
`(x, x̂, σ)` on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`) of the plant, the observer and the
integrator (as in `hasDerivWithinAt_obsIntegralController_closedLoop`), with constant `r`, `d`, the
output tracks the reference: `Cx(t) → r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.3. -/
@[blueprint "thm:tendsto-obsIntegralController-output"
  (title := "Separation with integral action: tracking")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$, $K_\sigma \in \mathbb{R}^{m\times p}$ and
    $L \in \mathbb{R}^{n\times p}$; let $\bar A$, $\bar B$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append} and
    $\bar K = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]$. Suppose
    $\bar A + \bar B\bar K$ and $A - LC$ are Hurwitz (\cref{def:stability-isHurwitz}). Let
    $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$, and let
    $x, \hat x : \mathbb{R} \to \mathbb{R}^n$ and $\sigma : \mathbb{R} \to \mathbb{R}^p$ be such
    that, with $u(t) = K\hat x(t) + K_\sigma\sigma(t)$, on $[0, \infty)$
    (\cref{def:continuousLTV-isTrajectoryOn}) $x$ solves
    $\dot x = Ax + \left[\begin{smallmatrix}B & E\end{smallmatrix}\right](u, d)$, $\hat x$ solves
    $\dot{\hat x} = (A - LC)\hat x + \left[\begin{smallmatrix}B & L\end{smallmatrix}\right]
    (u, Cx)$, and $\sigma$ solves $\dot\sigma = Cx - r$. Then
    \[
    \lim_{t\to\infty} Cx(t) = r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.3.
  -/)
  (proof := /-- By \cref{thm:spectrum-obsIntegralController-closedLoop} and
    \cref{thm:isHurwitz-iff-forall-mem-spectrum}, $M_{\mathrm{cl}}$ is Hurwitz. By
    \cref{thm:hasDerivWithinAt-obsIntegralController-closedLoop}, $(\bar x, \tilde x)$ solves
    a linear system with Hurwitz matrix $M_{\mathrm{cl}}$ and constant forcing on
    $[0, \infty)$, so it converges to the unique equilibrium of that system, as in
    \cref{thm:exists-exp-bound-integralAction-state}. At the equilibrium the integrator rows
    $\dot\sigma = Cx - r$ vanish, so the limit $x_{ss}$ of $x$ has $Cx_{ss} = r$, and
    $Cx(t) \to Cx_{ss} = r$. -/)]
theorem tendsto_obsIntegralController_output {q : ℕ} (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Kσ : Matrix (Fin m) (Fin p) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (hD : sys.D = 0) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    IsHurwitz (Ab + Bb * Kb) → IsHurwitz (sys.A - L * sys.C) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        (sys.withDisturbance E).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
        (sys.observer L).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (sys.C *ᵥ x t)) xh (Set.Ici 0) →
        (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
          (fun t => sys.C *ᵥ x t - r) σ (Set.Ici 0) →
        Tendsto (fun t => sys.C *ᵥ x t) atTop (𝓝 r) := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain rfl : D = 0 := hD
  intro Ab Bb Kb hK hL r d x xh σ hx hxh hσ
  exact ((observer_integral_separation A A B B C C E E K Kσ L).2.2.2.1 hK hL r d x xh σ hx hxh
    hσ).1

-- With both blocks Hurwitz the estimation error converges to (A - LC)⁻¹Ed
/-- If `Ā + B̄K̄` and `A - LC` are both Hurwitz (`IsHurwitz`), then along every closed-loop solution
`(x, x̂, σ)` on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`) of the plant, the observer and the
integrator (as in `hasDerivWithinAt_obsIntegralController_closedLoop`), with constant `r`, `d`, the
estimation error converges: `x̂(t) - x(t) → x̃_ss = (A - LC)⁻¹Ed`, which is nonzero in general.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.3. -/
@[blueprint "thm:tendsto-obsIntegralController-error"
  (title := "Separation with integral action: the estimation error")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$, $K_\sigma \in \mathbb{R}^{m\times p}$ and
    $L \in \mathbb{R}^{n\times p}$; let $\bar A$, $\bar B$ be as in
    \cref{thm:integralAugmented-mulVec-add-eq-append} and
    $\bar K = \left[\begin{smallmatrix}K & K_\sigma\end{smallmatrix}\right]$. Suppose
    $\bar A + \bar B\bar K$ and $A - LC$ are Hurwitz (\cref{def:stability-isHurwitz}). Let
    $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$, and let
    $x, \hat x : \mathbb{R} \to \mathbb{R}^n$ and $\sigma : \mathbb{R} \to \mathbb{R}^p$ be such
    that, with $u(t) = K\hat x(t) + K_\sigma\sigma(t)$, on $[0, \infty)$
    (\cref{def:continuousLTV-isTrajectoryOn}) $x$ solves
    $\dot x = Ax + \left[\begin{smallmatrix}B & E\end{smallmatrix}\right](u, d)$, $\hat x$ solves
    $\dot{\hat x} = (A - LC)\hat x + \left[\begin{smallmatrix}B & L\end{smallmatrix}\right]
    (u, Cx)$, and $\sigma$ solves $\dot\sigma = Cx - r$. Then
    \[
    \lim_{t\to\infty} \bigl(\hat x(t) - x(t)\bigr) = (A - LC)^{-1}Ed .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.3.
  -/)
  (proof := /-- As in \cref{thm:tendsto-obsIntegralController-output}, $(\bar x, \tilde x)$
    converges to the equilibrium of the closed loop of
    \cref{thm:hasDerivWithinAt-obsIntegralController-closedLoop}. Its last $n$ rows give
    $(A - LC)\tilde x_{ss} - Ed = 0$, and $A - LC$ is invertible because it is Hurwitz
    (\cref{thm:isHurwitz-iff-forall-mem-spectrum}), so
    $\tilde x_{ss} = (A - LC)^{-1}Ed$. -/)]
theorem tendsto_obsIntegralController_error {q : ℕ} (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Kσ : Matrix (Fin m) (Fin p) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (hD : sys.D = 0) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A 0 sys.C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    IsHurwitz (Ab + Bb * Kb) → IsHurwitz (sys.A - L * sys.C) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        (sys.withDisturbance E).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
        (sys.observer L).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (sys.C *ᵥ x t)) xh (Set.Ici 0) →
        (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
          (fun t => sys.C *ᵥ x t - r) σ (Set.Ici 0) →
        Tendsto (fun t => xh t - x t) atTop (𝓝 ((sys.A - L * sys.C)⁻¹ *ᵥ (E *ᵥ d))) := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain rfl : D = 0 := hD
  intro Ab Bb Kb hK hL r d x xh σ hx hxh hσ
  exact ((observer_integral_separation A A B B C C E E K Kσ L).2.2.2.1 hK hL r d x xh σ hx hxh
    hσ).2

-- The observer-based integral loop tracks the reference for every plant it keeps Hurwitz
/-- Robustness of the observer-based integral controller designed for `(A, B, C)`: applied to a
plant `ẋ = A'x + B'u + E'd`, `y = C'x`, its closed loop in the coordinates `(x, x̂, σ)` has
matrix `M_pert = [A', B'K, B'K_σ; LC', A + BK - LC, BK_σ; C', 0, 0]` (re-indexed to
`Fin (n + (n + p))`). If `M_pert` is Hurwitz (`IsHurwitz`), then along every closed-loop
solution on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`) with constant `r`, `d`, the output tracks the
reference: `C'x(t) → r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 19.3. -/
@[blueprint "thm:tendsto-obsIntegralController-output-perturbed"
  (title := "Separation with integral action: robust tracking")
  (statement := /-- Let $A, A' \in \mathbb{R}^{n\times n}$, $B, B' \in \mathbb{R}^{n\times m}$,
    $C, C' \in \mathbb{R}^{p\times n}$, $E' \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$, $K_\sigma \in \mathbb{R}^{m\times p}$ and
    $L \in \mathbb{R}^{n\times p}$, and let
    \[
    M_{\mathrm{pert}} = \begin{bmatrix}A' & B'K & B'K_\sigma\\ LC' & A + BK - LC & BK_\sigma\\
      C' & 0 & 0\end{bmatrix} ,
    \]
    its indices numbered $1, \dots, 2n + p$. Suppose $M_{\mathrm{pert}}$ is Hurwitz
    (\cref{def:stability-isHurwitz}). Let $r \in \mathbb{R}^p$, $d \in \mathbb{R}^q$, and let
    $x, \hat x : \mathbb{R} \to \mathbb{R}^n$ and $\sigma : \mathbb{R} \to \mathbb{R}^p$ be such
    that, with $u(t) = K\hat x(t) + K_\sigma\sigma(t)$, on $[0, \infty)$
    (\cref{def:continuousLTV-isTrajectoryOn}) $x$ solves the plant
    $\dot x = A'x + \left[\begin{smallmatrix}B' & E'\end{smallmatrix}\right](u, d)$, $\hat x$
    solves the observer
    $\dot{\hat x} = (A - LC)\hat x + \left[\begin{smallmatrix}B & L\end{smallmatrix}\right]
    (u, C'x)$, and $\sigma$ solves $\dot\sigma = C'x - r$. Then
    \[
    \lim_{t\to\infty} C'x(t) = r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~19.3.
  -/)
  (proof := /-- Substituting $u = K\hat x + K_\sigma\sigma$, the triple $(x, \hat x, \sigma)$
    solves $\dot z = M_{\mathrm{pert}}z + (E'd, 0, -r)$ on $[0, \infty)$. Since
    $M_{\mathrm{pert}}$ is Hurwitz, $z$ converges to the unique equilibrium of this system, as
    in \cref{thm:exists-exp-bound-integralAction-state}. At the equilibrium the last $p$ rows,
    $\dot\sigma = C'x - r$, vanish, so the limit $x_{ss}$ of $x$ has $C'x_{ss} = r$; this uses
    only the integrator, not the plant matrices. -/)]
theorem tendsto_obsIntegralController_output_perturbed {q : ℕ}
    (sys sys' : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ) (E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (hD : sys.D = 0) :
    let e : Fin n ⊕ (Fin n ⊕ Fin p) ≃ Fin (n + (n + p)) :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    let Mpert : Matrix (Fin (n + (n + p))) (Fin (n + (n + p))) ℝ := Matrix.reindex e e
      (Matrix.fromBlocks sys'.A (Matrix.fromCols (sys'.B * K) (sys'.B * Kσ))
      (Matrix.fromRows (L * sys'.C) sys'.C)
        (Matrix.fromBlocks (sys.A + sys.B * K - L * sys.C) (sys.B * Kσ) 0 0))
    IsHurwitz Mpert →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        (sys'.withDisturbance E').IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x (Set.Ici 0) →
        (sys.observer L).IsTrajectoryOn
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (sys'.C *ᵥ x t)) xh (Set.Ici 0) →
        (ContinuousLTI.integrator (Fin p) ℝ).IsTrajectoryOn
          (fun t => sys'.C *ᵥ x t - r) σ (Set.Ici 0) →
        Tendsto (fun t => sys'.C *ᵥ x t) atTop (𝓝 r) := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain ⟨A', B', C', D'⟩ := sys'
  obtain rfl : D = 0 := hD
  exact (observer_integral_separation A A' B B' C C' E' E' K Kσ L).2.2.2.2

end PartsB

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

/-! ## The chapter 19 results, one theorem per part (disturbance observers, disturbance
rejection, discrete-time integral action)

Each theorem below is one part of one of George's results above (the disturbance-augmented plant,
Definition 19.5; observability of the augmented pair, Theorem 19.4; disturbance rejection by
observer, Theorem 19.5; discrete-time integral action, Theorem 19.6), stated as he states it and
proved from it. The disturbance observer of Definition 19.5, rewritten as
`x̂_e' = (A_e - L_eC_e)x̂_e + B_eu + L_ey`, gets no theorem here: it is
`predictionObserver_update_eq` at `(A_e, B_e, C_e, L_e)`.

Conventions: the augmented state `x_e = (x, d)` is `Fin.append x d`, and
`A_e = [A, E; 0, 0]`, `B_e = [B; 0]`, `C_e = [C, 0]` are `Matrix.fromBlocks`, `Matrix.fromRows`,
`Matrix.fromCols` re-indexed to `Fin (n + q)` (`finSumFinEquiv`). "Observable" without a horizon
is `∀ T, 0 < T → ObservableOn A C T`; "reachable" in discrete time is
`rank 𝒞(A, B) = n` (`controllabilityMatrix`). Plant and observer signals are solutions on `[0, ∞)`
(`ContinuousLTI.IsTrajectoryOn`), the plant `ẋ = Ax + Bu + Ed` with input `(u, d)` through `[B E]`
(`Matrix.fromCols B E`, input `Sum.elim (u t) d`). The regulator matrix is `Π = regMatrix A B C` and
its inverse has blocks `Π⁻¹ = [Γ₁₁, Γ₁₂; Γ₂₁, Γ₂₂]` (`Matrix.toBlocks₁₁`, …). Spectra are complex
(`complexify`). Parts that never use one of George's matrices (the unused plant or observer data)
drop it; the bundle is then applied with the nominal data or `0` in its place. -/
section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### The disturbance-augmented plant (Definition 19.5) -/

-- The augmented state obeys x_e' = A_e x_e + B_e u
/-- For the plant `ẋ = Ax + Bu + Ed` with a constant disturbance `d`, the augmented state
`x_e = (x, d)` obeys `ẋ_e = A_ex_e + B_eu` with `A_e = [A, E; 0, 0]` and `B_e = [B; 0]`: for all
`x ∈ ℝⁿ`, `d ∈ ℝ^q` and `u ∈ ℝᵐ`, `A_e(x, d) + B_eu = (Ax + Bu + Ed, 0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.5. -/
@[blueprint "thm:disturbanceAugmented-update-eq"
  (title := "The disturbance-augmented plant: dynamics")
  (latexEnv := "lemma")
  (statement := /-- For the plant $\dot x = Ax + Bu + Ed$, $y = Cx$ with constant $d$, the
    \emph{disturbance-augmented plant} has state $x_e = (x, d) \in \mathbb{R}^{n + q}$ and
    matrices
    \[
    A_e = \begin{bmatrix}A & E\\ 0 & 0\end{bmatrix}, \qquad
    B_e = \begin{bmatrix}B\\ 0\end{bmatrix} .
    \]
    Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $E \in \mathbb{R}^{n\times q}$. Then for all $x \in \mathbb{R}^n$, $d \in \mathbb{R}^q$ and
    $u \in \mathbb{R}^m$,
    \[
    A_e\begin{bmatrix}x\\ d\end{bmatrix} + B_eu
    = \begin{bmatrix}Ax + Bu + Ed\\ 0\end{bmatrix} ,
    \]
    so for constant $d$ (that is, $\dot d = 0$) the plant is $\dot x_e = A_ex_e + B_eu$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.5.
  -/)
  (proof := /-- Multiply out the blocks: the first block row of $A_e(x, d) + B_eu$ is
    $Ax + Ed + Bu$, the second is $0x + 0d + 0u = 0$. -/)]
theorem disturbanceAugmented_update_eq {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (x : Fin n → ℝ)
    (d : Fin q → ℝ) (u : Fin m → ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    Ae *ᵥ Fin.append x d + Be *ᵥ u = Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) 0 :=
  (disturbance_observer_closed_loop A B (0 : Matrix (Fin 0) (Fin n) ℝ) E 0 x d u 0 0).1

-- The augmented output is y = C_e x_e
/-- The output of the disturbance-augmented plant is `y = C_ex_e` with `C_e = [C, 0]`: for all
`x ∈ ℝⁿ` and `d ∈ ℝ^q`, `C_e(x, d) = Cx`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.5. -/
@[blueprint "thm:disturbanceAugmented-output-eq"
  (title := "The disturbance-augmented plant: output")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{p\times n}$ and
    $C_e = \begin{bmatrix}C & 0\end{bmatrix} \in \mathbb{R}^{p\times(n + q)}$, the output
    matrix of the disturbance-augmented plant (\cref{thm:disturbanceAugmented-update-eq}).
    Then for all $x \in \mathbb{R}^n$ and $d \in \mathbb{R}^q$,
    \[
    C_e\begin{bmatrix}x\\ d\end{bmatrix} = Cx ,
    \]
    so the output of the augmented plant is $y = C_ex_e$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.5.
  -/)
  (proof := /-- Multiply out the blocks: $C_e(x, d) = Cx + 0d$. -/)]
theorem disturbanceAugmented_output_eq {q : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (x : Fin n → ℝ)
    (d : Fin q → ℝ) :
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    Ce *ᵥ Fin.append x d = C *ᵥ x :=
  (disturbance_observer_closed_loop (0 : Matrix (Fin n) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin 0) ℝ) C (0 : Matrix (Fin n) (Fin q) ℝ) 0 x d 0 0 0).2.1

/-! ### Observability of the augmented pair (Theorem 19.4) -/

-- The augmented pair is observable iff (A, C) is and rank [A E; C 0] = n + q
/-- With `A_e = [A, E; 0, 0]` and `C_e = [C, 0]`, the augmented pair `(A_e, C_e)` is observable
(`ObservableOn` on every horizon `T > 0`) iff `(A, C)` is observable and
`rank [A, E; C, 0] = n + q`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.4. -/
@[blueprint "thm:forall-observableOn-disturbanceAugmented-iff"
  (title := "Observability of the augmented pair")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $E \in \mathbb{R}^{n\times q}$, and let
    $A_e = \left[\begin{smallmatrix}A & E\\ 0 & 0\end{smallmatrix}\right]$ and
    $C_e = \left[\begin{smallmatrix}C & 0\end{smallmatrix}\right]$
    (\cref{thm:disturbanceAugmented-update-eq}, \cref{thm:disturbanceAugmented-output-eq}).
    Then $(A_e, C_e)$ is observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}) if
    and only if $(A, C)$ is observable on $[0, T]$ for every $T > 0$ and
    \[
    \operatorname{rank}\begin{bmatrix}A & E\\ C & 0\end{bmatrix} = n + q .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.4.
  -/)
  (proof := /-- By the PBH test (\cref{thm:observableOn-iff-pbh-rank}) observability asks for
    full column rank of the PBH matrix at every $\lambda \in \mathbb{C}$. The PBH matrix of the
    augmented pair at $\lambda$ is
    \[
    \begin{bmatrix}\lambda I - A_e\\ C_e\end{bmatrix}
    = \begin{bmatrix}\lambda I_n - A & -E\\ 0 & \lambda I_q\\ C & 0\end{bmatrix} .
    \]
    Let $(x_0, d_0)$, $x_0 \in \mathbb{C}^n$, $d_0 \in \mathbb{C}^q$, be a null vector. For
    $\lambda \ne 0$ the middle block gives $d_0 = 0$, and the rest reads
    $(\lambda I - A)x_0 = 0$, $Cx_0 = 0$: a nonzero null vector exists exactly when the PBH
    matrix of $(A, C)$ fails at $\lambda$. For $\lambda = 0$ the middle block vanishes and the
    matrix has full column rank if and only if
    $\left[\begin{smallmatrix}-A & -E\\ C & 0\end{smallmatrix}\right]$ does, that is, if and
    only if $\operatorname{rank}\left[\begin{smallmatrix}A & E\\ C &
    0\end{smallmatrix}\right] = n + q$; and this implies
    $\operatorname{rank}\left[\begin{smallmatrix}A\\ C\end{smallmatrix}\right] = n$, the PBH
    condition of $(A, C)$ at $0$, since the first $n$ columns of a matrix of full column rank
    are independent. Assembling the cases over all $\lambda$ gives the claim. -/)]
theorem forall_observableOn_disturbanceAugmented_iff {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    (∀ T, 0 < T → ObservableOn Ae Ce T) ↔
      (∀ T, 0 < T → ObservableOn A C T) ∧ (Matrix.fromBlocks A E C 0).rank = n + q :=
  (disturbance_augmented_observable_iff A C E).1

-- The augmented pair is detectable iff (A, C) is and rank [A E; C 0] = n + q
/-- With `A_e = [A, E; 0, 0]` and `C_e = [C, 0]`, the augmented pair `(A_e, C_e)` is detectable
(`IsDetectable`) iff `(A, C)` is detectable and `rank [A, E; C, 0] = n + q`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.4. -/
@[blueprint "thm:isDetectable-disturbanceAugmented-iff"
  (title := "Detectability of the augmented pair")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $E \in \mathbb{R}^{n\times q}$, and let
    $A_e = \left[\begin{smallmatrix}A & E\\ 0 & 0\end{smallmatrix}\right]$ and
    $C_e = \left[\begin{smallmatrix}C & 0\end{smallmatrix}\right]$
    (\cref{thm:disturbanceAugmented-update-eq}, \cref{thm:disturbanceAugmented-output-eq}).
    Then $(A_e, C_e)$ is detectable (\cref{def:isDetectable}) if and only if $(A, C)$ is
    detectable and
    \[
    \operatorname{rank}\begin{bmatrix}A & E\\ C & 0\end{bmatrix} = n + q .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.4.
  -/)
  (proof := /-- By the PBH test for detectability (\cref{thm:isDetectable-iff-rank-fromRows}),
    detectability asks for full column rank of the PBH matrix at every $\lambda \in \mathbb{C}$
    with $\operatorname{Re}\lambda \ge 0$. The case analysis of
    \cref{thm:forall-observableOn-disturbanceAugmented-iff}, over these $\lambda$ only (which
    include $\lambda = 0$), gives the claim: for $\lambda \ne 0$ the augmented PBH matrix has
    full column rank if and only if that of $(A, C)$ has, and at $\lambda = 0$ if and only if
    $\operatorname{rank}\left[\begin{smallmatrix}A & E\\ C & 0\end{smallmatrix}\right] = n + q$,
    which implies the PBH condition of $(A, C)$ at $0$. -/)]
theorem isDetectable_disturbanceAugmented_iff {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    IsDetectable Ae Ce ↔ IsDetectable A C ∧ (Matrix.fromBlocks A E C 0).rank = n + q :=
  (disturbance_augmented_observable_iff A C E).2.1

-- An observable augmented pair needs q ≤ p
/-- If the augmented pair `(A_e, C_e)` is observable (`ObservableOn` on every horizon `T > 0`),
then `q ≤ p`: one cannot estimate more disturbance components than there are measured outputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.4. -/
@[blueprint "thm:le-of-forall-observableOn-disturbanceAugmented"
  (title := "Observability of the augmented pair needs $q \\le p$")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $E \in \mathbb{R}^{n\times q}$, and let
    $A_e = \left[\begin{smallmatrix}A & E\\ 0 & 0\end{smallmatrix}\right]$ and
    $C_e = \left[\begin{smallmatrix}C & 0\end{smallmatrix}\right]$
    (\cref{thm:disturbanceAugmented-update-eq}, \cref{thm:disturbanceAugmented-output-eq}).
    If $(A_e, C_e)$ is observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}),
    then
    \[
    q \le p .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.4.
  -/)
  (proof := /-- By \cref{thm:forall-observableOn-disturbanceAugmented-iff},
    $\operatorname{rank}\left[\begin{smallmatrix}A & E\\ C & 0\end{smallmatrix}\right] = n + q$.
    This matrix has $n + p$ rows, so $n + q \le n + p$. -/)]
theorem le_of_forall_observableOn_disturbanceAugmented {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    (∀ T, 0 < T → ObservableOn Ae Ce T) → q ≤ p :=
  (disturbance_augmented_observable_iff A C E).2.2.1

-- A detectable augmented pair needs q ≤ p
/-- If the augmented pair `(A_e, C_e)` is detectable (`IsDetectable`), then `q ≤ p`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.4. -/
@[blueprint "thm:le-of-isDetectable-disturbanceAugmented"
  (title := "Detectability of the augmented pair needs $q \\le p$")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $E \in \mathbb{R}^{n\times q}$, and let
    $A_e = \left[\begin{smallmatrix}A & E\\ 0 & 0\end{smallmatrix}\right]$ and
    $C_e = \left[\begin{smallmatrix}C & 0\end{smallmatrix}\right]$
    (\cref{thm:disturbanceAugmented-update-eq}, \cref{thm:disturbanceAugmented-output-eq}).
    If $(A_e, C_e)$ is detectable (\cref{def:isDetectable}), then
    \[
    q \le p .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.4.
  -/)
  (proof := /-- By \cref{thm:isDetectable-disturbanceAugmented-iff},
    $\operatorname{rank}\left[\begin{smallmatrix}A & E\\ C & 0\end{smallmatrix}\right] = n + q$.
    This matrix has $n + p$ rows, so $n + q \le n + p$. -/)]
theorem le_of_isDetectable_disturbanceAugmented {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    IsDetectable Ae Ce → q ≤ p :=
  (disturbance_augmented_observable_iff A C E).2.2.2

/-! ### Disturbance rejection by observer (Theorem 19.5) -/

-- The closed-loop characteristic polynomial factors
/-- Let `p = m` (`C ∈ ℝ^{m×n}`), let the regulator matrix `Π = [A, B; C, 0]` be invertible, with
`Π⁻¹ = [Γ₁₁, Γ₁₂; Γ₂₁, Γ₂₂]`, let `A + BK` be Hurwitz, and let `L_e` make `A_e - L_eC_e`
Hurwitz. With `K_d = -(Γ₂₁ - KΓ₁₁)E` and `K_e = [K, K_d]`, the closed loop of the plant with the
disturbance observer and the control `u = Kx̂ + K_dd̂ + Nr` has, on `(x, x̂_e)`, the matrix
`M_cl = [A, BK_e; L_eC, A_e + B_eK_e - L_eC_e]`, and
`det(λI - M_cl) = det(λI - A - BK) det(λI - A_e + L_eC_e)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.5. -/
@[blueprint "thm:charpoly-disturbanceRejection-closedLoop"
  (title := "Disturbance rejection: the closed-loop characteristic polynomial")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$ (so $p = m$), $E \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$ and $L_e \in \mathbb{R}^{(n + q)\times m}$. Let the
    regulator matrix $\Pi = \left[\begin{smallmatrix}A & B\\ C & 0\end{smallmatrix}\right]$
    (\cref{def:regMatrix}) be invertible, with
    $\Pi^{-1} = \left[\begin{smallmatrix}\Gamma_{11} & \Gamma_{12}\\ \Gamma_{21} &
    \Gamma_{22}\end{smallmatrix}\right]$, let $A + BK$ be Hurwitz
    (\cref{def:stability-isHurwitz}), and let $A_e$, $B_e$, $C_e$ be the matrices of the
    disturbance-augmented plant (\cref{thm:disturbanceAugmented-update-eq},
    \cref{thm:disturbanceAugmented-output-eq}) with $A_e - L_eC_e$ Hurwitz. Put
    \[
    K_d = -(\Gamma_{21} - K\Gamma_{11})E, \qquad K_e = \begin{bmatrix}K & K_d\end{bmatrix},
    \qquad
    M_{\mathrm{cl}} = \begin{bmatrix}A & BK_e\\ L_eC & A_e + B_eK_e - L_eC_e\end{bmatrix} ,
    \]
    the closed-loop matrix on $(x, \hat x_e)$ of the plant with the controller
    $\dot{\hat x}_e = A_e\hat x_e + B_eu + L_e(y - C_e\hat x_e)$,
    $u = K\hat x + K_d\hat d + Nr$. Then
    \[
    \det(\lambda I - M_{\mathrm{cl}})
    = \det(\lambda I - A - BK)\,\det(\lambda I - A_e + L_eC_e) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.5.
  -/)
  (proof := /-- The invertibility and Hurwitz hypotheses are not needed. Let
    $J = \left[\begin{smallmatrix}I_n\\ 0\end{smallmatrix}\right] \in
    \mathbb{R}^{(n + q)\times n}$, so that $JA = A_eJ$, $JB = B_e$, $C_eJ = C$ and $K_eJ = K$,
    and change coordinates to $(x, \tilde x_e)$ with $\tilde x_e = \hat x_e - Jx$, that is,
    conjugate $M_{\mathrm{cl}}$ by the invertible
    $T = \left[\begin{smallmatrix}I & 0\\ -J & I\end{smallmatrix}\right]$. Then
    \[
    TM_{\mathrm{cl}}T^{-1}
    = \begin{bmatrix}A + BK & BK_e\\ 0 & A_e - L_eC_e\end{bmatrix} ,
    \]
    since $A + BK_eJ = A + BK$ and the lower-left block is
    $L_eC + (A_e + B_eK_e - L_eC_e)J - JA - JBK_eJ = 0$. Similar matrices have the same
    characteristic polynomial, and that of a block upper-triangular matrix is the product of
    those of its diagonal blocks. -/)]
theorem charpoly_disturbanceRejection_closedLoop {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix A B C).det) (hK : IsHurwitz (A + B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    let Γ := (regMatrix A B C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    let Mcl : Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ :=
      Matrix.fromBlocks A (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce)
    IsHurwitz (Ae - Le * Ce) →
      Mcl.charpoly = (A + B * K).charpoly * (Ae - Le * Ce).charpoly := by
  intro Ae Be Ce Γ Kd Ke Mcl hLe
  exact (disturbance_rejection A A B B C C E E K Le hPi hK hLe).1

-- The closed-loop spectrum is the union of the two spectra
/-- In the setting of `charpoly_disturbanceRejection_closedLoop`, the spectrum of the
closed-loop matrix `M_cl = [A, BK_e; L_eC, A_e + B_eK_e - L_eC_e]` (re-indexed to
`Fin (n + (n + q))`) is `σ(M_cl) = σ(A + BK) ∪ σ(A_e - L_eC_e)`, all read over `ℂ`
(`complexify`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.5. -/
@[blueprint "thm:spectrum-disturbanceRejection-closedLoop"
  (title := "Disturbance rejection: the closed-loop spectrum")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{m\times n}$, $E \in \mathbb{R}^{n\times q}$,
    $K \in \mathbb{R}^{m\times n}$ and $L_e \in \mathbb{R}^{(n + q)\times m}$, with $\Pi$
    invertible (\cref{def:regMatrix}), $A + BK$ Hurwitz and $A_e - L_eC_e$ Hurwitz
    (\cref{def:stability-isHurwitz}), and let $K_d$, $K_e$ and
    \[
    M_{\mathrm{cl}} = \begin{bmatrix}A & BK_e\\ L_eC & A_e + B_eK_e - L_eC_e\end{bmatrix}
    \in \mathbb{R}^{(2n + q)\times(2n + q)}
    \]
    be as in \cref{thm:charpoly-disturbanceRejection-closedLoop}. Reading the real matrices as
    complex ones (\cref{def:matrix-complexify}),
    \[
    \sigma(M_{\mathrm{cl}}) = \sigma(A + BK) \cup \sigma(A_e - L_eC_e) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.5.
  -/)
  (proof := /-- Numbering the indices of $M_{\mathrm{cl}}$ by $1, \dots, 2n + q$ does not change
    its characteristic polynomial, which by \cref{thm:charpoly-disturbanceRejection-closedLoop}
    is $\det(\lambda I - A - BK)\det(\lambda I - A_e + L_eC_e)$; reading a real matrix over
    $\mathbb{C}$ reads the coefficients of its characteristic polynomial in $\mathbb{C}$. The
    spectrum of a complex matrix is the set of roots of its characteristic polynomial, and the
    roots of a product are the roots of its factors. -/)]
theorem spectrum_disturbanceRejection_closedLoop {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix A B C).det) (hK : IsHurwitz (A + B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    let Γ := (regMatrix A B C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    let Mcl : Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ :=
      Matrix.fromBlocks A (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce)
    IsHurwitz (Ae - Le * Ce) →
      spectrum ℂ (complexify (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl)) =
        spectrum ℂ (complexify (A + B * K)) ∪ spectrum ℂ (complexify (Ae - Le * Ce)) := by
  intro Ae Be Ce Γ Kd Ke Mcl hLe
  exact (disturbance_rejection A A B B C C E E K Le hPi hK hLe).2.1

-- The disturbance observer converges: x̂_e(t) - (x(t), d) → 0
/-- In the setting of `charpoly_disturbanceRejection_closedLoop`, with `N = Γ₂₂ - KΓ₁₂`, let `x`
solve the plant `ẋ = Ax + Bu + Ed` on `[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`) for constant `r` and
`d` and the control `u(t) = K_ex̂_e(t) + Nr`, and let `x̂_e` solve the disturbance observer `x̂_e' =
(A_e - L_eC_e)x̂_e + B_eu + L_ey` on `[0, ∞)` with the same `u` and `y = Cx`. Then the estimate
converges: `x̂_e(t) - (x(t), d) → 0` as `t → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.5. -/
@[blueprint "thm:tendsto-disturbanceObserver-error"
  (title := "Disturbance rejection: the observer converges")
  (statement := /-- Let $A$, $B$, $C \in \mathbb{R}^{m\times n}$, $E$, $K$, $L_e$, $\Pi$,
    $\Gamma_{ij}$, $K_d$ and $K_e$ be as in \cref{thm:charpoly-disturbanceRejection-closedLoop}:
    $\Pi$ invertible (\cref{def:regMatrix}), $A + BK$ and $A_e - L_eC_e$ Hurwitz
    (\cref{def:stability-isHurwitz}), and put $N = \Gamma_{22} - K\Gamma_{12}$. Let
    $r \in \mathbb{R}^m$ and $d \in \mathbb{R}^q$, let $x$ be a solution of
    $\dot x = Ax + Bu + Ed$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) with input
    $u(t) = K_e\hat x_e(t) + Nr$ and the constant disturbance $d$, and let $\hat x_e$ be a
    solution of
    \[
    \dot{\hat x}_e = (A_e - L_eC_e)\hat x_e + B_eu + L_ey
    \]
    on $[0, \infty)$ with the same input $u$ and $y(t) = Cx(t)$. Then
    \[
    \lim_{t\to\infty}\Bigl(\hat x_e(t) - \begin{bmatrix}x(t)\\ d\end{bmatrix}\Bigr) = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.5.
  -/)
  (proof := /-- Since $d$ is constant, the augmented state $x_e = (x, d)$ obeys
    $\dot x_e = A_ex_e + B_eu$ and $y = C_ex_e$ (\cref{thm:disturbanceAugmented-update-eq},
    \cref{thm:disturbanceAugmented-output-eq}). The inputs are continuous, since $x$ and
    $\hat x_e$ are, so both solutions are differentiable within $[0, \infty)$, and the error
    $\tilde x_e = \hat x_e - x_e$ satisfies
    $\dot{\tilde x}_e = (A_e - L_eC_e)\hat x_e + L_eC_ex_e - A_ex_e = (A_e - L_eC_e)\tilde x_e$,
    as for any Luenberger observer (\cref{thm:luenberger-error-hasDerivWithinAt}). Hence
    $\tilde x_e(t) = e^{(A_e - L_eC_e)t}\tilde x_e(0)$, which tends to $0$ because
    $A_e - L_eC_e$ is Hurwitz. -/)]
theorem tendsto_disturbanceObserver_error {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix sys.A sys.B sys.C).det) (hK : IsHurwitz (sys.A + sys.B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols sys.C 0)
    let Γ := (regMatrix sys.A sys.B sys.C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let N : Matrix (Fin m) (Fin m) ℝ := Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    IsHurwitz (Ae - Le * Ce) →
    ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      (sys.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
      ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer Le).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (sys.C *ᵥ x t)) xe (Set.Ici 0) →
      Tendsto (fun t => xe t - Fin.append (x t) d) atTop (𝓝 0) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro Ae Be Ce Γ Kd N Ke hLe r d x xe hx hxe
  exact ((disturbance_rejection A A B B C C E E K Le hPi hK hLe).2.2.1 r d x xe hx hxe).1

-- The output tracks the reference: y(t) → r
/-- In the setting of `tendsto_disturbanceObserver_error` (nominal plant, constant `r` and
`d`, control `u = K_ex̂_e + Nr`), the output tracks the reference: `Cx(t) → r` as `t → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.5. -/
@[blueprint "thm:tendsto-output-disturbanceRejection"
  (title := "Disturbance rejection: the output tracks the reference")
  (statement := /-- Let $A$, $B$, $C \in \mathbb{R}^{m\times n}$, $E$, $K$, $L_e$, $\Pi$,
    $\Gamma_{ij}$, $K_d$, $K_e$ and $N = \Gamma_{22} - K\Gamma_{12}$ be as in
    \cref{thm:tendsto-disturbanceObserver-error}: $\Pi$ invertible (\cref{def:regMatrix}),
    $A + BK$ and $A_e - L_eC_e$ Hurwitz (\cref{def:stability-isHurwitz}). Let
    $r \in \mathbb{R}^m$ and $d \in \mathbb{R}^q$, let $x$ be a solution of
    $\dot x = Ax + Bu + Ed$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) with input
    $u(t) = K_e\hat x_e(t) + Nr$ and the constant disturbance $d$, and let $\hat x_e$ be a
    solution of $\dot{\hat x}_e = (A_e - L_eC_e)\hat x_e + B_eu + L_ey$ on $[0, \infty)$ with
    the same input $u$ and $y(t) = Cx(t)$. Then
    \[
    \lim_{t\to\infty} Cx(t) = r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.5.
  -/)
  (proof := /-- Let $\tilde x_e = \hat x_e - (x, d)$, which tends to $0$ by
    \cref{thm:tendsto-disturbanceObserver-error} (and so does $e^{(A_e - L_eC_e)t}$ applied to
    it). From $\Pi\Pi^{-1} = I$, the pair $x_{ss} = -\Gamma_{11}Ed + \Gamma_{12}r$,
    $u_{ss} = -\Gamma_{21}Ed + \Gamma_{22}r$ solves the regulator equations
    $Ax_{ss} + Bu_{ss} + Ed = 0$, $Cx_{ss} = r$, and $Kx_{ss} + K_dd + Nr = u_{ss}$ by the
    choice of $K_d$ and $N$. Hence
    $u = K(x - x_{ss}) + u_{ss} + K_e\tilde x_e$, and $\xi = x - x_{ss}$ obeys
    \[
    \dot\xi = (A + BK)\xi + BK_e\tilde x_e .
    \]
    Since $A + BK$ is Hurwitz and the forcing $BK_e\tilde x_e$ tends to $0$ exponentially,
    $\xi(t) \to 0$; so $x(t) \to x_{ss}$ and $Cx(t) \to Cx_{ss} = r$. -/)]
theorem tendsto_output_disturbanceRejection {q : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix sys.A sys.B sys.C).det) (hK : IsHurwitz (sys.A + sys.B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols sys.C 0)
    let Γ := (regMatrix sys.A sys.B sys.C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let N : Matrix (Fin m) (Fin m) ℝ := Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    IsHurwitz (Ae - Le * Ce) →
    ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      (sys.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
      ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer Le).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (sys.C *ᵥ x t)) xe (Set.Ici 0) →
      Tendsto (fun t => sys.C *ᵥ x t) atTop (𝓝 r) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro Ae Be Ce Γ Kd N Ke hLe r d x xe hx hxe
  exact ((disturbance_rejection A A B B C C E E K Le hPi hK hLe).2.2.1 r d x xe hx hxe).2

-- Robust tracking when q = m: y(t) → r for every plant keeping the loop Hurwitz
/-- Robustness of disturbance rejection by observer: let the controller (`K`, `L_e`, and `K_d`,
`N` from `Π⁻¹`) be designed from the nominal plant `(A, B, C, E)` as in
`tendsto_output_disturbanceRejection`, with as many disturbance components as outputs
(`q = m`). Apply it to any plant `(A', B', C', E')` whose closed-loop matrix
`[A', B'K_e; L_eC', A_e + B_eK_e - L_eC_e]` (re-indexed to `Fin (n + (n + q))`) is Hurwitz.
Then for every constant `r` and `d` and every closed-loop solution pair, `C'x(t) → r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.5. -/
@[blueprint "thm:tendsto-output-disturbanceRejection-of-isHurwitz"
  (title := "Disturbance rejection: robust tracking")
  (statement := /-- Let $A, A' \in \mathbb{R}^{n\times n}$, $B, B' \in \mathbb{R}^{n\times m}$,
    $C, C' \in \mathbb{R}^{m\times n}$, $E, E' \in \mathbb{R}^{n\times q}$ with $q = m$,
    $K \in \mathbb{R}^{m\times n}$ and $L_e \in \mathbb{R}^{(n + q)\times m}$. Let the nominal
    data $(A, B, C, E)$, $K$, $L_e$ be as in \cref{thm:tendsto-output-disturbanceRejection}:
    $\Pi = \left[\begin{smallmatrix}A & B\\ C & 0\end{smallmatrix}\right]$ invertible
    (\cref{def:regMatrix}), $A + BK$ and $A_e - L_eC_e$ Hurwitz
    (\cref{def:stability-isHurwitz}), with $A_e$, $B_e$, $C_e$, $K_d$, $K_e$, $N$ built from the
    nominal data. Suppose the closed-loop matrix of the plant $(A', B', C', E')$,
    \[
    M'_{\mathrm{cl}} = \begin{bmatrix}A' & B'K_e\\ L_eC' & A_e + B_eK_e - L_eC_e\end{bmatrix} ,
    \]
    is Hurwitz. Let $r \in \mathbb{R}^m$ and $d \in \mathbb{R}^q$, let $x$ be a solution of
    $\dot x = A'x + B'u + E'd$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) with input
    $u(t) = K_e\hat x_e(t) + Nr$ and the constant disturbance $d$, and let $\hat x_e$ be a
    solution of $\dot{\hat x}_e = (A_e - L_eC_e)\hat x_e + B_eu + L_ey$ on $[0, \infty)$ with
    the same input $u$ and $y(t) = C'x(t)$. Then
    \[
    \lim_{t\to\infty} C'x(t) = r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.5.
  -/)
  (proof := /-- The closed loop is a linear system in $(x, \hat x_e)$ with matrix
    $M'_{\mathrm{cl}}$ driven by the constants $r$ and $d$; as $M'_{\mathrm{cl}}$ is Hurwitz it
    converges to its unique equilibrium, at which every derivative vanishes. Let
    $\varepsilon = y - C_e\hat x_e = C'x - C\hat x$ there, and partition
    $L_e = \left[\begin{smallmatrix}L_{e,1}\\ L_{e,2}\end{smallmatrix}\right]$ with
    $L_{e,2} \in \mathbb{R}^{q\times m}$. The observer at rest reads
    $0 = A\hat x + Bu + E\hat d + L_{e,1}\varepsilon$ and $0 = L_{e,2}\varepsilon$. The last
    $q$ rows of $A_e - L_eC_e$ are $\left[\begin{smallmatrix}-L_{e,2}C & 0\end{smallmatrix}
    \right]$, so any $\eta$ with $\eta^{\mathsf{T}} L_{e,2} = 0$ gives
    $\left[\begin{smallmatrix}0 & \eta^{\mathsf{T}}\end{smallmatrix}\right](A_e - L_eC_e) = 0$;
    $A_e - L_eC_e$ is Hurwitz, hence invertible, so $\eta = 0$, and the square ($q = m$) matrix
    $L_{e,2}$ is invertible. Therefore $\varepsilon = 0$. With
    $x_{ss}(\hat d, r) = -\Gamma_{11}E\hat d + \Gamma_{12}r$ and $\hat\xi = \hat x - x_{ss}$, the
    control is $u = K\hat\xi + u_{ss}(\hat d, r)$ and the first equation becomes
    $0 = (A + BK)\hat\xi$, the remaining terms cancelling by the regulator equations with
    $\hat d$ in place of $d$. As $A + BK$ is invertible, $\hat\xi = 0$, so
    $C\hat x = Cx_{ss} = r$, and $\varepsilon = 0$ gives $C'x = C\hat x = r$ at the
    equilibrium. Since $x(t)$ converges to the equilibrium value, $C'x(t) \to r$. -/)]
theorem tendsto_output_disturbanceRejection_of_isHurwitz {q : ℕ}
    (sys sys' : ContinuousLTI (Fin n) (Fin m) (Fin m) ℝ) (E E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix sys.A sys.B sys.C).det) (hK : IsHurwitz (sys.A + sys.B * K))
    (hq : q = m) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks sys.A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows sys.B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols sys.C 0)
    let Γ := (regMatrix sys.A sys.B sys.C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let N : Matrix (Fin m) (Fin m) ℝ := Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    let Mcl : Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ :=
      Matrix.fromBlocks sys'.A (sys'.B * Ke) (Le * sys'.C) (Ae + Be * Ke - Le * Ce)
    IsHurwitz (Ae - Le * Ce) → IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl) →
    ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      (sys'.withDisturbance E').IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x (Set.Ici 0) →
      ((⟨Ae, Be, Ce, 0⟩ : ContinuousLTI (Fin (n + q)) (Fin m) (Fin m) ℝ).observer Le).IsTrajectoryOn
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (sys'.C *ᵥ x t)) xe (Set.Ici 0) →
      Tendsto (fun t => sys'.C *ᵥ x t) atTop (𝓝 r) := by
  obtain ⟨A, B, C, D⟩ := sys
  obtain ⟨A', B', C', D'⟩ := sys'
  intro Ae Be Ce Γ Kd N Ke Mcl hLe hcl r d x xe hx hxe
  exact (disturbance_rejection A A' B B' C C' E E' K Le hPi hK hLe).2.2.2 hq hcl r d x xe hx hxe

/-! ### Discrete-time integral action (Theorem 19.6) -/

-- The integral-augmented pair is reachable iff (A, B) is and rank [A - I B; C 0] = n + p
/-- With `Ā_d = [A, 0; C, I]` and `B̄ = [B; 0]` (re-indexed to `Fin (n + p)`), the pair
`(Ā_d, B̄)` is reachable (`rank 𝒞(Ā_d, B̄) = n + p`, `controllabilityMatrix`) iff `(A, B)` is
reachable (`rank 𝒞(A, B) = n`) and `rank [A - I, B; C, 0] = n + p`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.6. -/
@[blueprint "thm:rank-controllabilityMatrix-dtIntegralAugmented-iff"
  (title := "Discrete-time integral action: reachability of the augmented pair")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let
    \[
    \bar A_d = \begin{bmatrix}A & 0\\ C & I\end{bmatrix}, \qquad
    \bar B = \begin{bmatrix}B\\ 0\end{bmatrix}
    \]
    be the matrices of the plant $x(k + 1) = Ax(k) + Bu(k)$ augmented with the discrete
    integrator $\sigma(k + 1) = \sigma(k) + Cx(k) - r$. Then, with $\mathcal{C}$ the
    controllability matrix (\cref{def:controllabilityMatrix}),
    \[
    \operatorname{rank}\mathcal{C}(\bar A_d, \bar B) = n + p
    \iff
    \operatorname{rank}\mathcal{C}(A, B) = n \text{ and }
    \operatorname{rank}\begin{bmatrix}A - I & B\\ C & 0\end{bmatrix} = n + p .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.6.
  -/)
  (proof := /-- Full rank of the controllability matrix is the PBH condition at every
    $\lambda \in \mathbb{C}$ (\cref{thm:controllableOn-iff-rank-ctrb},
    \cref{thm:controllableOn-iff-pbh-rank}). The PBH matrix of the augmented pair is
    $\left[\begin{smallmatrix}\lambda I - A & 0 & B\\ -C & (\lambda - 1)I &
    0\end{smallmatrix}\right]$. For $\lambda \ne 1$ the block $(\lambda - 1)I$ forces the second
    block of any left null vector to vanish, and the condition reduces to the PBH condition of
    $(A, B)$ at $\lambda$. For $\lambda = 1$ the matrix is
    $\left[\begin{smallmatrix}I - A & 0 & B\\ -C & 0 & 0\end{smallmatrix}\right]$, of rank
    equal to that of $\left[\begin{smallmatrix}A - I & B\\ C & 0\end{smallmatrix}\right]$; and
    this rank being $n + p$ implies the PBH condition of $(A, B)$ at $1$. -/)]
theorem rank_controllabilityMatrix_dtIntegralAugmented_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    let Abd : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 1)
    let Bbar : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    (controllabilityMatrix Abd Bbar).rank = n + p ↔
      (controllabilityMatrix A B).rank = n ∧ (Matrix.fromBlocks (A - 1) B C 0).rank = n + p :=
  (dt_integral_action_regulation A A B B C C (0 : Matrix (Fin n) (Fin 0) ℝ)).1

-- A Schur integral-action loop makes y(k) → r, for every plant
/-- Discrete-time integral action regulates any plant whose closed loop is Schur: for a plant
`(A, B, C, E)` (nominal or perturbed), `Ā_d = [A, 0; C, I]`, `B̄ = [B; 0]`, `Ē = [E; 0]`,
`R̄ = [0; -I]` and a gain `K̄` with `Ā_d + B̄K̄` Schur (`IsSchur`), every solution of the closed
loop `x̄(k + 1) = (Ā_d + B̄K̄)x̄(k) + Ēd + R̄r` with constant `r` and `d` has output
`y(k) = Cx(k) → r`, where `x(k)` is the first `n` components of `x̄(k)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.6. -/
@[blueprint "thm:tendsto-output-dtIntegralAction-of-isSchur"
  (title := "Discrete-time integral action: tracking")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $E \in \mathbb{R}^{n\times q}$ (the nominal plant or any
    perturbed plant $(A', B', C', E')$), and let
    \[
    \bar A_d = \begin{bmatrix}A & 0\\ C & I\end{bmatrix}, \quad
    \bar B = \begin{bmatrix}B\\ 0\end{bmatrix}, \quad
    \bar E = \begin{bmatrix}E\\ 0\end{bmatrix}, \quad
    \bar R = \begin{bmatrix}0\\ -I\end{bmatrix} .
    \]
    Let $\bar K \in \mathbb{R}^{m\times(n + p)}$ make $\bar A_d + \bar B\bar K$ Schur
    (\cref{def:stability-isSchur}), let $r \in \mathbb{R}^p$ and $d \in \mathbb{R}^q$, and let
    $\bar x = (x, \sigma) : \mathbb{N} \to \mathbb{R}^{n + p}$ satisfy, for all $k$,
    \[
    \bar x(k + 1) = (\bar A_d + \bar B\bar K)\bar x(k) + \bar Ed + \bar Rr .
    \]
    Then
    \[
    \lim_{k\to\infty} Cx(k) = r .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.6.
  -/)
  (proof := /-- Write $M = \bar A_d + \bar B\bar K$ and $f = \bar Ed + \bar Rr$. Since $M$ is
    Schur, $1$ is not an eigenvalue of $M$ (\cref{thm:isSchur-iff-forall-mem-spectrum}), so
    $I - M$ is invertible and $\bar x_{ss} = (I - M)^{-1}f$ is a fixed point,
    $M\bar x_{ss} + f = \bar x_{ss}$. By induction
    $\bar x(k) - \bar x_{ss} = M^k(\bar x(0) - \bar x_{ss})$, which tends to $0$
    (\cref{thm:isSchur-iff-tendsto-pow}), so $\bar x(k) \to \bar x_{ss}$. At the fixed point the
    last $p$ rows read $\sigma_{ss} = \sigma_{ss} + Cx_{ss} - r$, that is, $Cx_{ss} = r$; hence
    $Cx(k) \to Cx_{ss} = r$. -/)]
theorem tendsto_output_dtIntegralAction_of_isSchur {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) :
    let Abd : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 1)
    let Bbar : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    ∀ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsSchur (Abd + Bbar * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xb : ℕ → Fin (n + p) → ℝ),
        (∀ k, xb (k + 1) = (Abd + Bbar * Kb) *ᵥ xb k + Eb *ᵥ d + Rb *ᵥ r) →
        Tendsto (fun k => C *ᵥ (fun i => xb k (Fin.castAdd p i))) atTop (𝓝 r) :=
  (dt_integral_action_regulation A A B B C C E).2

end PartsC

end PartsC

section PartsD

open Matrix intervalIntegral Filter Topology
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsD

open Matrix intervalIntegral Filter Topology Polynomial VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix

variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 19 results, one theorem per part (exosystems and the Francis equations)

Each theorem below is one part of one of George's results above (the exosystem, Definition 19.6;
the Francis equations, Definition 19.7; regulation with an exosystem, Theorem 19.7), stated as he
states it and proved from it. The first two parts of Definition 19.6 (the classes `S_r`, `S_d`
are `exoClass S Q`, `exoClass S F`) are the definition of `exoClass` and get no theorem.

Conventions: the exosystem is `ẇ = Sw`, `w ∈ ℝˢ`, with solutions `w(t) = e^{St}w(0)`
(`NormedSpace.exp (t • S)`); the plant is `ẋ = Ax + Bu + Ed`, `y = Cx`, with input `(u, d)`
through `[B E]` (`Matrix.fromCols`, `Sum.elim`), and its solutions are the trajectories on
`[0, ∞)` (`ContinuousLTI.IsTrajectoryOn`); the Euclidean norm is `lpNorm ℝ 2 v`;
`Π(μ) = [A - μI, B; C, 0]` is taken over `ℂ` (`complexify`). -/

/-! ### Exosystems (Definition 19.6) -/

-- Constant signals are generated by S = 0
/-- The exosystem with `S = 0 ∈ ℝ^{p×p}` and output matrix `Q = I` generates exactly the constant
signals: `exoClass 0 1` is the set of `r : ℝ → ℝᵖ` with `r(t) = c` for all `t`, for some
`c ∈ ℝᵖ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.6. -/
@[blueprint "thm:exoClass-zero-one"
  (title := "Exosystems: constant signals")
  (latexEnv := "lemma")
  (statement := /-- Let $S = 0 \in \mathbb{R}^{p\times p}$ and $Q = I \in \mathbb{R}^{p\times p}$.
    The class of signals generated by the exosystem $\dot w = Sw$, $r = Qw$
    (\cref{def:exoClass}) is the set of constant signals:
    \[
    \bigl\{\, r : \mathbb{R} \to \mathbb{R}^p \bigm| \exists w_0 \in \mathbb{R}^p,\
    \forall t,\ r(t) = Qe^{St}w_0 \,\bigr\}
    = \bigl\{\, r \bigm| \exists c \in \mathbb{R}^p,\ \forall t \in \mathbb{R},\
    r(t) = c \,\bigr\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.6.
  -/)
  (proof := /-- For $S = 0$, $e^{St} = I$ for every $t$, so $Qe^{St}w_0 = w_0$: the generated
    signals are the constants $c = w_0$. -/)]
theorem exoClass_zero_one :
    exoClass (0 : Matrix (Fin p) (Fin p) ℝ) 1 = {r | ∃ c : Fin p → ℝ, ∀ t, r t = c} :=
  (exoClass_examples (0 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)
    (0 : Matrix (Fin 0) (Fin p) ℝ) 0).2.2.1

-- Sinusoids of frequency ω are generated by S = [0, ω; -ω, 0]
/-- The exosystem with `S = [0, ω; -ω, 0]` and output matrix `Q = [1, 0]` generates exactly the
sinusoids of frequency `ω`: `exoClass S Q` is the set of scalar signals `r` with
`r(t) = a cos ωt + b sin ωt` for all `t`, for some `a, b ∈ ℝ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.6. -/
@[blueprint "thm:exoClass-oscillator"
  (title := "Exosystems: sinusoids")
  (latexEnv := "lemma")
  (statement := /-- Let $\omega \in \mathbb{R}$,
    $S = \begin{bmatrix}0 & \omega\\ -\omega & 0\end{bmatrix}$ and
    $Q = \begin{bmatrix}1 & 0\end{bmatrix}$. The class of signals generated by the exosystem
    $\dot w = Sw$, $r = Qw$ (\cref{def:exoClass}) is the set of sinusoids of frequency $\omega$:
    \[
    \bigl\{\, r : \mathbb{R} \to \mathbb{R}^1 \bigm| \exists w_0 \in \mathbb{R}^2,\
    \forall t,\ r(t) = Qe^{St}w_0 \,\bigr\}
    = \bigl\{\, r \bigm| \exists a, b \in \mathbb{R},\ \forall t \in \mathbb{R},\
    r(t) = a\cos\omega t + b\sin\omega t \,\bigr\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.6.
  -/)
  (proof := /-- By \cref{thm:expm-rotation} with $\alpha = 0$, $\beta = -\omega$,
    \[
    e^{St} = \begin{bmatrix}\cos\omega t & \sin\omega t\\ -\sin\omega t & \cos\omega t
    \end{bmatrix},
    \]
    so $Qe^{St}w_0 = w_{0,1}\cos\omega t + w_{0,2}\sin\omega t$. Take $(a, b) = w_0$, and
    conversely $w_0 = (a, b)$. -/)]
theorem exoClass_oscillator (ω : ℝ) :
    exoClass (!![0, ω; -ω, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0] =
      {r | ∃ a b : ℝ, ∀ t, r t = ![a * Real.cos (ω * t) + b * Real.sin (ω * t)]} :=
  (exoClass_examples (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ)
    (0 : Matrix (Fin 0) (Fin 0) ℝ) ω).2.2.2.1

-- Polynomials of degree less than s are generated by a nilpotent Jordan block
/-- The exosystem whose `S ∈ ℝ^{s×s}` is a single nilpotent Jordan block (ones on the
superdiagonal, `S_{ij} = 1` iff `j = i + 1`), with output matrix `Q = e₁ᵀ = [1, 0, …, 0]`,
generates exactly the polynomials of degree less than `s`: `exoClass S Q` is the set of scalar
signals `r` with `r(t) = ∑ᵢ cᵢ tⁱ` (`i = 0, …, s - 1`) for all `t`, for some `c ∈ ℝˢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.6. -/
@[blueprint "thm:exoClass-shift"
  (title := "Exosystems: polynomials")
  (latexEnv := "lemma")
  (statement := /-- Let $s \in \mathbb{N}$, let $S \in \mathbb{R}^{s\times s}$ be the nilpotent
    Jordan block, $S_{ij} = 1$ if $j = i + 1$ and $S_{ij} = 0$ otherwise, and let
    $Q = e_1^{\mathsf{T}} = \begin{bmatrix}1 & 0 & \cdots & 0\end{bmatrix} \in
    \mathbb{R}^{1\times s}$. The class of signals generated by the exosystem $\dot w = Sw$,
    $r = Qw$ (\cref{def:exoClass}) is the set of polynomials of degree less than $s$:
    \[
    \bigl\{\, r : \mathbb{R} \to \mathbb{R}^1 \bigm| \exists w_0 \in \mathbb{R}^s,\
    \forall t,\ r(t) = Qe^{St}w_0 \,\bigr\}
    = \Bigl\{\, r \Bigm| \exists c \in \mathbb{R}^s,\ \forall t \in \mathbb{R},\
    r(t) = \sum_{i=0}^{s-1} c_i t^i \,\Bigr\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.6.
  -/)
  (proof := /-- By induction on $k$, $(S^k)_{ij} = 1$ if $j = i + k$ and $0$ otherwise. Summing
    the exponential series entrywise, the first row of $e^{St}$ is
    $\bigl(t^j/j!\bigr)_{j=0}^{s-1}$, so $Qe^{St}w_0 = \sum_j \frac{t^j}{j!}w_{0,j}$. Take
    $c_j = w_{0,j}/j!$, and conversely $w_{0,j} = j!\,c_j$. -/)]
theorem exoClass_shift {s : ℕ} :
    exoClass (Matrix.of fun i j : Fin s => if (j : ℕ) = i + 1 then (1 : ℝ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin s) => if (j : ℕ) = 0 then (1 : ℝ) else 0) =
      {r | ∃ c : Fin s → ℝ, ∀ t, r t = ![∑ i, c i * t ^ (i : ℕ)]} :=
  (exoClass_examples (0 : Matrix (Fin s) (Fin s) ℝ) (0 : Matrix (Fin 0) (Fin s) ℝ)
    (0 : Matrix (Fin 0) (Fin s) ℝ) 0).2.2.2.2

/-! ### The Francis equations (Definition 19.7) -/

-- For constant signals the Francis equations are the regulator equations
/-- The Francis equations `XS = AX + BU + EF`, `CX = Q` with `S = 0`, `s = p`, `Q = I`, `F = 0`
are the regulator equations: `(X, U)` solves them iff for every `r ∈ ℝᵖ`, `(x_ss, u_ss) =
(Xr, Ur)` solves the regulator equations in block form, `Π(Xr, Ur) = (0, r)` with
`Π = regMatrix A B C`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 19.7. -/
@[blueprint "thm:francis-equations-iff-regMatrix-mulVec-eq"
  (title := "Francis equations for constant signals")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $E \in \mathbb{R}^{n\times q}$, $X \in \mathbb{R}^{n\times p}$
    and $U \in \mathbb{R}^{m\times p}$. Then $(X, U)$ solves the \emph{Francis equations}
    $XS = AX + BU + EF$, $CX = Q$ for the exosystem $S = 0 \in \mathbb{R}^{p\times p}$,
    $Q = I \in \mathbb{R}^{p\times p}$, $F = 0 \in \mathbb{R}^{q\times p}$, that is,
    \[
    X \cdot 0 = AX + BU + E \cdot 0 \quad\text{and}\quad CX = I ,
    \]
    if and only if for every $r \in \mathbb{R}^p$ the pair $(x_{ss}, u_{ss}) = (Xr, Ur)$ solves
    the regulator equations in block form,
    \[
    \Pi\begin{bmatrix}Xr\\ Ur\end{bmatrix} = \begin{bmatrix}0\\ r\end{bmatrix},
    \qquad \Pi = \begin{bmatrix}A & B\\ C & 0\end{bmatrix}
    \quad\text{(\cref{def:regMatrix})}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~19.7.
  -/)
  (proof := /-- The block form $\Pi(x, u) = (0, r)$ is $Ax + Bu = 0$, $Cx = r$. If $AX + BU = 0$
    and $CX = I$, then $AXr + BUr = 0$ and $CXr = r$ for every $r$. Conversely, applying the
    equations to the standard basis vectors $r = e_j$ gives the columns of $AX + BU = 0$ and of
    $CX = I$. -/)]
theorem francis_equations_iff_regMatrix_mulVec_eq {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (U : Matrix (Fin m) (Fin p) ℝ) :
    (X * (0 : Matrix (Fin p) (Fin p) ℝ) = A * X + B * U + E * (0 : Matrix (Fin q) (Fin p) ℝ) ∧
        C * X = 1) ↔
      ∀ r : Fin p → ℝ,
        regMatrix A B C *ᵥ Sum.elim (X *ᵥ r) (U *ᵥ r) = Sum.elim (0 : Fin n → ℝ) r :=
  (francis_equations_iff A B C E X U).trans
    (forall_congr' fun r => regMatrix_eq_iff A B C r (X *ᵥ r) (U *ᵥ r))

/-! ### Regulation with an exosystem (Theorem 19.7) -/

-- A Francis solution and a stabilizing gain drive x - Xw to zero exponentially
/-- If `(X, U)` solves the first Francis equation `XS = AX + BU + EF` and `A + BK` is Hurwitz
(`IsHurwitz`), then with the exosystem state `w(t) = e^{St}w₀` and the controller `u = K(x - Xw) +
Uw`, every plant solution `x` of `ẋ = Ax + Bu + Ed`, `d = Fw`, on `[0, ∞)`
(`ContinuousLTI.IsTrajectoryOn`, input `(u, d)` through `[B E]`) has `‖x(t) - Xw(t)‖₂ ≤ c e^{-αt}`
for all `t ≥ 0`, for some `c` and some `α > 0`. George's statement also assumes `CX = Q`, which this
part does not use; it is dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.7. -/
@[blueprint "thm:francis-state-error-exp-bound"
  (title := "Regulation with an exosystem: the state follows Xw")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $E \in \mathbb{R}^{n\times q}$, $S \in \mathbb{R}^{s\times s}$, $F \in \mathbb{R}^{q\times s}$,
    $X \in \mathbb{R}^{n\times s}$, $U \in \mathbb{R}^{m\times s}$ and
    $K \in \mathbb{R}^{m\times n}$, with
    \[
    XS = AX + BU + EF
    \]
    and $A + BK$ Hurwitz (\cref{def:stability-isHurwitz}). Let $w_0 \in \mathbb{R}^s$ and
    $w(t) = e^{St}w_0$, and let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution on
    $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) of
    \[
    \dot x = Ax + Bu + Ed, \qquad u = K(x - Xw) + Uw, \qquad d = Fw .
    \]
    Then there are $c \in \mathbb{R}$ and $\alpha > 0$ with
    $\lVert x(t) - Xw(t)\rVert_2 \le c\,e^{-\alpha t}$ for every $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.7.
  -/)
  (proof := /-- Let $\xi = x - Xw$. Since $\dot w = Sw$,
    $\dot\xi = Ax + B\bigl(K\xi + Uw\bigr) + EFw - XSw = (A + BK)\xi + (AX + BU + EF - XS)w
    = (A + BK)\xi$ on $[0, \infty)$. As $A + BK$ is Hurwitz, every solution of
    $\dot\xi = (A + BK)\xi$ decays exponentially. -/)]
theorem francis_state_error_exp_bound {q s : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) Y ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (S : Matrix (Fin s) (Fin s) ℝ)
    (F : Matrix (Fin q) (Fin s) ℝ) (X : Matrix (Fin n) (Fin s) ℝ) (U : Matrix (Fin m) (Fin s) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hXS : X * S = sys.A * X + sys.B * U + E * F)
    (hK : IsHurwitz (sys.A + sys.B * K)) (w₀ : Fin s → ℝ) (x : ℝ → Fin n → ℝ) :
    let w : ℝ → Fin s → ℝ := fun t => NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀
    (sys.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ (x t - X *ᵥ w t) + U *ᵥ w t) (F *ᵥ w t)) x (Set.Ici 0) →
      ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
        lpNorm ℝ 2 (x t - X *ᵥ w t) ≤ c * Real.exp (-α * t) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro w hx
  exact ((francis_regulation (p := 0) A B E S).1 0 0 F X U K hXS (Matrix.zero_mul X) hK w₀ x
    hx).1

-- A Francis solution and a stabilizing gain drive the tracking error to zero exponentially
/-- If `(X, U)` solves the Francis equations `XS = AX + BU + EF`, `CX = Q` and `A + BK` is Hurwitz
(`IsHurwitz`), then with the exosystem state `w(t) = e^{St}w₀`, the reference `r = Qw` and the
controller `u = K(x - Xw) + Uw`, every plant solution `x` of `ẋ = Ax + Bu + Ed`, `d = Fw`, on `[0,
∞)` (`ContinuousLTI.IsTrajectoryOn`, input `(u, d)` through `[B E]`) has tracking error `‖Cx(t) -
Qw(t)‖₂ ≤ c e^{-αt}` for all `t ≥ 0`, for some `c` and some `α > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.7. -/
@[blueprint "thm:francis-tracking-error-exp-bound"
  (title := "Regulation with an exosystem: the tracking error decays")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $E \in \mathbb{R}^{n\times q}$, $S \in \mathbb{R}^{s\times s}$, $C \in \mathbb{R}^{p\times n}$,
    $Q \in \mathbb{R}^{p\times s}$, $F \in \mathbb{R}^{q\times s}$,
    $X \in \mathbb{R}^{n\times s}$, $U \in \mathbb{R}^{m\times s}$ and
    $K \in \mathbb{R}^{m\times n}$. Suppose $(X, U)$ solves the Francis equations
    \[
    XS = AX + BU + EF, \qquad CX = Q ,
    \]
    and $A + BK$ is Hurwitz (\cref{def:stability-isHurwitz}). Let $w_0 \in \mathbb{R}^s$ and
    $w(t) = e^{St}w_0$, and let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution on
    $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) of
    \[
    \dot x = Ax + Bu + Ed, \qquad u = K(x - Xw) + Uw, \qquad d = Fw .
    \]
    Then there are $c \in \mathbb{R}$ and $\alpha > 0$ such that the tracking error
    $e(t) = y(t) - r(t) = Cx(t) - Qw(t)$ satisfies
    $\lVert e(t)\rVert_2 \le c\,e^{-\alpha t}$ for every $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.7.
  -/)
  (proof := /-- Let $\xi = x - Xw$. As in \cref{thm:francis-state-error-exp-bound},
    $\dot\xi = (A + BK)\xi$ on $[0, \infty)$, and
    $e = Cx - Qw = C\xi + (CX - Q)w = C\xi$. As $A + BK$ is Hurwitz, $C\xi$ decays
    exponentially. -/)]
theorem francis_tracking_error_exp_bound {q s : ℕ}
    (sys : ContinuousLTI (Fin n) (Fin m) (Fin p) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (S : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin p) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ)
    (X : Matrix (Fin n) (Fin s) ℝ) (U : Matrix (Fin m) (Fin s) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hXS : X * S = sys.A * X + sys.B * U + E * F) (hCX : sys.C * X = Q)
    (hK : IsHurwitz (sys.A + sys.B * K))
    (w₀ : Fin s → ℝ) (x : ℝ → Fin n → ℝ) :
    let w : ℝ → Fin s → ℝ := fun t => NormedSpace.exp ((t : ℝ) • S) *ᵥ w₀
    (sys.withDisturbance E).IsTrajectoryOn
        (fun t => Sum.elim (K *ᵥ (x t - X *ᵥ w t) + U *ᵥ w t) (F *ᵥ w t)) x (Set.Ici 0) →
      ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
        lpNorm ℝ 2 (sys.C *ᵥ x t - Q *ᵥ w t) ≤ c * Real.exp (-α * t) := by
  obtain ⟨A, B, C, D⟩ := sys
  intro w hx
  exact ((francis_regulation A B E S).1 C Q F X U K hXS hCX hK w₀ x hx).2

-- Unique solvability of the Francis equations
/-- For a square plant (`p = m`, `C ∈ ℝ^{m×n}`), the Francis equations `XS = AX + BU + EF`,
`CX = Q` have a unique solution `(X, U)` for every `Q ∈ ℝ^{m×s}` and every `F ∈ ℝ^{q×s}` iff
`Π(μ) = [A - μI, B; C, 0]` is invertible (`IsUnit` of its determinant, over `ℂ`) for every
eigenvalue `μ ∈ σ(S)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 19.7. -/
@[blueprint "thm:francis-existsUnique-iff-isUnit-det"
  (title := "Unique solvability of the Francis equations")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $E \in \mathbb{R}^{n\times q}$, $S \in \mathbb{R}^{s\times s}$ and
    $C \in \mathbb{R}^{m\times n}$ (so $p = m$). The Francis equations
    \[
    XS = AX + BU + EF, \qquad CX = Q
    \]
    have a unique solution $(X, U) \in \mathbb{R}^{n\times s}\times\mathbb{R}^{m\times s}$ for
    every $Q \in \mathbb{R}^{m\times s}$ and every $F \in \mathbb{R}^{q\times s}$ if and only if
    \[
    \Pi(\mu) = \begin{bmatrix}A - \mu I & B\\ C & 0\end{bmatrix} \in
    \mathbb{C}^{(n+m)\times(n+m)}
    \]
    is invertible for every eigenvalue $\mu \in \sigma(S)$, the matrices read as complex ones
    (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~19.7.
  -/)
  (proof := /-- The map $\mathcal L(X, U) = (XS - AX - BU, CX)$ is linear on a space of
    dimension $(n + m)s$ into itself, and the equations read $\mathcal L(X, U) = (EF, Q)$; so
    they are uniquely solvable for every right-hand side iff $\mathcal L$ is injective.

    ($\Leftarrow$) If $\mathcal L(X, U) = 0$, then for every eigenvalue $\mu$ of $S$ and every
    $v$ with $(S - \mu I)^k v = 0$, induction on $k$ gives $Xv = 0$, $Uv = 0$: from
    $X(S - \mu I)v = 0$ we get $\Pi(\mu)(Xv, Uv) = 0$, and $\Pi(\mu)$ is invertible. The
    generalized eigenspaces of $S$ span $\mathbb{C}^s$, so $X = 0$ and $U = 0$.

    ($\Rightarrow$) If $\Pi(\mu)(\xi, \upsilon) = 0$ with $(\xi, \upsilon) \ne 0$ and $\eta$ is a
    left eigenvector of $S$ for $\mu$, then $(\xi\eta^{\mathsf{T}}, \upsilon\eta^{\mathsf{T}})$
    is a nonzero complex solution of $\mathcal L(X, U) = 0$; its real or its imaginary part is a
    nonzero real one, so $\mathcal L$ is not injective. -/)]
theorem francis_existsUnique_iff_isUnit_det {q s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (S : Matrix (Fin s) (Fin s) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (Q : Matrix (Fin m) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ),
      ∃! XU : Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ,
        XU.1 * S = A * XU.1 + B * XU.2 + E * F ∧ C * XU.1 = Q) ↔
      ∀ μ ∈ spectrum ℂ (complexify S),
        IsUnit (Matrix.fromBlocks (complexify A - μ • 1) (complexify B) (complexify C) 0).det :=
  (francis_regulation (p := 0) A B E S).2 C

end PartsD

end PartsD

end LinearSystems
