/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Observers
public import ControlLib.Analysis.SLemma
public import Architect

/-!
# Finite-horizon linear quadratic regulation

Chapter 20 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the discrete-time finite-horizon LQR problem, its cost and value function; dynamic programming
and the Bellman equation; minimization of a quadratic; the backward Riccati recursion and the
optimal feedback gain; the Joseph form; time-varying data; tracking.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `OptimalControl/Riccati.lean` -/

section S30

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `riccatiStep A B Q R P`: one step of the discrete-time Riccati recursion,
`Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA`. The inverse is Mathlib's `Matrix` inverse, which is the zero
matrix when `R + BᵀPB` is singular; the theorems only use the step when `R + BᵀPB > 0`. It is a
plain matrix function of `P`, so it applies to singular `P` (for example `P = Q_f = 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2. -/
@[blueprint "def:riccatiStep"
  (title := "Riccati step")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q, P \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$. One \emph{step of the
    Riccati recursion} maps $P$ to
    \[
    Q + A^{\mathsf{T}} PA - A^{\mathsf{T}} PB\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}
    B^{\mathsf{T}} PA \in \mathbb{R}^{n\times n} .
    \]
    The inverse is taken to be $0$ when $R + B^{\mathsf{T}} PB$ is singular; the results only
    use the step when $R + B^{\mathsf{T}} PB > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2.
  -/)]
noncomputable def riccatiStep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A

/-- `riccatiSeq A B Q R Qf N t`: the backward Riccati recursion `P_t` over the horizon `N`,
`P_N = Q_f` and `P_t = Q_t + A_tᵀP_{t+1}A_t - A_tᵀP_{t+1}B_t(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`
(`riccatiStep`) for `t = N - 1, …, 0`. The data are time-indexed, so the time-varying recursion
of Theorem 20.3 is the same object; the book's constant data are `fun _ => A`, …. The value
`Q_f` for `t > N` is a convention, never used (the theorems take `t ≤ N`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2. -/
@[blueprint "def:riccatiSeq"
  (title := "Backward Riccati recursion")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t \in \mathbb{R}^{n\times n}$ and $R_t \in \mathbb{R}^{m\times m}$ for $t \in \mathbb{N}$,
    $Q_f \in \mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$. The \emph{backward Riccati
    recursion} is the sequence $P_t \in \mathbb{R}^{n\times n}$ given by $P_t = Q_f$ for
    $t \ge N$ and, for $t = N - 1, \dots, 0$, by one Riccati step (\cref{def:riccatiStep})
    from $P_{t+1}$:
    \[
    P_t = Q_t + A_t^{\mathsf{T}} P_{t+1}A_t - A_t^{\mathsf{T}} P_{t+1}B_t\bigl(R_t +
    B_t^{\mathsf{T}} P_{t+1}B_t\bigr)^{-1}B_t^{\mathsf{T}} P_{t+1}A_t .
    \]
    In particular $P_N = Q_f$. With constant data $A_t = A$, $B_t = B$, $Q_t = Q$, $R_t = R$
    this is the recursion
    $P_t = Q + A^{\mathsf{T}} P_{t+1}A - A^{\mathsf{T}} P_{t+1}B(R + B^{\mathsf{T}}
    P_{t+1}B)^{-1}B^{\mathsf{T}} P_{t+1}A$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2.
  -/)]
noncomputable def riccatiSeq (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if t < N then riccatiStep (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1)) else Qf
termination_by N - t

end S30

/-! ## From `OptimalControl/LQRFinite.lean` -/

section S31

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `lqrCost Q R Qf t N x u`: the LQR cost-to-go from time `t` over the horizon `N` of a state
sequence `x` and an input sequence `u`,
`J_t(x, u) = ∑_{j=t}^{N-1} (x(j)ᵀQ_j x(j) + u(j)ᵀR_j u(j)) + x(N)ᵀQ_f x(N)`.
The weights are time-indexed (`Q R : ℕ → Matrix`), so the time-varying cost of Theorem 20.3 is
the same object; the book's constant weights are `fun _ => Q`, `fun _ => R`. With `t = 0` and
constant weights this is the LQR cost `J(U)` of the finite-horizon LQR problem, where `x` is
the state sequence generated from `x(0) = x₀` by `U = (u(0), …, u(N-1))`; the optimal cost `J⋆`
is the value `lqrValue … N 0 x₀`. Signals are `ℕ`-indexed sequences, of which only the values
at `t, …, N` (inputs at `t, …, N - 1`) enter. The book's standing hypotheses (`N ≥ 1`,
`Q, Q_f ≥ 0`, `R > 0`) are not part of the definition; the theorems assume them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 20.1. -/
@[blueprint "def:lqrCost"
  (title := "Finite-horizon LQR cost")
  (statement := /-- Let $Q_j \in \mathbb{R}^{n\times n}$ and $R_j \in \mathbb{R}^{m\times m}$
    for $j \in \mathbb{N}$, $Q_f \in \mathbb{R}^{n\times n}$, $t, N \in \mathbb{N}$, and let
    $x : \mathbb{N} \to \mathbb{R}^n$ and $u : \mathbb{N} \to \mathbb{R}^m$ be sequences. The
    \emph{LQR cost-to-go} from time $t$ over the horizon $N$ is
    \[
    J_t(x, u) = \sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Q_j x(j) + u(j)^{\mathsf{T}} R_j u(j)\bigr)
    + x(N)^{\mathsf{T}} Q_f x(N) .
    \]
    For constant weights $Q_j = Q$, $R_j = R$ with $Q = Q^{\mathsf{T}} \ge 0$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$, $R = R^{\mathsf{T}} > 0$, a horizon $N \ge 1$, $t = 0$ and
    $x(0) = x_0, x(1), \dots, x(N)$ the states generated by the input sequence
    $U = (u(0), \dots, u(N-1))$, this is the \emph{LQR cost}
    \[
    J(U) = \sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    + x(N)^{\mathsf{T}} Q_fx(N) .
    \]
    The \emph{finite-horizon LQR problem} is to find the input sequence that minimizes $J(U)$;
    its least value, the \emph{optimal cost} $J^\star$, is the value $V_0(x_0)$
    (\cref{def:lqrValue}). Only the values of $x$ at $t, \dots, N$ and of $u$ at
    $t, \dots, N-1$ enter.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~20.1.
  -/)]
def lqrCost (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (t N : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q j *ᵥ x j) + u j ⬝ᵥ (R j *ᵥ u j))) + x N ⬝ᵥ (Qf *ᵥ x N)

/-- `lqrValue A B Q R Qf N t z`: the value function `V_t(z)`, the infimum of the LQR cost-to-go
`J_t(x, u)` (`lqrCost`) over all state and input sequences with `x(t) = z` and
`x(j + 1) = A_j x(j) + B_j u(j)` for `j = t, …, N - 1`. The infimum is `sInf` of the set of
attainable costs; it is meaningful for `t ≤ N` and nonnegative weights, when the set is nonempty
and bounded below by `0`. The data are time-indexed; the book's constant data are
`fun _ => A`, …, and the optimal cost `J⋆` of the finite-horizon LQR problem is
`lqrValue … N 0 x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 20.2. -/
@[blueprint "def:lqrValue"
  (title := "Value function")
  (statement := /-- Let $A_j \in \mathbb{R}^{n\times n}$, $B_j \in \mathbb{R}^{n\times m}$,
    $Q_j \in \mathbb{R}^{n\times n}$ and $R_j \in \mathbb{R}^{m\times m}$ for $j \in \mathbb{N}$,
    $Q_f \in \mathbb{R}^{n\times n}$, $N, t \in \mathbb{N}$ and $z \in \mathbb{R}^n$. The
    \emph{value function} at time $t$ is the least LQR cost-to-go (\cref{def:lqrCost}) from
    state $z$ at time $t$,
    \[
    V_t(z) = \inf\bigl\{\, J_t(x, u) \;:\; x(t) = z,\ x(j+1) = A_j x(j) + B_j u(j)
    \text{ for } j = t, \dots, N-1 \,\bigr\},
    \]
    the infimum over all sequences $x : \mathbb{N} \to \mathbb{R}^n$,
    $u : \mathbb{N} \to \mathbb{R}^m$. For $t \le N$ and nonnegative weights the set is nonempty
    and bounded below by $0$. With constant data $A_j = A$, $B_j = B$, $Q_j = Q$, $R_j = R$ this
    is
    \[
    V_t(z) = \inf_{u(t), \dots, u(N-1)}\ \sum_{j=t}^{N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) +
    u(j)^{\mathsf{T}} Ru(j)\bigr) + x(N)^{\mathsf{T}} Q_fx(N)
    \]
    subject to $x(t) = z$ and $x(j+1) = Ax(j) + Bu(j)$ for $j = t, \dots, N-1$, and the optimal
    cost of the finite-horizon LQR problem is $J^\star = V_0(x_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~20.2.
  -/)]
noncomputable def lqrValue (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N t : ℕ) (z : Fin n → ℝ) : ℝ :=
  sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
    (∀ j ∈ Finset.Ico t N, x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) ∧ c = lqrCost Q R Qf t N x u}

/-- `lqrGain A B R P`: the LQR gain `K = -(R + BᵀPB)⁻¹BᵀPA` computed from the next Riccati
matrix `P = P_{t+1}`; the optimal input of the finite-horizon LQR problem is `u(t) = K_t x(t)`
with `K_t = lqrGain A B R P_{t+1}`. The inverse is Mathlib's `Matrix` inverse (zero when
`R + BᵀPB` is singular; the theorems only use the gain when `R + BᵀPB > 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2. -/
@[blueprint "def:lqrGain"
  (title := "LQR gain")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $R \in \mathbb{R}^{m\times m}$ and $P \in \mathbb{R}^{n\times n}$. The \emph{LQR gain} is
    \[
    K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA \in \mathbb{R}^{m\times n} ,
    \]
    the inverse taken to be $0$ when $R + B^{\mathsf{T}} PB$ is singular. With
    $P = P_{t+1}$ from the backward Riccati recursion (\cref{def:riccatiSeq}) this is the gain
    $K_t$ of the optimal feedback $u^\star(t) = K_t x(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2.
  -/)]
noncomputable def lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A)

/-- Helper (no book label, l20:thm:riccati): moving a matrix across the dot product. -/
lemma lqr_dot_mulVec_left {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) (a : Fin l → ℝ)
    (w : Fin k → ℝ) : (G *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (Gᵀ *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_comm a, ← dotProduct_mulVec, dotProduct_comm]

/-- Helper (no book label, l20:thm:riccati): a bilinear form with both arguments mapped. -/
lemma lqr_bil {k l l' : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin l') ℝ) (a : Fin l → ℝ) (b : Fin l' → ℝ) :
    (G *ᵥ a) ⬝ᵥ (M *ᵥ (H *ᵥ b)) = a ⬝ᵥ ((Gᵀ * M * H) *ᵥ b) := by
  rw [lqr_dot_mulVec_left, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l20:thm:riccati): swapping the arguments of a bilinear form. -/
lemma lqr_dot_swap {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (a : Fin k → ℝ) (b : Fin l → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (Mᵀ *ᵥ a) := by
  rw [dotProduct_comm, lqr_dot_mulVec_left]

/-- Helper (no book label, l20:thm:riccati): expanding a quadratic form of a sum of images. -/
lemma lqr_qf_add {k l l' : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : Mᵀ = M)
    (G : Matrix (Fin k) (Fin l) ℝ) (H : Matrix (Fin k) (Fin l') ℝ) (a : Fin l → ℝ)
    (b : Fin l' → ℝ) :
    (G *ᵥ a + H *ᵥ b) ⬝ᵥ (M *ᵥ (G *ᵥ a + H *ᵥ b)) =
      a ⬝ᵥ ((Gᵀ * M * G) *ᵥ a) + 2 * (a ⬝ᵥ ((Gᵀ * M * H) *ᵥ b)) +
        b ⬝ᵥ ((Hᵀ * M * H) *ᵥ b) := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, lqr_bil, lqr_bil, lqr_bil,
    lqr_bil, lqr_dot_swap (Hᵀ * M * G) b a]
  simp only [transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  ring

/-- Helper (no book label, l20:thm:riccati, l20:pro:joseph): with `S = R + BᵀPB` invertible and
`K = lqrGain A B R P`, `SK = -BᵀPA` and the two equivalent forms of the Riccati step. -/
lemma riccatiStep_eq_gain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hS : IsUnit (R + Bᵀ * P * B).det) :
    (R + Bᵀ * P * B) * lqrGain A B R P = -(Bᵀ * P * A) ∧
    riccatiStep A B Q R P = Q + Aᵀ * P * (A + B * lqrGain A B R P) ∧
    riccatiStep A B Q R P = Q + (lqrGain A B R P)ᵀ * R * lqrGain A B R P +
      (A + B * lqrGain A B R P)ᵀ * P * (A + B * lqrGain A B R P) := by
  set S := R + Bᵀ * P * B with hSdef
  set K := lqrGain A B R P with hK
  have hSK : S * K = -(Bᵀ * P * A) := by
    rw [hK, lqrGain, Matrix.mul_neg, hSdef]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hS, Matrix.one_mul]
  have hJ1 : riccatiStep A B Q R P = Q + Aᵀ * P * (A + B * K) := by
    rw [riccatiStep, hK, lqrGain]
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    abel
  refine ⟨hSK, hJ1, ?_⟩
  have h0 : R * K + Bᵀ * P * (A + B * K) = 0 := by
    have : R * K + Bᵀ * P * (A + B * K) = S * K + Bᵀ * P * A := by
      simp only [hSdef, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [this, hSK, neg_add_cancel]
  have e : Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K) =
      Q + Aᵀ * P * (A + B * K) + Kᵀ * (R * K + Bᵀ * P * (A + B * K)) := by
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e, h0, Matrix.mul_zero, add_zero, hJ1]

/-- Helper (no book label, l20:thm:riccati): completing the square in one step of the LQR
recursion: `xᵀQx + uᵀRu + (Ax + Bu)ᵀP(Ax + Bu) = xᵀP⁺x + (u - Kx)ᵀS(u - Kx)` with
`P⁺ = riccatiStep A B Q R P`, `S = R + BᵀPB`, `K = lqrGain A B R P`. -/
lemma lqr_step_identity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hR : Rᵀ = R) (hP : Pᵀ = P) (hS : IsUnit (R + Bᵀ * P * B).det) (x : Fin n → ℝ)
    (u : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) +
        (u - lqrGain A B R P *ᵥ x) ⬝ᵥ ((R + Bᵀ * P * B) *ᵥ (u - lqrGain A B R P *ᵥ x)) := by
  obtain ⟨hSK, -, hJ2⟩ := riccatiStep_eq_gain A B Q R P hS
  set K := lqrGain A B R P with hK
  set F := A + B * K with hF
  obtain ⟨v, rfl⟩ : ∃ v, u = K *ᵥ x + v := ⟨u - K *ᵥ x, by abel⟩
  have hAx : A *ᵥ x + B *ᵥ (K *ᵥ x + v) = F *ᵥ x + B *ᵥ v := by
    rw [hF, mulVec_add, add_mulVec, mulVec_mulVec]; abel
  have hX : Kᵀ * R + Fᵀ * (P * B) = 0 := by
    have h0 : R * K + Bᵀ * P * F = 0 := by
      have : R * K + Bᵀ * P * F = (R + Bᵀ * P * B) * K + Bᵀ * P * A := by
        simp only [hF, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      rw [this, hSK, neg_add_cancel]
    have := congrArg transpose h0
    simp only [transpose_add, transpose_mul, transpose_transpose, hR, hP, transpose_zero,
      Matrix.mul_assoc] at this
    exact this
  have e1 := lqr_qf_add R hR K 1 x v
  have e2 := lqr_qf_add P hP F B x v
  rw [one_mulVec] at e1
  rw [hAx, e1, e2, add_sub_cancel_left, hJ2]
  have e5 : x ⬝ᵥ ((Kᵀ * R) *ᵥ v) + x ⬝ᵥ ((Fᵀ * (P * B)) *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hX, zero_mulVec, dotProduct_zero]
  simp only [add_mulVec, dotProduct_add, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc] at e5 ⊢
  linear_combination 2 * e5

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): the terminal value `P_N = Q_f`. -/
lemma riccatiSeq_self : riccatiSeq A B Q R Qf N N = Qf := by
  rw [riccatiSeq]; simp
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): one backward step of the Riccati recursion. -/
lemma riccatiSeq_of_lt {t : ℕ} (ht : t < N) :
    riccatiSeq A B Q R Qf N t =
      riccatiStep (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1)) := by
  rw [riccatiSeq]; simp [ht]
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): a real positive semidefinite matrix is symmetric. -/
lemma lqr_transpose_of_psd {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef) :
    Mᵀ = M :=
  (conjTranspose_eq_transpose_of_trivial M).symm.trans h.1
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): congruence preserves positive semidefiniteness. -/
lemma lqr_psd_conj {k l : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef)
    (G : Matrix (Fin k) (Fin l) ℝ) : (Gᵀ * M * G).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same G
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): `wᵀSw ≥ 0` for positive definite `S`. -/
lemma lqr_res_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (w : Fin k → ℝ) :
    0 ≤ w ⬝ᵥ (S *ᵥ w) := by
  simpa using hS.posSemidef.dotProduct_mulVec_nonneg w
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): `wᵀSw = 0` iff `w = 0`, for positive definite `S`. -/
lemma lqr_res_eq_zero {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (w : Fin k → ℝ) :
    w ⬝ᵥ (S *ᵥ w) = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hw
  have := hS.dotProduct_mulVec_pos hw
  simp only [star_trivial] at this
  linarith
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- With `Q_t ≥ 0`, `R_t > 0` for every `t` and `Q_f ≥ 0`, every Riccati matrix `P_t`,
`t ≤ N` (`riccatiSeq`), is symmetric positive semidefinite. The book states it for constant
data; it holds for time-varying data.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2 and Theorem 20.3. -/
@[blueprint "thm:riccatiSeq-posSemidef"
  (title := "The Riccati matrices are positive semidefinite")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t = Q_t^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R_t = R_t^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ for every $t \in \mathbb{N}$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$, and let
    $P_t$ be the backward Riccati recursion (\cref{def:riccatiSeq}). Then for every $t \le N$,
    \[
    P_t = P_t^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2 and Theorem~20.3.
  -/)
  (proof := /-- Backward induction on $t$. At $t = N$, $P_N = Q_f \ge 0$. If
    $P_{t+1} \ge 0$ and $t < N$, then $S_t = R_t + B_t^{\mathsf{T}} P_{t+1}B_t > 0$ is
    invertible, and with $K_t$ the gain of \cref{def:lqrGain} the recursion can be written
    \[
    P_t = Q_t + K_t^{\mathsf{T}} R_tK_t + (A_t + B_tK_t)^{\mathsf{T}} P_{t+1}(A_t + B_tK_t) ,
    \]
    a sum of three positive semidefinite matrices. -/)]
lemma riccatiSeq_posSemidef (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) : ∀ t ≤ N, (riccatiSeq A B Q R Qf N t).PosSemidef := by
  suffices h : ∀ k t, t + k = N → (riccatiSeq A B Q R Qf N t).PosSemidef from
    fun t ht => h (N - t) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    obtain rfl : t = N := by omega
    rw [riccatiSeq_self]; exact hQf
  | succ k ih =>
    intro t ht
    have hP1 := ih (t + 1) (by omega)
    have hS : (R t + (B t)ᵀ * riccatiSeq A B Q R Qf N (t + 1) * B t).PosDef :=
      (hR t).add_posSemidef (lqr_psd_conj hP1 _)
    rw [riccatiSeq_of_lt A B Q R Qf N (by omega : t < N),
      (riccatiStep_eq_gain _ _ (Q t) _ _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')).2.2]
    exact ((hQ t).add (lqr_psd_conj (hR t).posSemidef _)).add (lqr_psd_conj hP1 _)
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- With `Q_t ≥ 0`, `R_t > 0` for every `t` and `Q_f ≥ 0`, the matrix `R_t + B_tᵀP_{t+1}B_t`
is positive definite for every `t < N`, so the inverse in the Riccati recursion (`riccatiSeq`)
and in the gain `K_t` (`lqrGain`) exists: `P_t` and `K_t` are well defined. The book states it
for constant data; it holds for time-varying data.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2 and Theorem 20.3. -/
@[blueprint "thm:riccatiSeq-gain-posDef"
  (title := "The Riccati recursion is well defined")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t = Q_t^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R_t = R_t^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ for every $t \in \mathbb{N}$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$, and let
    $P_t$ be the backward Riccati recursion (\cref{def:riccatiSeq}). Then for every $t < N$,
    \[
    R_t + B_t^{\mathsf{T}} P_{t+1}B_t > 0 .
    \]
    In particular the inverses in $P_t$ and in the gain $K_t$ (\cref{def:lqrGain}) exist.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2 and Theorem~20.3.
  -/)
  (proof := /-- By \cref{thm:riccatiSeq-posSemidef}, $P_{t+1} \ge 0$, so
    $w^{\mathsf{T}}(R_t + B_t^{\mathsf{T}} P_{t+1}B_t)w = w^{\mathsf{T}} R_tw +
    (B_tw)^{\mathsf{T}} P_{t+1}(B_tw) \ge w^{\mathsf{T}} R_tw > 0$ for $w \ne 0$. -/)]
lemma riccatiSeq_gain_posDef (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t < N) :
    (R t + (B t)ᵀ * riccatiSeq A B Q R Qf N (t + 1) * B t).PosDef :=
  (hR t).add_posSemidef (lqr_psd_conj (riccatiSeq_posSemidef hQ hR hQf (t + 1) ht) _)
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- Helper (no book label, l20:thm:riccati): peeling the first stage off the cost-to-go. -/
lemma lqrCost_succ {t : ℕ} (ht : t < N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    lqrCost Q R Qf t N x u =
      x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t) + lqrCost Q R Qf (t + 1) N x u := by
  unfold lqrCost; rw [Finset.sum_eq_sum_Ico_succ_bot ht]; ring
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- Helper (no book label, l20:thm:riccati): the cost-to-go of any trajectory is
`x(t)ᵀP_t x(t) + ∑_{j=t}^{N-1} (u(j) - K_j x(j))ᵀS_j(u(j) - K_j x(j))`. -/
lemma lqrCost_eq_riccati (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) :
    lqrCost Q R Qf t N x u = x t ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j) ⬝ᵥ
          ((R j + (B j)ᵀ * riccatiSeq A B Q R Qf N (j + 1) * B j) *ᵥ
            (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j)) := by
  suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) →
      lqrCost Q R Qf t N x u = x t ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j) ⬝ᵥ
          ((R j + (B j)ᵀ * riccatiSeq A B Q R Qf N (j + 1) * B j) *ᵥ
            (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j)) from
    h (N - t) t (by omega) hx
  intro k
  induction k with
  | zero =>
    intro t ht _
    obtain rfl : t = N := by omega
    simp [lqrCost, riccatiSeq_self]
  | succ k ih =>
    intro t ht hx
    have htN : t < N := by omega
    have hP1 := riccatiSeq_posSemidef (A := A) (B := B) hQ hR hQf (t + 1) htN
    have hS := riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf htN
    have e := lqr_step_identity (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1))
      (lqr_transpose_of_psd (hR t).posSemidef) (lqr_transpose_of_psd hP1)
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') (x t) (u t)
    rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
      hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN,
      riccatiSeq_of_lt A B Q R Qf N htN]
    linear_combination e
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- Helper (no book label, l20:thm:riccati): a trajectory of `x(j + 1) = f_j(x(j))`, `j ≥ t`, from
`x(t) = z` exists. -/
lemma lqr_traj_exists (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℕ) (z : Fin n → ℝ) :
    ∃ x : ℕ → Fin n → ℝ, x t = z ∧ ∀ j, t ≤ j → x (j + 1) = f j (x j) := by
  let y : ℕ → Fin n → ℝ := fun k => Nat.rec (motive := fun _ => Fin n → ℝ) z
    (fun k yk => f (t + k) yk) k
  refine ⟨fun j => y (j - t), by simp [y], fun j hj => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = t + k := ⟨j - t, by omega⟩
  simp only [show t + k + 1 - t = k + 1 by omega, show t + k - t = k by omega, y]
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- Helper (no book label, l20:thm:riccati): the closed-loop trajectory `u(j) = K_j x(j)` from
`x(t) = z` exists. -/
lemma lqr_feedback_traj (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (z : Fin n → ℝ) :
    ∃ x : ℕ → Fin n → ℝ, x t = z ∧
      ∀ j, t ≤ j → x (j + 1) = A j *ᵥ x j + B j *ᵥ (K j *ᵥ x j) :=
  lqr_traj_exists (fun j v => A j *ᵥ v + B j *ᵥ (K j *ᵥ v)) t z
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- With `Q_t ≥ 0`, `R_t > 0` for every `t` and `Q_f ≥ 0`, the value function is the quadratic
form of the Riccati matrix: `V_t(z) = zᵀP_t z` (`lqrValue`, `riccatiSeq`) for every `t ≤ N`
and every `z`. At `t = 0` this is the optimal cost `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`. The book states it
for constant data; it holds for time-varying data.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2 and Theorem 20.3. -/
@[blueprint "thm:lqrValue-eq-riccati"
  (title := "The value function is quadratic")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t = Q_t^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R_t = R_t^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ for every $t \in \mathbb{N}$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$, let $V_t$
    be the value function (\cref{def:lqrValue}) and $P_t$ the backward Riccati recursion
    (\cref{def:riccatiSeq}) of these data over the horizon $N$. Then for every $t \le N$ and
    every $z \in \mathbb{R}^n$,
    \[
    V_t(z) = z^{\mathsf{T}} P_tz .
    \]
    In particular the optimal cost is $J^\star = V_0(x_0) = x_0^{\mathsf{T}} P_0x_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2 and Theorem~20.3.
  -/)
  (proof := /-- Let $S_j = R_j + B_j^{\mathsf{T}} P_{j+1}B_j > 0$
    (\cref{thm:riccatiSeq-gain-posDef}) and $K_j$ the gain (\cref{def:lqrGain}). Completing the
    square one stage at a time (backward induction, using $P_{j+1}$ and $R_j$ symmetric), every
    trajectory $x(j+1) = A_jx(j) + B_ju(j)$, $t \le j < N$, has LQR cost-to-go
    (\cref{def:lqrCost})
    \[
    J_t(x, u) = x(t)^{\mathsf{T}} P_tx(t) + \sum_{j=t}^{N-1}\bigl(u(j) - K_jx(j)\bigr)^{\mathsf{T}}
    S_j\bigl(u(j) - K_jx(j)\bigr) .
    \]
    The sum is nonnegative, so every trajectory from $x(t) = z$ costs at least
    $z^{\mathsf{T}} P_tz$; the closed-loop trajectory $u(j) = K_jx(j)$ from $z$ makes the sum
    vanish. So $z^{\mathsf{T}} P_tz$ is the least element of the set of costs, hence its
    infimum. -/)]
lemma lqrValue_eq_riccati (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (z : Fin n → ℝ) :
    lqrValue A B Q R Qf N t z = z ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ z) := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj A B
      (fun j => lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1))) t z
    refine ⟨x, _, hx0, fun j hj => hx j (Finset.mem_Ico.mp hj).1, ?_⟩
    rw [lqrCost_eq_riccati hQ hR hQf ht x _ (fun j h1 _ => hx j h1), hx0]
    simp
  · rintro c ⟨x, u, hx0, hx, rfl⟩
    rw [lqrCost_eq_riccati hQ hR hQf ht x u
      (fun j h1 h2 => hx j (Finset.mem_Ico.mpr ⟨h1, h2⟩)), hx0]
    have := Finset.sum_nonneg (s := Finset.Ico t N) (fun j hj =>
      lqr_res_nonneg (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf (Finset.mem_Ico.mp hj).2)
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j))
    linarith
end

section
variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)
variable {A B Q R Qf N}

/-- With `Q_t ≥ 0`, `R_t > 0` for every `t` and `Q_f ≥ 0`, a trajectory `(x, u)` of
`x(j + 1) = A_j x(j) + B_j u(j)`, `t ≤ j < N`, attains the value `V_t(x(t))` (its cost-to-go
`lqrCost` equals `lqrValue`) iff it uses the optimal feedback `u(j) = K_j x(j)` for
`t ≤ j < N`, `K_j = lqrGain A_j B_j R_j P_{j+1}`. At `t = 0` this says the unique optimal input
sequence from `x₀` is `u⋆(t) = K_t x(t)`. The book states it for constant data; it holds for
time-varying data.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.2 and Theorem 20.3. -/
@[blueprint "thm:lqrCost-eq-value-iff"
  (title := "The optimal input is the Riccati feedback")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t = Q_t^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R_t = R_t^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ for every $t \in \mathbb{N}$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$; let $J_t$
    be the LQR cost-to-go (\cref{def:lqrCost}), $V_t$ the value function (\cref{def:lqrValue})
    and $P_t$ the backward Riccati recursion (\cref{def:riccatiSeq}) of these data over the
    horizon $N$, and $K_j = -(R_j + B_j^{\mathsf{T}} P_{j+1}B_j)^{-1}B_j^{\mathsf{T}}
    P_{j+1}A_j$ (\cref{def:lqrGain}). Let $t \le N$ and let $x : \mathbb{N} \to \mathbb{R}^n$,
    $u : \mathbb{N} \to \mathbb{R}^m$ satisfy $x(j+1) = A_jx(j) + B_ju(j)$ for $t \le j < N$.
    Then
    \[
    J_t(x, u) = V_t\bigl(x(t)\bigr) \iff u(j) = K_jx(j) \text{ for every } t \le j < N .
    \]
    In particular, at $t = 0$ the unique optimal input sequence from $x(0) = x_0$ is the
    linear time-varying state feedback $u^\star(t) = K_tx(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.2 and Theorem~20.3.
  -/)
  (proof := /-- By the completed-square identity in the proof of
    \cref{thm:lqrValue-eq-riccati} and $V_t(x(t)) = x(t)^{\mathsf{T}} P_tx(t)$,
    \[
    J_t(x, u) - V_t\bigl(x(t)\bigr) = \sum_{j=t}^{N-1}\bigl(u(j) - K_jx(j)\bigr)^{\mathsf{T}}
    S_j\bigl(u(j) - K_jx(j)\bigr), \qquad S_j = R_j + B_j^{\mathsf{T}} P_{j+1}B_j .
    \]
    Each term is nonnegative, so the sum vanishes if and only if every term does; since
    $S_j > 0$ (\cref{thm:riccatiSeq-gain-posDef}), the $j$-th term vanishes if and only if
    $u(j) = K_jx(j)$. -/)]
lemma lqrCost_eq_value_iff (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) :
    lqrCost Q R Qf t N x u = lqrValue A B Q R Qf N t (x t) ↔
      ∀ j, t ≤ j → j < N →
        u j = lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j := by
  rw [lqrCost_eq_riccati hQ hR hQf ht x u hx, lqrValue_eq_riccati hQ hR hQf ht, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      lqr_res_nonneg
        (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf (Finset.mem_Ico.mp hj).2) _)]
  refine ⟨fun h j h1 h2 => ?_, fun h j hj => ?_⟩
  · have := (lqr_res_eq_zero (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf h2) _).mp
      (h j (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    exact sub_eq_zero.mp this
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [← h j h1 h2, sub_self]
    simp
end

/-- `l20:def:lqr` The finite-horizon LQR problem: for the input sequence `U = (u(0), …, u(N-1))`
and the resulting states `x(0) = x₀, …, x(N)`, the LQR cost is
`J(U) = ∑_{t=0}^{N-1} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)`, and the optimal cost `J⋆` is its
least value over `U`.
DECISION: `J(U)` is the approved `lqrCost (fun _ => Q) (fun _ => R) Q_f 0 N x u` of the trajectory
`(x, u)`; `J⋆` is the approved `lqrValue … N 0 x₀` (an infimum: existence and uniqueness of the
minimizer are l20:thm:riccati); "the minimizing sequence `u⋆`" and "optimal cost" are names; the
definition's hypotheses (`N ≥ 1`, `Q, Q_f ≥ 0`, `R > 0`) are carried, though the identities do not
need them. -/
private theorem lqr_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 0 x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u} := by
  refine ⟨fun x u => by simp only [lqrCost, Finset.range_eq_Ico], ?_⟩
  unfold lqrValue
  simp only [Finset.mem_Ico, zero_le, true_and]

/-- `l20:def:value` The value function `V_t(z)`, for `t = 0, …, N` and `z ∈ ℝⁿ`: the infimum,
over `u(t), …, u(N - 1)`, of `∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)` subject to
`x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for `j = t, …, N - 1`.
DECISION: `V_t` is the approved `lqrValue` at constant data; stated as its unfolding for
`t ≤ N`. -/
private theorem lqrValue_const_eq_sInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N t : ℕ) (_ht : t ≤ N)
    (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
          x N ⬝ᵥ (Qf *ᵥ x N)} := by
  unfold lqrValue lqrCost
  simp only [Finset.mem_Ico, and_imp]

/-- `l20:thm:bellman` Principle of optimality (Bellman equation): for every `z` and every
`t = N - 1, …, 0`, `V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))`, with `V_N(z) = zᵀQ_f z`;
an input sequence from `(t, z)` attains `V_t(z)` iff `u(t)` attains the infimum and
`u(t + 1), …, u(N - 1)` attain `V_{t+1}(x(t + 1))` from `x(t + 1) = Az + Bu(t)`.
DECISION: the standing weights hypotheses (`Q, Q_f ≥ 0`, `R > 0`) are assumed; the infimum over
`w` is `⨅ w`; "attains" means the cost of the trajectory equals the value (resp. the expression at
`u(t)` equals the infimum); trajectories from `(t, z)` follow the standing convention. -/
private theorem lqrValue_bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    (∀ z, V N z = z ⬝ᵥ (Qf *ᵥ z)) ∧
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) +
      ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
    (∀ t < N, ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      x t = z → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = V t z ↔
        (u t ⬝ᵥ (R *ᵥ u t) + V (t + 1) (A *ᵥ z + B *ᵥ u t) =
            ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
        lqrCost (fun _ => Q) (fun _ => R) Qf (t + 1) N x u = V (t + 1) (x (t + 1)))) := by
  intro V
  set P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N with hPdef
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ' hR' hQf ht z
  have key : ∀ t < N, ∀ z w, w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w) =
      z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (w - lqrGain A B R (P (t + 1)) *ᵥ z) ⬝ᵥ
          ((R + Bᵀ * P (t + 1) * B) *ᵥ (w - lqrGain A B R (P (t + 1)) *ᵥ z)) := by
    intro t ht z w
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    have e := lqr_step_identity A B Q R (P (t + 1)) (lqr_transpose_of_psd hR.posSemidef)
      (lqr_transpose_of_psd (riccatiSeq_posSemidef hQ' hR' hQf (t + 1) ht))
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') z w
    have hP : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
    rw [hval (t + 1) ht, hP]
    linear_combination e
  have hinf : ∀ t < N, ∀ z, (⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) =
      z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) := by
    intro t ht z
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    simp_rw [key t ht z]
    apply le_antisymm
    · refine (ciInf_le ⟨z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z), ?_⟩
        (lqrGain A B R (P (t + 1)) *ᵥ z)).trans ?_
      · rintro c ⟨w, rfl⟩
        have := lqr_res_nonneg hS (w - lqrGain A B R (P (t + 1)) *ᵥ z)
        dsimp only
        linarith
      · simp
    · exact le_ciInf fun w => by
        have := lqr_res_nonneg hS (w - lqrGain A B R (P (t + 1)) *ᵥ z)
        linarith
  refine ⟨fun z => by rw [hval N le_rfl, hPdef, riccatiSeq_self], fun t ht z => ?_,
    fun t ht z x u hx0 hx => ?_⟩
  · rw [hinf t ht z, hval t ht.le]; ring
  · have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    have c0 := lqrCost_eq_riccati hQ' hR' hQf ht.le x u hx
    have c1 := lqrCost_eq_riccati hQ' hR' hQf (Nat.succ_le_of_lt ht) x u
      (fun j hj hj' => hx j (by omega) hj')
    rw [Finset.sum_eq_sum_Ico_succ_bot ht, hx0] at c0
    have k1 := key t ht z (u t)
    have hr := lqr_res_nonneg hS (u t - lqrGain A B R (P (t + 1)) *ᵥ z)
    have hsum := Finset.sum_nonneg (s := Finset.Ico (t + 1) N) (fun j hj =>
      lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf
        (Finset.mem_Ico.mp hj).2)
        (u j - lqrGain A B R (P (j + 1)) *ᵥ x j))
    rw [hinf t ht z, k1, hval t ht.le, hval (t + 1) ht, c0, c1]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      linarith

/-- `l20:lem:quadmin` Minimizing a quadratic: for `S = Sᵀ > 0`, `b ∈ ℝᵐ`, `c ∈ ℝ`, the function
`f(w) = wᵀSw + 2bᵀw + c` has the unique minimizer `w⋆ = -S⁻¹b`, with minimum value
`f(w⋆) = c - bᵀS⁻¹b`. -/
private theorem quadratic_min_posDef (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) (b : Fin m → ℝ)
    (c : ℝ) :
    let f : (Fin m → ℝ) → ℝ := fun w => w ⬝ᵥ (S *ᵥ w) + 2 * (b ⬝ᵥ w) + c
    let wstar : Fin m → ℝ := -(S⁻¹ *ᵥ b)
    (∀ w, f wstar ≤ f w) ∧ (∀ w, f w = f wstar → w = wstar) ∧
    f wstar = c - b ⬝ᵥ (S⁻¹ *ᵥ b) := by
  intro f wstar
  have hSt : Sᵀ = S := lqr_transpose_of_psd hS.posSemidef
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSw : S *ᵥ wstar = -b := by
    simp only [wstar, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h3 : wstar ⬝ᵥ (S *ᵥ wstar) = -(b ⬝ᵥ wstar) := by
    rw [hSw, dotProduct_neg, dotProduct_comm]
  have key : ∀ w, f w = f wstar + (w - wstar) ⬝ᵥ (S *ᵥ (w - wstar)) := by
    intro w
    have h1 : wstar ⬝ᵥ (S *ᵥ w) = -(b ⬝ᵥ w) := by
      rw [lqr_dot_swap, hSt, hSw, dotProduct_neg, dotProduct_comm]
    have h2 : w ⬝ᵥ (S *ᵥ wstar) = -(b ⬝ᵥ w) := by
      rw [hSw, dotProduct_neg, dotProduct_comm]
    simp only [f]
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2, h3]
    ring
  refine ⟨fun w => by linarith [key w, lqr_res_nonneg hS (w - wstar)], fun w hw => ?_, ?_⟩
  · have := (lqr_res_eq_zero hS (w - wstar)).mp (by linarith [key w])
    exact sub_eq_zero.mp this
  · simp only [f]
    rw [h3]
    simp only [wstar, dotProduct_neg]
    ring

/-- `l20:thm:riccati` Finite-horizon LQR solution: with `P_N = Q_f` and the backward Riccati
recursion `P_t = Q + AᵀP_{t+1}A - AᵀP_{t+1}B(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, each `P_t` is well
defined, symmetric and positive semidefinite, and `V_t(z) = zᵀP_t z` for all `z` and
`t = 0, …, N`; with `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, the unique optimal input sequence is
`u⋆(t) = K_t x(t)`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: `P_t` is the approved `riccatiSeq` and `K_t` the approved `lqrGain A B R P_{t+1}`; "well
defined" is `R + BᵀP_{t+1}B > 0` (so the inverse exists) for `t < N`; "symmetric and positive
semidefinite" is `PosSemidef`; "unique optimal input" is the standing reading (an optimal
trajectory from `x₀` exists, and a trajectory is optimal iff `u(t) = K_t x(t)` for `t < N`). -/
private theorem lqr_riccati_solution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    P N = Qf ∧
    (∀ t < N, P t = Q + Aᵀ * P (t + 1) * A -
      Aᵀ * P (t + 1) * B * (R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A) ∧
    (∀ t < N, (R + Bᵀ * P (t + 1) * B).PosDef) ∧
    (∀ t ≤ N, (P t).PosSemidef) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro P K V
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ' hR' hQf ht z
  refine ⟨riccatiSeq_self _ _ _ _ _ _, fun t ht => ?_, fun t ht =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht,
    riccatiSeq_posSemidef hQ' hR' hQf, hval, fun t _ => rfl, ?_, ?_, hval 0 (Nat.zero_le N) x₀⟩
  · change riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t = _
    rw [riccatiSeq_of_lt _ _ _ _ _ N ht]
    rfl
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B) K 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff hQ' hR' hQf (Nat.zero_le N) x _
      (fun j _ _ => hx j (Nat.zero_le j))).mpr (fun j _ _ => rfl)
  · intro x u hx0 hx
    rw [← hx0]
    have := lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf (Nat.zero_le N)
      x u (fun j _ hj => hx j hj)
    simpa only [zero_le, true_implies] using this

/-- `l20:pro:joseph` Equivalent forms of the recursion: with `K_t` as in l20:thm:riccati,
`P_t = Q + AᵀP_{t+1}(A + BK_t) = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)`.
DECISION: under the hypotheses of l20:thm:riccati ("with `K_t` as in"), for `t = 0, …, N - 1`. -/
theorem riccatiSeq_joseph (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ t < N,
      P t = Q + Aᵀ * P (t + 1) * (A + B * K t) ∧
      P t = Q + (K t)ᵀ * R * K t + (A + B * K t)ᵀ * P (t + 1) * (A + B * K t) := by
  intro P K t ht
  have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
    (fun _ => hR) hQf ht
  obtain ⟨-, e1, e2⟩ := riccatiStep_eq_gain A B Q R (P (t + 1))
    (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hP : P t = riccatiStep A B Q R (P (t + 1)) :=
    riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
  exact ⟨hP.trans e1, hP.trans e2⟩

/-- `l20:thm:ltv` Time-varying LQR: for `x(t + 1) = A_t x(t) + B_t u(t)` with cost
`∑_{t=0}^{N-1} (x(t)ᵀQ_t x(t) + u(t)ᵀR_t u(t)) + x(N)ᵀQ_f x(N)`, `Q_t = Q_tᵀ ≥ 0`,
`R_t = R_tᵀ > 0` for every `t`, `Q_f = Q_fᵀ ≥ 0`, the value functions are `V_t(z) = zᵀP_t z` with
`P_N = Q_f` and `P_t = Q_t + A_tᵀP_{t+1}A_t - A_tᵀP_{t+1}B_t(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`;
the unique optimal input is `u⋆(t) = K_t x(t)` with
`K_t = -(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: the same approved definitions as l20:thm:riccati with time-indexed data; the hypotheses on
`Q_t`, `R_t` are for every `t` (only `t < N` matter); the horizon is `N ≥ 1` (standing); "unique
optimal input" is the standing reading. -/
theorem lqr_riccati_solution_ltv (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : Fin n → ℝ) :
    let P := riccatiSeq A B Q R Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain (A t) (B t) (R t) (P (t + 1))
    let V := lqrValue A B Q R Qf N
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost Q R Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) +
          x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    P N = Qf ∧
    (∀ t < N, P t = Q t + (A t)ᵀ * P (t + 1) * A t -
      (A t)ᵀ * P (t + 1) * B t * (R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧ lqrCost Q R Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (lqrCost Q R Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro P K V
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ hR hQf ht z
  refine ⟨fun x u => by simp only [lqrCost, Finset.range_eq_Ico], riccatiSeq_self A B Q R Qf N,
    fun t ht => ?_, hval, fun t _ => rfl, ?_, ?_, hval 0 (Nat.zero_le N) x₀⟩
  · change riccatiSeq A B Q R Qf N t = _
    rw [riccatiSeq_of_lt A B Q R Qf N ht]
    rfl
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj A B K 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff hQ hR hQf (Nat.zero_le N) x _
      (fun j _ _ => hx j (Nat.zero_le j))).mpr (fun j _ _ => rfl)
  · intro x u hx0 hx
    rw [← hx0]
    have := lqrCost_eq_value_iff hQ hR hQf (Nat.zero_le N) x u (fun j _ hj => hx j hj)
    simpa only [zero_le, true_implies] using this

/-- The LQR tracking problem: given desired states `x̄_0, …, x̄_N` and desired inputs
`ū_0, …, ū_{N-1}` (the sequences `xb`, `ub`), minimize the tracking cost
`J(U) = ∑_{t=0}^{N-1} ((x(t) - x̄_t)ᵀQ(x(t) - x̄_t) + (u(t) - ū_t)ᵀR(u(t) - ū_t))
+ (x(N) - x̄_N)ᵀQ_f(x(N) - x̄_N)` subject to `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`. There is no
separate definition: the tracking cost is the LQR cost `lqrCost` (constant weights, start time
`0`) of the deviations `x - x̄`, `u - ū`, and this lemma writes it out. The optimal tracking cost
is the infimum of that cost over the trajectories from `x₀` (see `lqr_tracking_value_eq`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 20.3. -/
@[blueprint "thm:lqrCost-tracking-eq"
  (title := "Tracking problem")
  (latexEnv := "definition")
  (statement := /-- Let $Q, Q_f \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and
    $N \in \mathbb{N}$. Given desired state and input sequences
    $\bar x : \mathbb{N} \to \mathbb{R}^n$ and $\bar u : \mathbb{N} \to \mathbb{R}^m$ (of which
    $\bar x_0, \dots, \bar x_N$ and $\bar u_0, \dots, \bar u_{N-1}$ enter), the \emph{LQR
    tracking problem} is to minimize, over the inputs $U = (u(0), \dots, u(N-1))$ and subject to
    $x(t+1) = Ax(t) + Bu(t)$ and $x(0) = x_0$, the tracking cost $J(U) = J_0(x - \bar x,
    u - \bar u)$, where $J_0$ is the LQR cost of the constant weights $Q, R$, $Q_f$
    (\cref{def:lqrCost}). Written out, for all sequences $x : \mathbb{N} \to \mathbb{R}^n$ and
    $u : \mathbb{N} \to \mathbb{R}^m$,
    \[
    \begin{aligned}
    J_0(x - \bar x, u - \bar u) = {}&\sum_{t=0}^{N-1}\Bigl((x(t) - \bar x_t)^{\mathsf{T}}
    Q(x(t) - \bar x_t) + (u(t) - \bar u_t)^{\mathsf{T}} R(u(t) - \bar u_t)\Bigr)\\
    &+ (x(N) - \bar x_N)^{\mathsf{T}} Q_f(x(N) - \bar x_N) .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~20.3.
  -/)]
theorem lqrCost_tracking_eq (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (xb x : ℕ → Fin n → ℝ) (ub u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) =
      (∑ t ∈ Finset.range N, ((x t - xb t) ⬝ᵥ (Q *ᵥ (x t - xb t)) +
        (u t - ub t) ⬝ᵥ (R *ᵥ (u t - ub t)))) + (x N - xb N) ⬝ᵥ (Qf *ᵥ (x N - xb N)) := by
  simp only [lqrCost, Finset.range_eq_Ico, Pi.sub_apply]

/-- Helper (no book label, l20:thm:tracking): completing the square in one step of the tracking
recursion, with the affine value `zᵀP z + 2qᵀz + r` at the next step. -/
lemma lqr_track_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P' Pt : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (g κ : Fin m → ℝ)
    (q' qt : Fin n → ℝ) (r' rt : ℝ) (x xb : Fin n → ℝ) (u ub : Fin m → ℝ)
    (hQ : Qᵀ = Q) (hR : Rᵀ = R) (hP : P'ᵀ = P') (hS : S = R + Bᵀ * P' * B)
    (hdet : IsUnit S.det) (hK : K = lqrGain A B R P') (hg : g = Bᵀ *ᵥ q' - R *ᵥ ub)
    (hκ : κ = -(S⁻¹ *ᵥ g)) (hPt : Pt = riccatiStep A B Q R P')
    (hqt : qt = -(Q *ᵥ xb) + (A + B * K)ᵀ *ᵥ q' - Kᵀ *ᵥ (R *ᵥ ub))
    (hrt : rt = xb ⬝ᵥ (Q *ᵥ xb) + ub ⬝ᵥ (R *ᵥ ub) + r' - g ⬝ᵥ (S⁻¹ *ᵥ g)) :
    (x - xb) ⬝ᵥ (Q *ᵥ (x - xb)) + (u - ub) ⬝ᵥ (R *ᵥ (u - ub)) +
      ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u)) + 2 * (q' ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + r') =
    x ⬝ᵥ (Pt *ᵥ x) + 2 * (qt ⬝ᵥ x) + rt + (u - K *ᵥ x - κ) ⬝ᵥ (S *ᵥ (u - K *ᵥ x - κ)) := by
  have e := lqr_step_identity A B Q R P' hR hP (hS ▸ hdet) x u
  rw [← hK, ← hS, ← hPt] at e
  have hSs : Sᵀ = S := by
    rw [hS]
    simp only [transpose_add, transpose_mul, transpose_transpose, hR, hP, Matrix.mul_assoc]
  have hSκ : S *ᵥ κ = -g := by
    rw [hκ, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have E1 : ∀ w : Fin m → ℝ, (w - κ) ⬝ᵥ (S *ᵥ (w - κ)) = w ⬝ᵥ (S *ᵥ w) + 2 * (g ⬝ᵥ w) +
      g ⬝ᵥ (S⁻¹ *ᵥ g) := by
    intro w
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hSκ, lqr_dot_swap S κ w, hSs,
      hSκ, hκ]
    simp only [dotProduct_neg, neg_dotProduct, neg_neg]
    rw [dotProduct_comm w g, dotProduct_comm (S⁻¹ *ᵥ g) g]
    ring
  have L1 : (x - xb) ⬝ᵥ (Q *ᵥ (x - xb)) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * (xb ⬝ᵥ (Q *ᵥ x)) + xb ⬝ᵥ (Q *ᵥ xb) := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, lqr_dot_swap Q x xb, hQ]
    ring
  have L2 : (u - ub) ⬝ᵥ (R *ᵥ (u - ub)) =
      u ⬝ᵥ (R *ᵥ u) - 2 * (ub ⬝ᵥ (R *ᵥ u)) + ub ⬝ᵥ (R *ᵥ ub) := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, lqr_dot_swap R u ub, hR]
    ring
  have L3 : q' ⬝ᵥ (A *ᵥ x + B *ᵥ u) = q' ⬝ᵥ (A *ᵥ x) + q' ⬝ᵥ (B *ᵥ u) := dotProduct_add _ _ _
  have L4 : g ⬝ᵥ (u - K *ᵥ x) = q' ⬝ᵥ (B *ᵥ u) - ub ⬝ᵥ (R *ᵥ u) - q' ⬝ᵥ (B *ᵥ (K *ᵥ x)) +
      ub ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
    rw [hg]
    simp only [dotProduct_sub, sub_dotProduct, lqr_dot_mulVec_left, transpose_transpose, hR]
    ring
  have L5 : qt ⬝ᵥ x = -(xb ⬝ᵥ (Q *ᵥ x)) + q' ⬝ᵥ (A *ᵥ x) + q' ⬝ᵥ (B *ᵥ (K *ᵥ x)) -
      ub ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
    rw [hqt]
    simp only [sub_dotProduct, add_dotProduct, neg_dotProduct, lqr_dot_mulVec_left,
      transpose_transpose, hQ, hR, add_mulVec, ← mulVec_mulVec, dotProduct_add]
    ring
  rw [hrt]
  linear_combination e + L1 + L2 + 2 * L3 - 2 * L5 - E1 (u - K *ᵥ x) - 2 * L4

/-- `l20:thm:tracking` LQR tracking: the value functions of the tracking problem are
`V_t(z) = zᵀP_t z + 2q_tᵀz + r_t`, with `P_t`, `K_t` those of l20:thm:riccati and, with
`S_t = R + BᵀP_{t+1}B`, `q_N = -Q_f x̄_N`, `r_N = x̄_Nᵀ Q_f x̄_N`, and for `t = N - 1, …, 0`
`q_t = -Qx̄_t + (A + BK_t)ᵀq_{t+1} - K_tᵀRū_t`,
`r_t = x̄_tᵀQx̄_t + ū_tᵀRū_t + r_{t+1} - g_tᵀS_t⁻¹g_t`, `g_t = Bᵀq_{t+1} - Rū_t`; the unique optimal
input is `u(t) = K_t x(t) + κ_t`, `κ_t = -S_t⁻¹g_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀ + 2q_0ᵀx₀ + r_0`.
DECISION: the tracking value function `V_t(z)` is the infimum of the tracking cost-to-go from
`(t, z)` (written out with `lqrCost` of the deviations); `q`, `r` are any sequences satisfying the
recursion (they are then unique); the hypotheses of l20:thm:riccati are assumed; "unique optimal
input" is the standing reading. -/
private theorem lqr_tracking (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let κ : ℕ → Fin m → ℝ := fun t => -((S t)⁻¹ *ᵥ g t)
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀ ↔
        ∀ t < N, u t = K t *ᵥ x t + κ t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) + 2 * (q 0 ⬝ᵥ x₀) + r 0 := by
  intro P K S g κ V hqN hrN hq hr
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hSpd : ∀ t < N, (S t).PosDef := fun t ht =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
  have hQs := lqr_transpose_of_psd hQ
  have hRs := lqr_transpose_of_psd hR.posSemidef
  have hQfs := lqr_transpose_of_psd hQf
  have hcost : ∀ t ≤ N, ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub) =
        x t ⬝ᵥ (P t *ᵥ x t) + 2 * (q t ⬝ᵥ x t) + r t +
          ∑ j ∈ Finset.Ico t N, (u j - K j *ᵥ x j - κ j) ⬝ᵥ (S j *ᵥ (u j - K j *ᵥ x j - κ j)) := by
    intro t ht x u hx
    suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub) =
          x t ⬝ᵥ (P t *ᵥ x t) + 2 * (q t ⬝ᵥ x t) + r t +
            ∑ j ∈ Finset.Ico t N, (u j - K j *ᵥ x j - κ j) ⬝ᵥ
              (S j *ᵥ (u j - K j *ᵥ x j - κ j)) from h (N - t) t (by omega) hx
    intro k
    induction k with
    | zero =>
      intro t ht _
      obtain rfl : t = N := by omega
      have hPN : P t = Qf := riccatiSeq_self _ _ _ _ _ _
      simp only [lqrCost, Finset.Ico_self, Finset.sum_empty, zero_add, add_zero, Pi.sub_apply]
      rw [hPN, hqN, hrN, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        lqr_dot_swap Qf (x t) (xb t), hQfs, neg_dotProduct, lqr_dot_mulVec_left, hQfs]
      ring
    | succ k ih =>
      intro t ht hx
      have htN : t < N := by omega
      have hP1 : (P (t + 1)).PosSemidef :=
        riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf (t + 1) htN
      have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
        riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N htN
      have e := lqr_track_step A B Q R (P (t + 1)) (P t) (K t) (S t) (g t) (κ t) (q (t + 1)) (q t)
        (r (t + 1)) (r t) (x t) (xb t) (u t) (ub t) hQs hRs (lqr_transpose_of_psd hP1) rfl
        (isUnit_iff_ne_zero.mpr (hSpd t htN).det_pos.ne') rfl rfl rfl hPt (hq t htN) (hr t htN)
      rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
        hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN]
      simp only [Pi.sub_apply]
      linear_combination e
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t := by
    intro t ht z
    change sInf _ = _
    apply IsLeast.csInf_eq
    constructor
    · obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun j v => A *ᵥ v + B *ᵥ (K j *ᵥ v + κ j)) t z
      refine ⟨x, fun j => K j *ᵥ x j + κ j, hx0, fun j h1 _ => hx j h1, ?_⟩
      rw [hcost t ht x _ (fun j h1 _ => hx j h1), hx0]
      simp
    · rintro c ⟨x, u, hx0, hx, rfl⟩
      rw [hcost t ht x u hx, hx0]
      have := Finset.sum_nonneg (s := Finset.Ico t N) (fun j hj =>
        lqr_res_nonneg (hSpd j (Finset.mem_Ico.mp hj).2) (u j - K j *ᵥ x j - κ j))
      linarith
  refine ⟨hval, ?_, fun x u hx0 hx => ?_, hval 0 (Nat.zero_le N) x₀⟩
  · obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun j v => A *ᵥ v + B *ᵥ (K j *ᵥ v + κ j)) 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j + κ j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [hval 0 (Nat.zero_le N), hcost 0 (Nat.zero_le N) x _ (fun j h1 _ => hx j h1), hx0]
    simp
  · rw [hval 0 (Nat.zero_le N), hcost 0 (Nat.zero_le N) x u (fun j _ hj => hx j hj), hx0,
      add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
        lqr_res_nonneg (hSpd j (Finset.mem_Ico.mp hj).2) _)]
    refine ⟨fun h t ht => ?_, fun h j hj => ?_⟩
    · have := (lqr_res_eq_zero (hSpd t ht) _).mp (h t (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩))
      rw [sub_sub, sub_eq_zero] at this
      exact this
    · rw [h j (Finset.mem_Ico.mp hj).2]
      simp

end S31

/-! ## From `LinearSystemsBook/Ch20.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics
open scoped Matrix
variable {n m p : ℕ}
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l20:def:lqr` The finite-horizon LQR problem: for the input sequence `U = (u(0), …, u(N-1))`
and the resulting states `x(0) = x₀, …, x(N)`, the LQR cost is
`J(U) = ∑_{t=0}^{N-1} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)`, and the optimal cost `J⋆` is its
least value over `U`.
DECISION: `J(U)` is the approved `lqrCost (fun _ => Q) (fun _ => R) Q_f 0 N x u` of the trajectory
`(x, u)`; `J⋆` is the approved `lqrValue … N 0 x₀` (an infimum: existence and uniqueness of the
minimizer are l20:thm:riccati); "the minimizing sequence `u⋆`" and "optimal cost" are names; the
definition's hypotheses (`N ≥ 1`, `Q, Q_f ≥ 0`, `R > 0`) are carried, though the identities do not
need them. -/
private theorem lqr_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 0 x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u} :=
  LinearSystems.lqr_problem_spec A B Q Qf R N _hN _hQ _hQf _hR x₀

/-- `l20:def:value` The value function `V_t(z)`, for `t = 0, …, N` and `z ∈ ℝⁿ`: the infimum,
over `u(t), …, u(N - 1)`, of `∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)` subject to
`x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for `j = t, …, N - 1`.
DECISION: `V_t` is the approved `lqrValue` at constant data; stated as its unfolding for
`t ≤ N`. -/
private theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N t : ℕ) (_ht : t ≤ N)
    (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
          x N ⬝ᵥ (Qf *ᵥ x N)} :=
  LinearSystems.lqrValue_const_eq_sInf A B Q Qf R N t _ht z

/-- `l20:thm:bellman` Principle of optimality (Bellman equation): for every `z` and every
`t = N - 1, …, 0`, `V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))`, with `V_N(z) = zᵀQ_f z`;
an input sequence from `(t, z)` attains `V_t(z)` iff `u(t)` attains the infimum and
`u(t + 1), …, u(N - 1)` attain `V_{t+1}(x(t + 1))` from `x(t + 1) = Az + Bu(t)`.
DECISION: the standing weights hypotheses (`Q, Q_f ≥ 0`, `R > 0`) are assumed; the infimum over
`w` is `⨅ w`; "attains" means the cost of the trajectory equals the value (resp. the expression at
`u(t)` equals the infimum); trajectories from `(t, z)` follow the standing convention. -/
private theorem bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    (∀ z, V N z = z ⬝ᵥ (Qf *ᵥ z)) ∧
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) +
      ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
    (∀ t < N, ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      x t = z → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = V t z ↔
        (u t ⬝ᵥ (R *ᵥ u t) + V (t + 1) (A *ᵥ z + B *ᵥ u t) =
            ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
        lqrCost (fun _ => Q) (fun _ => R) Qf (t + 1) N x u = V (t + 1) (x (t + 1)))) :=
  LinearSystems.lqrValue_bellman A B Q Qf R N hQ hQf hR

/-- `l20:lem:quadmin` Minimizing a quadratic: for `S = Sᵀ > 0`, `b ∈ ℝᵐ`, `c ∈ ℝ`, the function
`f(w) = wᵀSw + 2bᵀw + c` has the unique minimizer `w⋆ = -S⁻¹b`, with minimum value
`f(w⋆) = c - bᵀS⁻¹b`. -/
private theorem quadmin (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) (b : Fin m → ℝ) (c : ℝ) :
    let f : (Fin m → ℝ) → ℝ := fun w => w ⬝ᵥ (S *ᵥ w) + 2 * (b ⬝ᵥ w) + c
    let wstar : Fin m → ℝ := -(S⁻¹ *ᵥ b)
    (∀ w, f wstar ≤ f w) ∧ (∀ w, f w = f wstar → w = wstar) ∧
    f wstar = c - b ⬝ᵥ (S⁻¹ *ᵥ b) :=
  LinearSystems.quadratic_min_posDef S hS b c

/-- `l20:thm:riccati` Finite-horizon LQR solution: with `P_N = Q_f` and the backward Riccati
recursion `P_t = Q + AᵀP_{t+1}A - AᵀP_{t+1}B(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, each `P_t` is well
defined, symmetric and positive semidefinite, and `V_t(z) = zᵀP_t z` for all `z` and
`t = 0, …, N`; with `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, the unique optimal input sequence is
`u⋆(t) = K_t x(t)`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: `P_t` is the approved `riccatiSeq` and `K_t` the approved `lqrGain A B R P_{t+1}`; "well
defined" is `R + BᵀP_{t+1}B > 0` (so the inverse exists) for `t < N`; "symmetric and positive
semidefinite" is `PosSemidef`; "unique optimal input" is the standing reading (an optimal
trajectory from `x₀` exists, and a trajectory is optimal iff `u(t) = K_t x(t)` for `t < N`). -/
private theorem riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    P N = Qf ∧
    (∀ t < N, P t = Q + Aᵀ * P (t + 1) * A -
      Aᵀ * P (t + 1) * B * (R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A) ∧
    (∀ t < N, (R + Bᵀ * P (t + 1) * B).PosDef) ∧
    (∀ t ≤ N, (P t).PosSemidef) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) :=
  LinearSystems.lqr_riccati_solution A B Q Qf R N _hN hQ hQf hR x₀

/-- `l20:pro:joseph` Equivalent forms of the recursion: with `K_t` as in l20:thm:riccati,
`P_t = Q + AᵀP_{t+1}(A + BK_t) = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)`.
DECISION: under the hypotheses of l20:thm:riccati ("with `K_t` as in"), for `t = 0, …, N - 1`. -/
private theorem joseph (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ t < N,
      P t = Q + Aᵀ * P (t + 1) * (A + B * K t) ∧
      P t = Q + (K t)ᵀ * R * K t + (A + B * K t)ᵀ * P (t + 1) * (A + B * K t) :=
  LinearSystems.riccatiSeq_joseph A B Q Qf R N _hN hQ hQf hR

/-- `l20:thm:ltv` Time-varying LQR: for `x(t + 1) = A_t x(t) + B_t u(t)` with cost
`∑_{t=0}^{N-1} (x(t)ᵀQ_t x(t) + u(t)ᵀR_t u(t)) + x(N)ᵀQ_f x(N)`, `Q_t = Q_tᵀ ≥ 0`,
`R_t = R_tᵀ > 0` for every `t`, `Q_f = Q_fᵀ ≥ 0`, the value functions are `V_t(z) = zᵀP_t z` with
`P_N = Q_f` and `P_t = Q_t + A_tᵀP_{t+1}A_t - A_tᵀP_{t+1}B_t(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`;
the unique optimal input is `u⋆(t) = K_t x(t)` with
`K_t = -(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: the same approved definitions as l20:thm:riccati with time-indexed data; the hypotheses on
`Q_t`, `R_t` are for every `t` (only `t < N` matter); the horizon is `N ≥ 1` (standing); "unique
optimal input" is the standing reading. -/
private theorem ltv (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : Fin n → ℝ) :
    let P := riccatiSeq A B Q R Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain (A t) (B t) (R t) (P (t + 1))
    let V := lqrValue A B Q R Qf N
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost Q R Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) +
          x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    P N = Qf ∧
    (∀ t < N, P t = Q t + (A t)ᵀ * P (t + 1) * A t -
      (A t)ᵀ * P (t + 1) * B t * (R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧ lqrCost Q R Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (lqrCost Q R Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) :=
  LinearSystems.lqr_riccati_solution_ltv A B Q R Qf N _hN hQ hR hQf x₀

/-- `l20:def:tracking` The LQR tracking problem: given desired states `x̄_0, …, x̄_N` and inputs
`ū_0, …, ū_{N-1}`, minimize
`J(U) = ∑_{t=0}^{N-1} ((x(t) - x̄_t)ᵀQ(x(t) - x̄_t) + (u(t) - ū_t)ᵀR(u(t) - ū_t))
+ (x(N) - x̄_N)ᵀQ_f(x(N) - x̄_N)` subject to `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`.
DECISION: the tracking cost is the approved `lqrCost` of the deviations `x - x̄`, `u - ū`; the
problem's optimal cost is the infimum over trajectories from `x₀`, written out (no new
definition). -/
private theorem tracking_spec (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N :
    ℕ)
    (xb x : ℕ → Fin n → ℝ) (ub u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) =
      (∑ t ∈ Finset.range N, ((x t - xb t) ⬝ᵥ (Q *ᵥ (x t - xb t)) +
        (u t - ub t) ⬝ᵥ (R *ᵥ (u t - ub t)))) + (x N - xb N) ⬝ᵥ (Qf *ᵥ (x N - xb N)) :=
  LinearSystems.lqrCost_tracking_eq Q Qf R N xb x ub u

/-- `l20:thm:tracking` LQR tracking: the value functions of the tracking problem are
`V_t(z) = zᵀP_t z + 2q_tᵀz + r_t`, with `P_t`, `K_t` those of l20:thm:riccati and, with
`S_t = R + BᵀP_{t+1}B`, `q_N = -Q_f x̄_N`, `r_N = x̄_Nᵀ Q_f x̄_N`, and for `t = N - 1, …, 0`
`q_t = -Qx̄_t + (A + BK_t)ᵀq_{t+1} - K_tᵀRū_t`,
`r_t = x̄_tᵀQx̄_t + ū_tᵀRū_t + r_{t+1} - g_tᵀS_t⁻¹g_t`, `g_t = Bᵀq_{t+1} - Rū_t`; the unique optimal
input is `u(t) = K_t x(t) + κ_t`, `κ_t = -S_t⁻¹g_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀ + 2q_0ᵀx₀ + r_0`.
DECISION: the tracking value function `V_t(z)` is the infimum of the tracking cost-to-go from
`(t, z)` (written out with `lqrCost` of the deviations); `q`, `r` are any sequences satisfying the
recursion (they are then unique); the hypotheses of l20:thm:riccati are assumed; "unique optimal
input" is the standing reading. -/
private theorem tracking (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let κ : ℕ → Fin m → ℝ := fun t => -((S t)⁻¹ *ᵥ g t)
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀ ↔
        ∀ t < N, u t = K t *ᵥ x t + κ t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) + 2 * (q 0 ⬝ᵥ x₀) + r 0 :=
  LinearSystems.lqr_tracking A B Q Qf R N _hN hQ hQf hR x₀ xb ub q r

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

/-! ## The chapter 20 results, one theorem per part (the finite-horizon LQR problem, the value
function, the principle of optimality)

Each theorem below is one part of George's Bellman equation (Theorem 20.1,
`lqrValue_bellman`, wrapped by `bellman`), stated as he states it and proved from it. The
finite-horizon LQR problem (Definition 20.1, George's `lqr_problem_spec`, wrapped by `lqr_spec`)
is the unfolding of `lqrCost` and `lqrValue`, and the value function (Definition 20.2, George's
`lqrValue_const_eq_sInf`, wrapped by `value_spec`) is the unfolding of `lqrValue`: neither gets a
theorem here.

Conventions: the book's constant data `A, B, Q, R` are the sequences `fun _ => A`, …; the
standing hypotheses are `Q, Q_f ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which include
symmetry); the infimum over `w ∈ ℝᵐ` is `⨅ w`; a trajectory from `(t, z)` is a pair of sequences
`(x, u)` with `x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for `t ≤ j < N`; "attains" means that the
cost of the trajectory equals the value (resp. that the expression at `u(t)` equals the
infimum). -/

/-! ### The principle of optimality (Theorem 20.1) -/

-- The terminal value V_N(z) = zᵀQ_f z
/-- At the end of the horizon the value function is the terminal cost: `V_N(z) = zᵀQ_f z` for
every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.1. -/
@[blueprint "thm:lqrValue-const-self"
  (title := "The terminal value function")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $V_t$ be
    the value function of the constant data $A, B, Q, R$, $Q_f$ over the horizon $N$
    (\cref{def:lqrValue}). Then for every $z \in \mathbb{R}^n$,
    \[
    V_N(z) = z^{\mathsf{T}} Q_f z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.1.
  -/)
  (proof := /-- For $t \le N$ the value function is the quadratic form of the Riccati matrix,
    $V_t(z) = z^{\mathsf{T}} P_t z$, where $P_t$ is the backward Riccati recursion
    (\cref{def:riccatiSeq}): every trajectory from $(t, z)$ costs $z^{\mathsf{T}} P_t z$ plus a
    sum of nonnegative completed squares, and the feedback $u(j) = K_j x(j)$
    (\cref{def:lqrGain}) makes them all vanish. At $t = N$ the recursion starts from
    $P_N = Q_f$. -/)]
theorem lqrValue_const_self (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N N z = z ⬝ᵥ (Qf *ᵥ z) :=
  (lqrValue_bellman A B Q Qf R N hQ hQf hR).1 z

-- The Bellman equation V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))
/-- The Bellman equation: for every time `t < N` and every state `z`,
`V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))`, the infimum over all `w ∈ ℝᵐ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.1. -/
@[blueprint "thm:lqrValue-const-eq-add-iInf"
  (title := "Bellman equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $V_t$ be
    the value function of the constant data $A, B, Q, R$, $Q_f$ over the horizon $N$
    (\cref{def:lqrValue}). Then for every $t < N$ and every $z \in \mathbb{R}^n$,
    \[
    V_t(z) = z^{\mathsf{T}} Qz + \inf_{w \in \mathbb{R}^m}\bigl(w^{\mathsf{T}} Rw +
    V_{t+1}(Az + Bw)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.1.
  -/)
  (proof := /-- Let $P_t$ be the backward Riccati recursion (\cref{def:riccatiSeq}), so that
    $V_s(z) = z^{\mathsf{T}} P_s z$ for $s \le N$ (every trajectory from $(s, z)$ costs
    $z^{\mathsf{T}} P_s z$ plus nonnegative completed squares, which the feedback of
    \cref{def:lqrGain} makes vanish). Put $S = R + B^{\mathsf{T}} P_{t+1} B > 0$ and
    $K = -S^{-1} B^{\mathsf{T}} P_{t+1} A$ (\cref{def:lqrGain}). Completing the square, with
    $P_t = Q + A^{\mathsf{T}} P_{t+1} A - A^{\mathsf{T}} P_{t+1} B S^{-1} B^{\mathsf{T}} P_{t+1} A$
    (\cref{def:riccatiStep}),
    \[
    w^{\mathsf{T}} Rw + V_{t+1}(Az + Bw) = z^{\mathsf{T}} P_t z - z^{\mathsf{T}} Qz
    + (w - Kz)^{\mathsf{T}} S (w - Kz) .
    \]
    The last term is nonnegative and vanishes at $w = Kz$, so the infimum over $w$ is
    $z^{\mathsf{T}} P_t z - z^{\mathsf{T}} Qz = V_t(z) - z^{\mathsf{T}} Qz$. -/)]
theorem lqrValue_const_eq_add_iInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t : ℕ) (ht : t < N)
    (z : Fin n → ℝ) :
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    V t z = z ⬝ᵥ (Q *ᵥ z) + ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w)) :=
  (lqrValue_bellman A B Q Qf R N hQ hQf hR).2.1 t ht z

-- Principle of optimality: optimal iff the first step attains the infimum and the tail is optimal
/-- The principle of optimality: let `t < N` and let `(x, u)` be a trajectory from `(t, z)`.
Its cost-to-go attains `V_t(z)` iff `u(t)` attains the infimum
`inf_w (wᵀRw + V_{t+1}(Az + Bw))` of the Bellman equation and the tail
`u(t + 1), …, u(N - 1)` attains `V_{t+1}(x(t + 1))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.1. -/
@[blueprint "thm:lqrCost-eq-lqrValue-const-iff"
  (title := "Principle of optimality")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $J_t$ and
    $V_t$ be the LQR cost-to-go (\cref{def:lqrCost}) and the value function
    (\cref{def:lqrValue}) of the constant data $A, B, Q, R$, $Q_f$ over the horizon $N$. Let
    $t < N$, $z \in \mathbb{R}^n$, and let $x : \mathbb{N} \to \mathbb{R}^n$,
    $u : \mathbb{N} \to \mathbb{R}^m$ satisfy $x(t) = z$ and $x(j+1) = Ax(j) + Bu(j)$ for
    $t \le j < N$. Then $J_t(x, u) = V_t(z)$ if and only if
    \[
    u(t)^{\mathsf{T}} Ru(t) + V_{t+1}\bigl(Az + Bu(t)\bigr) =
    \inf_{w \in \mathbb{R}^m}\bigl(w^{\mathsf{T}} Rw + V_{t+1}(Az + Bw)\bigr)
    \quad\text{and}\quad J_{t+1}(x, u) = V_{t+1}\bigl(x(t+1)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.1.
  -/)
  (proof := /-- Let $P_s$ be the backward Riccati recursion (\cref{def:riccatiSeq}),
    $S_s = R + B^{\mathsf{T}} P_{s+1} B > 0$ and $K_s$ the gain of \cref{def:lqrGain}, and write
    $r_s = (u(s) - K_s x(s))^{\mathsf{T}} S_s (u(s) - K_s x(s)) \ge 0$. Completing the square
    stage by stage,
    \[
    J_t(x, u) = z^{\mathsf{T}} P_t z + r_t + \sum_{s=t+1}^{N-1} r_s, \qquad
    J_{t+1}(x, u) = x(t+1)^{\mathsf{T}} P_{t+1} x(t+1) + \sum_{s=t+1}^{N-1} r_s ,
    \]
    and $V_s(y) = y^{\mathsf{T}} P_s y$ for $s \le N$. By the proof of
    \cref{thm:lqrValue-const-eq-add-iInf},
    $u(t)^{\mathsf{T}} Ru(t) + V_{t+1}(Az + Bu(t))$ exceeds the infimum over $w$ by exactly
    $r_t$. So $J_t(x, u) = V_t(z)$ says $r_t + \sum_{s>t} r_s = 0$; since every $r_s \ge 0$,
    this holds if and only if $r_t = 0$ (the first step attains the infimum) and
    $\sum_{s>t} r_s = 0$ (the tail attains $V_{t+1}(x(t+1))$). -/)]
theorem lqrCost_eq_lqrValue_const_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (N : ℕ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t : ℕ) (ht : t < N)
    (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (hx0 : x t = z)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) :
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = V t z ↔
      (u t ⬝ᵥ (R *ᵥ u t) + V (t + 1) (A *ᵥ z + B *ᵥ u t) =
          ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
        lqrCost (fun _ => Q) (fun _ => R) Qf (t + 1) N x u = V (t + 1) (x (t + 1)) :=
  (lqrValue_bellman A B Q Qf R N hQ hQf hR).2.2 t ht z x u hx0 hx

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
open Lure (quadFun)

variable {n m p : ℕ}

/-! ## The chapter 20 results, one theorem per part (minimizing a quadratic, the finite-horizon
LQR solution)

Each theorem below is one part of George's minimization of a quadratic (Lemma 20.1,
`quadratic_min_posDef`, wrapped by `quadmin`) or of his finite-horizon LQR solution
(Theorem 20.2, `lqr_riccati_solution`, wrapped by `riccati`), stated as he states it and proved
from it. The quadratic `f(w) = wᵀSw + 2bᵀw + c` is ControlLib's `quadFun S b c`, whose body is
George's inline quadratic. Parts of Theorem 20.2 with no theorem here: `P_N = Q_f` and the
backward recursion are the definition `riccatiSeq` (George's `riccatiSeq_self`,
`riccatiSeq_of_lt`), and the gain formula is the definition `lqrGain`; that
`R + BᵀP_{t+1}B > 0`, that `P_t ≥ 0`, that `V_t(z) = zᵀP_t z` (with `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`
its case `t = 0`) and that a trajectory is optimal iff `u(t) = K_t x(t)` are George's helpers
`riccatiSeq_gain_posDef`, `riccatiSeq_posSemidef`, `lqrValue_eq_riccati` and
`lqrCost_eq_value_iff`, which state them for time-varying data.

Conventions: the book's constant data `A, B, Q, R` are the sequences `fun _ => A`, …; the
standing hypotheses are `N ≥ 1`, `Q, Q_f ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which include
symmetry); a trajectory from `x₀` is a pair of sequences `(x, u)` with `x(0) = x₀` and
`x(t + 1) = Ax(t) + Bu(t)` for `t < N`. -/

/-! ### Minimizing a quadratic (Lemma 20.1) -/

-- The point w⋆ = -S⁻¹b minimizes f(w) = wᵀSw + 2bᵀw + c
/-- For `S > 0`, the quadratic `f(w) = wᵀSw + 2bᵀw + c` (`quadFun S b c`) is smallest at
`w⋆ = -S⁻¹b`: `f(w⋆) ≤ f(w)` for every `w`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 20.1. -/
@[blueprint "thm:quadFun-neg-inv-mulVec-le"
  (title := "The minimizer of a quadratic")
  (latexEnv := "lemma")
  (statement := /-- Let $S = S^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $b \in \mathbb{R}^m$ and $c \in \mathbb{R}$, and let
    $f(w) = w^{\mathsf{T}} Sw + 2b^{\mathsf{T}} w + c$
    (\cref{ctds:eq:quadratic-function:function}). Then for every $w \in \mathbb{R}^m$,
    \[
    f\bigl(-S^{-1}b\bigr) \le f(w) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~20.1.
  -/)
  (proof := /-- Put $w^\star = -S^{-1}b$, so $Sw^\star = -b$. Since $S$ is symmetric, expanding
    the product gives
    \[
    f(w) = f(w^\star) + (w - w^\star)^{\mathsf{T}} S(w - w^\star) ,
    \]
    and the last term is nonnegative because $S > 0$. -/)]
theorem quadFun_neg_inv_mulVec_le (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (b : Fin m → ℝ) (c : ℝ) (w : Fin m → ℝ) :
    quadFun S b c (-(S⁻¹ *ᵥ b)) ≤ quadFun S b c w :=
  (quadratic_min_posDef S hS b c).1 w

-- The minimizer of a quadratic is unique
/-- For `S > 0`, the minimizer `w⋆ = -S⁻¹b` of `f(w) = wᵀSw + 2bᵀw + c` (`quadFun S b c`) is
unique: if `f(w) = f(w⋆)`, then `w = w⋆`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 20.1. -/
@[blueprint "thm:eq-neg-inv-mulVec-of-quadFun-eq"
  (title := "The minimizer of a quadratic is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $S = S^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $b \in \mathbb{R}^m$ and $c \in \mathbb{R}$, and let
    $f(w) = w^{\mathsf{T}} Sw + 2b^{\mathsf{T}} w + c$
    (\cref{ctds:eq:quadratic-function:function}). If $w \in \mathbb{R}^m$ satisfies
    $f(w) = f(-S^{-1}b)$, then
    \[
    w = -S^{-1}b .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~20.1.
  -/)
  (proof := /-- Put $w^\star = -S^{-1}b$. As in \cref{thm:quadFun-neg-inv-mulVec-le},
    $f(w) = f(w^\star) + (w - w^\star)^{\mathsf{T}} S(w - w^\star)$, so
    $(w - w^\star)^{\mathsf{T}} S(w - w^\star) = 0$. Since $S > 0$, this forces
    $w - w^\star = 0$. -/)]
theorem eq_neg_inv_mulVec_of_quadFun_eq (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (b : Fin m → ℝ) (c : ℝ) (w : Fin m → ℝ)
    (hw : quadFun S b c w = quadFun S b c (-(S⁻¹ *ᵥ b))) :
    w = -(S⁻¹ *ᵥ b) :=
  (quadratic_min_posDef S hS b c).2.1 w hw

-- The minimum value of a quadratic is c - bᵀS⁻¹b
/-- For `S > 0`, the minimum value of `f(w) = wᵀSw + 2bᵀw + c` (`quadFun S b c`) is
`f(w⋆) = c - bᵀS⁻¹b`, `w⋆ = -S⁻¹b`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 20.1. -/
@[blueprint "thm:quadFun-neg-inv-mulVec"
  (title := "The minimum value of a quadratic")
  (latexEnv := "lemma")
  (statement := /-- Let $S = S^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $b \in \mathbb{R}^m$ and $c \in \mathbb{R}$, and let
    $f(w) = w^{\mathsf{T}} Sw + 2b^{\mathsf{T}} w + c$
    (\cref{ctds:eq:quadratic-function:function}). Then
    \[
    f\bigl(-S^{-1}b\bigr) = c - b^{\mathsf{T}} S^{-1}b .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~20.1.
  -/)
  (proof := /-- Since $S > 0$ it is invertible, so $w^\star = -S^{-1}b$ has $Sw^\star = -b$ and
    $w^{\star\mathsf{T}} Sw^\star = -b^{\mathsf{T}} w^\star = b^{\mathsf{T}} S^{-1}b$. Hence
    $f(w^\star) = b^{\mathsf{T}} S^{-1}b - 2b^{\mathsf{T}} S^{-1}b + c = c - b^{\mathsf{T}}
    S^{-1}b$. -/)]
theorem quadFun_neg_inv_mulVec (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (b : Fin m → ℝ) (c : ℝ) :
    quadFun S b c (-(S⁻¹ *ᵥ b)) = c - b ⬝ᵥ (S⁻¹ *ᵥ b) :=
  (quadratic_min_posDef S hS b c).2.2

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

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

variable {n m p : ℕ}

/-! ## The chapter 20 results, one theorem per part (equivalent forms of the Riccati recursion,
time-varying LQR)

Each theorem below is one part of one of George's results above (the equivalent forms of the
recursion, Proposition 20.1, `joseph`; time-varying LQR, Theorem 20.3, `ltv`), stated as he
states it and proved from it. Most parts of Theorem 20.3 get no theorem here:
- the cost `J(U) = ∑_{t=0}^{N-1} (x(t)ᵀQ_t x(t) + u(t)ᵀR_t u(t)) + x(N)ᵀQ_f x(N)` is the
  unfolding of `lqrCost` at `t = 0`;
- `P_N = Q_f` and the recursion `P_t = Q_t + A_tᵀP_{t+1}A_t - …` are the defining equations of
  `riccatiSeq`, George's `riccatiSeq_self` and `riccatiSeq_of_lt` (with `riccatiStep` unfolded);
- `K_t = -(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t` is the unfolding of `lqrGain`;
- `V_t(z) = zᵀP_t z` for `t ≤ N` is George's helper `lqrValue_eq_riccati`, and
  `J⋆ = V_0(x₀) = x₀ᵀP_0x₀` is its case `t = 0`;
- "a trajectory from `x₀` is optimal iff `u(t) = K_t x(t)` for `t < N`" is George's helper
  `lqrCost_eq_value_iff` at `t = 0` (it holds from every start time `t ≤ N`).
Both helpers are tagged by lane B (`thm:lqrValue-eq-riccati`, `thm:lqrCost-eq-value-iff`).

Conventions: the data are time-indexed sequences; the book's constant data of Proposition 20.1
are `fun _ => A`, …; `P_t` is `riccatiSeq` and `K_t = lqrGain A_t B_t R_t P_{t+1}`; the
hypotheses `Q_t ≥ 0`, `R_t > 0`, `Q_f ≥ 0` are `PosSemidef`, `PosDef` (which include symmetry),
for every `t`; a trajectory from `x₀` is a pair of sequences `(x, u)` with `x(0) = x₀` and
`x(t + 1) = A_t x(t) + B_t u(t)` for `t < N`; "optimal" means that its cost equals the value
`V_0(x₀)`. -/

/-! ### Equivalent forms of the recursion (Proposition 20.1) -/

-- The Riccati recursion through the closed loop: P_t = Q + AᵀP_{t+1}(A + BK_t)
/-- For `t < N`, the Riccati matrix satisfies `P_t = Q + AᵀP_{t+1}(A + BK_t)`, where `P_t` is the
backward Riccati recursion of the constant data (`riccatiSeq`) and
`K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A` the LQR gain (`lqrGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 20.1. -/
@[blueprint "thm:riccatiSeq-eq-closedLoop"
  (title := "The Riccati recursion through the closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$. Let $P_0, \dots, P_N$ be
    the backward Riccati recursion of the constant data $A, B, Q, R$ with $P_N = Q_f$
    (\cref{def:riccatiSeq}), and
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}). Then for every $t < N$,
    \[
    P_t = Q + A^{\mathsf{T}} P_{t+1}(A + BK_t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~20.1.
  -/)
  (proof := /-- Abbreviate $P = P_{t+1}$, $K = K_t$, $S = R + B^{\mathsf{T}} PB$ and
    $M = B^{\mathsf{T}} PA$. By \cref{thm:riccatiSeq-gain-posDef}, $S > 0$, so $S$ is
    invertible, $K = -S^{-1}M$, and the recursion reads
    $P_t = Q + A^{\mathsf{T}} PA - M^{\mathsf{T}} S^{-1}M$
    (\cref{def:riccatiStep}). As $S^{-1}M = -K$,
    $M^{\mathsf{T}} S^{-1}M = -M^{\mathsf{T}} K = -A^{\mathsf{T}} PBK$, so
    \[
    P_t = Q + A^{\mathsf{T}} PA + A^{\mathsf{T}} PBK = Q + A^{\mathsf{T}} P(A + BK) .
    \]
    -/)]
theorem riccatiSeq_eq_closedLoop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t : ℕ) (ht : t < N) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    P t = Q + Aᵀ * P (t + 1) * (A + B * K t) :=
  (joseph A B Q Qf R N hN hQ hQf hR t ht).1

-- The Joseph form: P_t = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)
/-- For `t < N`, the Riccati matrix has the Joseph form
`P_t = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)`, where `P_t` is the backward Riccati
recursion of the constant data (`riccatiSeq`) and `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A` the LQR
gain (`lqrGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 20.1. -/
@[blueprint "thm:riccatiSeq-eq-josephForm"
  (title := "The Joseph form of the Riccati recursion")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$. Let $P_0, \dots, P_N$ be
    the backward Riccati recursion of the constant data $A, B, Q, R$ with $P_N = Q_f$
    (\cref{def:riccatiSeq}), and
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}). Then for every $t < N$,
    \[
    P_t = Q + K_t^{\mathsf{T}} RK_t + (A + BK_t)^{\mathsf{T}} P_{t+1}(A + BK_t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~20.1.
  -/)
  (proof := /-- Abbreviate $P = P_{t+1}$, $K = K_t$, $S = R + B^{\mathsf{T}} PB$ and
    $M = B^{\mathsf{T}} PA$; as in \cref{thm:riccatiSeq-eq-closedLoop}, $S > 0$ is invertible,
    $M = -SK$ and $P_t = Q + A^{\mathsf{T}} P(A + BK)$. Expanding,
    \[
    (A + BK)^{\mathsf{T}} P(A + BK)
    = A^{\mathsf{T}} PA + A^{\mathsf{T}} PBK + K^{\mathsf{T}} M + K^{\mathsf{T}}
    B^{\mathsf{T}} PBK ,
    \]
    where $K^{\mathsf{T}} M = -K^{\mathsf{T}} SK$ and $K^{\mathsf{T}} B^{\mathsf{T}} PBK =
    K^{\mathsf{T}}(S - R)K$. Hence
    $(A + BK)^{\mathsf{T}} P(A + BK) = A^{\mathsf{T}} P(A + BK) - K^{\mathsf{T}} RK$, and adding
    $Q + K^{\mathsf{T}} RK$ to both sides gives
    $Q + K^{\mathsf{T}} RK + (A + BK)^{\mathsf{T}} P(A + BK) = Q + A^{\mathsf{T}} P(A + BK) = P_t$.
    -/)]
theorem riccatiSeq_eq_josephForm (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t : ℕ) (ht : t < N) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    P t = Q + (K t)ᵀ * R * K t + (A + B * K t)ᵀ * P (t + 1) * (A + B * K t) :=
  (joseph A B Q Qf R N hN hQ hQf hR t ht).2

/-! ### Time-varying LQR (Theorem 20.3) -/

-- Time-varying LQR: an optimal trajectory from x₀ exists
/-- For time-varying data with `Q_t ≥ 0`, `R_t > 0` for every `t` and `Q_f ≥ 0`, the optimal cost
`V_0(x₀)` is attained: some trajectory `(x, u)` from `x(0) = x₀`, with
`x(t + 1) = A_t x(t) + B_t u(t)` for `t < N`, has LQR cost (`lqrCost`) equal to the value
`V_0(x₀)` (`lqrValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.3. -/
@[blueprint "thm:exists-lqrCost-eq-lqrValue-ltv"
  (title := "Time-varying LQR: an optimal input exists")
  (statement := /-- Let $A_t \in \mathbb{R}^{n\times n}$, $B_t \in \mathbb{R}^{n\times m}$,
    $Q_t = Q_t^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R_t = R_t^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ for every $t \in \mathbb{N}$, let
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $N \ge 1$ and
    $x_0 \in \mathbb{R}^n$. Then there are sequences $x : \mathbb{N} \to \mathbb{R}^n$ with
    $x(0) = x_0$ and $u : \mathbb{N} \to \mathbb{R}^m$ such that
    $x(t+1) = A_tx(t) + B_tu(t)$ for every $t < N$ and
    \[
    \sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Q_tx(t) + u(t)^{\mathsf{T}} R_tu(t)\bigr) +
    x(N)^{\mathsf{T}} Q_fx(N) = V_0(x_0) ,
    \]
    the left side being the LQR cost (\cref{def:lqrCost}) and $V_0$ the value function
    (\cref{def:lqrValue}): the infimum defining the optimal cost $J^\star = V_0(x_0)$ is a
    minimum.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.3.
  -/)
  (proof := /-- Let $P_t$ be the backward Riccati recursion (\cref{def:riccatiSeq}) and
    $K_t = -\bigl(R_t + B_t^{\mathsf{T}} P_{t+1}B_t\bigr)^{-1}B_t^{\mathsf{T}} P_{t+1}A_t$
    (\cref{def:lqrGain}). Define $x$ recursively by $x(0) = x_0$ and
    $x(t+1) = A_tx(t) + B_tK_tx(t)$, and put $u(t) = K_tx(t)$. This is a trajectory from $x_0$
    with $u(t) = K_tx(t)$ for every $t < N$, so by \cref{thm:lqrCost-eq-value-iff} (at start
    time $0$) its cost equals $V_0(x_0)$. -/)]
theorem exists_lqrCost_eq_lqrValue_ltv (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → Matrix (Fin n) (Fin m) ℝ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : Fin n → ℝ) :
    ∃ x ∈ {y : ℕ → Fin n → ℝ | y 0 = x₀}, ∃ u : ℕ → Fin m → ℝ,
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧
        lqrCost Q R Qf 0 N x u = lqrValue A B Q R Qf N 0 x₀ := by
  obtain ⟨x, u, h0, hx, hc⟩ := (ltv A B Q R Qf N hN hQ hR hQf x₀).2.2.2.2.2.1
  exact ⟨x, h0, u, hx, hc⟩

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

/-! ## The chapter 20 results, one theorem per part (LQR tracking)

Each theorem below is one part of George's LQR tracking theorem (Theorem 20.4, `lqr_tracking`,
wrapped by `tracking`), stated as he states it and proved from it. The tracking problem
(Definition 20.3, George's `lqrCost_tracking_eq`, wrapped by `tracking_spec`) is a single
equation, the unfolding of `lqrCost` at the deviations `x - x̄`, `u - ū`; it is not split, and
its blueprint node is put on `lqrCost_tracking_eq` itself. The last part of Theorem 20.4,
`J⋆ = V_0(x₀) = x₀ᵀP_0x₀ + 2q_0ᵀx₀ + r_0`, gets no theorem: it is the case `t = 0` of
`lqr_tracking_value_eq`.

Conventions: the book's constant data `A, B, Q, R` are the sequences `fun _ => A`, …; the
standing hypotheses are `N ≥ 1`, `Q, Q_f ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which include
symmetry); `P_t` is `riccatiSeq` and `K_t = lqrGain A B R P_{t+1}`; `x̄`, `ū` are the desired
sequences `xb`, `ub`; `q`, `r` are any sequences satisfying the backward recursions of the theorem
(they are then unique). The tracking value function `V_t(z)` is the infimum of the tracking
cost-to-go `J_t(x - x̄, u - ū)` (`lqrCost`) over all trajectories `(x, u)` with `x(t) = z` and
`x(j + 1) = Ax(j) + Bu(j)` for `t ≤ j < N`. George writes the constraints of that infimum as a
conjunction; here they are binders `(_ : x t = z) (_ : …)` (the same set, by `exists_prop`), to
keep the statements within the conjunction rule. A trajectory is optimal when its cost equals
`V_0(x₀)`. -/

/-! ### LQR tracking (Theorem 20.4) -/

-- The tracking value function V_t(z) = zᵀP_t z + 2q_tᵀz + r_t
/-- The value functions of the LQR tracking problem are affine-quadratic: for every `t ≤ N` and
every `z`, `V_t(z) = zᵀP_t z + 2q_tᵀz + r_t`, where `P_t` is the backward Riccati recursion
(`riccatiSeq`), `K_t` the LQR gain (`lqrGain`) and, with `S_t = R + BᵀP_{t+1}B` and
`g_t = Bᵀq_{t+1} - Rū_t`, the sequences `q`, `r` satisfy `q_N = -Q_f x̄_N`,
`r_N = x̄_NᵀQ_f x̄_N` and, for `t < N`, `q_t = -Qx̄_t + (A + BK_t)ᵀq_{t+1} - K_tᵀRū_t` and
`r_t = x̄_tᵀQx̄_t + ū_tᵀRū_t + r_{t+1} - g_tᵀS_t⁻¹g_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.4. -/
@[blueprint "thm:lqr-tracking-value-eq"
  (title := "LQR tracking: the value functions")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$, and let
    $\bar x : \mathbb{N} \to \mathbb{R}^n$ and $\bar u : \mathbb{N} \to \mathbb{R}^m$ be the
    desired state and input sequences. Let $P_t$ be the backward Riccati recursion of the
    constant data $A, B, Q, R$, $Q_f$ over the horizon $N$ (\cref{def:riccatiSeq}), $K_t$ the
    gain computed from $P_{t+1}$ (\cref{def:lqrGain}) and $S_t = R + B^{\mathsf{T}} P_{t+1}B$.
    Let $J_t$ be the LQR cost-to-go of the constant weights $Q, R$, $Q_f$ (\cref{def:lqrCost})
    and let
    \[
    V_t(z) = \inf\bigl\{\, J_t(x - \bar x, u - \bar u) \;:\; x(t) = z,\
    x(j+1) = Ax(j) + Bu(j) \text{ for } t \le j < N \,\bigr\}
    \]
    be the value function of the tracking problem (\cref{thm:lqrCost-tracking-eq}), the infimum
    over all sequences $x : \mathbb{N} \to \mathbb{R}^n$, $u : \mathbb{N} \to \mathbb{R}^m$.
    Let $q : \mathbb{N} \to \mathbb{R}^n$ and $r : \mathbb{N} \to \mathbb{R}$ satisfy
    $q_N = -Q_f\bar x_N$, $r_N = \bar x_N^{\mathsf{T}} Q_f\bar x_N$ and, for every $t < N$,
    \[
    \begin{aligned}
    q_t &= -Q\bar x_t + (A + BK_t)^{\mathsf{T}} q_{t+1} - K_t^{\mathsf{T}} R\bar u_t ,\\
    r_t &= \bar x_t^{\mathsf{T}} Q\bar x_t + \bar u_t^{\mathsf{T}} R\bar u_t + r_{t+1} -
    g_t^{\mathsf{T}} S_t^{-1}g_t ,
    \qquad g_t = B^{\mathsf{T}} q_{t+1} - R\bar u_t .
    \end{aligned}
    \]
    Then for every $t \le N$ and every $z \in \mathbb{R}^n$,
    \[
    V_t(z) = z^{\mathsf{T}} P_tz + 2q_t^{\mathsf{T}} z + r_t .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.4.
  -/)
  (proof := /-- For $t < N$ the matrix $S_t$ is positive definite
    (\cref{thm:riccatiSeq-gain-posDef}); put $\kappa_t = -S_t^{-1}g_t$. Completing the square in
    one step, with $P_t$ the Riccati step from $P_{t+1}$ (\cref{def:riccatiStep}) and the
    recursions for $q_t$ and $r_t$, gives for all $x \in \mathbb{R}^n$, $u \in \mathbb{R}^m$
    \[
    \begin{aligned}
    &(x - \bar x_t)^{\mathsf{T}} Q(x - \bar x_t) + (u - \bar u_t)^{\mathsf{T}} R(u - \bar u_t)
    + y^{\mathsf{T}} P_{t+1}y + 2q_{t+1}^{\mathsf{T}} y + r_{t+1}\\
    &\quad = x^{\mathsf{T}} P_tx + 2q_t^{\mathsf{T}} x + r_t
    + (u - K_tx - \kappa_t)^{\mathsf{T}} S_t(u - K_tx - \kappa_t),
    \qquad y = Ax + Bu .
    \end{aligned}
    \]
    By backward induction from $P_N = Q_f$, $q_N = -Q_f\bar x_N$,
    $r_N = \bar x_N^{\mathsf{T}} Q_f\bar x_N$, every trajectory with $x(t) = z$ has
    \[
    J_t(x - \bar x, u - \bar u) = z^{\mathsf{T}} P_tz + 2q_t^{\mathsf{T}} z + r_t
    + \sum_{j=t}^{N-1}\bigl(u(j) - K_jx(j) - \kappa_j\bigr)^{\mathsf{T}}
    S_j\bigl(u(j) - K_jx(j) - \kappa_j\bigr) .
    \]
    Each summand is nonnegative, so $z^{\mathsf{T}} P_tz + 2q_t^{\mathsf{T}} z + r_t$ is a lower
    bound, and the affine feedback $u(j) = K_jx(j) + \kappa_j$ from $x(t) = z$ attains it. So it
    is the least element, hence the infimum $V_t(z)$. -/)]
theorem lqr_tracking_value_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (_ : x t = z)
        (_ : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j),
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t := by
  intro P K S g V hqN hrN hq hr
  have hV : ∀ (t : ℕ) (z : Fin n → ℝ), V t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)} := fun t z => by
    simp only [V, exists_prop]
  intro t ht z
  exact (hV t z).trans
    ((lqr_tracking A B Q Qf R N hN hQ hQf hR 0 xb ub q r hqN hrN hq hr).1 t ht z)

-- An optimal tracking input exists
/-- The LQR tracking problem has a solution: under the hypotheses of
`lqr_tracking_value_eq`, some trajectory `(x, u)` of `x(t + 1) = Ax(t) + Bu(t)`, `t < N`, from
`x(0) = x₀` has tracking cost `J(U)` (`lqrCost` of the deviations `x - x̄`, `u - ū`) equal to the
optimal cost `V_0(x₀)`, so the infimum defining `J⋆` is a minimum.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.4. -/
@[blueprint "thm:exists-lqrCost-tracking-eq-value"
  (title := "LQR tracking: an optimal input exists")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, $N \ge 1$ and
    $x_0 \in \mathbb{R}^n$, and let $\bar x : \mathbb{N} \to \mathbb{R}^n$ and
    $\bar u : \mathbb{N} \to \mathbb{R}^m$ be the desired state and input sequences. Let
    $P_t$, $K_t$, $S_t$, $g_t$, the value function $V_t$ of the tracking problem and the
    sequences $q$, $r$ be as in \cref{thm:lqr-tracking-value-eq} (with $q$, $r$ satisfying the
    recursions there), and let $J_0$ be the LQR cost of the constant weights $Q, R$, $Q_f$
    (\cref{def:lqrCost}). Then there are sequences $u : \mathbb{N} \to \mathbb{R}^m$ and
    $x : \mathbb{N} \to \mathbb{R}^n$ with $x(t+1) = Ax(t) + Bu(t)$ for $t < N$ such that
    \[
    x(0) = x_0 \quad\text{and}\quad J_0(x - \bar x, u - \bar u) = V_0(x_0) .
    \]
    So the infimum defining the optimal tracking cost $J^\star = V_0(x_0)$ is attained.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.4.
  -/)
  (proof := /-- Put $\kappa_t = -S_t^{-1}g_t$. Define $x(0) = x_0$,
    $u(t) = K_tx(t) + \kappa_t$ and $x(t+1) = Ax(t) + Bu(t)$. By the proof of
    \cref{thm:lqr-tracking-value-eq}, its tracking cost is
    $x_0^{\mathsf{T}} P_0x_0 + 2q_0^{\mathsf{T}} x_0 + r_0$ plus a sum of terms
    $(u(t) - K_tx(t) - \kappa_t)^{\mathsf{T}} S_t(u(t) - K_tx(t) - \kappa_t)$, all zero here.
    By \cref{thm:lqr-tracking-value-eq} at $t = 0$ this is $V_0(x_0)$. -/)]
theorem exists_lqrCost_tracking_eq_value (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (_ : x t = z)
        (_ : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j),
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    ∃ u : ℕ → Fin m → ℝ,
      ∃ x ∈ {y : ℕ → Fin n → ℝ | ∀ t < N, y (t + 1) = A *ᵥ y t + B *ᵥ u t},
        x 0 = x₀ ∧ lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀ := by
  intro P K S g V hqN hrN hq hr
  have hV : ∀ (t : ℕ) (z : Fin n → ℝ), V t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)} := fun t z => by
    simp only [V, exists_prop]
  obtain ⟨x, u, hx0, hx, hJ⟩ :=
    (lqr_tracking A B Q Qf R N hN hQ hQf hR x₀ xb ub q r hqN hrN hq hr).2.1
  exact ⟨u, x, hx, hx0, hJ.trans (hV 0 x₀).symm⟩

-- Optimal iff u(t) = K_t x(t) + κ_t
/-- The optimal tracking input is the affine state feedback `u(t) = K_t x(t) + κ_t`,
`κ_t = -S_t⁻¹g_t`: under the hypotheses of `lqr_tracking_value_eq`, a trajectory `(x, u)` of
`x(t + 1) = Ax(t) + Bu(t)`, `t < N`, from `x(0) = x₀` has tracking cost `J(U)` (`lqrCost` of the
deviations) equal to `V_0(x₀)` iff `u(t) = K_t x(t) + κ_t` for every `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 20.4. -/
@[blueprint "thm:lqrCost-tracking-eq-value-iff"
  (title := "LQR tracking: the optimal input is an affine feedback")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, $N \ge 1$ and
    $x_0 \in \mathbb{R}^n$, and let $\bar x : \mathbb{N} \to \mathbb{R}^n$ and
    $\bar u : \mathbb{N} \to \mathbb{R}^m$ be the desired state and input sequences. Let
    $P_t$, $K_t$, $S_t$, $g_t$, the value function $V_t$ of the tracking problem and the
    sequences $q$, $r$ be as in \cref{thm:lqr-tracking-value-eq} (with $q$, $r$ satisfying the
    recursions there), put $\kappa_t = -S_t^{-1}g_t$, and let $J_0$ be the LQR cost of the
    constant weights $Q, R$, $Q_f$ (\cref{def:lqrCost}). Let $x : \mathbb{N} \to \mathbb{R}^n$
    and $u : \mathbb{N} \to \mathbb{R}^m$ satisfy $x(0) = x_0$ and $x(t+1) = Ax(t) + Bu(t)$ for
    $t < N$. Then
    \[
    J_0(x - \bar x, u - \bar u) = V_0(x_0)
    \iff u(t) = K_tx(t) + \kappa_t \text{ for every } t < N .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~20.4.
  -/)
  (proof := /-- By the proof of \cref{thm:lqr-tracking-value-eq},
    \[
    J_0(x - \bar x, u - \bar u) = x_0^{\mathsf{T}} P_0x_0 + 2q_0^{\mathsf{T}} x_0 + r_0
    + \sum_{t=0}^{N-1}\bigl(u(t) - K_tx(t) - \kappa_t\bigr)^{\mathsf{T}}
    S_t\bigl(u(t) - K_tx(t) - \kappa_t\bigr),
    \]
    and $x_0^{\mathsf{T}} P_0x_0 + 2q_0^{\mathsf{T}} x_0 + r_0 = V_0(x_0)$. So the cost equals
    $V_0(x_0)$ iff the sum of these nonnegative terms vanishes, iff each term vanishes; since
    $S_t > 0$ (\cref{thm:riccatiSeq-gain-posDef}), this holds iff
    $u(t) = K_tx(t) + \kappa_t$ for every $t < N$. -/)]
theorem lqrCost_tracking_eq_value_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let κ : ℕ → Fin m → ℝ := fun t => -((S t)⁻¹ *ᵥ g t)
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (_ : x t = z)
        (_ : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j),
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀ ↔
        ∀ t < N, u t = K t *ᵥ x t + κ t) := by
  intro P K S g κ V hqN hrN hq hr
  have hV : ∀ (t : ℕ) (z : Fin n → ℝ), V t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)} := fun t z => by
    simp only [V, exists_prop]
  intro x u hx0 hx
  rw [hV 0 x₀]
  exact (lqr_tracking A B Q Qf R N hN hQ hQf hR x₀ xb ub q r hqN hrN hq hr).2.2.1 x u hx0 hx

end PartsD

end PartsD

end LinearSystems
