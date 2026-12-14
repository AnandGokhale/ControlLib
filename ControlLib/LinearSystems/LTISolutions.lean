/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.MatrixFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Architect

/-!
# Solutions of continuous-time LTI systems

Chapter 7 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: the
zero-input solution `x(t) = e^{At}x₀` and the state transition matrix `Φ(t, t₀) = e^{A(t-t₀)}`, the
modes of `ẋ = Ax`, phase portraits of planar systems (nodes, saddles, foci, centers, the
trace–determinant classification, polar coordinates), the forced response (variation of constants)
for piecewise-continuous inputs, the output response, change of basis and the invariants of
similarity, and sampled-data systems with a zero-order hold.

George Pappas's statements and proofs, copied from LinearSystems. Solutions here are George's
classical solutions (`IsCTSolutionOn`), not ControlLib's Carathéodory trajectories
(`ContinuousLTI.IsTrajectoryOn`); see the book-port technical-debt notes.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

@[expose] public section

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## From `Foundations/Matrix.lean` -/

/-- Helper (no book label): `(M, v) ↦ M *ᵥ v` is continuous (stated on pairs; composing
`Continuous.matrix_mulVec` with `continuous_fst`/`continuous_snd` times out since Mathlib v4.36). -/
theorem continuous_mulVec_fst_snd {κ ι : Type*} [Fintype ι] :
    Continuous fun q : Matrix κ ι ℝ × (ι → ℝ) => q.1 *ᵥ q.2 := by
  have h : (fun q : Matrix κ ι ℝ × (ι → ℝ) => q.1 *ᵥ q.2) =
      fun q i => ∑ j, q.1 i j * q.2 j := by
    ext q i; simp [mulVec, dotProduct]
  rw [h]
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

/-! ## From `Foundations/Integrals.lean` -/

/-- Helper: an invertible matrix commutes with interval integrals of vector functions. -/
lemma mulVec_intervalIntegral (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (f : ℝ → Fin n → ℝ) (a b : ℝ) :
    M *ᵥ (∫ t in a..b, f t) = ∫ t in a..b, M *ᵥ f t := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  by_cases hf : IntervalIntegrable f volume a b
  · exact (L.intervalIntegral_comp_comm hf).symm
  · have hMf : ¬ IntervalIntegrable (fun t => M *ᵥ f t) volume a b := by
      intro h
      let L' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap M⁻¹.mulVecLin
      apply hf
      have := (intervalIntegrable_iff.mp h)
      refine intervalIntegrable_iff.mpr ((L'.integrable_comp this).congr ?_)
      refine Filter.Eventually.of_forall fun t => ?_
      simp [L', mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hMf, mulVec_zero]

/-- Dictionary entry `IsPiecewiseContinuous` (book chapter 7 standing assumption on inputs, before
l07:thm:zi; module `Foundations/Integrals`): `u : [t₀, ∞) → ℝ^ι` is piecewise continuous: in every
bounded interval `[t₀, T]` it is continuous (as a function on `[t₀, ∞)`) except at the points of a
finite set `S`, and at each point of `S` in `[t₀, T]` it has finite one-sided limits (the left limit
only for points `> t₀`). Values of `u` before `t₀` play no role. Such a `u` is bounded and
interval-integrable on every `[t₀, T]`, so the response integrals are genuine. -/
@[blueprint "def:isPiecewiseContinuous"
  (title := "Piecewise-continuous input")
  (statement := /-- Let $t_0 \in \mathbb{R}$ and let $u : \mathbb{R} \to \mathbb{R}^m$ (the
    components indexed by a finite set). The input $u$ is \emph{piecewise continuous on
    $[t_0, \infty)$} if for every $T$ there is a finite set $S \subset \mathbb{R}$ such that
    \begin{itemize}
    \item the restriction of $u$ to $[t_0, \infty)$ is continuous at every
      $t \in [t_0, T] \setminus S$, and
    \item at every $s \in S \cap [t_0, T]$ the right limit $\lim_{\tau \to s^+} u(\tau)$ exists
      and, if $s > t_0$, so does the left limit $\lim_{\tau \to s^-} u(\tau)$.
    \end{itemize}
    That is, $u$ is continuous except at finitely many points in every bounded interval, at each
    of which it has one-sided limits. The values of $u$ before $t_0$ play no role.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Chapter~7 (standing assumption on inputs).
  -/)]
def IsPiecewiseContinuous {ι : Type*} (t₀ : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  ∀ T, ∃ S : Finset ℝ,
    (∀ t ∈ Set.Icc t₀ T, t ∉ S → ContinuousWithinAt u (Set.Ici t₀) t) ∧
    ∀ s ∈ S, s ∈ Set.Icc t₀ T →
      (t₀ < s → ∃ l, Tendsto u (𝓝[<] s) (𝓝 l)) ∧ ∃ r, Tendsto u (𝓝[>] s) (𝓝 r)

/-! ## From `Foundations/MatrixExp.lean` -/

/-- Helper: The continuous linear map `X ↦ X i j`. -/
private noncomputable def entryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Helper (no book label): `t ↦ e^{At}` is continuous. -/
lemma continuous_expm (A : Matrix (Fin n) (Fin n) ℝ) : Continuous ((fun t : ℝ => NormedSpace.exp (t
    • A))) := by
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Helper: `e^{A·0} = I`. -/
lemma expm_zero (A : Matrix (Fin n) (Fin n) ℝ) : NormedSpace.exp ((0 : ℝ) • A) = 1 := by
  simp

/-- Helper: `d/dt e^{At} = e^{At} A`. -/
lemma hasDerivAt_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt ((fun t : ℝ => NormedSpace.exp (t • A))) (NormedSpace.exp (t • A) * A) t := by
  exact hasDerivAt_exp_smul_const A t

/-- Helper (expm_commute). -/
lemma expm_commute (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : A * NormedSpace.exp (t • A) =
    NormedSpace.exp (t • A) * A := by
  exact ((Commute.refl A).smul_right t).exp_right

/-- Helper: `τ ↦ e^{A(T-τ)}B` is continuous. -/
lemma continuous_expm_shift_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) : Continuous fun τ => NormedSpace.exp ((T - τ) • A) * B :=
  ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mul continuous_const

/-- Helper: `e^{A(s+t)} = e^{As}e^{At}`. -/
lemma expm_add (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left s |>.smul_right t)

/-- Helper: `e^{At}e^{-At} = I`. -/
lemma expm_mul_expm_neg (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← expm_add, add_neg_cancel, expm_zero]

/-- Helper: `e^{(P⁻¹AP)t} = P⁻¹e^{At}P`. -/
lemma expm_similarity (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    NormedSpace.exp (t • (P⁻¹ * A * P)) = P⁻¹ * NormedSpace.exp (t • A) * P := by
  rw [show t • (P⁻¹ * A * P) = P⁻¹ * (t • A) * P by simp]
  exact Matrix.exp_conj' P (t • A) ((Matrix.isUnit_iff_isUnit_det P).mpr hP)

/-- Helper (no book label): `e^{As}` is injective. -/
lemma expm_mulVec_injective (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {x x' : Fin n → ℝ}
    (h : NormedSpace.exp (s • A) *ᵥ x = NormedSpace.exp (s • A) *ᵥ x') : x = x' := by
  have h1 := congrArg (NormedSpace.exp ((-s) • A) *ᵥ ·) h
  have h2 := expm_mul_expm_neg A (-s)
  rw [neg_neg] at h2
  simp only [mulVec_mulVec, h2, one_mulVec] at h1
  exact h1

/-- `l06:pro:expderivative` `t ↦ e^{At}` is differentiable on `ℝ`,
`d/dt e^{At} = Ae^{At} = e^{At}A`, `e^{A·0} = I`; so `x(t) = e^{At}x₀` satisfies `ẋ = Ax`,
`x(0) = x₀`. -/
theorem expm_deriv (A : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ ((fun t : ℝ => NormedSpace.exp (t • A))) ∧ (∀ t : ℝ, HasDerivAt ((fun t : ℝ =>
        NormedSpace.exp (t • A))) (A * NormedSpace.exp (t • A)) t) ∧
    (∀ t : ℝ, A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A) ∧ NormedSpace.exp ((0 : ℝ)
        • A) = 1 ∧
    ∀ x₀ : Fin n → ℝ, (∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ x₀) (A *ᵥ
        (NormedSpace.exp (t • A) *ᵥ x₀)) t) ∧
      NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀ = x₀ := by
  refine ⟨fun t => (hasDerivAt_expm A t).differentiableAt,
    fun t => expm_commute A t ▸ hasDerivAt_expm A t, expm_commute A, expm_zero A,
    fun x₀ => ⟨fun t => ?_, by rw [expm_zero, one_mulVec]⟩⟩
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ x₀
        map_add' := fun M N => add_mulVec M N x₀
        map_smul' := fun c M => smul_mulVec c M x₀ }
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
  rw [mulVec_mulVec, expm_commute]
  exact h

/-! ## From `Foundations/Spectrum.lean` -/

/-- Helper. -/
lemma complexify_mul {k l p : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (N : Matrix (Fin l) (Fin p) ℝ) :
    complexify (M * N) = complexify M * complexify N :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Helper (complexify_expm). -/
lemma complexify_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    complexify (NormedSpace.exp (t • A)) = NormedSpace.exp ((t : ℂ) • complexify A) := by
  have hf : Continuous (Complex.ofRealHom.mapMatrix :
      Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix :
      Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) hf (t • A)
  have h2 : (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ)
      (t • A) = (t : ℂ) • complexify A := by
    ext i j; simp [complexify]
  rw [h2] at this
  exact this

/-- Helper (no book label, l15:def:stabilizable): `complexify 1 = 1`. -/
lemma complexify_one' : complexify (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

/-! ## From `Foundations/JordanForm.lean` -/

/-- Dictionary entry `IsJordanForm` (book l04:thm:jordan; module `Foundations/JordanForm`): `J`
is in Jordan form: upper bidiagonal, every superdiagonal entry is `0` or `1`, and a `1` at
`(i, i+1)` joins two equal diagonal entries (so the `1`s delimit the Jordan blocks). -/
@[blueprint "def:isJordanForm"
  (title := "Matrix in Jordan form")
  (statement := /-- A matrix $J \in \mathbb{C}^{n\times n}$ is \emph{in Jordan form} if
    \begin{itemize}
    \item $J_{ij} = 0$ unless $j = i$ or $j = i + 1$ ($J$ is upper bidiagonal), and
    \item every superdiagonal entry $J_{i,i+1}$ is $0$ or $1$, and $J_{i,i+1} = 1$ only if
      $J_{ii} = J_{i+1,i+1}$.
    \end{itemize}
    Equivalently, $J = \operatorname{diag}\bigl(J_{k_1}(\lambda_1), \dots,
    J_{k_q}(\lambda_q)\bigr)$ is block diagonal with Jordan blocks (\cref{def:jordanBlock})
    placed consecutively along the diagonal, the superdiagonal zeros separating the blocks; it is
    a Jordan matrix (\cref{def:jordanMatrix}) laid out in order.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.8.
  -/)]
def IsJordanForm (J : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → J i j = 0) ∧
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 ∨ (J i j = 1 ∧ J i i = J j j)

/-! ## From `Foundations/MatrixFunction.lean` -/

/-- `l06:thm:jordanblock` (part: e^{J_k(λ)t}) `e^{J_k(λ)t} = e^{λt}[t^{j-i}/(j-i)!]_{i ≤ j}`. -/
theorem exp_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (μ : 𝕂) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • jordanBlock k μ) = NormedSpace.exp ((t : 𝕂) * μ) •
      Matrix.of fun i j : Fin k =>
        if i ≤ j then (t : 𝕂) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  set N := jordanBlock k (0 : 𝕂)
  have hsplit : (t : 𝕂) • jordanBlock k μ =
      ((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) + (t : 𝕂) • N := by
    rw [jordanBlock_eq_smul_one_add, smul_add, smul_smul]
  have hcomm : Commute (((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) ((t : 𝕂) • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have h1 : NormedSpace.exp (((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) =
      NormedSpace.exp ((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      NormedSpace.algebraMap_exp_comm]
    rfl
  have h2 : NormedSpace.exp ((t : 𝕂) • N) = ∑ l ∈ Finset.range k,
      ((l.factorial : 𝕂)⁻¹ * (t : 𝕂) ^ l) • N ^ l := by
    rw [NormedSpace.exp_eq_tsum 𝕂]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_pow, smul_smul]
    · intro l hl
      rw [smul_pow, jordanBlock_zero_pow_eq_zero k l (by simpa using hl), smul_zero,
        smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, h1, h2, smul_one_mul]
  congr 1
  ext i j
  rw [sum_smul_jordanBlock_zero_pow_apply, of_apply]
  split_ifs
  · rw [div_eq_mul_inv, mul_comm]
  · rfl

/-! ## From `Foundations/LinearODE.lean` -/

/-- Helper (no book label, l07:thm:zi): two solutions on `ℝ` of `ẋ = Lx` (`L` a continuous linear
map) that agree at one time agree everywhere. -/
theorem eq_of_hasDerivAt_clm_of_eq_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E
    →L[ℝ] E)
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (L (f t)) t) (hg : ∀ t, HasDerivAt g (L (g t)) t)
    (t₀ : ℝ) (h : f t₀ = g t₀) : f = g :=
  ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (K := ‖L‖₊)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩)
    (fun t => ⟨hg t, trivial⟩) h

/-- `l07:thm:zi` For `A ∈ ℝ^{n×n}` and `x₀ ∈ ℝⁿ`, the initial value problem `ẋ = Ax`,
`x(0) = x₀` has exactly one differentiable solution `x : ℝ → ℝⁿ`, namely `x(t) = e^{At}x₀`.
DECISION: "differentiable solution `x : ℝ → ℝⁿ`" is `∀ t, HasDerivAt x (A *ᵥ x t) t` (two-sided,
every real `t`); stated as: exactly one solution exists, `e^{At}x₀` is a solution, and every
solution equals it on all of `ℝ`. -/
private theorem zero_input (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    (∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x 0 = x₀) ∧
    ((∀ t : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) *ᵥ x₀) (A *ᵥ (NormedSpace.exp (t •
        A) *ᵥ x₀)) t) ∧
      NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = x₀ →
      ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ x₀ := by
  have hE := (expm_deriv A).2.2.2.2 x₀
  have huniq : ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = x₀ →
      ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ x₀ := fun x hx h0 t =>
    congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hE.1 0
      (by rw [h0, hE.2])) t
  exact ⟨⟨fun s : ℝ => NormedSpace.exp (s • A) *ᵥ x₀, hE, fun y hy => funext (huniq y hy.1 hy.2)⟩,
      hE, huniq⟩

/-- `l07:thm:zit0` For every `t₀ ∈ ℝ` and `x₀ ∈ ℝⁿ`, `ẋ = Ax`, `x(t₀) = x₀` has the unique
solution `x(t) = e^{A(t-t₀)}x₀`, `t ∈ ℝ`.
DECISION: solutions as in `l07:thm:zi` (differentiable on all of `ℝ`). -/
private theorem zero_input_t0 (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    (∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x t₀ = x₀) ∧
    ((∀ t, HasDerivAt (fun s => NormedSpace.exp ((s - t₀) • A) *ᵥ x₀) (A *ᵥ (NormedSpace.exp ((t -
        t₀) • A) *ᵥ x₀)) t) ∧
      NormedSpace.exp ((t₀ - t₀) • A) *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ := by
  have hE := (expm_deriv A).2.2.2.2 x₀
  have hE' : (∀ t, HasDerivAt (fun s => NormedSpace.exp ((s - t₀) • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀)) t) ∧ NormedSpace.exp ((t₀ - t₀) • A) *ᵥ x₀ = x₀
          :=
    ⟨fun t => (hE.1 (t - t₀)).comp_sub_const t t₀, by rw [sub_self, hE.2]⟩
  have huniq : ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ := fun x hx h0 t =>
    congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hE'.1 t₀
      (by rw [h0, hE'.2])) t
  exact ⟨⟨fun s => NormedSpace.exp ((s - t₀) • A) *ᵥ x₀, hE', fun y hy => funext (huniq y hy.1
      hy.2)⟩, hE',
    huniq⟩

/-- `l07:def:stm` The state transition matrix of `ẋ = Ax` is `Φ(t, t₀) = e^{A(t-t₀)}`,
`t, t₀ ∈ ℝ`, so that the solution from `x(t₀)` is `x(t) = Φ(t, t₀)x(t₀)`. -/
private theorem stm_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t t₀ : ℝ, NormedSpace.exp ((t - t₀) • A) = NormedSpace.exp ((t - t₀) • A)) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      ∀ t t₀ : ℝ, x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x t₀ :=
  ⟨fun _ _ => rfl, fun x hx t t₀ =>
    (zero_input_t0 A t₀ (x t₀)).2.2 x hx rfl t⟩

/-- Helper (no book label, l07:pro:stm): every complex square matrix has its eigenvalues listed
with repetition, `χ_B = ∏ (X - μᵢ)`. -/
theorem exists_charpoly_eq_prod_X_sub_C (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ mu : Fin n → ℂ, B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) := by
  have hcard : B.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hl : B.charpoly.roots.toList.length = n := by rw [Multiset.length_toList, hcard]
  have hprod : (B.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod =
      B.charpoly := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq B.charpoly_monic
      (by rw [hcard, charpoly_natDegree_eq_dim, Fintype.card_fin])
  refine ⟨fun i => B.charpoly.roots.toList.get (Fin.cast hl.symm i), ?_⟩
  refine hprod.symm.trans ?_
  rw [← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hl) _ _ fun _ => rfl

/-- Helper (no book label, l07:pro:stm): `det e^{At} = e^{t tr A}`. -/
theorem det_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • A)).det = Real.exp (t * A.trace) := by
  apply Complex.ofReal_injective
  obtain ⟨mu, hmu⟩ := exists_charpoly_eq_prod_X_sub_C ((t : ℂ) • complexify A)
  have h1 : ((NormedSpace.exp (t • A)).det : ℂ) = (complexify (NormedSpace.exp (t • A))).det :=
    Complex.ofRealHom.map_det (NormedSpace.exp (t • A))
  have h2 : (complexify A).trace = (A.trace : ℂ) := by
    simp [complexify, Matrix.trace]
  rw [h1, complexify_expm, det_exp_eq_exp_trace _ mu hmu, trace_smul, h2,
    Complex.ofReal_exp, smul_eq_mul, Complex.ofReal_mul]

/-- `l07:pro:stm` For all `t, s, r ∈ ℝ`: (i) `Φ(t, t) = I`; (ii) `Φ(t, s)Φ(s, r) = Φ(t, r)`;
(iii) `Φ(t, s)` is invertible with `Φ(t, s)⁻¹ = Φ(s, t)`; (iv) `∂Φ(t, s)/∂t = AΦ(t, s)` and
`∂Φ(t, s)/∂s = -Φ(t, s)A`; (v) `det Φ(t, s) = e^{(t-s) tr A}`.
DECISION: derivatives of matrix-valued functions in the (entrywise-equivalent) `linftyOp` norm,
as `expm_deriv` (Ch. 6). -/
private theorem stm_props (A : Matrix (Fin n) (Fin n) ℝ) (t s r : ℝ) :
    NormedSpace.exp ((t - t) • A) = 1 ∧ NormedSpace.exp ((t - s) • A) * NormedSpace.exp ((s - r) •
        A) = NormedSpace.exp ((t - r) • A) ∧
    IsUnit (NormedSpace.exp ((t - s) • A)).det ∧ (NormedSpace.exp ((t - s) • A))⁻¹ =
        NormedSpace.exp ((s - t) • A) ∧
    HasDerivAt (fun t' => NormedSpace.exp ((t' - s) • A)) (A * NormedSpace.exp ((t - s) • A)) t ∧
    HasDerivAt (fun s' => NormedSpace.exp ((t - s') • A)) (-(NormedSpace.exp ((t - s) • A) * A)) s ∧
    (NormedSpace.exp ((t - s) • A)).det = Real.exp ((t - s) * A.trace) := by
  have hmul : ∀ a b c : ℝ, NormedSpace.exp ((a - b) • A) * NormedSpace.exp ((b - c) • A) =
      NormedSpace.exp ((a - c) • A) := fun a b c => by
    rw [← expm_add]
    congr 1
    ring
  have hid : ∀ a : ℝ, NormedSpace.exp ((a - a) • A) = 1 := fun a => by
    rw [sub_self, expm_zero]
  have hinv : NormedSpace.exp ((t - s) • A) * NormedSpace.exp ((s - t) • A) = 1 := by rw [hmul, hid]
  refine ⟨hid t, hmul t s r, isUnit_det_of_right_inverse hinv, inv_eq_right_inv hinv, ?_, ?_,
    det_expm A (t - s)⟩
  · rw [expm_commute]
    exact (hasDerivAt_expm A (t - s)).comp_sub_const t s
  · have h := (hasDerivAt_expm A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine h.congr_deriv ?_
    simp

/-- Helper (no book label, l07:pro:modes): uniqueness for the complexified equation
`ż = (complexify A) z`. -/
theorem eq_of_hasDerivAt_complexify_mulVec_of_eq_at (A : Matrix (Fin n) (Fin n) ℝ) {z w : ℝ → Fin n
    → ℂ}
    (hz : ∀ t, HasDerivAt z (complexify A *ᵥ z t) t) (hw : ∀ t, HasDerivAt w (complexify A *ᵥ w t)
        t)
    (t₀ : ℝ) (h : z t₀ = w t₀) : z = w :=
  eq_of_hasDerivAt_clm_of_eq_at (((complexify A).mulVecLin).restrictScalars
      ℝ).toContinuousLinearMap hz hw
      t₀ h

/-- Helper (no book label, l07:pro:modes): for an eigenpair `(λ, v)` of `complexify A`,
`t ↦ c e^{λt} v` solves `ż = (complexify A) z`. -/
theorem hasDerivAt_mul_cexp_smul_of_complexify_mulVec_eq_smul (A : Matrix (Fin n) (Fin n) ℝ) (lam c
    : ℂ)
    (v : Fin n → ℂ)
    (hv : complexify A *ᵥ v = lam • v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (c * Complex.exp (lam * s)) • v)
      (complexify A *ᵥ ((c * Complex.exp (lam * t)) • v)) t := by
  have h := ((((hasDerivAt_id t).ofReal_comp.const_mul lam).cexp).const_mul c).smul_const v
  refine h.congr_deriv ?_
  rw [mulVec_smul, hv, smul_smul]
  simp only [id, Complex.ofReal_one]
  ring_nf

/-- `l07:pro:modes` (part: (i)) If `Ax₀ = λx₀` then the solution from `x₀` is `e^{λt}x₀`.
DECISION: two readings, both stated: `λ`, `x₀` real and `x` a real solution; `λ`, `x₀` complex
and `z` a solution of the complexified equation `ż = (complexify A) z`. -/
private theorem modes_eigenvector (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (lam : ℝ) (x : ℝ → Fin n → ℝ), (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      A *ᵥ x 0 = lam • x 0 → ∀ t, x t = Real.exp (lam * t) • x 0) ∧
    ∀ (lam : ℂ) (z : ℝ → Fin n → ℂ), (∀ t, HasDerivAt z (complexify A *ᵥ z t) t) →
      complexify A *ᵥ z 0 = lam • z 0 → ∀ t : ℝ, z t = Complex.exp (lam * t) • z 0 := by
  refine ⟨fun lam x hx hv t => ?_, fun lam z hz hv t => ?_⟩
  · have hy : ∀ t, HasDerivAt (fun s => Real.exp (lam * s) • x 0)
        (A *ᵥ (Real.exp (lam * t) • x 0)) t := fun t => by
      refine (((hasDerivAt_id t).const_mul lam).exp.smul_const (x 0)).congr_deriv ?_
      rw [mulVec_smul, hv, smul_smul]
      simp only [id]
      ring_nf
    exact congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hy 0
      (by simp)) t
  · have hy : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 * Complex.exp (lam * s)) • z 0)
        (complexify A *ᵥ ((1 * Complex.exp (lam * t)) • z 0)) t :=
            hasDerivAt_mul_cexp_smul_of_complexify_mulVec_eq_smul A lam 1 (z 0) hv
    have := congrFun (eq_of_hasDerivAt_complexify_mulVec_of_eq_at A hz hy 0 (by simp)) t
    simpa using this

/-- Helper (no book label, l07:pro:modes): a real solution of `ẋ = Ax`, viewed as complex, solves
`ż = (complexify A) z`. -/
theorem hasDerivAt_ofReal_complexify_mulVec (A : Matrix (Fin n) (Fin n) ℝ) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (t : ℝ) :
    HasDerivAt (fun s j => (x s j : ℂ)) (complexify A *ᵥ fun j => (x t j : ℂ)) t := by
  refine hasDerivAt_pi.2 fun j => ?_
  refine (hasDerivAt_pi.1 (hx t) j).ofReal_comp.congr_deriv ?_
  simp [complexify, mulVec, dotProduct]

/-- If the complexification `A_ℂ` of `A` has `n` linearly independent eigenvectors `vᵢ`,
`A_ℂ vᵢ = λᵢvᵢ`, and a solution of `ẋ = Ax` (differentiable at every real `t`) starts at
`x(0) = ∑ βᵢvᵢ`, then `x(t) = ∑ βᵢe^{λᵢt}vᵢ` for every real `t` (both sides read in `ℂⁿ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.1. -/
@[blueprint "thm:modes-diagonalizable"
  (title := "Modes of a diagonalizable matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ with complexification
    $A_{\mathbb C} \in \mathbb{C}^{n\times n}$ (\cref{def:matrix-complexify}). Let
    $v_1, \dots, v_n \in \mathbb{C}^n$ be linearly independent eigenvectors of $A_{\mathbb C}$,
    $A_{\mathbb C}v_i = \lambda_i v_i$ with $\lambda_i \in \mathbb{C}$, and let
    $\beta_1, \dots, \beta_n \in \mathbb{C}$. Let $x : \mathbb{R} \to \mathbb{R}^n$ be
    differentiable at every $t \in \mathbb{R}$ with $\dot x(t) = Ax(t)$ for all
    $t \in \mathbb{R}$ and, viewed in $\mathbb{C}^n$, $x(0) = \sum_{i=1}^n \beta_i v_i$. Then,
    in $\mathbb{C}^n$,
    \[
    x(t) = \sum_{i=1}^n \beta_i e^{\lambda_i t} v_i \qquad \text{for all } t \in \mathbb{R} .
    \]
    Linear independence is not needed for the formula; it only makes the $\beta_i$ unique.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.1.
  -/)
  (proof := /-- Viewed in $\mathbb{C}^n$, $x$ solves $\dot z = A_{\mathbb C}z$. Each
    $t \mapsto \beta_i e^{\lambda_i t}v_i$ has derivative
    $\lambda_i\beta_i e^{\lambda_i t}v_i = A_{\mathbb C}(\beta_i e^{\lambda_i t}v_i)$, so by
    linearity $w(t) = \sum_i \beta_i e^{\lambda_i t}v_i$ also solves $\dot z = A_{\mathbb C}z$,
    and $w(0) = \sum_i \beta_i v_i = x(0)$. Uniqueness for this linear equation gives
    $x = w$. -/)]
theorem modes_diagonalizable (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (hv : ∀ i, complexify A *ᵥ v i = lam i • v i)
    (hli : LinearIndependent ℂ v) (β : Fin n → ℂ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (h0 : (fun j => (x 0 j : ℂ)) = ∑ i, β i • v i) :
    ∀ t : ℝ, (fun j => (x t j : ℂ)) = ∑ i, (β i * Complex.exp (lam i * t)) • v i := by
  -- linear independence is not needed for the formula (it only makes the `βᵢ` unique)
  have _ := hli
  intro t
  have hw : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ∑ i, (β i * Complex.exp (lam i * s)) • v i)
      (complexify A *ᵥ ∑ i, (β i * Complex.exp (lam i * t)) • v i) t := fun t => by
    rw [mulVec_sum]
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_mul_cexp_smul_of_complexify_mulVec_eq_smul A
        (lam i) (β
        i) (v i) (hv i) t
  exact congrFun (eq_of_hasDerivAt_complexify_mulVec_of_eq_at A
      (hasDerivAt_ofReal_complexify_mulVec A hx) hw 0
      (by simp [h0])) t

/-- Helper (no book label, l07:pro:modes): the matrix exponential commutes with reindexing. -/
theorem exp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (X : Matrix ι ι ℂ) :
    NormedSpace.exp (reindex e e X) = reindex e e (NormedSpace.exp X) :=
  (NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e) (continuous_id.matrix_reindex e e) X).symm

/-- Helper (no book label, l07:pro:modes): every entry of `t ↦ e^{Bt}` (complex `B`, eigenvalues
`μᵢ` listed with repetition) lies in the span of the functions `tʲe^{μᵢt}`, `j < n`. -/
theorem exp_smul_apply_mem_span_pow_mul_cexp (B : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (k l : Fin n) :
    (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • B)) k l) ∈ Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n => fun t : ℝ => (t : ℂ) ^ (p.2 : ℕ) *
        Complex.exp (mu p.1 * t)) := by
  classical
  set V := Submodule.span ℂ (Set.range fun p : Fin n × Fin n => fun t : ℝ =>
    (t : ℂ) ^ (p.2 : ℕ) * Complex.exp (mu p.1 * t))
  obtain ⟨s, lam, hinj, hrange⟩ := exists_injective_range_eq_spectrum B
  obtain ⟨q, ev, kk, h, M, hM, hA⟩ := exists_eq_mul_jordanMatrix_mul_inv B lam hinj hrange
  set σ := finSigmaFinEquiv.trans (finCongr h)
  set μ : Fin q → ℂ := fun b => lam (ev b)
  set J := jordanMatrix μ kk (finSigmaFinEquiv.trans (finCongr h))
  have hblock : ∀ (b : Fin q) (i j : Fin (kk b)),
      (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) ∈ V := by
    intro b i j
    obtain ⟨i0, hi0⟩ := (mem_spectrum_iff_of_charpoly_eq_prod B mu hmu (μ b)).mp
      (hrange ▸ Set.mem_range_self (ev b))
    have hkn : kk b ≤ n := h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
    have hEJ : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j =
        Complex.exp ((t : ℂ) * μ b) *
          if i ≤ j then (t : ℂ) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ) else 0 := by
      intro t
      refine (congrFun₂ (exp_jordanBlock (kk b) (μ b) t) i j).trans ?_
      rw [Complex.exp_eq_exp_ℂ]
      rfl
    by_cases hij : i ≤ j
    · have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) =
          ((((j : ℕ) - i).factorial : ℂ)⁻¹) • fun t : ℝ =>
            (t : ℂ) ^ (((⟨(j : ℕ) - i, by omega⟩ : Fin n) : ℕ)) * Complex.exp (mu i0 * t) := by
        funext t
        rw [hEJ t, ite_eq_left hij]
        simp only [Pi.smul_apply, smul_eq_mul, hi0]
        ring_nf
      rw [e]
      exact V.smul_mem _ (Submodule.subset_span ⟨(i0, ⟨(j : ℕ) - i, by omega⟩), rfl⟩)
    · have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) = 0 := by
        funext t
        rw [hEJ t, ite_eq_right hij, mul_zero]
        rfl
      rw [e]
      exact V.zero_mem
  have hJ : ∀ u w : Fin n, (fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w) ∈ V := by
    intro u w
    have he : ∀ t : ℝ, (t : ℂ) • J =
        reindex σ σ (blockDiagonal' fun b => (t : ℂ) • jordanBlock (kk b) (μ b)) := by
      intro t
      rw [show (fun b => (t : ℂ) • jordanBlock (kk b) (μ b)) =
        (t : ℂ) • fun b => jordanBlock (kk b) (μ b) from rfl, blockDiagonal'_smul]
      rfl
    have hE : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • J) = reindex σ σ
        (blockDiagonal' fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) := by
      intro t
      rw [he, exp_reindex, Matrix.exp_blockDiagonal']
      congr 2
      funext b
      exact NormedSpace.map_exp (Pi.evalRingHom _ b) (continuous_apply b) _
    have hf : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w) = fun t : ℝ =>
        blockDiagonal' (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)))
          (σ.symm u) (σ.symm w) := funext fun t => by rw [hE t]; rfl
    rw [hf]
    obtain ⟨⟨b, i⟩, hu⟩ : ∃ x, σ.symm u = x := ⟨_, rfl⟩
    obtain ⟨⟨b', j⟩, hw⟩ : ∃ x, σ.symm w = x := ⟨_, rfl⟩
    rw [hu, hw]
    by_cases hb : b = b'
    · subst hb
      have e : (fun t : ℝ => blockDiagonal'
          (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) ⟨b, i⟩ ⟨b, j⟩) =
          fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j :=
        funext fun t => blockDiagonal'_apply_eq _ _ _ _
      rw [e]
      exact hblock b i j
    · have e : (fun t : ℝ => blockDiagonal'
          (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) ⟨b, i⟩ ⟨b', j⟩) = 0 :=
        funext fun t => blockDiagonal'_apply_ne _ _ _ hb
      rw [e]
      exact V.zero_mem
  have hconj : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) =
      M * NormedSpace.exp ((t : ℂ) • J) * M⁻¹ := by
    intro t
    rw [hA, show (t : ℂ) • (M * J * M⁻¹) = M * ((t : ℂ) • J) * M⁻¹ by
      simp,
      Matrix.exp_conj M _ ((Matrix.isUnit_iff_isUnit_det M).mpr hM)]
  have e : (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • B)) k l) =
      ∑ w, ∑ u, (M k u * M⁻¹ w l) • fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w := by
    funext t
    rw [hconj t]
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [e]
  exact Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun u _ => V.smul_mem _ (hJ u w)

/-- `l07:pro:modes` (part: (iii)) Every entry of `x(t)` is a finite linear combination of the
functions `tʲe^{λᵢt}`, `λᵢ` an eigenvalue of `A`, `0 ≤ j < n`; for a non-real `λₖ = αₖ + iβₖ`
the functions `tʲe^{αₖt}cos βₖt` and `tʲe^{αₖt}sin βₖt` appear instead.
DECISION: eigenvalues listed with repetition, `χ_{complexify A} = ∏ (X - μᵢ)`; the first claim is a
complex combination, the second a real combination of `tʲe^{(Re μᵢ)t}cos((Im μᵢ)t)` and
`tʲe^{(Re μᵢ)t}sin((Im μᵢ)t)` (for real `μᵢ` these are `tʲe^{μᵢt}` and `0`). -/
private theorem modes_general (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (x : ℝ → Fin n → ℝ) (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (k : Fin n) :
    (∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ,
      (x t k : ℂ) = ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
    ∃ a b : Fin n → Fin n → ℝ, ∀ t : ℝ,
      x t k = ∑ i, ∑ j : Fin n, t ^ (j : ℕ) * Real.exp ((mu i).re * t) *
        (a i j * Real.cos ((mu i).im * t) + b i j * Real.sin ((mu i).im * t)) := by
  have hsol := (zero_input A (x 0)).2.2 x hx rfl
  have hmem : (fun t : ℝ => (x t k : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n => fun t : ℝ => (t : ℂ) ^ (p.2 : ℕ) *
        Complex.exp (mu p.1 * t)) := by
    have e : (fun t : ℝ => (x t k : ℂ)) =
        ∑ l, (x 0 l : ℂ) • fun t : ℝ => (NormedSpace.exp ((t : ℂ) • complexify A)) k l := by
      funext t
      rw [hsol t, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← complexify_expm]
      simp [complexify, mulVec, dotProduct, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (exp_smul_apply_mem_span_pow_mul_cexp _ mu hmu k l)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hc1 : ∀ t : ℝ, (x t k : ℂ) =
      ∑ i, ∑ j : Fin n, c (i, j) * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) := by
    intro t
    rw [← congrFun hc t, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨⟨fun i j => c (i, j), hc1⟩, fun i j => (c (i, j)).re, fun i j => -(c (i, j)).im,
    fun t => ?_⟩
  have h := congrArg Complex.re (hc1 t)
  rw [Complex.ofReal_re] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
    Complex.exp_im, Complex.mul_im]
  ring_nf

/-- Helper (no book label, l07:lem:realjordan): derivative of a planar curve `s ↦ (a s, b s)`. -/
theorem hasDerivAt_vecCons_fin_two {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => ![a s, b s]) ![a', b'] t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using ha
  · simpa using hb

/-- The exponential of the real Jordan block `J_r = [α -β; β α]`:
`e^{J_r t} = e^{αt} [cos βt -sin βt; sin βt cos βt]`. This is the exponential part of the real
Jordan form for a complex pair (the similarity is `real_jordan_inv_mul_mul`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 7.1. -/
@[blueprint "thm:expm-rotation"
  (title := "Exponential of a real Jordan block")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ and $J_r = \begin{bmatrix}\alpha & -\beta\\
    \beta & \alpha\end{bmatrix}$. Then for every $t \in \mathbb{R}$
    \[
    e^{J_rt} = e^{\alpha t}\begin{bmatrix}\cos\beta t & -\sin\beta t\\ \sin\beta t & \cos\beta
    t\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~7.1.
  -/)
  (proof := /-- Fix $w \in \mathbb{R}^2$ and let $f(s) = e^{\alpha s}\left[\begin{smallmatrix}
    \cos\beta s & -\sin\beta s\\ \sin\beta s & \cos\beta s\end{smallmatrix}\right] w$.
    Differentiating, $\dot f(s) = J_r f(s)$, and $f(0) = w$. By uniqueness of solutions of
    $\dot x = J_r x$ (Theorem~7.1), $f(t) = e^{J_rt}w$. As $w$ is arbitrary, the two matrices
    agree. -/)]
theorem expm_rotation (α β t : ℝ) :
    NormedSpace.exp (t • (!![α, -β; β, α])) = Real.exp (α * t) • !![Real.cos (β * t), -Real.sin (β
        * t);
      Real.sin (β * t), Real.cos (β * t)] := by
  set Jr : Matrix (Fin 2) (Fin 2) ℝ := !![α, -β; β, α]
  refine ext_of_mulVec_single fun j => ?_
  set w : Fin 2 → ℝ := Pi.single j 1
  set f : ℝ → Fin 2 → ℝ := fun s =>
    ![Real.exp (α * s) * (Real.cos (β * s) * w 0 - Real.sin (β * s) * w 1),
      Real.exp (α * s) * (Real.sin (β * s) * w 0 + Real.cos (β * s) * w 1)] with hf
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * s) * α) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul α).exp
  have hC : ∀ s, HasDerivAt (fun s => Real.cos (β * s)) (-Real.sin (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).cos
  have hS : ∀ s, HasDerivAt (fun s => Real.sin (β * s)) (Real.cos (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).sin
  have hder : ∀ s, HasDerivAt f (Jr *ᵥ f s) s := fun s => by
    have h := hasDerivAt_vecCons_fin_two
      ((hE s).mul (((hC s).mul_const (w 0)).sub ((hS s).mul_const (w 1))))
      ((hE s).mul (((hS s).mul_const (w 0)).add ((hC s).mul_const (w 1))))
    refine h.congr_deriv ?_
    ext i
    fin_cases i <;> simp [Jr, f, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h0 : f 0 = w := by
    ext i
    fin_cases i <;> simp [f]
  have hsol := (zero_input Jr w).2.2 f hder h0 t
  rw [← hsol]
  ext i
  fin_cases i <;> simp [f, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `l07:lem:realjordan` Let `A ∈ ℝ^{2×2}` have the eigenvalue `λ = α + iβ`, `β ≠ 0`, with
eigenvector `v = v_r + iv_i` (`v_r, v_i ∈ ℝ²`). Then `M = [v_i v_r]` is invertible,
`M⁻¹AM = J_r = [α -β; β α]` and `e^{J_r t} = e^{αt}[cos βt -sin βt; sin βt cos βt]`.
DECISION: an eigenvector is nonzero; `M` has columns `v_i`, `v_r`. -/
private theorem real_jordan (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0) (vr vi : Fin 2 →
    ℝ)
    (hv0 : (fun j => ((vr j : ℂ) + vi j * Complex.I)) ≠ 0)
    (hv : complexify A *ᵥ (fun j => ((vr j : ℂ) + vi j * Complex.I)) =
      ((α : ℂ) + β * Complex.I) • fun j => ((vr j : ℂ) + vi j * Complex.I)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![vi 0, vr 0; vi 1, vr 1]
    let Jr : Matrix (Fin 2) (Fin 2) ℝ := !![α, -β; β, α]
    IsUnit M.det ∧ M⁻¹ * A * M = Jr ∧
    ∀ t : ℝ, NormedSpace.exp (t • Jr) = Real.exp (α * t) • !![Real.cos (β * t), -Real.sin (β * t);
      Real.sin (β * t), Real.cos (β * t)] := by
  intro M Jr
  have hre : ∀ j, A j 0 * vr 0 + A j 1 * vr 1 = α * vr j - β * vi j := fun j => by
    have e := congrArg Complex.re (congrFun hv j)
    simpa [complexify, mulVec, dotProduct, Fin.sum_univ_two] using e
  have him : ∀ j, A j 0 * vi 0 + A j 1 * vi 1 = β * vr j + α * vi j := fun j => by
    have e := congrArg Complex.im (congrFun hv j)
    simp [complexify, mulVec, dotProduct, Fin.sum_univ_two] at e
    linarith
  have hS : 0 < vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2 := by
    by_contra hneg
    have h0 : vr 0 = 0 ∧ vr 1 = 0 ∧ vi 0 = 0 ∧ vi 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (vr 0), sq_nonneg (vr 1),
        sq_nonneg (vi 0), sq_nonneg (vi 1)]
    apply hv0
    funext j
    fin_cases j <;> simp [h0]
  have hkey : β * (vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2) =
      (A 0 1 - A 1 0) * (vr 0 * vi 1 - vr 1 * vi 0) := by
    linear_combination (-vr 0) * him 0 - vr 1 * him 1 + vi 0 * hre 0 + vi 1 * hre 1
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    intro h0
    have : β * (vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2) = 0 := by
      rw [hkey]
      linear_combination (-(A 0 1 - A 1 0)) * h0
    rcases mul_eq_zero.mp this with h | h
    · exact hβ h
    · exact hS.ne' h
  have hAM : A * M = M * Jr := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Jr, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hre 0, hre 1, him 0, him 1]
  refine ⟨hdet, ?_, expm_rotation α β⟩
  rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-! ## From `Model/DT.lean` -/

/-! ## From `Model/LTI.lean` -/

/-- Dictionary entry `IsCTSolutionOn` (book l07:thm:forced and the chapter 7 introduction; module
`Model/LTI`): `x` solves `ẋ = Ax + Bu` on `[t₀, ∞)` for a piecewise-continuous input: `x` is
continuous on `[t₀, ∞)`, and at every `t ≥ t₀` at which `u` is continuous (within `[t₀, ∞)`) it
has derivative `Ax(t) + Bu(t)` (one-sided at `t₀`, two-sided for `t > t₀`). At a jump of `u` only
continuity of `x` is required (the book's one-sided derivatives there follow). Values of `x` before
`t₀` play no role. This is the classical solution notion, not ControlLib's Carathéodory
`ContinuousLTV.IsTrajectoryOn`. -/
@[blueprint "def:isCTSolutionOn"
  (title := "Solution of $\\dot x = Ax + Bu$ on $[t_0, \\infty)$")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set), $t_0 \in \mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R}^m$.
    A function $x : \mathbb{R} \to \mathbb{R}^n$ is a \emph{solution of $\dot x = Ax + Bu$ on
    $[t_0, \infty)$} if
    \begin{itemize}
    \item $x$ is continuous on $[t_0, \infty)$, and
    \item at every $t \ge t_0$ at which the restriction of $u$ to $[t_0, \infty)$ is continuous,
      the restriction of $x$ to $[t_0, \infty)$ is differentiable with
      \[
      \dot x(t) = Ax(t) + Bu(t)
      \]
      (a right derivative at $t = t_0$).
    \end{itemize}
    At a discontinuity of $u$ only continuity of $x$ is required; the values of $x$ before $t_0$
    play no role. This is the classical solution notion, distinct from ControlLib's
    trajectories \cref{def:continuousLTV-isTrajectoryOn} (Carath\'eodory solutions).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3 and the introduction to Chapter~7.
  -/)]
def IsCTSolutionOn {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) ι ℝ) (t₀ : ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici t₀) ∧
    ∀ t, t₀ ≤ t → ContinuousWithinAt u (Set.Ici t₀) t →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t

/-- Dictionary entry `finalState` (book l07:thm:forced; module `Structure/Controllability`): the
variation-of-constants formula from time `0`, `x(T) = e^{AT}x₀ + ∫₀ᵀ e^{A(T-τ)}Bu(τ) dτ`. For a
piecewise-continuous `u` and `T ≥ 0` it is the state at time `T` of the solution of
`ẋ = Ax + Bu`, `x(0) = x₀`, in the classical sense of `IsCTSolutionOn` (not ControlLib's
Carathéodory `ContinuousLTV.IsTrajectoryOn`). -/
@[blueprint "def:finalState"
  (title := "Variation-of-constants formula (final state)")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ (the
    columns indexed by a finite set), $T \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$ and
    $u : \mathbb{R} \to \mathbb{R}^m$. The \emph{final state} at time $T$ is
    \[
    x(T) = e^{AT}x_0 + \int_0^T e^{A(T-\tau)}Bu(\tau)\,d\tau ,
    \]
    the integral being oriented ($\int_0^T = -\int_T^0$ for $T < 0$). For $u$ piecewise
    continuous on $[0, \infty)$ (\cref{def:isPiecewiseContinuous}) and $T \ge 0$ it is the value
    at $T$ of the unique solution of $\dot x = Ax + Bu$, $x(0) = x_0$
    (\cref{thm:isCTSolutionOn-finalState}, \cref{thm:eq-finalState-of-isCTSolutionOn}); that
    solution is meant in the classical sense of \cref{def:isCTSolutionOn}, distinct from
    ControlLib's trajectories \cref{def:continuousLTV-isTrajectoryOn} (Carath\'eodory solutions).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3.
  -/)]
noncomputable def finalState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  NormedSpace.exp (T • A) *ᵥ x₀ + ∫ τ in (0)..T, NormedSpace.exp ((T - τ) • A) *ᵥ (B *ᵥ u τ)

/-- Helper (no book label, l07:thm:forced): a piecewise-continuous input is bounded on every
`[t₀, T]`. -/
theorem exists_norm_le_Icc_of_isPiecewiseContinuous {ι : Type*} [Fintype ι] {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (T : ℝ) : ∃ K, ∀ t ∈ Set.Icc t₀ T, ‖u t‖ ≤ K := by
  obtain ⟨S, hc, hj⟩ := hu T
  refine isCompact_Icc.induction_on (p := fun s => ∃ K, ∀ t ∈ s, ‖u t‖ ≤ K)
    ⟨0, by simp⟩ (fun s s' hss ⟨K, hK⟩ => ⟨K, fun t ht => hK t (hss ht)⟩)
    (fun s s' ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ => ⟨max K₁ K₂, fun t ht => ht.elim
      (fun h => (h₁ t h).trans (le_max_left _ _)) (fun h => (h₂ t h).trans (le_max_right _ _))⟩)
    ?_
  intro x hx
  suffices h : ∃ K, ∀ᶠ y in 𝓝[Set.Icc t₀ T] x, ‖u y‖ ≤ K by
    obtain ⟨K, hK⟩ := h
    exact ⟨{y | ‖u y‖ ≤ K}, hK, K, fun y hy => hy⟩
  by_cases hxS : x ∈ S
  · obtain ⟨hl, r, hr⟩ := hj x hxS hx
    have hR : ∀ᶠ y in 𝓝 x, x < y → ‖u y‖ ≤ ‖r‖ + 1 := by
      have := hr.norm.eventually (eventually_le_nhds (lt_add_one ‖r‖))
      exact eventually_nhdsWithin_iff.1 this
    have hL : ∃ L, ∀ᶠ y in 𝓝 x, y ∈ Set.Icc t₀ T → y < x → ‖u y‖ ≤ L := by
      by_cases hx0 : t₀ < x
      · obtain ⟨l, hl⟩ := hl hx0
        have := eventually_nhdsWithin_iff.1 (hl.norm.eventually (eventually_le_nhds
          (lt_add_one ‖l‖)))
        exact ⟨‖l‖ + 1, this.mono fun y hy _ hyx => hy hyx⟩
      · refine ⟨0, Eventually.of_forall fun y hy hyx => ?_⟩
        exact absurd (lt_of_le_of_lt hy.1 hyx) hx0
    obtain ⟨L, hL⟩ := hL
    refine ⟨max L (max (‖r‖ + 1) ‖u x‖), eventually_nhdsWithin_iff.2 ?_⟩
    filter_upwards [hL, hR] with y hy1 hy2 hy
    rcases lt_trichotomy y x with h | h | h
    · exact (hy1 hy h).trans (le_max_left _ _)
    · subst h; exact (le_max_right _ _).trans' (le_max_right _ _)
    · exact (hy2 h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h := (hc x hx hxS).norm.eventually (eventually_le_nhds (lt_add_one ‖u x‖))
    exact ⟨‖u x‖ + 1, nhdsWithin_mono _ Set.Icc_subset_Ici_self h⟩

/-- Helper (no book label, l07:thm:forced): a piecewise-continuous input is a.e. strongly
measurable on every `(t₀, T]`. -/
theorem aestronglyMeasurable_Ioc_of_isPiecewiseContinuous {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (T : ℝ) :
    AEStronglyMeasurable u (volume.restrict (Set.Ioc t₀ T)) := by
  obtain ⟨S, hc, -⟩ := hu T
  have hF : ((↑S : Set ℝ) ∪ {T}).Finite := S.finite_toSet.union (Set.finite_singleton T)
  refine AEStronglyMeasurable.mono_set (t := (Set.Ioo t₀ T \ ↑S) ∪ ((↑S : Set ℝ) ∪ {T}))
    ?_ (aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩)
  · intro t ht
    by_cases htS : t ∈ (↑S : Set ℝ)
    · exact Or.inr (Or.inl htS)
    · rcases ht.2.lt_or_eq with h | h
      · exact Or.inl ⟨⟨ht.1, h⟩, htS⟩
      · exact Or.inr (Or.inr h)
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
      (measurableSet_Ioo.diff S.finite_toSet.measurableSet)
    exact (hc t (Set.Ioo_subset_Icc_self ht.1) ht.2).mono
      (fun s hs => (hs.1.1.le : t₀ ≤ s))
  · rw [Measure.restrict_eq_zero.2 (hF.measure_zero volume)]
    exact aestronglyMeasurable_zero_measure _

/-- Helper (no book label, l07:thm:forced): `‖Mv‖ ≤ (∑ᵢⱼ |Mᵢⱼ|) ‖v‖` (sup norms). -/
theorem norm_mulVec_le_sum_abs_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := by
  have hS : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hS (norm_nonneg v))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, ← Real.norm_eq_abs (v j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖v‖ := Finset.sum_mul _ _ _ |>.symm
    _ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg v)

/-- Helper (no book label, l07:thm:forced): `τ ↦ M(τ)u(τ)`, `M` continuous and `u` piecewise
continuous, is a.e. strongly measurable on every `(t₀, T]`. -/
theorem aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m →
    ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    (T : ℝ) : AEStronglyMeasurable (fun τ => M τ *ᵥ u τ) (volume.restrict (Set.Ioc t₀ T)) :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun τ v => M τ *ᵥ v)
    (continuous_mulVec_fst_snd.comp ((hM.comp continuous_fst).prodMk continuous_snd))
    aestronglyMeasurable_id
    (aestronglyMeasurable_Ioc_of_isPiecewiseContinuous hu T)

/-- Helper (no book label, l07:thm:forced): `τ ↦ M(τ)u(τ)`, `M` continuous and `u` piecewise
continuous, is interval integrable on every interval in `[t₀, ∞)`. -/
theorem intervalIntegrable_mulVec_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    {a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    IntervalIntegrable (fun τ => M τ *ᵥ u τ) volume a b := by
  set T := max a b
  obtain ⟨Ku, hKu⟩ := exists_norm_le_Icc_of_isPiecewiseContinuous hu T
  have hf : Continuous fun τ => ∑ i, ∑ j, |M τ i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hM.matrix_elem i j).abs
  obtain ⟨KM, hKM⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hI : IntegrableOn (fun τ => M τ *ᵥ u τ) (Set.Ioc t₀ T) volume := by
    refine Integrable.of_bound (aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous hu hM T)
        (KM * Ku) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_
    have hτ' : τ ∈ Set.Icc t₀ T := Set.Ioc_subset_Icc_self hτ
    have h1 := hKM τ hτ'
    rw [Real.norm_eq_abs] at h1
    calc ‖M τ *ᵥ u τ‖ ≤ (∑ i, ∑ j, |M τ i j|) * ‖u τ‖ := norm_mulVec_le_sum_abs_mul _ _
      _ ≤ KM * Ku := mul_le_mul ((le_abs_self _).trans h1) (hKu τ hτ') (norm_nonneg _)
          ((abs_nonneg _).trans h1)
  rw [intervalIntegrable_iff]
  exact hI.mono_set (Set.Ioc_subset_Ioc (le_min ha hb) le_rfl)

/-- Helper (no book label, l07:thm:forced): fundamental theorem of calculus for
`s ↦ ∫_{t₀}^s M(τ)u(τ) dτ` at a point `t ≥ t₀` where `u` is continuous (within `[t₀, ∞)`). -/
theorem hasDerivWithinAt_integral_mulVec_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m →
    ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    {t : ℝ} (ht : t₀ ≤ t) (hct : ContinuousWithinAt u (Set.Ici t₀) t) :
    HasDerivWithinAt (fun s => ∫ τ in t₀..s, M τ *ᵥ u τ) (M t *ᵥ u t) (Set.Ici t₀) t := by
  have hg : ContinuousWithinAt (fun τ => M τ *ᵥ u τ) (Set.Ici t₀) t :=
    (continuous_mulVec_fst_snd.comp
      ((hM.comp continuous_fst).prodMk continuous_snd)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk hct)
  have hmeas : AEStronglyMeasurable (fun τ => M τ *ᵥ u τ)
      (volume.restrict (Set.Ioo t₀ (t + 1))) :=
    (aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous hu hM (t + 1)).mono_set
        Set.Ioo_subset_Ioc_self
  rcases ht.eq_or_lt with rfl | hlt
  · exact integral_hasDerivWithinAt_right (s := Set.Ici t₀) (t := Set.Ioi t₀)
      IntervalIntegrable.refl ⟨_, Ioo_mem_nhdsGT (lt_add_one t₀), hmeas⟩
      (hg.mono Set.Ioi_subset_Ici_self)
  · exact (integral_hasDerivAt_right (intervalIntegrable_mulVec_of_isPiecewiseContinuous hu hM
      le_rfl ht)
      ⟨_, Ioo_mem_nhds hlt (lt_add_one t), hmeas⟩
      (hg.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

/-- Helper (no book label, l07:thm:forced): the product rule for `t ↦ M(t)v(t)`. -/
theorem hasDerivWithinAt_matrix_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r => M r *ᵥ v r) (M' *ᵥ v t + M t *ᵥ v') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  have h1 : HasDerivWithinAt (fun r => M r i j) (M' i j) s t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hM
  exact h1.mul (hasDerivWithinAt_pi.1 hv j)

/-- Helper (no book label, l07:thm:forced): `det e^{As} ≠ 0`. -/
theorem isUnit_det_expm (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    IsUnit (NormedSpace.exp (s • A)).det :=
  Matrix.isUnit_det_of_right_inverse (expm_mul_expm_neg A s)

/-- Helper (no book label, l07:thm:forced): the variation-of-constants formula from `t₀` solves
`ẋ = Ax + Bu` on `[t₀, ∞)`. -/
private theorem isCTSolutionOn_expm_add_integral (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    IsCTSolutionOn A B t₀ u
      (fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ + ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A)
          *ᵥ (B *ᵥ u τ)) := by
  set M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun τ => NormedSpace.exp ((t₀ - τ) • A) * B
  have hM : Continuous M := continuous_expm_shift_mul A B t₀
  set G : ℝ → Fin n → ℝ := fun s => ∫ τ in t₀..s, M τ *ᵥ u τ
  have hx : (fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ + ∫ τ in t₀..t, NormedSpace.exp ((t - τ)
      • A) *ᵥ (B *ᵥ u τ)) =
      fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ (x₀ + G t) := by
    funext t
    rw [mulVec_add, mulVec_intervalIntegral _ (isUnit_det_expm A _)]
    congr 2
    funext τ
    simp only [M, mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add]
    ring_nf
  have hG : ContinuousOn G (Set.Ici t₀) := by
    intro t ht
    have h1 := continuousOn_primitive_interval'
      (intervalIntegrable_mulVec_of_isPiecewiseContinuous hu hM le_rfl (le_trans ht
          (le_add_of_nonneg_right zero_le_one)))
      Set.left_mem_uIcc
    rw [Set.uIcc_of_le (le_trans ht (le_add_of_nonneg_right zero_le_one))] at h1
    refine (h1 t ⟨ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t))
  rw [hx]
  have hmv : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
    continuous_mulVec_fst_snd
  have hEc : Continuous fun s => NormedSpace.exp ((s - t₀) • A) :=
    (continuous_expm A).comp (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ (x₀ + G t)) (Set.Ici t₀) :=
    hmv.comp_continuousOn (f := fun t => (NormedSpace.exp ((t - t₀) • A), x₀ + G t))
      (hEc.continuousOn.prodMk (continuousOn_const.add hG))
  refine ⟨hcont, fun t ht hct => ?_⟩
  have hE : HasDerivWithinAt (fun s => NormedSpace.exp ((s - t₀) • A)) (NormedSpace.exp ((t - t₀) •
      A) * A) (Set.Ici t₀) t :=
    ((hasDerivAt_expm A (t - t₀)).comp_sub_const t t₀).hasDerivWithinAt
  have hV : HasDerivWithinAt (fun s => x₀ + G s) (M t *ᵥ u t) (Set.Ici t₀) t :=
    (hasDerivWithinAt_integral_mulVec_of_isPiecewiseContinuous hu hM ht hct).const_add x₀
  convert hasDerivWithinAt_matrix_mulVec hE hV using 1
  simp only [M]
  rw [← expm_commute, ← mulVec_mulVec]
  congr 1
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, show t - t₀ + (t₀ - t) = 0 by ring,
    expm_zero, Matrix.one_mul]

/-- Helper (no book label, l07:thm:forced): two solutions of `ẋ = Ax + Bu` on `[t₀, ∞)` with
the same value at `t₀` agree on `[t₀, ∞)`. -/
theorem eq_of_isCTSolutionOn_of_eq_at {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {x y : ℝ → Fin n → ℝ} (hx : IsCTSolutionOn A B t₀ u x)
    (hy : IsCTSolutionOn A B t₀ u y) (h0 : x t₀ = y t₀) : ∀ t, t₀ ≤ t → x t = y t := by
  intro T hT
  obtain ⟨S, hc, -⟩ := hu T
  set φ : ℝ → Fin n → ℝ := fun s => NormedSpace.exp ((t₀ - s) • A) *ᵥ (x s - y s)
  have hmv : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
    continuous_mulVec_fst_snd
  have hEc : Continuous fun s => NormedSpace.exp ((t₀ - s) • A) :=
    (continuous_expm A).comp (continuous_const.sub continuous_id)
  have hφc : ContinuousOn φ (Set.Icc t₀ T) :=
    hmv.comp_continuousOn (f := fun s => (NormedSpace.exp ((t₀ - s) • A), x s - y s))
        (hEc.continuousOn.prodMk
      ((hx.1.sub hy.1).mono Set.Icc_subset_Ici_self))
  have hd : ∀ s ∈ Set.Ioo t₀ T \ ↑S, HasDerivAt φ 0 s := by
    intro s hs
    have hsI : t₀ < s := hs.1.1
    have hcs := hc s (Set.Ioo_subset_Icc_self hs.1) hs.2
    have hxd := (hx.2 s hsI.le hcs).hasDerivAt (Ici_mem_nhds hsI)
    have hyd := (hy.2 s hsI.le hcs).hasDerivAt (Ici_mem_nhds hsI)
    have hE : HasDerivAt (fun r => NormedSpace.exp ((t₀ - r) • A)) (-(NormedSpace.exp ((t₀ - s) •
        A) * A)) s :=
      (hasDerivAt_expm A (t₀ - s)).comp_const_sub t₀ s
    have h := hasDerivWithinAt_matrix_mulVec (s := Set.univ) hE.hasDerivWithinAt
      (hxd.sub hyd).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at h
    refine (h : HasDerivAt φ _ s).congr_deriv ?_
    rw [add_sub_add_right_eq_sub, ← mulVec_sub, mulVec_mulVec, Pi.sub_apply, neg_mulVec,
      neg_add_cancel]
  have h := integral_eq_of_hasDerivAt_off_countable_of_le φ (fun _ => 0) hT S.countable_toSet
    hφc hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, φ, sub_self, h0, mulVec_zero, sub_zero] at h
  have h2 : NormedSpace.exp ((t₀ - T) • A) *ᵥ (x T - y T) = NormedSpace.exp ((t₀ - T) • A) *ᵥ 0 :=
      by
    rw [mulVec_zero]; exact h.symm
  exact sub_eq_zero.1 (expm_mulVec_injective A _ h2)

/-- `l07:thm:forced` Let `u : [0, ∞) → ℝᵐ` be piecewise continuous. `ẋ = Ax + Bu`, `x(0) = x₀`
has exactly one continuous solution on `[0, ∞)`, differentiable wherever `u` is continuous,
namely `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ`.
DECISION: solutions are `IsCTSolutionOn A B 0 u x` (continuous on `[0, ∞)`, derivative
`Ax + Bu` wherever `u` is continuous, one-sided at `0`); "exactly one" is: the formula
(`finalState A B t x₀ u`) is a solution with `x(0) = x₀`, and every solution equals it on
`[0, ∞)`. -/
private theorem variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    (IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) ∧ finalState A B 0 x₀ u = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 u x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t = finalState A B t x₀ u := by
  have hf : (fun t => finalState A B t x₀ u) =
      fun t => NormedSpace.exp ((t - 0) • A) *ᵥ x₀ + ∫ τ in (0)..t, NormedSpace.exp ((t - τ) • A)
          *ᵥ (B *ᵥ u τ) := by
    funext t
    simp only [finalState, sub_zero]
  have hsol : IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) := by
    rw [hf]
    exact isCTSolutionOn_expm_add_integral A B 0 x₀ u hu
  have h0 : finalState A B 0 x₀ u = x₀ := by
    simp [finalState]
  exact ⟨⟨hsol, h0⟩, fun x hx hx0 t ht =>
    eq_of_isCTSolutionOn_of_eq_at hu hx hsol (hx0.trans h0.symm) t ht⟩

/-- `l07:cor:forcedt0` For every `t₀` and `x₀`, the unique solution of `ẋ = Ax + Bu`,
`x(t₀) = x₀`, on `[t₀, ∞)` is `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ`, `t ≥ t₀`.
DECISION: `u` piecewise continuous on `[t₀, ∞)` (standing assumption); solutions and
uniqueness as in `l07:thm:forced`, on `[t₀, ∞)`. -/
private theorem forced_t0 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ + ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u
          τ)
    (IsCTSolutionOn A B t₀ u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B t₀ u x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = xf t := by
  intro xf
  have hsol : IsCTSolutionOn A B t₀ u xf := isCTSolutionOn_expm_add_integral A B t₀ x₀ u hu
  have h0 : xf t₀ = x₀ := by
    simp [xf]
  exact ⟨⟨hsol, h0⟩, fun x hx hx0 t ht =>
    eq_of_isCTSolutionOn_of_eq_at hu hx hsol (hx0.trans h0.symm) t ht⟩

/-- Helper (no book label, l07:thm:response): a matrix passes through the integral of
`τ ↦ e^{A(t-τ)}Bu(τ)` over `[t₀, t]`. -/
theorem mulVec_intervalIntegral_expm_mulVec {k : ℕ} (C : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t₀ t : ℝ}
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuous t₀ u) (ht : t₀ ≤ t) :
    C *ᵥ (∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) =
      ∫ τ in t₀..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) := by
  have hint : IntervalIntegrable (fun τ => NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) volume t₀ t
      := by
    simpa only [mulVec_mulVec] using
      intervalIntegrable_mulVec_of_isPiecewiseContinuous hu (continuous_expm_shift_mul A B t) le_rfl
          ht
  have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin C)).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  exact h.symm

/-- `l07:thm:response` For `ẋ = Ax + Bu`, `y = Cx + Du`, `x(t₀) = x₀`, `u` piecewise continuous
on `[t₀, ∞)`: for all `t ≥ t₀`, `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` and
`y(t) = 𝒮(t₀, x₀, u)(t) = Ce^{A(t-t₀)}x₀ + ∫_{t₀}^t Ce^{A(t-τ)}Bu(τ) dτ + Du(t)`.
DECISION: `x` is any solution (`IsCTSolutionOn`) with `x(t₀) = x₀`, `y` any signal with
`y = Cx + Du` on `[t₀, ∞)` (existence: `forced_t0`); `𝒮` is notation for the right side. -/
private theorem response (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) (x : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x) (hx₀ : x t₀ = x₀)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    ∀ t, t₀ ≤ t →
      x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ + (∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ
          (B *ᵥ u τ)) ∧
      y t = C *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) +
        (∫ τ in t₀..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t := by
  intro t ht
  have hx' : x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ + (∫ τ in t₀..t, NormedSpace.exp ((t - τ) •
      A) *ᵥ (B *ᵥ u τ)) :=
    eq_of_isCTSolutionOn_of_eq_at hu hx (isCTSolutionOn_expm_add_integral A B t₀ x₀ u hu)
      (by simp [hx₀]) t ht
  refine ⟨hx', ?_⟩
  rw [hy t ht, hx', mulVec_add, mulVec_intervalIntegral_expm_mulVec C A B hu ht]

/-- Helper (no book label, l07:thm:similarity): the complexified characteristic polynomial is
invariant under real similarity. -/
theorem charpoly_complexify_conj_eq (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (P * A * P⁻¹).charpoly = A.charpoly ∧
      (complexify (P * A * P⁻¹)).charpoly = (complexify A).charpoly := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  have h1 : (P * A * P⁻¹).charpoly = A.charpoly := by
    rw [← hU]
    exact Matrix.charpoly_units_conj U A
  have hm : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (complexify M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := fun M =>
    Matrix.charpoly_map M (algebraMap ℝ ℂ)
  exact ⟨h1, by rw [hm, hm, h1]⟩

/-- `l07:thm:similarity` Let `Â = PAP⁻¹`, `P` invertible. Then `χ_Â(λ) = χ_A(λ)` for all `λ`;
consequently `A` and `Â` have the same eigenvalues with the same algebraic multiplicities, the
same trace and the same determinant.
DECISION: real `A`, `P`; `χ` equal as polynomials and at every complex `λ`; eigenvalues and
algebraic multiplicities over `ℂ` (`complexify`). -/
private theorem similarity_invariance (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    Ah.charpoly = A.charpoly ∧
    (∀ lam : ℂ, (complexify Ah).charpoly.eval lam = (complexify A).charpoly.eval lam) ∧
    spectrum ℂ (complexify Ah) = spectrum ℂ (complexify A) ∧
    (∀ μ : ℂ, algMult (complexify Ah) μ = algMult (complexify A) μ) ∧
    Ah.trace = A.trace ∧ Ah.det = A.det := by
  intro Ah
  obtain ⟨h1, h2⟩ := charpoly_complexify_conj_eq A P hP
  refine ⟨h1, fun lam => by rw [h2], ?_, fun μ => by simp only [algMult, Ah, h2], ?_, ?_⟩
  · ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, h2]
  · simp only [Ah]
    rw [Matrix.trace_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · exact Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).2 hP) A

/-- Helper (no book label, l07:pro:cob): `e^{(PAP⁻¹)t} = Pe^{At}P⁻¹`. -/
private theorem expm_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    NormedSpace.exp (t • (P * A * P⁻¹)) = P * NormedSpace.exp (t • A) * P⁻¹ := by
  have hPinv : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  have h := expm_similarity A P⁻¹ hPinv t
  rwa [Matrix.nonsing_inv_nonsing_inv P hP] at h

/-- Helper (no book label, l07:pro:invariants): similarity to a fixed `J` transfers along
`Y = QXQ⁻¹`. -/
theorem exists_conj_eq_of_conj_of_mul_eq_one {X Y J Q Qi : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qi =
    1)
    (hY : Y = Q * X * Qi) :
    (∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ X = M * J * M⁻¹) →
      ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ Y = M * J * M⁻¹ := by
  rintro ⟨M, hM, rfl⟩
  have hQd : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
  refine ⟨Q * M, by rw [Matrix.det_mul]; exact hQd.mul hM, ?_⟩
  rw [hY, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hQ]
  simp only [Matrix.mul_assoc]

/-- Helper (no book label, l07:pro:invariants): every entry of `e^{At}` is a complex combination
of `tʲe^{μᵢt}` (from `l07:pro:modes`(iii) applied to the columns of `e^{At}`). -/
private theorem ofReal_expm_apply_eq_sum_pow_mul_cexp (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n →
    ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (a b : Fin n) :
    ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (NormedSpace.exp (t • A) a b : ℂ) =
      ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) := by
  obtain ⟨c, hc⟩ := (modes_general A mu hmu
    (fun t : ℝ => NormedSpace.exp (t • A) *ᵥ Pi.single b 1) (fun t : ℝ => ((expm_deriv A).2.2.2.2
        _).1 t) a).1
  refine ⟨c, fun t => ?_⟩
  rw [← hc t]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- `l07:pro:invariants` For `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`:
(i) `e^{Ât} = Pe^{At}P⁻¹`, so the Jordan form, the modes and the geometric multiplicities of `Â`
are those of `A`; (ii) `Ĉe^{Ât}B̂ = Ce^{At}B`; (iii) `ĈÂᵏB̂ = CAᵏB` for every `k ≥ 0`; the
eigenvectors of `Â` are `Pv` for the eigenvectors `v` of `A`.
DECISION: `P` invertible (the context of l07:pro:cob); "the
same Jordan form" is: a Jordan matrix `J` is similar to `complexify A` iff it is similar to
`complexify Â`; "the
same modes" (as in `l07:pro:modes`(iii)): for a list `μ` of the eigenvalues of `A` with repetition,
`μ` is also such a list for `Â`, and every entry of `e^{At}` and of `e^{Ât}` is a complex linear
combination of the same functions `tʲe^{μᵢt}`, `j < n`;
eigenvectors over `ℂ`. -/
private theorem invariants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    (∀ t : ℝ, NormedSpace.exp (t • Ah) = P * NormedSpace.exp (t • A) * P⁻¹) ∧
    (∀ J : Matrix (Fin n) (Fin n) ℂ, IsJordanForm J →
      ((∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ complexify A = M * J * M⁻¹) ↔
        ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ complexify Ah = M * J * M⁻¹)) ∧
    (∀ mu : Fin n → ℂ, (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      (complexify Ah).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) ∧
      ∀ a b : Fin n, (∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (NormedSpace.exp (t • A) a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
        ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (NormedSpace.exp (t • Ah) a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
    (∀ μ : ℂ, geoMult (complexify Ah) μ = geoMult (complexify A) μ) ∧
    (∀ t : ℝ, Ch * NormedSpace.exp (t • Ah) * Bh = C * NormedSpace.exp (t • A) * B) ∧
    (∀ k : ℕ, Ch * Ah ^ k * Bh = C * A ^ k * B) ∧
    ∀ (μ : ℂ) (v : Fin n → ℂ),
      complexify A *ᵥ v = μ • v ↔ complexify Ah *ᵥ (complexify P *ᵥ v) = μ • (complexify P *ᵥ v) :=
          by
  intro Ah Bh Ch
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • Ah) = P * NormedSpace.exp (t • A) * P⁻¹ := expm_conj A
      P hP
  set Q := complexify P
  set Qi := complexify P⁻¹
  have hQ : Q * Qi = 1 := by rw [← complexify_mul, Matrix.mul_nonsing_inv _ hP, complexify_one']
  have hQi : Qi * Q = 1 := by rw [← complexify_mul, Matrix.nonsing_inv_mul _ hP, complexify_one']
  have hAh : complexify Ah = Q * complexify A * Qi := by simp only [Ah, complexify_mul, Q, Qi]
  have hA' : complexify A = Qi * complexify Ah * Q := by
    rw [hAh]
    simp only [Matrix.mul_assoc, hQi, Matrix.mul_one, ← Matrix.mul_assoc Qi Q, Matrix.one_mul]
  have hc := (charpoly_complexify_conj_eq A P hP).2
  refine ⟨hexp, fun J _ => ⟨exists_conj_eq_of_conj_of_mul_eq_one hQ hAh,
      exists_conj_eq_of_conj_of_mul_eq_one hQi hA'⟩,
    fun mu hmu => ⟨hc.trans hmu, fun a b => ⟨ofReal_expm_apply_eq_sum_pow_mul_cexp A mu hmu a b,
      ofReal_expm_apply_eq_sum_pow_mul_cexp Ah mu (hc.trans hmu) a b⟩⟩, fun μ => ?_, fun t => ?_,
    fun k => ?_, fun μ v => ?_⟩
  · have h1 := geoMult_add_rank_sub_smul_one (complexify Ah) μ
    have h2 := geoMult_add_rank_sub_smul_one (complexify A) μ
    have hQd : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
    have hQid : IsUnit Qi.det := Matrix.isUnit_det_of_right_inverse hQi
    have hr : (complexify Ah - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank =
        (complexify A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank := by
      rw [hAh, show Q * complexify A * Qi - μ • (1 : Matrix (Fin n) (Fin n) ℂ) =
          Q * (complexify A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * Qi by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ],
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQid,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hQd]
    omega
  · rw [hexp]
    simp only [Ch, Bh, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
    have hpow : Ah ^ k = P * A ^ k * P⁻¹ := by
      simp only [Ah]
      rw [← hU, ← Matrix.coe_units_inv]
      exact Units.conj_pow U A k
    rw [hpow]
    simp only [Ch, Bh, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · have key : complexify Ah *ᵥ (Q *ᵥ v) = Q *ᵥ (complexify A *ᵥ v) := by
      rw [hAh, mulVec_mulVec, mulVec_mulVec]
      congr 1
      simp only [Matrix.mul_assoc, hQi, Matrix.mul_one]
    constructor
    · intro h
      rw [key, h, mulVec_smul]
    · intro h
      rw [key, ← mulVec_smul] at h
      have h' := congrArg (Qi *ᵥ ·) h
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hQi, Matrix.one_mul, one_mulVec] using h'

/-- Helper (no book label, l07:pro:cob): `(CP⁻¹)e^{(PAP⁻¹)t}(Pv) = Ce^{At}v`. -/
theorem mulVec_expm_conj_mulVec {k : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (C : Matrix (Fin k) (Fin n) ℝ) (t : ℝ) (v : Fin n → ℝ) :
    (C * P⁻¹) *ᵥ (NormedSpace.exp (t • (P * A * P⁻¹)) *ᵥ (P *ᵥ v)) = C *ᵥ (NormedSpace.exp (t • A)
        *ᵥ v) := by
  rw [expm_conj A P hP t]
  simp only [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP,
    Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]

/-- Helper (no book label, l07:pro:cob): a constant matrix maps a solution on `[t₀, ∞)` of
`ẋ = Ax + Bu` to a function with derivative `M(Ax + Bu)` wherever `u` is continuous. -/
theorem isCTSolutionOn_mulVec_of_mulVec_add {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n)
    (Fin m) ℝ}
    {t₀ : ℝ} {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsCTSolutionOn A B t₀ u x)
    (hM : ∀ v w, M *ᵥ (A *ᵥ v + B *ᵥ w) = A' *ᵥ (M *ᵥ v) + B' *ᵥ w) :
    IsCTSolutionOn A' B' t₀ u (fun t => M *ᵥ x t) := by
  refine ⟨(continuous_const.matrix_mulVec continuous_id).comp_continuousOn hx.1,
    fun t ht hc => ?_⟩
  have h := hasDerivWithinAt_matrix_mulVec (hasDerivWithinAt_const t _ M) (hx.2 t ht hc)
  refine h.congr_deriv ?_
  rw [zero_mulVec, zero_add, hM]

-- DECISION: `LinearSystems.change_of_basis` was the Ch. 2 result (`l02:thm:cob`, in the
-- since-deleted Foundations/LinearMaps), so the Ch. 7 result `l07:pro:cob` is
-- `LinearSystems.LTI.change_of_basis`; the book name `LinearSystemsBook.Ch07.change_of_basis`
-- is unchanged.

/-- `l07:pro:cob` Let `P` be invertible, `z = Px`. If `x` satisfies `ẋ = Ax + Bu`, `y = Cx + Du`,
`x(t₀) = x₀`, then `ż = Âz + B̂u`, `y = Ĉz + D̂u`, `z(t₀) = Px₀` with `Â = PAP⁻¹`, `B̂ = PB`,
`Ĉ = CP⁻¹`, `D̂ = D`; conversely, if `z` satisfies the transformed equations, `x = P⁻¹z`
satisfies the original ones; and `𝒮̂(t₀, Px₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: solutions on `[t₀, ∞)` (`IsCTSolutionOn`), `u` piecewise continuous; the response
maps are the output formulas of `l07:thm:response`, compared at every `t ≥ t₀`. -/
private theorem LTI.change_of_basis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    let Dh := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn A B t₀ u x →
      (∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) → x t₀ = x₀ →
      IsCTSolutionOn Ah Bh t₀ u (fun t => P *ᵥ x t) ∧
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ (P *ᵥ x t) + Dh *ᵥ u t) ∧ P *ᵥ x t₀ = P *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn Ah Bh t₀ u z →
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ z t + Dh *ᵥ u t) → z t₀ = P *ᵥ x₀ →
      IsCTSolutionOn A B t₀ u (fun t => P⁻¹ *ᵥ z t) ∧
      (∀ t, t₀ ≤ t → y t = C *ᵥ (P⁻¹ *ᵥ z t) + D *ᵥ u t) ∧ P⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ) (t : ℝ), t₀ ≤ t →
      Ch *ᵥ (NormedSpace.exp ((t - t₀) • Ah) *ᵥ (P *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch *ᵥ (NormedSpace.exp ((t - τ) • Ah) *ᵥ (Bh *ᵥ u τ))) + Dh *ᵥ u t =
        C *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) +
          (∫ τ in t₀..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t := by
  -- `hu` (the standing assumption) is not needed: every claim is algebraic.
  have _ := hu
  intro Ah Bh Ch Dh
  refine ⟨fun x₀ x y hx hy hx0 => ⟨isCTSolutionOn_mulVec_of_mulVec_add P hx fun v w => ?_,
    fun t ht => ?_, by rw [hx0]⟩, fun x₀ z y hz hy hz0 => ⟨isCTSolutionOn_mulVec_of_mulVec_add P⁻¹
        hz
    fun v w => ?_, fun t ht => ?_, ?_⟩, fun x₀ t _ => ?_⟩
  · simp only [Ah, Bh, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
  · rw [hy t ht]
    simp only [Ch, Dh, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
      Matrix.mul_one]
  · simp only [Ah, Bh, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · rw [hy t ht]
    simp only [Ch, Dh, mulVec_mulVec]
  · rw [hz0, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  · have hint : ∀ τ, Ch *ᵥ (NormedSpace.exp ((t - τ) • Ah) *ᵥ (Bh *ᵥ u τ)) =
        C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) := fun τ => by
      rw [show Bh *ᵥ u τ = P *ᵥ (B *ᵥ u τ) from (mulVec_mulVec _ _ _).symm]
      exact mulVec_expm_conj_mulVec A P hP C (t - τ) _
    simp only [hint]
    rw [mulVec_expm_conj_mulVec A P hP C]

/-! ## From `Model/Linearization.lean` -/

/-! ## From `Structure/Controllability.lean` -/

/-! ## From `Model/PhasePortrait.lean` -/

/-- The origin is a stable node of `ẋ = Ax` (`A` real `2 × 2`): `A` has distinct real eigenvalues
`λ₁ ≠ λ₂` (`χ_A = (X - λ₁)(X - λ₂)` over `ℝ`), both negative.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "def:isStableNode"
  (title := "Stable node")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is a \emph{stable node} of
    $\dot x = Ax$ if there are $\lambda_1, \lambda_2 \in \mathbb{R}$ with $\lambda_1 \ne
    \lambda_2$,
    \[
    \chi_A(s) = (s - \lambda_1)(s - \lambda_2),
    \]
    $\lambda_1 < 0$ and $\lambda_2 < 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)]
def IsStableNode (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    l₁ < 0 ∧ l₂ < 0

/-- The origin is an unstable node of `ẋ = Ax` (`A` real `2 × 2`): `A` has distinct real
eigenvalues `λ₁ ≠ λ₂` (`χ_A = (X - λ₁)(X - λ₂)` over `ℝ`), both positive.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "def:isUnstableNode"
  (title := "Unstable node")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is an \emph{unstable node} of
    $\dot x = Ax$ if there are $\lambda_1, \lambda_2 \in \mathbb{R}$ with $\lambda_1 \ne
    \lambda_2$,
    \[
    \chi_A(s) = (s - \lambda_1)(s - \lambda_2),
    \]
    $\lambda_1 > 0$ and $\lambda_2 > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)]
def IsUnstableNode (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    0 < l₁ ∧ 0 < l₂

/-- The origin is a saddle of `ẋ = Ax` (`A` real `2 × 2`): `A` has real eigenvalues
`λ₁ < 0 < λ₂` (`χ_A = (X - λ₁)(X - λ₂)` over `ℝ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "def:isSaddle"
  (title := "Saddle")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is a \emph{saddle} of $\dot x =
    Ax$ if there are $\lambda_1, \lambda_2 \in \mathbb{R}$ with $\lambda_1 \ne \lambda_2$,
    \[
    \chi_A(s) = (s - \lambda_1)(s - \lambda_2),
    \]
    and $\lambda_1 < 0 < \lambda_2$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)]
def IsSaddle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    l₁ < 0 ∧ 0 < l₂

/-- The origin is a stable focus of `ẋ = Ax` (`A` real `2 × 2`): `A` has the eigenvalues `α ± iβ`
with `β ≠ 0` (`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`) and `α < 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "def:isStableFocus"
  (title := "Stable focus")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is a \emph{stable focus} of
    $\dot x = Ax$ if there are $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$,
    \[
    \chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta)),
    \]
    the characteristic polynomial of $A$ viewed as a complex matrix
    (\cref{def:matrix-complexify}), and $\alpha < 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)]
def IsStableFocus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ α < 0

/-- The origin is an unstable focus of `ẋ = Ax` (`A` real `2 × 2`): `A` has the eigenvalues
`α ± iβ` with `β ≠ 0` (`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`) and `α > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "def:isUnstableFocus"
  (title := "Unstable focus")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is an \emph{unstable focus} of
    $\dot x = Ax$ if there are $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$,
    \[
    \chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta)),
    \]
    the characteristic polynomial of $A$ viewed as a complex matrix
    (\cref{def:matrix-complexify}), and $\alpha > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)]
def IsUnstableFocus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ 0 < α

/-- The origin is a center of `ẋ = Ax` (`A` real `2 × 2`): `A` has the eigenvalues `α ± iβ` with
`β ≠ 0` (`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`) and `α = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "def:isCenter"
  (title := "Center")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$. The origin is a \emph{center} of $\dot x =
    Ax$ if there are $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$,
    \[
    \chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta)),
    \]
    the characteristic polynomial of $A$ viewed as a complex matrix
    (\cref{def:matrix-complexify}), and $\alpha = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)]
def IsCenter (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ α = 0

/-- Helper (no book label, l07:def:node): if `(X - r)(X - s) = (X - u)(X - v)` then `r ∈ {u, v}`. -/
lemma eq_or_eq_of_X_sub_C_mul_X_sub_C_eq {K : Type*} [Field K] {r s u v : K}
    (h : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) =
      (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v)) : r = u ∨ r = v := by
  have h1 := congrArg (Polynomial.eval r) h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · exact Or.inr (sub_eq_zero.1 h2)

/-- Helper (no book label, l07:def:node): if `χ_A = (X - a)(X - b) = (X - l₁)(X - l₂)` with
`a ≠ b`, then `{a, b} = {l₁, l₂}`. -/
lemma pair_eq_of_X_sub_C_mul_X_sub_C_eq {K : Type*} [Field K] {a b l₁ l₂ : K} (hab : a ≠ b)
    (h : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    (a = l₁ ∧ b = l₂) ∨ (a = l₂ ∧ b = l₁) := by
  have ha := eq_or_eq_of_X_sub_C_mul_X_sub_C_eq h
  have hb := eq_or_eq_of_X_sub_C_mul_X_sub_C_eq ((mul_comm _ _).trans h)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hab

/-- `l07:def:node` For `A ∈ ℝ^{2×2}` with real eigenvalues `λ₁ ≠ λ₂`, the origin is a stable
node if `λ₁, λ₂ < 0`, an unstable node if `λ₁, λ₂ > 0`, and a saddle if `λ₁ < 0 < λ₂`.
DECISION: "real eigenvalues `λ₁ ≠ λ₂`" is `χ_A = (X - λ₁)(X - λ₂)` over `ℝ`; the labels are
unordered, so the saddle condition reads `λ₁ < 0 < λ₂` or `λ₂ < 0 < λ₁`. -/
private theorem node_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    (IsStableNode A ↔ l₁ < 0 ∧ l₂ < 0) ∧ (IsUnstableNode A ↔ 0 < l₁ ∧ 0 < l₂) ∧
    (IsSaddle A ↔ l₁ < 0 ∧ 0 < l₂ ∨ l₂ < 0 ∧ 0 < l₁) := by
  have key : ∀ a b : ℝ, a ≠ b →
      A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) →
      (a = l₁ ∧ b = l₂) ∨ (a = l₂ ∧ b = l₁) := fun a b hab h =>
    pair_eq_of_X_sub_C_mul_X_sub_C_eq hab (h.symm.trans hA)
  have hA' : A.charpoly = (Polynomial.X - Polynomial.C l₂) * (Polynomial.X - Polynomial.C l₁) :=
    hA.trans (mul_comm _ _)
  refine ⟨⟨?_, fun h => ⟨l₁, l₂, hne, hA, h.1, h.2⟩⟩, ⟨?_, fun h => ⟨l₁, l₂, hne, hA, h.1, h.2⟩⟩,
    ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (h | h)
    · exact ⟨l₁, l₂, hne, hA, h.1, h.2⟩
    · exact ⟨l₂, l₁, hne.symm, hA', h.1, h.2⟩

/-- Helper (no book label, l07:ex:saddle): `t ↦ e^{λt}` has derivative `λe^{λt}`. -/
lemma hasDerivAt_exp_const_mul (l t : ℝ) :
    HasDerivAt (fun s => Real.exp (l * s)) (l * Real.exp (l * t)) t := by
  have := ((hasDerivAt_id t).const_mul l).exp
  simp only [id, mul_one] at this
  rw [mul_comm]
  exact this

/-- Helper (no book label, l07:pro:polar): a continuous real function with values in `2πℤ` is
constant. -/
lemma eq_apply_zero_of_continuous_int_mul_two_pi (g : ℝ → ℝ) (hg : Continuous g)
    (hk : ∀ t, ∃ k : ℤ, g t = k * (2 * Real.pi)) (t : ℝ) : g t = g 0 := by
  choose k hk using hk
  have hkc : Continuous k := by
    have : Continuous fun t => ((k t : ℤ) : ℝ) := by
      have e : (fun t => ((k t : ℤ) : ℝ)) = fun t => g t / (2 * Real.pi) := by
        funext t
        rw [hk t, mul_div_cancel_right₀ _ (by positivity)]
      rw [e]
      exact hg.div_const _
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 this
  rw [hk t, hk 0, hkc.isConst_of_preconnectedSpace t 0]

/-- `l07:pro:polar` With `z₁ = r cos θ`, `z₂ = r sin θ`, `r = √(z₁² + z₂²)` and `θ` an angle of
`z` chosen to vary continuously along the trajectory: along every solution of `ż = J_r z`,
`z(0) ≠ 0`, `ṙ = αr` and `θ̇ = β`, hence `r(t) = e^{αt}r(0)` and `θ(t) = θ(0) + βt`.
DECISION: `J_r = [α -β; β α]` with `β ≠ 0` (the section's standing case, l07:lem:realjordan);
solutions on all of `ℝ`; "`θ = atan2(z₂, z₁)` up to a multiple of `2π`, varying continuously" is
any continuous `θ` with `z = r(cos θ, sin θ)` (equivalent, as `r > 0`); the existence of such
a `θ`, presupposed by the book, is stated. -/
private theorem polar (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    (∀ t, HasDerivAt r (α * r t) t) ∧ (∀ t, r t = Real.exp (α * t) * r 0) ∧
    (∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) ∧
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) →
      (∀ t, HasDerivAt θ β t) ∧ ∀ t, θ t = θ 0 + β * t := by
  -- `β ≠ 0` is the section's standing case; the polar form holds for every `β`
  have _ := hβ
  intro r
  -- polar coordinates of `z(0)`
  set w : ℂ := ⟨z 0 0, z 0 1⟩
  have hw0 : w ≠ 0 := by
    intro h
    apply h0
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hr0 : r 0 = ‖w‖ := by
    simp only [r, Complex.norm_eq_sqrt_sq_add_sq, w]
  have hr0pos : 0 < r 0 := by rw [hr0]; exact norm_pos_iff.2 hw0
  set θ₀ := Complex.arg w
  have hc0 : z 0 0 = r 0 * Real.cos θ₀ := by
    rw [Complex.cos_arg hw0, hr0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
  have hs0 : z 0 1 = r 0 * Real.sin θ₀ := by
    rw [Complex.sin_arg, hr0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
  -- the explicit solution
  let y : ℝ → Fin 2 → ℝ := fun t =>
    ![Real.exp (α * t) * r 0 * Real.cos (θ₀ + β * t),
      Real.exp (α * t) * r 0 * Real.sin (θ₀ + β * t)]
  have hy : ∀ t, HasDerivAt y (!![α, -β; β, α] *ᵥ y t) t := by
    intro t
    have he := (hasDerivAt_exp_const_mul α t).mul_const (r 0)
    have hθ : HasDerivAt (fun s => θ₀ + β * s) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add θ₀
    have hc := he.mul (hθ.cos)
    have hs := he.mul (hθ.sin)
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine hc.congr_deriv ?_
      simp [y, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · refine hs.congr_deriv ?_
      simp [y, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hy0 : y 0 = z 0 := by
    ext i
    fin_cases i
    · simp [y, hc0]
    · simp [y, hs0]
  have hzi := (zero_input !![α, -β; β, α] (z 0)).2.2
  have hzy : ∀ t, z t = y t := fun t => by rw [hzi z hz rfl t, hzi y hy hy0 t]
  have hrt : ∀ t, r t = Real.exp (α * t) * r 0 := by
    intro t
    simp only [r, hzy t, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (Real.exp (α * t) * r 0 * Real.cos (θ₀ + β * t)) ^ 2 +
        (Real.exp (α * t) * r 0 * Real.sin (θ₀ + β * t)) ^ 2 =
        (Real.exp (α * t) * r 0) ^ 2 by
      linear_combination (Real.exp (α * t) * r 0) ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + β * t)]
    exact Real.sqrt_sq (by positivity)
  have hrpos : ∀ t, 0 < r t := fun t => by rw [hrt t]; positivity
  have hpol : ∀ t, z t 0 = r t * Real.cos (θ₀ + β * t) ∧ z t 1 = r t * Real.sin (θ₀ + β * t) := by
    intro t
    rw [hzy t, hrt t]
    exact ⟨rfl, rfl⟩
  refine ⟨fun t => ?_, hrt, ⟨fun t => θ₀ + β * t, by fun_prop, hpol⟩, fun θ hθc hθ => ?_⟩
  · rw [show r = fun t => Real.exp (α * t) * r 0 from funext hrt]
    change HasDerivAt (fun t => Real.exp (α * t) * r 0) (α * (Real.exp (α * t) * r 0)) t
    have := (hasDerivAt_exp_const_mul α t).mul_const (r 0)
    rw [← mul_assoc]
    exact this
  · -- `θ - (θ₀ + βt)` is a continuous function with values in `2πℤ`
    have hk : ∀ t, ∃ k : ℤ, θ t - (θ₀ + β * t) = k * (2 * Real.pi) := by
      intro t
      have hcos : Real.cos (θ t) = Real.cos (θ₀ + β * t) :=
        mul_left_cancel₀ (hrpos t).ne' (((hθ t).1).symm.trans (hpol t).1)
      have hsin : Real.sin (θ t) = Real.sin (θ₀ + β * t) :=
        mul_left_cancel₀ (hrpos t).ne' (((hθ t).2).symm.trans (hpol t).2)
      have hexp : Complex.exp ((θ t : ℂ) * Complex.I) =
          Complex.exp (((θ₀ + β * t : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hconst := eq_apply_zero_of_continuous_int_mul_two_pi (fun t => θ t - (θ₀ + β * t)) (by
        fun_prop) hk
    have hθt : ∀ t, θ t = θ 0 + β * t := by
      intro t
      have := hconst t
      simp only [mul_zero, add_zero] at this
      linarith
    refine ⟨fun t => ?_, hθt⟩
    rw [show θ = fun t => θ 0 + β * t from funext hθt]
    simpa using ((hasDerivAt_id t).const_mul β).const_add (θ 0)

/-- Helper (no book label, l07:def:focus): if `χ_{complexify A}` is `(X - (a ± ib))` and also
`(X - (α ± iβ))`, then `a = α`. -/
lemma eq_of_complexify_charpoly_eq_X_sub_C_conj_pair (A : Matrix (Fin 2) (Fin 2) ℝ) (a b α β : ℝ)
    (h : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
      (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)))
    (hA : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) : a = α := by
  rcases eq_or_eq_of_X_sub_C_mul_X_sub_C_eq (h.symm.trans hA) with h1 | h1 <;>
  · have := congrArg Complex.re h1
    simpa using this

/-- `l07:def:focus` For `A ∈ ℝ^{2×2}` with eigenvalues `α ± iβ`, `β ≠ 0`, the origin is a stable
focus if `α < 0`, an unstable focus if `α > 0`, and a center if `α = 0`.
DECISION: "eigenvalues `α ± iβ`" is `χ_{complexify A} = (X - (α + iβ))(X - (α - iβ))`. -/
private theorem focus_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    (IsStableFocus A ↔ α < 0) ∧ (IsUnstableFocus A ↔ 0 < α) ∧ (IsCenter A ↔ α = 0) := by
  refine ⟨⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩, ⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩,
    ⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩⟩ <;>
  · rintro ⟨a, b, -, h, ha⟩
    rwa [← eq_of_complexify_charpoly_eq_X_sub_C_conj_pair A a b α β h hA]

/-- Helper (no book label, l07:pro:tracedet): `(X - a)(X - b) = X² - (a + b)X + ab`. -/
lemma X_sub_C_mul_X_sub_C_eq_quadratic {K : Type*} [CommRing K] (a b : K) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Helper (no book label, l07:pro:tracedet): a `2 × 2` real matrix with `a + b = tr A`,
`ab = det A` has `χ_A = (X - a)(X - b)`. -/
lemma charpoly_fin_two_eq_X_sub_C_mul_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hs : a
    + b = A.trace)
    (hp : a * b = A.det) :
    A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [Matrix.charpoly_fin_two, X_sub_C_mul_X_sub_C_eq_quadratic, hs, hp]

/-- Helper (no book label, l07:pro:tracedet): a `2 × 2` real matrix with `2α = tr A`,
`α² + β² = det A` has `χ_{complexify A} = (X - (α + iβ))(X - (α - iβ))`. -/
lemma complexify_charpoly_fin_two_eq_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ)
    (hs : 2 * α = A.trace) (hp : α ^ 2 + β ^ 2 = A.det) :
    (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) := by
  have hmap : (complexify A).charpoly = A.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map A Complex.ofRealHom
  rw [hmap, Matrix.charpoly_fin_two, X_sub_C_mul_X_sub_C_eq_quadratic]
  have e1 : (α : ℂ) + β * Complex.I + ((α : ℂ) - β * Complex.I) = ((A.trace : ℝ) : ℂ) := by
    rw [← hs]; push_cast; ring
  have e2 : ((α : ℂ) + β * Complex.I) * ((α : ℂ) - β * Complex.I) = ((A.det : ℝ) : ℂ) := by
    rw [← hp]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e1, e2]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

/-- `l07:pro:tracedet` For `A ∈ ℝ^{2×2}`, `τ = tr A`, `δ = det A`: (i) `δ < 0`: a saddle;
(ii) `δ > 0`, `τ² > 4δ`: a node, stable if `τ < 0`, unstable if `τ > 0`; (iii) `δ > 0`,
`τ² < 4δ`: a focus, stable if `τ < 0`, unstable if `τ > 0`, a center if `τ = 0`; (iv) `δ > 0`,
`τ² = 4δ`: the eigenvalue `τ/2` is repeated, a star node if `A = (τ/2)I` and a degenerate node
otherwise; (v) `δ = 0`: `0` is an eigenvalue and every point of its eigenspace is an
equilibrium.
DECISION: star node and degenerate node are defined in prose (§7.3, repeated eigenvalues): a
repeated real eigenvalue with `A` diagonalizable (then `A = λI`), resp. not diagonalizable;
(iv) is stated as `χ_A = (X - τ/2)²` and `A` diagonalizable iff `A = (τ/2)I`. (v): the
equilibrium is the approved `IsEquilibrium` of `ẋ = Ax`
(no input, `Fin 0`). -/
private theorem trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.det < 0 → IsSaddle A) ∧
    (0 < A.det → 4 * A.det < A.trace ^ 2 →
      (IsStableNode A ∨ IsUnstableNode A) ∧ (A.trace < 0 → IsStableNode A) ∧
      (0 < A.trace → IsUnstableNode A)) ∧
    (0 < A.det → A.trace ^ 2 < 4 * A.det →
      (IsStableFocus A ∨ IsUnstableFocus A ∨ IsCenter A) ∧ (A.trace < 0 → IsStableFocus A) ∧
      (0 < A.trace → IsUnstableFocus A) ∧ (A.trace = 0 → IsCenter A)) ∧
    (0 < A.det → A.trace ^ 2 = 4 * A.det →
      A.charpoly = (Polynomial.X - Polynomial.C (A.trace / 2)) ^ 2 ∧
      (IsDiagonalizable A ↔ A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (A.det = 0 → (0 : ℂ) ∈ spectrum ℂ (complexify A) ∧
      ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 →
        A *ᵥ x = 0) := by
  set τ := A.trace with hτ
  set δ := A.det with hδ
  -- the real roots `(τ ∓ √(τ² - 4δ))/2` when `τ² > 4δ`
  have real_roots : 4 * δ < τ ^ 2 → ∃ s : ℝ, 0 < s ∧ s ^ 2 = τ ^ 2 - 4 * δ ∧
      A.charpoly = (Polynomial.X - Polynomial.C ((τ - s) / 2)) *
        (Polynomial.X - Polynomial.C ((τ + s) / 2)) ∧ (τ - s) / 2 ≠ (τ + s) / 2 := by
    intro h
    refine ⟨Real.sqrt (τ ^ 2 - 4 * δ), Real.sqrt_pos.2 (by linarith),
      Real.sq_sqrt (by linarith), charpoly_fin_two_eq_X_sub_C_mul_of_trace_det A _ _ (by ring) ?_,
          ?_⟩
    · have := Real.sq_sqrt (show (0 : ℝ) ≤ τ ^ 2 - 4 * δ by linarith)
      nlinarith
    · have := Real.sqrt_pos.2 (show (0 : ℝ) < τ ^ 2 - 4 * δ by linarith)
      intro h'
      linarith
  refine ⟨fun hd => ?_, fun hd hd' => ?_, fun hd hd' => ?_, fun hd hd' => ?_, fun hd => ?_⟩
  · obtain ⟨s, hs, hs2, hc, hne⟩ := real_roots (by nlinarith)
    exact ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
  · obtain ⟨s, hs, hs2, hc, hne⟩ := real_roots hd'
    have hst : τ < 0 → IsStableNode A := fun ht => ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
    have hun : 0 < τ → IsUnstableNode A := fun ht => ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
    refine ⟨?_, hst, hun⟩
    rcases lt_trichotomy τ 0 with ht | ht | ht
    · exact Or.inl (hst ht)
    · rw [ht] at hd'; linarith
    · exact Or.inr (hun ht)
  · set β := Real.sqrt (4 * δ - τ ^ 2) / 2
    have hβ2 : β ^ 2 = (4 * δ - τ ^ 2) / 4 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    have hβ : β ≠ 0 := by
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 4 * δ - τ ^ 2 by linarith)
      positivity
    have hc := complexify_charpoly_fin_two_eq_of_trace_det A (τ / 2) β (by ring) (by rw [hβ2]; ring)
    refine ⟨?_, fun ht => ⟨_, _, hβ, hc, by linarith⟩, fun ht => ⟨_, _, hβ, hc, by linarith⟩,
      fun ht => ⟨_, _, hβ, hc, by rw [ht]; ring⟩⟩
    rcases lt_trichotomy τ 0 with ht | ht | ht
    · exact Or.inl ⟨_, _, hβ, hc, by linarith⟩
    · exact Or.inr (Or.inr ⟨_, _, hβ, hc, by rw [ht]; ring⟩)
    · exact Or.inr (Or.inl ⟨_, _, hβ, hc, by linarith⟩)
  · refine ⟨by rw [sq]; exact charpoly_fin_two_eq_X_sub_C_mul_of_trace_det A _ _ (by ring) (by
      nlinarith), ?_⟩
    constructor
    · rintro ⟨M, d, hM, hAM⟩
      have htr : τ = d 0 + d 1 := by
        rw [hτ, hAM, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul M hM, Matrix.one_mul,
          Matrix.trace_diagonal, Fin.sum_univ_two]
      have hdt : δ = d 0 * d 1 := by
        rw [hδ, hAM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
          mul_comm, ← mul_assoc, Matrix.det_nonsing_inv_mul_det _ hM, one_mul]
      have hsq : (d 0 - d 1) ^ 2 = 0 := by
        rw [htr, hdt] at hd'
        linear_combination hd'
      have hd01 : d 0 = d 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
      have hD : Matrix.diagonal d = (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [htr, hd01]
      rw [hAM, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_nonsing_inv M hM]
    · intro h
      refine ⟨1, fun _ => τ / 2, by simp, ?_⟩
      rw [inv_one, Matrix.mul_one, Matrix.one_mul]
      conv_lhs => rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · refine ⟨?_, fun x hx => hx⟩
    rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det]
    have : (complexify A).det = ((A.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det A).symm
    rw [this, ← hδ, hd]
    simp

/-! ## From `Model/Sampled.lean` -/

/-- Dictionary entry `IsZOH` (book l07:def:zoh; module `Model/Sampled`): `u` is generated by a
zero-order hold with sampling period `T` from the sequence `u(kT)`: `u(t) = u(kT)` for
`kT ≤ t < (k+1)T`, `k = 0, 1, 2, …`. The book's `T > 0` is a hypothesis where it is used. The
sampled sequence of a signal `x` is `fun k : ℕ => x (k * T)`, with no definition of its own. -/
@[blueprint "def:isZOH"
  (title := "Sampling and zero-order hold")
  (statement := /-- Let $T \in \mathbb{R}$ (the \emph{sampling period}; the book's $T > 0$ is
    assumed where it is used). A signal $x$ is \emph{sampled} at the instants $kT$,
    $k = 0, 1, 2, \dots$, producing the sequence $k \mapsto x(kT)$. An input
    $u : \mathbb{R} \to \mathbb{R}^m$ is generated by a \emph{zero-order hold} from the sequence
    $u(kT)$ if it is constant on each sampling interval,
    \[
    u(t) = u(kT) \qquad\text{for all } k \in \mathbb{N} \text{ and all } t \text{ with }
    kT \le t < (k+1)T .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.4.
  -/)]
def IsZOH {ι : Type*} (T : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  ∀ k : ℕ, ∀ t, k * T ≤ t → t < (k + 1) * T → u t = u (k * T)

/-- Dictionary entry `sampledB` (book l07:thm:sampled; module `Model/Sampled`): the input matrix
of the sampled-data system, `B_d = ∫₀ᵀ e^{As}B ds`, entrywise. The other matrices of the
sampled-data system are `A_d = e^{AT}` (`exp (T • A)`), `C_d = C` and `D_d = D`. -/
@[blueprint "def:sampledB"
  (title := "Input matrix of the sampled-data system")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T \in \mathbb{R}$. The input matrix of the sampled-data system is
    \[
    B_d = \int_0^T e^{As}B\,ds \in \mathbb{R}^{n\times m},
    \]
    the integral taken entry by entry: $(B_d)_{ij} = \int_0^T \bigl(e^{As}B\bigr)_{ij}\,ds$.
    Together with $A_d = e^{AT}$, $C_d = C$ and $D_d = D$ it gives the sampled-data system of
    Theorem~7.6.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.6.
  -/)]
noncomputable def sampledB {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) ι ℝ) (T : ℝ) : Matrix (Fin n) ι ℝ :=
  Matrix.of fun i j => ∫ s in (0)..T, (NormedSpace.exp (s • A) * B) i j

/-- `l07:def:zoh` Let `T > 0` be the sampling period. A signal `x` is sampled at `kT`,
`k = 0, 1, 2, …`, producing `x(kT)`; an input `u` is generated by a zero-order hold from the
sequence `u(kT)` if `u(t) = u(kT)` for `kT ≤ t < (k+1)T`.
DECISION: the sampled sequence is `fun k : ℕ => x (k * T)` (no definition needed). -/
private theorem zoh_spec {ι : Type*} (T : ℝ) (hT : 0 < T) (u : ℝ → ι → ℝ) :
    IsZOH T u ↔ ∀ k : ℕ, ∀ t, k * T ≤ t → t < (k + 1) * T → u t = u (k * T) := by
  -- the definition is the book's sentence; `T > 0` is not needed for the unfolding
  have _ := hT
  exact Iff.rfl

/-- Helper (no book label, l07:thm:sampled): `s ↦ (B_d(s))ᵢⱼ` has derivative `(e^{As}B)ᵢⱼ`. -/
lemma hasDerivAt_sampledB_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (j : Fin m) (s : ℝ) :
    HasDerivAt (fun s : ℝ => sampledB A B s i j) ((NormedSpace.exp (s • A) * B) i j) s := by
  have hc : Continuous fun s : ℝ => (NormedSpace.exp (s • A) * B) i j :=
    ((continuous_expm A).matrix_mul continuous_const).matrix_elem i j
  simpa [sampledB] using (hc.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- Helper (no book label, l07:thm:sampled, l08:ex:varsampling): one zero-order-hold step,
`x(b) = e^{A(b-a)}x(a) + B_d(b-a)u(a)`, when `u` is held at `u(a)` on `[a, b)` and `x` solves
`ẋ = Ax + Bu` on `[t₀, ∞)` with `t₀ ≤ a < b`. -/
theorem sampled_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t₀ a b : ℝ}
    (ha0 : t₀ ≤ a) (hab : a < b) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : IsCTSolutionOn A B t₀ u x) (hhold : ∀ s, a ≤ s → s < b → u s = u a) :
    x b = NormedSpace.exp ((b - a) • A) *ᵥ x a + sampledB A B (b - a) *ᵥ u a := by
  set c := u a
  have hxd : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t + B *ᵥ c) t := by
    intro t ht
    have hev : u =ᶠ[𝓝 t] fun _ => c := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hhold s hs.1.le hs.2
    have hcont : ContinuousWithinAt u (Set.Ici t₀) t :=
      (continuousAt_const.congr hev.symm).continuousWithinAt
    have := (hx.2 t (by linarith [ht.1]) hcont).hasDerivAt
      (Ici_mem_nhds (by linarith [ht.1]))
    rwa [hev.eq_of_nhds] at this
  have hEd : ∀ i j s, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j) ((NormedSpace.exp (s •
      A) * A) i j) s :=
    fun i j s => (entryCLM i j).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expm A s)
  ext i
  let h : ℝ → ℝ := fun t =>
    ∑ j, NormedSpace.exp ((b - t) • A) i j * x t j + ∑ j, sampledB A B (b - t) i j * c j
  have hcont : ContinuousOn h (Set.Icc a b) := by
    have hxc : ContinuousOn x (Set.Icc a b) :=
      hx.1.mono fun t ht => le_trans ha0 ht.1
    refine ContinuousOn.add (f := fun t => ∑ j, NormedSpace.exp ((b - t) • A) i j * x t j)
      (g := fun t => ∑ j, sampledB A B (b - t) i j * c j)
      (continuousOn_finsetSum _ fun j _ => ?_) (continuousOn_finsetSum _ fun j _ => ?_)
    · exact ((((continuous_expm A).matrix_elem i j).comp
        (continuous_const.sub continuous_id)).continuousOn).mul
        ((continuous_apply j).comp_continuousOn hxc)
    · exact (((continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_sampledB_apply A B i j s).continuousAt).comp
        (continuous_const.sub continuous_id)).mul continuous_const).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt h 0 t := by
    intro t ht
    have hxj := hasDerivAt_pi.1 (hxd t ht)
    have hs := (hasDerivAt_id t).const_sub b
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hEd i j (b - t)).comp t hs).mul (hxj j)
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_sampledB_apply A B i j (b - t)).comp t hs).mul_const (c j)
    set E := NormedSpace.exp ((b - t) • A)
    have e1 : ∑ j, (E * A) i j * x t j = (E *ᵥ (A *ᵥ x t)) i := by
      rw [mulVec_mulVec]; rfl
    have e2 : ∑ j, E i j * (A *ᵥ x t + B *ᵥ c) j = (E *ᵥ (A *ᵥ x t + B *ᵥ c)) i := rfl
    have e3 : ∑ j, (E * B) i j * c j = (E *ᵥ (B *ᵥ c)) i := by
      rw [mulVec_mulVec]; rfl
    have hD : ∑ j, ((E * A) i j * -1 * x t j + E i j * (A *ᵥ x t + B *ᵥ c) j) +
        ∑ j, (E * B) i j * -1 * c j = 0 := by
      simp only [mul_neg, mul_one, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [e1, e2, e3, mulVec_add]
      simp only [Pi.add_apply]
      ring
    have h3 := h1.add h2
    simp only [Function.comp_apply] at h3
    rw [hD] at h3
    exact h3
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hab hcont hderiv
  have heq : h b = h a := by
    have h0 : (h b - h a) / (b - a) = 0 := hξ.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> linarith
  have hS0 : sampledB A B 0 = 0 := by
    ext i j
    simp [sampledB]
  simp only [h, sub_self, expm_zero, hS0] at heq
  simpa [mulVec, dotProduct, Matrix.one_apply] using heq

/-- `l07:thm:sampled` If `ẋ = Ax + Bu`, `y = Cx + Du` is driven by a zero-order-hold input with
sampling period `T`, the samples satisfy the discrete-time LTI system
`x((k+1)T) = A_d x(kT) + B_d u(kT)`, `y(kT) = C_d x(kT) + D_d u(kT)`, `k = 0, 1, 2, …`, with
`A_d = e^{AT}`, `B_d = ∫₀ᵀ e^{As}B ds`, `C_d = C`, `D_d = D`.
DECISION: `T > 0` (l07:def:zoh); initial time `0`; `x` a solution on `[0, ∞)`
(`IsCTSolutionOn`), `y = Cx + Du` on `[0, ∞)`; the standing piecewise-continuity of `u` is kept
as a hypothesis (it follows from the hold). -/
private theorem sampled (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin m → ℝ) (hzoh : IsZOH T u) (hu : IsPiecewiseContinuous 0 u)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 u x) (y : ℝ → Fin p → ℝ)
    (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    (⟨NormedSpace.exp (T • A), sampledB A B T, C, D⟩ : DiscreteLTI (Fin n) (Fin m) (Fin p)
        ℝ).IsTrajectory
      (fun k : ℕ => u (k * T)) (fun k : ℕ => x (k * T)) ∧
    (∀ k : ℕ, x ((k + 1) * T) = NormedSpace.exp (T • A) *ᵥ x (k * T) + sampledB A B T *ᵥ u (k * T))
        ∧
    ∀ k : ℕ, y (k * T) = C *ᵥ x (k * T) + D *ᵥ u (k * T) := by
  -- the hold already makes `u` piecewise continuous; the hypothesis is not needed
  have _ := hu
  have key : ∀ k : ℕ,
      x ((k + 1) * T) = NormedSpace.exp (T • A) *ᵥ x (k * T) + sampledB A B T *ᵥ u (k * T) := by
    intro k
    have hab : (k : ℝ) * T < (k + 1) * T := by nlinarith
    have h := sampled_step A B (t₀ := 0) (by positivity) hab u x hx
      (fun s h1 h2 => hzoh k s h1 h2)
    rwa [show ((k : ℝ) + 1) * T - k * T = T by ring] at h
  refine ⟨fun k => ?_, key, fun k => hy _ (by positivity)⟩
  simpa using key k

/-- Helper (no book label, l07:pro:Bd): powers of the block matrix `[A B; 0 0]`. -/
lemma fromBlocks_zero_zero_pow_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) :
    Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ) ^ (k + 1) =
      Matrix.fromBlocks (A ^ (k + 1)) (A ^ k * B) 0 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply]
    simp [pow_succ, Matrix.mul_assoc]

/-- Helper (no book label, l07:pro:Bd): the shifted exponential series. -/
lemma hasSum_exp_smul_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (T : ℝ) :
    HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • M ^ (k + 1))
      (NormedSpace.exp (T • M) - 1) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (T • M)
  rw [← hasSum_nat_add_iff' 1] at h
  have e : (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • M ^ (k + 1)) =
      fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) • (T • M) ^ (k + 1) := by
    funext k
    rw [smul_pow, smul_smul, div_eq_inv_mul]
  have e2 : NormedSpace.exp (T • M) - 1 = NormedSpace.exp (T • M) -
      ∑ i ∈ Finset.range 1, ((i.factorial : ℝ)⁻¹) • (T • M) ^ i := by simp
  rw [e, e2]
  exact h

/-- Helper (no book label, l07:pro:Bd): `exp([A B; 0 0]T) = [e^{AT} G; 0 I]` with
`G = ∑ₖ T^{k+1}/(k+1)! AᵏB` (the top right block). -/
lemma exp_smul_fromBlocks_zero_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.fromBlocks (NormedSpace.exp (T • A)) (NormedSpace.exp (T • Matrix.fromBlocks A B
        (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ))).toBlocks₁₂ 0 1 ∧
    HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B)
      (NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ))).toBlocks₁₂ := by
  set M := Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
    with hM
  set E := NormedSpace.exp (T • M)
  have h := hasSum_exp_smul_sub_one M T
  simp only [hM, fromBlocks_zero_zero_pow_succ] at h
  have hE : E - 1 = Matrix.fromBlocks (E.toBlocks₁₁ - 1) E.toBlocks₁₂ E.toBlocks₂₁
      (E.toBlocks₂₂ - 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂]
  change HasSum _ (E - 1) at h
  rw [hE] at h
  let L11 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₁₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L12 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₁₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L21 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₂₁, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let L22 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.toBlocks₂₂, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h11 : HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ (k + 1))
      (E.toBlocks₁₁ - 1) := h.mapL L11
  have h12 : HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • (A ^ k * B))
      E.toBlocks₁₂ := h.mapL L12
  have h21 : HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) •
      (0 : Matrix (Fin m) (Fin n) ℝ)) E.toBlocks₂₁ := h.mapL L21
  have h22 : HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) •
      (0 : Matrix (Fin m) (Fin m) ℝ)) (E.toBlocks₂₂ - 1) := h.mapL L22
  simp only [smul_zero] at h21 h22
  have e11 : E.toBlocks₁₁ = NormedSpace.exp (T • A) := by
    have := (hasSum_exp_smul_sub_one A T).unique h11
    exact (sub_left_inj.mp this).symm
  have e21 : E.toBlocks₂₁ = 0 := (hasSum_zero.unique h21).symm
  have e22 : E.toBlocks₂₂ = 1 := (sub_eq_zero.mp (hasSum_zero.unique h22).symm)
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Matrix.fromBlocks_toBlocks E]
    rw [e11, e21, e22]
  · convert h12 using 2 with k
    exact Matrix.smul_mul _ _ _

/-- Helper (no book label, l07:pro:Bd): `B_d` is the top right block of `exp([A B; 0 0]T)`. -/
lemma sampledB_eq_toBlocks₁₂_exp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    sampledB A B T = (NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ))).toBlocks₁₂ := by
  set M := Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
    with hM
  ext i j
  let L : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X (Sum.inl i) (Sum.inr j), map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • M) (Sum.inl i) (Sum.inr j))
      ((NormedSpace.exp (s • A) * B) i j) s := by
    intro s
    have h1 := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const (𝕂 := ℝ) M s)
    have h2 : L (NormedSpace.exp (s • M) * M) = (NormedSpace.exp (s • A) * B) i j := by
      change (NormedSpace.exp (s • M) * M) (Sum.inl i) (Sum.inr j) = _
      rw [(exp_smul_fromBlocks_zero_zero A B s).1, hM, Matrix.fromBlocks_multiply]
      simp
    exact h2 ▸ h1
  have hc : Continuous fun s : ℝ => (NormedSpace.exp (s • A) * B) i j :=
    ((continuous_expm A).matrix_mul continuous_const).matrix_elem i j
  rw [sampledB, Matrix.of_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp [Matrix.toBlocks₁₂]

/-- `l07:pro:Bd` With `A_d = e^{AT}`, `B_d = ∫₀ᵀ e^{As}B ds`: (i) `B_d = ∑ₖ AᵏT^{k+1}/(k+1)! B
= (TI + T²/2! A + T³/3! A² + ⋯)B`; (ii) if `A` is invertible, `B_d = A⁻¹(e^{AT} - I)B
= (e^{AT} - I)A⁻¹B`; (iii) for every `A`, `exp([A B; 0 0]T) = [A_d B_d; 0 I]` (zero blocks
`m × n`, `m × m`).
DECISION: `T > 0` (the sampling period); series in the matrix topology; the block matrix is
`Matrix.fromBlocks` indexed by `Fin n ⊕ Fin m`, its exponential `NormedSpace.exp`. -/
private theorem sampledB_formulas (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B)
      (sampledB A B T) ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ,
      HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) S ∧
      sampledB A B T = S * B) ∧
    (IsUnit A.det → sampledB A B T = A⁻¹ * (NormedSpace.exp (T • A) - 1) * B ∧
      sampledB A B T = (NormedSpace.exp (T • A) - 1) * A⁻¹ * B) ∧
    NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.fromBlocks (NormedSpace.exp (T • A)) (sampledB A B T) 0 1 := by
  -- the formulas hold for every real `T`; the sampling period's sign is not needed
  have _ := hT
  obtain ⟨hE, hG⟩ := exp_smul_fromBlocks_zero_zero A B T
  have hBd := sampledB_eq_toBlocks₁₂_exp A B T
  have hi : HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B)
      (sampledB A B T) := hBd ▸ hG
  have hS := (exp_smul_fromBlocks_zero_zero A (1 : Matrix (Fin n) (Fin n) ℝ) T).2
  simp only [Matrix.mul_one] at hS
  set S := (NormedSpace.exp (T • Matrix.fromBlocks A (1 : Matrix (Fin n) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin n) ℝ))).toBlocks₁₂
  let R : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X * B, map_add' := fun X Y => Matrix.add_mul X Y B,
        map_smul' := fun c X => Matrix.smul_mul c X B }
  have hSB : sampledB A B T = S * B := hi.unique (hS.mapL R)
  have hAS : A * S = NormedSpace.exp (T • A) - 1 ∧ S * A = NormedSpace.exp (T • A) - 1 := by
    let L1 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => A * X, map_add' := fun X Y => Matrix.mul_add A X Y,
          map_smul' := fun c X => Matrix.mul_smul A c X }
    let L2 : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X * A, map_add' := fun X Y => Matrix.add_mul X Y A,
          map_smul' := fun c X => Matrix.smul_mul c X A }
    have he := hasSum_exp_smul_sub_one A T
    have h1 : HasSum (fun k : ℕ => A * ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k))
        (A * S) := hS.mapL L1
    have h2 : HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * A)
        (S * A) := hS.mapL L2
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ] at h1 h2
    exact ⟨h1.unique he, h2.unique he⟩
  refine ⟨hi, ⟨S, hS, hSB⟩, fun hA => ?_, hBd ▸ hE⟩
  constructor
  · rw [hSB, ← hAS.1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  · rw [hSB, ← hAS.2, Matrix.mul_assoc S, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]

/-- `l07:pro:sampledeig` If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity, then
`A_d = e^{AT}` has eigenvalues `e^{λ₁T}, …, e^{λₙT}`; in particular `Re λᵢ < 0` iff
`|e^{λᵢT}| < 1`, for every `T > 0`.
DECISION: eigenvalues with multiplicity as `χ = ∏ (X - μᵢ)` over `ℂ` (`conv-eigenvalue-lists`);
`T > 0` (the sampling period) for both claims. -/
private theorem sampled_eig (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (T : ℝ)
    (hT : 0 < T) :
    (complexify (NormedSpace.exp (T • A))).charpoly = ∏ i, (Polynomial.X - Polynomial.C
        (Complex.exp (mu i * T))) ∧
    ∀ i, ((mu i).re < 0 ↔ ‖Complex.exp (mu i * T)‖ < 1) := by
  refine ⟨?_, fun i => ?_⟩
  · have hc := charpoly_aeval_eq_prod (complexify A) mu hmu (Polynomial.C (T : ℂ) * Polynomial.X)
    have ha : Polynomial.aeval (complexify A) (Polynomial.C (T : ℂ) * Polynomial.X) =
        (T : ℂ) • complexify A := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
    rw [ha] at hc
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hc
    rw [complexify_expm, charpoly_exp_eq_prod _ _ hc]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  · rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have e : (mu i * T).re = (mu i).re * T := by simp
    rw [e]
    exact ⟨fun h => mul_neg_of_neg_of_pos h hT, fun h => by nlinarith⟩

/-! ## From `LinearSystemsBook/Ch07.lean` (results proved in the chapter file) -/

/-- A change of state variables `z = Px` does not preserve the Euclidean norm in general: some
invertible `P ∈ ℝ^{2×2}` and some `x ∈ ℝ²` have `‖Px‖₂ ≠ ‖x‖₂` (stated with squared lengths,
`(Px)·(Px) ≠ x·x`). The witness is `P = diag(2, 1)`, `x = e₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:invariants-norm"
  (title := "Change of variables does not preserve the norm")
  (latexEnv := "lemma")
  (statement := /-- There are an invertible $P \in \mathbb{R}^{2\times 2}$ and a vector
    $x \in \mathbb{R}^2$ with
    \[
    (Px)^{\mathsf T}(Px) \ne x^{\mathsf T}x, \qquad\text{that is,}\qquad
    \left\lVert Px\right\rVert_2 \ne \left\lVert x\right\rVert_2 .
    \]
    So for $z(t) = Px(t)$, $\left\lVert z(t)\right\rVert_2$ is in general different from
    $\left\lVert x(t)\right\rVert_2$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6.
  -/)
  (proof := /-- Take $P = \operatorname{diag}(2, 1)$, with $\det P = 2 \ne 0$, and $x = e_1$.
    Then $Px = 2e_1$ and $(Px)^{\mathsf T}(Px) = 4 \ne 1 = x^{\mathsf T}x$. -/)]
theorem invariants_norm :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      IsUnit P.det ∧ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≠ x ⬝ᵥ x := by
  refine ⟨!![2, 0; 0, 1], ![1, 0], ?_, ?_⟩
  · rw [det_fin_two_of]
    norm_num
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-! ## The chapter 7 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

/-! ## The chapter 7 results (lane A), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Zero-input solution from time 0: existence and uniqueness
/-- For every `A` and `x₀`, the initial value problem `ẋ = Ax`, `x(0) = x₀` has exactly one
solution `x : ℝ → ℝⁿ` differentiable at every real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.1. -/
@[blueprint "thm:existsUnique-hasDerivAt-mulVec"
  (title := "The zero-input problem has exactly one solution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $x_0 \in \mathbb{R}^n$. There is
    exactly one function $x : \mathbb{R} \to \mathbb{R}^n$, differentiable at every
    $t \in \mathbb{R}$, with
    \[
    \dot x(t) = Ax(t) \quad (t \in \mathbb{R}), \qquad x(0) = x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.1.
  -/)
  (proof := /-- \emph{Existence.} The function $t \mapsto e^{At}x_0$ has derivative
    $Ae^{At}x_0$ at every $t$ and value $e^{A\cdot 0}x_0 = x_0$ at $0$.

    \emph{Uniqueness.} Two solutions $x, y$ both solve the linear equation $\dot z = Az$, whose
    right-hand side $z \mapsto Az$ is a continuous linear map, and they agree at $t = 0$. By
    uniqueness for linear ordinary differential equations (a Gr\"onwall estimate on every bounded
    interval), $x = y$ on all of $\mathbb{R}$. -/)]
theorem existsUnique_hasDerivAt_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x 0 = x₀ :=
  (zero_input A x₀).1

-- Zero-input solution from time 0: the formula
/-- Every solution of `ẋ = Ax` (differentiable at every real `t`) with `x(0) = x₀` is
`x(t) = e^{At}x₀` for every real `t`, past times included.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.1. -/
@[blueprint "thm:eq-exp-smul-mulVec-of-hasDerivAt"
  (title := "Solution of ẋ = Ax")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $x_0 \in \mathbb{R}^n$, and let
    $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at every $t \in \mathbb{R}$ with
    $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$ and $x(0) = x_0$. Then
    \[
    x(t) = e^{At}x_0 \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.1.
  -/)
  (proof := /-- The function $t \mapsto e^{At}x_0$ has derivative $Ae^{At}x_0$ and value $x_0$ at
    $t = 0$, so it solves the same initial value problem as $x$. Both solve the linear equation
    $\dot z = Az$ and agree at $t = 0$, so by uniqueness for linear ordinary differential
    equations they agree at every $t \in \mathbb{R}$. -/)]
theorem eq_exp_smul_mulVec_of_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = x₀ →
      ∀ t : ℝ, x t = NormedSpace.exp (t • A) *ᵥ x₀ :=
  (zero_input A x₀).2.2

-- Zero-input solution from time t₀: existence and uniqueness
/-- For every `A`, initial time `t₀` and `x₀`, the initial value problem `ẋ = Ax`, `x(t₀) = x₀`
has exactly one solution `x : ℝ → ℝⁿ` differentiable at every real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.2. -/
@[blueprint "thm:existsUnique-hasDerivAt-mulVec-at"
  (title := "The zero-input problem from t₀ has exactly one solution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $t_0 \in \mathbb{R}$ and
    $x_0 \in \mathbb{R}^n$. There is exactly one function $x : \mathbb{R} \to \mathbb{R}^n$,
    differentiable at every $t \in \mathbb{R}$, with
    \[
    \dot x(t) = Ax(t) \quad (t \in \mathbb{R}), \qquad x(t_0) = x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.2.
  -/)
  (proof := /-- \emph{Existence.} The function $t \mapsto e^{A(t-t_0)}x_0$ has derivative
    $Ae^{A(t-t_0)}x_0$ at every $t$ (chain rule with the shift $t \mapsto t - t_0$) and value
    $e^{A\cdot 0}x_0 = x_0$ at $t_0$.

    \emph{Uniqueness.} Two solutions both solve the linear equation $\dot z = Az$ and agree at
    $t_0$, so by uniqueness for linear ordinary differential equations they agree on all of
    $\mathbb{R}$. -/)]
theorem existsUnique_hasDerivAt_mulVec_at (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) :
    ∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x t₀ = x₀ :=
  (zero_input_t0 A t₀ x₀).1

-- The shifted exponential solves ẋ = Ax
/-- The function `t ↦ e^{A(t-t₀)}x₀` has derivative `Ae^{A(t-t₀)}x₀` at every real `t`: it
solves `ẋ = Ax`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.2. -/
@[blueprint "thm:hasDerivAt-exp-sub-smul-mulVec"
  (title := "The shifted exponential solves ẋ = Ax")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $t_0 \in \mathbb{R}$ and
    $x_0 \in \mathbb{R}^n$. For every $t \in \mathbb{R}$,
    \[
    \frac{d}{dt}\bigl(e^{A(t-t_0)}x_0\bigr) = A e^{A(t-t_0)}x_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.2.
  -/)
  (proof := /-- The derivative of $s \mapsto e^{As}x_0$ at $s$ is $Ae^{As}x_0$; compose with the
    shift $t \mapsto t - t_0$, whose derivative is $1$. -/)]
theorem hasDerivAt_exp_sub_smul_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) :
    ∀ t, HasDerivAt (fun s => NormedSpace.exp ((s - t₀) • A) *ᵥ x₀)
      (A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀)) t :=
  (zero_input_t0 A t₀ x₀).2.1.1

-- Zero-input solution from time t₀: the formula
/-- Every solution of `ẋ = Ax` (differentiable at every real `t`) with `x(t₀) = x₀` is
`x(t) = e^{A(t-t₀)}x₀` for every real `t`, including `t < t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.2. -/
@[blueprint "thm:eq-exp-sub-smul-mulVec-of-hasDerivAt"
  (title := "Solution from an initial time t₀")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $t_0 \in \mathbb{R}$ and
    $x_0 \in \mathbb{R}^n$, and let $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at every
    $t \in \mathbb{R}$ with $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$ and $x(t_0) = x_0$.
    Then
    \[
    x(t) = e^{A(t-t_0)}x_0 \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.2.
  -/)
  (proof := /-- By \cref{thm:hasDerivAt-exp-sub-smul-mulVec}, $t \mapsto e^{A(t-t_0)}x_0$ solves
    $\dot z = Az$, and its value at $t_0$ is $e^{A\cdot 0}x_0 = x_0 = x(t_0)$. Uniqueness for
    linear ordinary differential equations gives $x(t) = e^{A(t-t_0)}x_0$ for every
    $t \in \mathbb{R}$. -/)]
theorem eq_exp_sub_smul_mulVec_of_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) :
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ :=
  (zero_input_t0 A t₀ x₀).2.2

-- The state transition matrix carries x(t₀) to x(t)
/-- Every solution of `ẋ = Ax` (differentiable at every real `t`) satisfies
`x(t) = Φ(t, t₀)x(t₀)` for all real `t` and `t₀`, where `Φ(t, t₀) = e^{A(t-t₀)}` is the state
transition matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.1. -/
@[blueprint "thm:eq-exp-sub-smul-mulVec-apply-of-hasDerivAt"
  (title := "The state transition matrix carries x(t₀) to x(t)")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, with state transition matrix
    $\Phi(t, t_0) = e^{A(t-t_0)}$, and let $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at
    every $t \in \mathbb{R}$ with $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$. Then for all
    $t, t_0 \in \mathbb{R}$,
    \[
    x(t) = \Phi(t, t_0)\,x(t_0) = e^{A(t-t_0)}x(t_0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.1.
  -/)
  (proof := /-- Fix $t_0$. Then $x$ solves $\dot x = Ax$ with initial value $x(t_0)$ at $t_0$, so
    \cref{thm:eq-exp-sub-smul-mulVec-of-hasDerivAt} with $x_0 = x(t_0)$ gives
    $x(t) = e^{A(t-t_0)}x(t_0)$. -/)]
theorem eq_exp_sub_smul_mulVec_apply_of_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      ∀ t t₀ : ℝ, x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x t₀ :=
  (stm_spec A).2

-- Determinant of the state transition matrix
/-- The determinant of the state transition matrix is `det Φ(t, s) = e^{(t-s) tr A}`, for all real
`t` and `s`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.2. -/
@[blueprint "thm:det-exp-sub-smul"
  (title := "Determinant of the state transition matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, with state transition matrix
    $\Phi(t, s) = e^{A(t-s)}$. For all $t, s \in \mathbb{R}$,
    \[
    \det \Phi(t, s) = \det e^{A(t-s)} = e^{(t-s)\operatorname{tr} A} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.2.
  -/)
  (proof := /-- Pass to the complexification $A_{\mathbb C}$ (\cref{def:matrix-complexify}),
    which does not change the determinant and commutes with the exponential. List the
    eigenvalues $\mu_1, \dots, \mu_n$ of $(t-s)A_{\mathbb C}$ with repetition, so that
    $\det e^{(t-s)A_{\mathbb C}} = \prod_i e^{\mu_i} = e^{\sum_i \mu_i}
    = e^{\operatorname{tr}((t-s)A)} = e^{(t-s)\operatorname{tr} A}$. -/)]
theorem det_exp_sub_smul (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    (NormedSpace.exp ((t - s) • A)).det = Real.exp ((t - s) * A.trace) :=
  (stm_props A t s t).2.2.2.2.2.2

-- Modes: a real eigenvector
/-- If a solution of `ẋ = Ax` (differentiable at every real `t`) starts at a real eigenvector,
`Ax(0) = λx(0)` with `λ` real, then `x(t) = e^{λt}x(0)` for every real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.1. -/
@[blueprint "thm:apply-eq-exp-mul-smul-of-mulVec-eq-smul"
  (title := "Modes: the solution from a real eigenvector")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $\lambda \in \mathbb{R}$, and let
    $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at every $t \in \mathbb{R}$ with
    $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$. If $Ax(0) = \lambda x(0)$, then
    \[
    x(t) = e^{\lambda t}x(0) \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.1.
  -/)
  (proof := /-- The function $y(t) = e^{\lambda t}x(0)$ has derivative
    $\lambda e^{\lambda t}x(0) = e^{\lambda t}Ax(0) = Ay(t)$ and $y(0) = x(0)$. By uniqueness for
    linear ordinary differential equations, $x = y$. -/)]
theorem apply_eq_exp_mul_smul_of_mulVec_eq_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (lam : ℝ) (x : ℝ → Fin n → ℝ), (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      A *ᵥ x 0 = lam • x 0 → ∀ t, x t = Real.exp (lam * t) • x 0 :=
  (modes_eigenvector A).1

-- Modes: a complex eigenvector
/-- If a complex solution of `ż = A_ℂ z` (`A_ℂ` the complexification of `A`, `z` differentiable
at every real `t`) starts at an eigenvector, `A_ℂ z(0) = λz(0)` with `λ` complex, then
`z(t) = e^{λt}z(0)` for every real `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.1. -/
@[blueprint "thm:apply-eq-cexp-mul-smul-of-complexify-mulVec-eq-smul"
  (title := "Modes: the solution from a complex eigenvector")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ with complexification
    $A_{\mathbb C} \in \mathbb{C}^{n\times n}$ (\cref{def:matrix-complexify}), let
    $\lambda \in \mathbb{C}$, and let $z : \mathbb{R} \to \mathbb{C}^n$ be differentiable at every
    $t \in \mathbb{R}$ with $\dot z(t) = A_{\mathbb C}z(t)$ for all $t \in \mathbb{R}$. If
    $A_{\mathbb C}z(0) = \lambda z(0)$, then
    \[
    z(t) = e^{\lambda t}z(0) \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.1.
  -/)
  (proof := /-- The function $w(t) = e^{\lambda t}z(0)$ has derivative
    $\lambda e^{\lambda t}z(0) = e^{\lambda t}A_{\mathbb C}z(0) = A_{\mathbb C}w(t)$ and
    $w(0) = z(0)$. By uniqueness for the linear equation $\dot z = A_{\mathbb C}z$, $z = w$. -/)]
theorem apply_eq_cexp_mul_smul_of_complexify_mulVec_eq_smul (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (lam : ℂ) (z : ℝ → Fin n → ℂ), (∀ t, HasDerivAt z (complexify A *ᵥ z t) t) →
      complexify A *ᵥ z 0 = lam • z 0 → ∀ t : ℝ, z t = Complex.exp (lam * t) • z 0 :=
  (modes_eigenvector A).2

-- Modes in general: complex combinations of tʲe^{μt}
/-- Let `μ₁, …, μₙ` be the eigenvalues of `A`, listed with repetition (`χ_{A_ℂ} = ∏ (X - μᵢ)`).
Every entry `xₖ(t)` of a solution of `ẋ = Ax` (differentiable at every real `t`) is a fixed
complex linear combination of the functions `tʲe^{μᵢt}`, `j < n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.1. -/
@[blueprint "thm:exists-apply-eq-sum-pow-mul-cexp"
  (title := "Modes: complex combinations of tʲe^{μt}")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ with complexification $A_{\mathbb C}$
    (\cref{def:matrix-complexify}), and let $\mu_1, \dots, \mu_n \in \mathbb{C}$ list its
    eigenvalues with repetition, $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i)$. Let
    $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at every $t \in \mathbb{R}$ with
    $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$, and let $k$ be an index. Then there are
    $c_{ij} \in \mathbb{C}$ with
    \[
    x_k(t) = \sum_{i=1}^{n} \sum_{j=0}^{n-1} c_{ij}\, t^j e^{\mu_i t}
    \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.1.
  -/)
  (proof := /-- By \cref{thm:eq-exp-smul-mulVec-of-hasDerivAt}, $x(t) = e^{At}x(0)$, so
    $x_k(t) = \sum_l (e^{A_{\mathbb C}t})_{kl}\,x_l(0)$. Write
    $A_{\mathbb C} = MJM^{-1}$ in Jordan form (\cref{def:jordanMatrix}); then
    $e^{A_{\mathbb C}t} = Me^{Jt}M^{-1}$, and every entry of $e^{Jt}$ is $0$ or
    $t^je^{\mu_it}/j!$ with $j$ less than the size of its Jordan block (\cref{def:jordanBlock}),
    hence $j < n$. So every entry of $e^{A_{\mathbb C}t}$, and then $x_k(t)$, lies in the span of
    the functions $t^je^{\mu_it}$. -/)]
theorem exists_apply_eq_sum_pow_mul_cexp (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (x : ℝ → Fin n → ℝ) (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (k : Fin n) :
    ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ,
      (x t k : ℂ) = ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) :=
  (modes_general A mu hmu x hx k).1

-- Modes in general: real combinations of tʲe^{αt}cos βt and tʲe^{αt}sin βt
/-- Let `μᵢ = αᵢ + iβᵢ` be the eigenvalues of `A`, listed with repetition
(`χ_{A_ℂ} = ∏ (X - μᵢ)`). Every entry `xₖ(t)` of a solution of `ẋ = Ax` (differentiable at every
real `t`) is a fixed real linear combination of the functions `tʲe^{αᵢt}cos βᵢt` and
`tʲe^{αᵢt}sin βᵢt`, `j < n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.1. -/
@[blueprint "thm:exists-apply-eq-sum-pow-mul-exp-mul-cos-add-sin"
  (title := "Modes: real combinations of tʲe^{αt}cos βt and tʲe^{αt}sin βt")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ with complexification $A_{\mathbb C}$
    (\cref{def:matrix-complexify}), and let $\mu_i = \alpha_i + i\beta_i \in \mathbb{C}$
    ($\alpha_i, \beta_i \in \mathbb{R}$, $i = 1, \dots, n$) list its eigenvalues with
    repetition, $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i)$. Let
    $x : \mathbb{R} \to \mathbb{R}^n$ be differentiable at every $t \in \mathbb{R}$ with
    $\dot x(t) = Ax(t)$ for all $t \in \mathbb{R}$, and let $k$ be an index. Then there are
    $a_{ij}, b_{ij} \in \mathbb{R}$ with
    \[
    x_k(t) = \sum_{i=1}^{n} \sum_{j=0}^{n-1} t^j e^{\alpha_i t}
    \bigl(a_{ij}\cos(\beta_i t) + b_{ij}\sin(\beta_i t)\bigr)
    \qquad \text{for all } t \in \mathbb{R} .
    \]
    For a real eigenvalue ($\beta_i = 0$) the terms reduce to $a_{ij}t^je^{\alpha_i t}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.1.
  -/)
  (proof := /-- By \cref{thm:exists-apply-eq-sum-pow-mul-cexp},
    $x_k(t) = \sum_{i,j} c_{ij}t^je^{\mu_i t}$ with $c_{ij} \in \mathbb{C}$. Since $x_k(t)$ is
    real it equals the real part of the right-hand side, and by Euler's formula
    $\operatorname{Re}\bigl(c\,t^je^{\mu_i t}\bigr)
    = t^je^{\alpha_i t}\bigl(\operatorname{Re}c\,\cos(\beta_i t)
    - \operatorname{Im}c\,\sin(\beta_i t)\bigr)$. Take $a_{ij} = \operatorname{Re}c_{ij}$ and
    $b_{ij} = -\operatorname{Im}c_{ij}$. -/)]
theorem exists_apply_eq_sum_pow_mul_exp_mul_cos_add_sin (A : Matrix (Fin n) (Fin n) ℝ)
    (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (x : ℝ → Fin n → ℝ) (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (k : Fin n) :
    ∃ a b : Fin n → Fin n → ℝ, ∀ t : ℝ,
      x t k = ∑ i, ∑ j : Fin n, t ^ (j : ℕ) * Real.exp ((mu i).re * t) *
        (a i j * Real.cos ((mu i).im * t) + b i j * Real.sin ((mu i).im * t)) :=
  (modes_general A mu hmu x hx k).2

-- Real Jordan form for a complex pair: the basis matrix is invertible
/-- Let `A` be a real `2 × 2` matrix with the eigenvalue `λ = α + iβ`, `β ≠ 0`, and eigenvector
`v = v_r + iv_i` (`v_r, v_i ∈ ℝ²`). Then `M = [v_i v_r]` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 7.1. -/
@[blueprint "thm:real-jordan-isUnit-det"
  (title := "Real Jordan form for a complex pair: the basis matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$, let $\alpha, \beta \in \mathbb{R}$ with
    $\beta \ne 0$, and let $v_r, v_i \in \mathbb{R}^2$ be such that $v = v_r + iv_i \ne 0$ and
    $Av = (\alpha + i\beta)v$, with $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).
    Then
    \[
    M = \begin{bmatrix} v_i & v_r \end{bmatrix} \in \mathbb{R}^{2\times 2}
    \]
    is invertible: $\det M \ne 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~7.1.
  -/)
  (proof := /-- Separating real and imaginary parts of $Av = \lambda v$ gives $Av_r = \alpha v_r -
    \beta v_i$ and $Av_i = \beta v_r + \alpha v_i$. Combining these,
    \[
    \beta\,(|v_r|^2 + |v_i|^2) = (a_{21} - a_{12}) \det M .
    \]
    If $\det M = 0$, then $\beta (|v_r|^2 + |v_i|^2) = 0$; as $\beta \ne 0$, this forces $v_r =
    v_i = 0$, contradicting $v \ne 0$. -/)]
theorem real_jordan_isUnit_det (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (vr vi : Fin 2 → ℝ)
    (hv0 : (fun j => ((vr j : ℂ) + vi j * Complex.I)) ≠ 0)
    (hv : complexify A *ᵥ (fun j => ((vr j : ℂ) + vi j * Complex.I)) =
      ((α : ℂ) + β * Complex.I) • fun j => ((vr j : ℂ) + vi j * Complex.I)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![vi 0, vr 0; vi 1, vr 1]
    IsUnit M.det :=
  (real_jordan A α β hβ vr vi hv0 hv).1

-- Real Jordan form for a complex pair: the similarity
/-- Let `A` be a real `2 × 2` matrix with the eigenvalue `λ = α + iβ`, `β ≠ 0`, and eigenvector
`v = v_r + iv_i` (`v_r, v_i ∈ ℝ²`). Then `M = [v_i v_r]` brings `A` to the real Jordan form
`M⁻¹AM = J_r = [α -β; β α]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 7.1. -/
@[blueprint "thm:real-jordan-inv-mul-mul"
  (title := "Real Jordan form for a complex pair")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$, let $\alpha, \beta \in \mathbb{R}$ with
    $\beta \ne 0$, and let $v_r, v_i \in \mathbb{R}^2$ be such that $v = v_r + iv_i \ne 0$ and
    $Av = (\alpha + i\beta)v$, with $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).
    Let $M = \begin{bmatrix} v_i & v_r \end{bmatrix}$. Then
    \[
    M^{-1}AM = J_r = \begin{bmatrix}\alpha & -\beta\\ \beta & \alpha\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~7.1.
  -/)
  (proof := /-- Separating real and imaginary parts of $Av = \lambda v$ gives $Av_r = \alpha v_r -
    \beta v_i$ and $Av_i = \beta v_r + \alpha v_i$, which in matrix form is $AM = MJ_r$. By
    \cref{thm:real-jordan-isUnit-det} $M$ is invertible, so $M^{-1}AM = J_r$. -/)]
theorem real_jordan_inv_mul_mul (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (vr vi : Fin 2 → ℝ)
    (hv0 : (fun j => ((vr j : ℂ) + vi j * Complex.I)) ≠ 0)
    (hv : complexify A *ᵥ (fun j => ((vr j : ℂ) + vi j * Complex.I)) =
      ((α : ℂ) + β * Complex.I) • fun j => ((vr j : ℂ) + vi j * Complex.I)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![vi 0, vr 0; vi 1, vr 1]
    let Jr : Matrix (Fin 2) (Fin 2) ℝ := !![α, -β; β, α]
    M⁻¹ * A * M = Jr :=
  (real_jordan A α β hβ vr vi hv0 hv).2.1

-- Distinct real eigenvalues: stable node
/-- If the real `2 × 2` matrix `A` has the distinct real eigenvalues `λ₁ ≠ λ₂`
(`χ_A = (X - λ₁)(X - λ₂)`), the origin is a stable node exactly when `λ₁, λ₂ < 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "thm:isStableNode-iff"
  (title := "Stable node in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\lambda_1, \lambda_2 \in \mathbb{R}$
    with $\lambda_1 \ne \lambda_2$ and $\chi_A(s) = (s - \lambda_1)(s - \lambda_2)$. Then the
    origin is a stable node (\cref{def:isStableNode}) if and only if $\lambda_1 < 0$ and
    $\lambda_2 < 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - a)(s - b)$ with $a \ne b$, then $a$ and $b$ are roots of
    $(s - \lambda_1)(s - \lambda_2)$, so $\{a, b\} = \{\lambda_1, \lambda_2\}$. Hence the condition
    in the definition does not depend on how the eigenvalues are named. -/)]
theorem isStableNode_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    IsStableNode A ↔ l₁ < 0 ∧ l₂ < 0 :=
  (node_spec A l₁ l₂ hne hA).1

-- Distinct real eigenvalues: unstable node
/-- If the real `2 × 2` matrix `A` has the distinct real eigenvalues `λ₁ ≠ λ₂`
(`χ_A = (X - λ₁)(X - λ₂)`), the origin is an unstable node exactly when `λ₁, λ₂ > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "thm:isUnstableNode-iff"
  (title := "Unstable node in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\lambda_1, \lambda_2 \in \mathbb{R}$
    with $\lambda_1 \ne \lambda_2$ and $\chi_A(s) = (s - \lambda_1)(s - \lambda_2)$. Then the
    origin is an unstable node (\cref{def:isUnstableNode}) if and only if $\lambda_1 > 0$ and
    $\lambda_2 > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - a)(s - b)$ with $a \ne b$, then $\{a, b\} = \{\lambda_1,
    \lambda_2\}$, so the condition in the definition does not depend on how the eigenvalues are
    named. -/)]
theorem isUnstableNode_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    IsUnstableNode A ↔ 0 < l₁ ∧ 0 < l₂ :=
  (node_spec A l₁ l₂ hne hA).2.1

-- Distinct real eigenvalues: saddle
/-- If the real `2 × 2` matrix `A` has the distinct real eigenvalues `λ₁ ≠ λ₂`
(`χ_A = (X - λ₁)(X - λ₂)`), the origin is a saddle exactly when the eigenvalues have opposite
signs, `λ₁λ₂ < 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.2. -/
@[blueprint "thm:isSaddle-iff"
  (title := "Saddle in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\lambda_1, \lambda_2 \in \mathbb{R}$
    with $\lambda_1 \ne \lambda_2$ and $\chi_A(s) = (s - \lambda_1)(s - \lambda_2)$. Then the
    origin is a saddle (\cref{def:isSaddle}) if and only if $\lambda_1 \lambda_2 < 0$, that is,
    the eigenvalues have opposite signs.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.2.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - a)(s - b)$ with $a \ne b$, then $(a, b) = (\lambda_1,
    \lambda_2)$ or $(a, b) = (\lambda_2, \lambda_1)$; the definition asks for $a < 0 < b$ in some
    naming, which gives the two cases. -/)]
theorem isSaddle_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    IsSaddle A ↔ l₁ * l₂ < 0 := by
  rw [(node_spec A l₁ l₂ hne hA).2.2, mul_neg_iff]
  tauto

-- Polar form: the radius grows at rate α
/-- Along every solution of `ż = J_r z`, `J_r = [α -β; β α]`, with `z(0) ≠ 0`, the radius
`r = √(z₁² + z₂²)` satisfies `ṙ = αr`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.3. -/
@[blueprint "thm:polar-hasDerivAt-radius"
  (title := "Polar form: the radius equation")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$, let $J_r =
    \left[\begin{smallmatrix}\alpha & -\beta\\ \beta & \alpha\end{smallmatrix}\right]$, and let
    $z = (z_1, z_2) : \mathbb{R} \to \mathbb{R}^2$ be differentiable with $\dot z(t) = J_r z(t)$
    for every $t \in \mathbb{R}$ and $z(0) \ne 0$. Let $r(t) = \sqrt{z_1(t)^2 + z_2(t)^2}$. Then
    $r$ is differentiable and
    \[
    \dot r(t) = \alpha\, r(t) \qquad \text{for every } t \in \mathbb{R}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.3.
  -/)
  (proof := /-- Let $\theta_0$ be an angle of $z(0)$, so $z(0) = r(0)(\cos\theta_0, \sin\theta_0)$
    with $r(0) > 0$. The function $y(t) = e^{\alpha t} r(0)(\cos(\theta_0 + \beta t),
    \sin(\theta_0 + \beta t))$ solves $\dot y = J_r y$ with $y(0) = z(0)$, so $z = y$ by
    uniqueness of solutions (Theorem~7.1). Hence $r(t) = e^{\alpha t} r(0)$, whose derivative is
    $\alpha r(t)$. -/)]
theorem polar_hasDerivAt_radius (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    ∀ t, HasDerivAt r (α * r t) t :=
  (polar α β hβ z hz h0).1

-- Polar form: the radius
/-- Along every solution of `ż = J_r z`, `J_r = [α -β; β α]`, with `z(0) ≠ 0`, the radius
`r = √(z₁² + z₂²)` is `r(t) = e^{αt} r(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.3. -/
@[blueprint "thm:polar-radius-eq"
  (title := "Polar form: the radius")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$, let $J_r =
    \left[\begin{smallmatrix}\alpha & -\beta\\ \beta & \alpha\end{smallmatrix}\right]$, and let
    $z = (z_1, z_2) : \mathbb{R} \to \mathbb{R}^2$ be differentiable with $\dot z(t) = J_r z(t)$
    for every $t \in \mathbb{R}$ and $z(0) \ne 0$. Let $r(t) = \sqrt{z_1(t)^2 + z_2(t)^2}$. Then
    \[
    r(t) = e^{\alpha t}\, r(0) \qquad \text{for every } t \in \mathbb{R}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.3.
  -/)
  (proof := /-- With $\theta_0$ an angle of $z(0)$, uniqueness of solutions (Theorem~7.1) gives
    $z(t) = e^{\alpha t} r(0)(\cos(\theta_0 + \beta t), \sin(\theta_0 + \beta t))$, whose length
    is $e^{\alpha t} r(0)$. -/)]
theorem polar_radius_eq (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    ∀ t, r t = Real.exp (α * t) * r 0 :=
  (polar α β hβ z hz h0).2.1

-- Polar form: a continuous angle exists
/-- Along every solution of `ż = J_r z`, `J_r = [α -β; β α]`, with `z(0) ≠ 0`, there is a
continuous angle `θ` with `z₁ = r cos θ` and `z₂ = r sin θ`, `r = √(z₁² + z₂²)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.3. -/
@[blueprint "thm:polar-exists-angle"
  (title := "Polar form: a continuous angle exists")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$, let $J_r =
    \left[\begin{smallmatrix}\alpha & -\beta\\ \beta & \alpha\end{smallmatrix}\right]$, and let
    $z = (z_1, z_2) : \mathbb{R} \to \mathbb{R}^2$ be differentiable with $\dot z(t) = J_r z(t)$
    for every $t \in \mathbb{R}$ and $z(0) \ne 0$. Let $r(t) = \sqrt{z_1(t)^2 + z_2(t)^2}$. Then
    there is a continuous $\theta : \mathbb{R} \to \mathbb{R}$ with
    \[
    z_1(t) = r(t)\cos\theta(t), \qquad z_2(t) = r(t)\sin\theta(t) \qquad \text{for every } t.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.3.
  -/)
  (proof := /-- With $\theta_0$ an angle of $z(0)$, uniqueness of solutions (Theorem~7.1) gives
    $z(t) = r(t)(\cos(\theta_0 + \beta t), \sin(\theta_0 + \beta t))$; take $\theta(t) =
    \theta_0 + \beta t$. -/)]
theorem polar_exists_angle (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t) :=
  (polar α β hβ z hz h0).2.2.1

-- Polar form: the angle equation
/-- Along every solution of `ż = J_r z`, `J_r = [α -β; β α]`, with `z(0) ≠ 0`, every continuous
angle `θ` with `z₁ = r cos θ`, `z₂ = r sin θ` satisfies `θ̇ = β`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.3. -/
@[blueprint "thm:polar-hasDerivAt-angle"
  (title := "Polar form: the angle equation")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$, let $J_r =
    \left[\begin{smallmatrix}\alpha & -\beta\\ \beta & \alpha\end{smallmatrix}\right]$, and let
    $z = (z_1, z_2) : \mathbb{R} \to \mathbb{R}^2$ be differentiable with $\dot z(t) = J_r z(t)$
    for every $t \in \mathbb{R}$ and $z(0) \ne 0$. Let $r(t) = \sqrt{z_1(t)^2 + z_2(t)^2}$. If
    $\theta : \mathbb{R} \to \mathbb{R}$ is continuous with $z_1(t) = r(t)\cos\theta(t)$ and
    $z_2(t) = r(t)\sin\theta(t)$ for every $t$, then $\theta$ is differentiable and
    \[
    \dot\theta(t) = \beta \qquad \text{for every } t \in \mathbb{R}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.3.
  -/)
  (proof := /-- By uniqueness of solutions, $z(t) = r(t)(\cos(\theta_0 + \beta t),
    \sin(\theta_0 + \beta t))$ with $\theta_0$ an angle of $z(0)$, and $r(t) > 0$. So $\theta(t)$
    and $\theta_0 + \beta t$ have the same cosine and sine, and $\theta(t) - (\theta_0 + \beta t)
    \in 2\pi\mathbb{Z}$ for every $t$. A continuous function with values in $2\pi\mathbb{Z}$ is
    constant, so $\theta(t) = \theta(0) + \beta t$, whose derivative is $\beta$. -/)]
theorem polar_hasDerivAt_angle (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) →
      ∀ t, HasDerivAt θ β t := by
  intro _ θ hθc hθ
  exact ((polar α β hβ z hz h0).2.2.2 θ hθc hθ).1

-- Polar form: the angle
/-- Along every solution of `ż = J_r z`, `J_r = [α -β; β α]`, with `z(0) ≠ 0`, every continuous
angle `θ` with `z₁ = r cos θ`, `z₂ = r sin θ` is `θ(t) = θ(0) + βt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.3. -/
@[blueprint "thm:polar-angle-eq"
  (title := "Polar form: the angle")
  (latexEnv := "lemma")
  (statement := /-- Let $\alpha, \beta \in \mathbb{R}$ with $\beta \ne 0$, let $J_r =
    \left[\begin{smallmatrix}\alpha & -\beta\\ \beta & \alpha\end{smallmatrix}\right]$, and let
    $z = (z_1, z_2) : \mathbb{R} \to \mathbb{R}^2$ be differentiable with $\dot z(t) = J_r z(t)$
    for every $t \in \mathbb{R}$ and $z(0) \ne 0$. Let $r(t) = \sqrt{z_1(t)^2 + z_2(t)^2}$. If
    $\theta : \mathbb{R} \to \mathbb{R}$ is continuous with $z_1(t) = r(t)\cos\theta(t)$ and
    $z_2(t) = r(t)\sin\theta(t)$ for every $t$, then
    \[
    \theta(t) = \theta(0) + \beta t \qquad \text{for every } t \in \mathbb{R}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.3.
  -/)
  (proof := /-- By uniqueness of solutions, $z(t) = r(t)(\cos(\theta_0 + \beta t),
    \sin(\theta_0 + \beta t))$ with $\theta_0$ an angle of $z(0)$, and $r(t) > 0$. So $\theta(t) -
    (\theta_0 + \beta t) \in 2\pi\mathbb{Z}$ for every $t$; being continuous, this difference is
    constant, equal to its value $\theta(0) - \theta_0$ at $t = 0$. -/)]
theorem polar_angle_eq (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) →
      ∀ t, θ t = θ 0 + β * t := by
  intro _ θ hθc hθ
  exact ((polar α β hβ z hz h0).2.2.2 θ hθc hθ).2

-- Complex eigenvalues: stable focus
/-- If the real `2 × 2` matrix `A` has the eigenvalues `α ± iβ`, `β ≠ 0`
(`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`), the origin is a stable focus exactly when
`α < 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "thm:isStableFocus-iff"
  (title := "Stable focus in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\alpha, \beta \in \mathbb{R}$ with
    $\beta \ne 0$ and $\chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta))$, the
    characteristic polynomial of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).
    Then the origin is a stable focus (\cref{def:isStableFocus}) if and only if $\alpha < 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - (a + ib))(s - (a - ib))$, then $a + ib$ is a root of
    $(s - (\alpha + i\beta))(s - (\alpha - i\beta))$, so $a + ib = \alpha \pm i\beta$ and, taking
    real parts, $a = \alpha$. -/)]
theorem isStableFocus_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    IsStableFocus A ↔ α < 0 :=
  (focus_spec A α β hβ hA).1

-- Complex eigenvalues: unstable focus
/-- If the real `2 × 2` matrix `A` has the eigenvalues `α ± iβ`, `β ≠ 0`
(`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`), the origin is an unstable focus exactly when
`α > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "thm:isUnstableFocus-iff"
  (title := "Unstable focus in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\alpha, \beta \in \mathbb{R}$ with
    $\beta \ne 0$ and $\chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta))$, the
    characteristic polynomial of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).
    Then the origin is an unstable focus (\cref{def:isUnstableFocus}) if and only if $\alpha > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - (a + ib))(s - (a - ib))$, then $a + ib = \alpha \pm
    i\beta$, so $a = \alpha$. -/)]
theorem isUnstableFocus_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    IsUnstableFocus A ↔ 0 < α :=
  (focus_spec A α β hβ hA).2.1

-- Complex eigenvalues: center
/-- If the real `2 × 2` matrix `A` has the eigenvalues `α ± iβ`, `β ≠ 0`
(`χ_A = (X - (α + iβ))(X - (α - iβ))` over `ℂ`), the origin is a center exactly when `α = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 7.3. -/
@[blueprint "thm:isCenter-iff"
  (title := "Center in terms of the eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ and let $\alpha, \beta \in \mathbb{R}$ with
    $\beta \ne 0$ and $\chi_A(s) = (s - (\alpha + i\beta))(s - (\alpha - i\beta))$, the
    characteristic polynomial of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).
    Then the origin is a center (\cref{def:isCenter}) if and only if $\alpha = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~7.3.
  -/)
  (proof := /-- If also $\chi_A(s) = (s - (a + ib))(s - (a - ib))$, then $a + ib = \alpha \pm
    i\beta$, so $a = \alpha$. -/)]
theorem isCenter_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (complexify A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    IsCenter A ↔ α = 0 :=
  (focus_spec A α β hβ hA).2.2

-- Trace and determinant: negative determinant gives a saddle
/-- For a real `2 × 2` matrix `A` with `δ = det A < 0`, the origin is a saddle.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isSaddle-of-det-neg"
  (title := "Negative determinant: a saddle")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\delta = \det A < 0$. Then the origin
    is a saddle (\cref{def:isSaddle}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(i).
  -/)
  (proof := /-- With $\tau = \operatorname{tr} A$, $\chi_A(s) = s^2 - \tau s + \delta$ and $\tau^2 -
    4\delta > 0$, so $\chi_A(s) = (s - \lambda_1)(s - \lambda_2)$ with $\lambda_{1,2} = (\tau \mp
    \sqrt{\tau^2 - 4\delta})/2$ real and distinct. Since $\lambda_1 \lambda_2 = \delta < 0$ and
    $\lambda_1 < \lambda_2$, we get $\lambda_1 < 0 < \lambda_2$. -/)]
theorem isSaddle_of_det_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det < 0) : IsSaddle A :=
  (trace_det A).1 hd

-- Trace and determinant: real distinct eigenvalues give a node
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0` and `τ² > 4δ`, `τ = tr A`, the origin is a
node, stable or unstable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isStableNode-or-isUnstableNode"
  (title := "Positive determinant, positive discriminant: a node")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$ and $\tau^2 > 4\delta$, the origin is a stable node
    (\cref{def:isStableNode}) or an unstable node (\cref{def:isUnstableNode}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(ii).
  -/)
  (proof := /-- The eigenvalues $\lambda_{1,2} = (\tau \mp \sqrt{\tau^2 - 4\delta})/2$ are real and
    distinct, with $\lambda_1\lambda_2 = \delta > 0$ and $\lambda_1 + \lambda_2 = \tau$. As
    $\tau^2 > 4\delta > 0$, $\tau \ne 0$; both eigenvalues have the sign of $\tau$. -/)]
theorem isStableNode_or_isUnstableNode (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : 4 * A.det < A.trace ^ 2) : IsStableNode A ∨ IsUnstableNode A :=
  ((trace_det A).2.1 hd hd').1

-- Trace and determinant: stable node
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0`, `τ² > 4δ` and `τ = tr A < 0`, the origin
is a stable node.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isStableNode-of-trace-neg"
  (title := "Positive discriminant, negative trace: a stable node")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$, $\tau^2 > 4\delta$ and $\tau < 0$, the origin is a stable node
    (\cref{def:isStableNode}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(ii).
  -/)
  (proof := /-- The eigenvalues $\lambda_{1,2} = (\tau \mp \sqrt{\tau^2 - 4\delta})/2$ are real and
    distinct with $\lambda_1\lambda_2 = \delta > 0$ and $\lambda_1 + \lambda_2 = \tau < 0$, so
    both are negative. -/)]
theorem isStableNode_of_trace_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : 4 * A.det < A.trace ^ 2) (ht : A.trace < 0) : IsStableNode A :=
  ((trace_det A).2.1 hd hd').2.1 ht

-- Trace and determinant: unstable node
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0`, `τ² > 4δ` and `τ = tr A > 0`, the origin
is an unstable node.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isUnstableNode-of-trace-pos"
  (title := "Positive discriminant, positive trace: an unstable node")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$, $\tau^2 > 4\delta$ and $\tau > 0$, the origin is an unstable node
    (\cref{def:isUnstableNode}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(ii).
  -/)
  (proof := /-- The eigenvalues $\lambda_{1,2} = (\tau \mp \sqrt{\tau^2 - 4\delta})/2$ are real and
    distinct with $\lambda_1\lambda_2 = \delta > 0$ and $\lambda_1 + \lambda_2 = \tau > 0$, so
    both are positive. -/)]
theorem isUnstableNode_of_trace_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : 4 * A.det < A.trace ^ 2) (ht : 0 < A.trace) : IsUnstableNode A :=
  ((trace_det A).2.1 hd hd').2.2 ht

-- Trace and determinant: complex eigenvalues give a focus or a center
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0` and `τ² < 4δ`, `τ = tr A`, the origin is a
stable focus, an unstable focus or a center.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isStableFocus-or-isUnstableFocus-or-isCenter"
  (title := "Negative discriminant: a focus or a center")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$ and $\tau^2 < 4\delta$, the origin is a stable focus
    (\cref{def:isStableFocus}), an unstable focus (\cref{def:isUnstableFocus}) or a center
    (\cref{def:isCenter}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iii).
  -/)
  (proof := /-- With $\alpha = \tau/2$ and $\beta = \sqrt{4\delta - \tau^2}/2 \ne 0$, $2\alpha =
    \tau$ and $\alpha^2 + \beta^2 = \delta$, so $\chi_A(s) = s^2 - \tau s + \delta = (s - (\alpha
    + i\beta))(s - (\alpha - i\beta))$. The sign of $\alpha$ is the sign of $\tau$. -/)]
theorem isStableFocus_or_isUnstableFocus_or_isCenter (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : 0 < A.det) (hd' : A.trace ^ 2 < 4 * A.det) :
    IsStableFocus A ∨ IsUnstableFocus A ∨ IsCenter A :=
  ((trace_det A).2.2.1 hd hd').1

-- Trace and determinant: stable focus
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0`, `τ² < 4δ` and `τ = tr A < 0`, the origin
is a stable focus.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isStableFocus-of-trace-neg"
  (title := "Negative discriminant, negative trace: a stable focus")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$, $\tau^2 < 4\delta$ and $\tau < 0$, the origin is a stable focus
    (\cref{def:isStableFocus}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iii).
  -/)
  (proof := /-- The eigenvalues are $\alpha \pm i\beta$ with $\alpha = \tau/2 < 0$ and $\beta =
    \sqrt{4\delta - \tau^2}/2 \ne 0$. -/)]
theorem isStableFocus_of_trace_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : A.trace ^ 2 < 4 * A.det) (ht : A.trace < 0) : IsStableFocus A :=
  ((trace_det A).2.2.1 hd hd').2.1 ht

-- Trace and determinant: unstable focus
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0`, `τ² < 4δ` and `τ = tr A > 0`, the origin
is an unstable focus.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isUnstableFocus-of-trace-pos"
  (title := "Negative discriminant, positive trace: an unstable focus")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$, $\tau^2 < 4\delta$ and $\tau > 0$, the origin is an unstable focus
    (\cref{def:isUnstableFocus}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iii).
  -/)
  (proof := /-- The eigenvalues are $\alpha \pm i\beta$ with $\alpha = \tau/2 > 0$ and $\beta =
    \sqrt{4\delta - \tau^2}/2 \ne 0$. -/)]
theorem isUnstableFocus_of_trace_pos (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : A.trace ^ 2 < 4 * A.det) (ht : 0 < A.trace) : IsUnstableFocus A :=
  ((trace_det A).2.2.1 hd hd').2.2.1 ht

-- Trace and determinant: center
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0`, `τ² < 4δ` and `τ = tr A = 0`, the origin
is a center.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isCenter-of-trace-eq-zero"
  (title := "Negative discriminant, zero trace: a center")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$, $\tau^2 < 4\delta$ and $\tau = 0$, the origin is a center
    (\cref{def:isCenter}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iii).
  -/)
  (proof := /-- The eigenvalues are $\alpha \pm i\beta$ with $\alpha = \tau/2 = 0$ and $\beta =
    \sqrt{4\delta - \tau^2}/2 \ne 0$. -/)]
theorem isCenter_of_trace_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : A.trace ^ 2 < 4 * A.det) (ht : A.trace = 0) : IsCenter A :=
  ((trace_det A).2.2.1 hd hd').2.2.2 ht

-- Trace and determinant: zero discriminant gives a repeated eigenvalue
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0` and `τ² = 4δ`, `τ = tr A`, the eigenvalue
`τ/2` is repeated: `χ_A = (X - τ/2)²`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:charpoly-eq-X-sub-C-trace-div-two-sq"
  (title := "Zero discriminant: a repeated eigenvalue")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$ and $\tau^2 = 4\delta$, then
    \[
    \chi_A(s) = \left(s - \tfrac{\tau}{2}\right)^2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iv).
  -/)
  (proof := /-- $\chi_A(s) = s^2 - \tau s + \delta$ and $\delta = \tau^2/4$, so $\chi_A(s) = (s -
    \tau/2)^2$. -/)]
theorem charpoly_eq_X_sub_C_trace_div_two_sq (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : 0 < A.det)
    (hd' : A.trace ^ 2 = 4 * A.det) :
    A.charpoly = (Polynomial.X - Polynomial.C (A.trace / 2)) ^ 2 :=
  ((trace_det A).2.2.2.1 hd hd').1

-- Trace and determinant: star node versus degenerate node
/-- For a real `2 × 2` matrix `A` with `δ = det A > 0` and `τ² = 4δ`, `τ = tr A`, `A` is
diagonalizable exactly when `A = (τ/2)I` (a star node; otherwise a degenerate node).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:isDiagonalizable-iff-eq-trace-div-two-smul-one"
  (title := "Zero discriminant: star node or degenerate node")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\tau = \operatorname{tr} A$ and $\delta
    = \det A$. If $\delta > 0$ and $\tau^2 = 4\delta$, then $A$ is diagonalizable
    (\cref{def:isDiagonalizable}) if and only if $A = \tfrac{\tau}{2} I$. (The origin is then
    called a star node; otherwise a degenerate node.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(iv).
  -/)
  (proof := /-- If $A = M \operatorname{diag}(d_1, d_2) M^{-1}$, then $\tau = d_1 + d_2$ and $\delta
    = d_1 d_2$, so $(d_1 - d_2)^2 = \tau^2 - 4\delta = 0$. Hence $d_1 = d_2 = \tau/2$ and $A =
    M (\tfrac{\tau}{2} I) M^{-1} = \tfrac{\tau}{2} I$. Conversely, $\tfrac{\tau}{2} I$ is diagonal
    (take $M = I$). -/)]
theorem isDiagonalizable_iff_eq_trace_div_two_smul_one (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : 0 < A.det) (hd' : A.trace ^ 2 = 4 * A.det) :
    IsDiagonalizable A ↔ A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  ((trace_det A).2.2.2.1 hd hd').2

-- Trace and determinant: zero determinant gives the eigenvalue 0
/-- For a real `2 × 2` matrix `A` with `det A = 0`, `0` is an eigenvalue: `0 ∈ σ(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.4. -/
@[blueprint "thm:zero-mem-spectrum-complexify-of-det-eq-zero"
  (title := "Zero determinant: the eigenvalue 0")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{2\times 2}$ with $\det A = 0$. Then $0 \in \sigma(A)$,
    the spectrum of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.4(v).
  -/)
  (proof := /-- The determinant of $A$ as a complex matrix is $\det A = 0$, so it is not invertible
    and $0 \in \sigma(A)$. -/)]
theorem zero_mem_spectrum_complexify_of_det_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hd : A.det = 0) : (0 : ℂ) ∈ spectrum ℂ (complexify A) :=
  ((trace_det A).2.2.2.2 hd).1

/-! ## The chapter 7 results (lane C), one theorem per part

Each theorem below is one part of one of George's results above (`variation_of_constants`,
`forced_t0`, `response`, `LTI.change_of_basis`, `similarity_invariance`, `invariants`), stated as
he states it and proved from it. -/

-- Variation of constants: the formula is a solution
/-- For a piecewise-continuous input `u` on `[0, ∞)`, the variation-of-constants formula
`x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ` (`finalState A B t x₀ u`) solves `ẋ = Ax + Bu` on
`[0, ∞)`: it is continuous there and has derivative `Ax(t) + Bu(t)` wherever `u` is continuous.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.3. -/
@[blueprint "thm:isCTSolutionOn-finalState"
  (title := "Variation of constants: the formula is a solution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}). Then
    \[
    x(t) = e^{At}x_0 + \int_0^t e^{A(t-\tau)}Bu(\tau)\,d\tau
    \]
    (\cref{def:finalState}) is a solution of $\dot x = Ax + Bu$ on $[0, \infty)$
    (\cref{def:isCTSolutionOn}): $x$ is continuous on $[0, \infty)$ and
    $\dot x(t) = Ax(t) + Bu(t)$ at every $t \ge 0$ at which $u$ is continuous.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3.
  -/)
  (proof := /-- Write $x(t) = e^{At}\bigl(x_0 + G(t)\bigr)$ with
    $G(t) = \int_0^t e^{-A\tau}Bu(\tau)\,d\tau$. A piecewise-continuous $u$ is bounded and
    integrable on every $[0, T]$, so $G$ is continuous on $[0, \infty)$, and by the fundamental
    theorem of calculus $\dot G(t) = e^{-At}Bu(t)$ wherever $u$ is continuous. The product rule
    then gives
    \[
    \dot x(t) = Ae^{At}\bigl(x_0 + G(t)\bigr) + e^{At}e^{-At}Bu(t) = Ax(t) + Bu(t) .
    \]
  -/)]
theorem isCTSolutionOn_finalState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) :=
  (variation_of_constants A B x₀ u hu).1.1

-- Variation of constants: the initial value
/-- The variation-of-constants formula `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ` takes the value
`x(0) = x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.3. -/
@[blueprint "thm:finalState-zero"
  (title := "Variation of constants: the initial value")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}), and let
    \[
    x(t) = e^{At}x_0 + \int_0^t e^{A(t-\tau)}Bu(\tau)\,d\tau
    \]
    (\cref{def:finalState}). Then $x(0) = x_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3.
  -/)
  (proof := /-- $e^{A\cdot 0} = I$ and the integral over $[0, 0]$ is $0$. -/)]
theorem finalState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    finalState A B 0 x₀ u = x₀ :=
  (variation_of_constants A B x₀ u hu).1.2

-- Variation of constants: every solution is the formula
/-- For a piecewise-continuous input `u` on `[0, ∞)`, every solution `x` of `ẋ = Ax + Bu` on
`[0, ∞)` with `x(0) = x₀` is given by the variation-of-constants formula
`x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ` for every `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.3. -/
@[blueprint "thm:eq-finalState-of-isCTSolutionOn"
  (title := "Variation of constants: uniqueness")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}). If $x : \mathbb{R} \to \mathbb{R}^n$ is a
    solution of $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with
    $x(0) = x_0$, then
    \[
    x(t) = e^{At}x_0 + \int_0^t e^{A(t-\tau)}Bu(\tau)\,d\tau \qquad \text{for all } t \ge 0
    \]
    (\cref{def:finalState}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3.
  -/)
  (proof := /-- By \cref{thm:isCTSolutionOn-finalState} and \cref{thm:finalState-zero}, the
    formula is a second solution $y$ with $y(0) = x_0$. Fix $T \ge 0$ and let $S$ be the finite
    set of discontinuities of $u$ in $[0, T]$. The function
    $\varphi(s) = e^{-As}\bigl(x(s) - y(s)\bigr)$ is continuous on $[0, T]$ and, by the product
    rule, has derivative $e^{-As}\bigl(\dot x(s) - \dot y(s) - A(x(s) - y(s))\bigr) = 0$ off $S$.
    A continuous function with zero derivative off a finite set is constant, so
    $\varphi(T) = \varphi(0) = 0$; since $e^{-AT}$ is invertible, $x(T) = y(T)$. -/)]
theorem eq_finalState_of_isCTSolutionOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous 0 u) (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 u x)
    (hx₀ : x 0 = x₀) :
    ∀ t, 0 ≤ t → x t = finalState A B t x₀ u :=
  (variation_of_constants A B x₀ u hu).2 x hx hx₀

-- Response from an initial time t₀: the formula is a solution
/-- For a piecewise-continuous input `u` on `[t₀, ∞)`, the formula
`x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` solves `ẋ = Ax + Bu` on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 7.1. -/
@[blueprint "thm:isCTSolutionOn-exp-sub-smul-mulVec-add-integral"
  (title := "Response from $t_0$: the formula is a solution")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $t_0 \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Then
    \[
    x(t) = e^{A(t-t_0)}x_0 + \int_{t_0}^t e^{A(t-\tau)}Bu(\tau)\,d\tau
    \]
    is a solution of $\dot x = Ax + Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~7.1.
  -/)
  (proof := /-- As in \cref{thm:isCTSolutionOn-finalState}, with $0$ replaced by $t_0$: write
    $x(t) = e^{A(t-t_0)}\bigl(x_0 + \int_{t_0}^t e^{A(t_0-\tau)}Bu(\tau)\,d\tau\bigr)$ and
    differentiate by the product rule and the fundamental theorem of calculus wherever $u$ is
    continuous; continuity on $[t_0, \infty)$ comes from the continuity of the integral of a
    function bounded on bounded intervals. -/)]
theorem isCTSolutionOn_exp_sub_smul_mulVec_add_integral (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    IsCTSolutionOn A B t₀ u (fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
      ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)) :=
  (forced_t0 A B t₀ x₀ u hu).1.1

-- Response from an initial time t₀: the initial value
/-- The formula `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` takes the value
`x(t₀) = x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 7.1. -/
@[blueprint "thm:exp-sub-smul-mulVec-add-integral-self"
  (title := "Response from $t_0$: the initial value")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $t_0 \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Let
    \[
    x(t) = e^{A(t-t_0)}x_0 + \int_{t_0}^t e^{A(t-\tau)}Bu(\tau)\,d\tau .
    \]
    Then $x(t_0) = x_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~7.1.
  -/)
  (proof := /-- $e^{A(t_0 - t_0)} = e^{0} = I$ and the integral over $[t_0, t_0]$ is $0$. -/)]
theorem exp_sub_smul_mulVec_add_integral_self (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    let x : ℝ → Fin n → ℝ := fun t => NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
      ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ)
    x t₀ = x₀ :=
  (forced_t0 A B t₀ x₀ u hu).1.2

-- Response from an initial time t₀: every solution is the formula
/-- For a piecewise-continuous input `u` on `[t₀, ∞)`, every solution `x` of `ẋ = Ax + Bu` on
`[t₀, ∞)` with `x(t₀) = x₀` is `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` for every
`t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 7.1. -/
@[blueprint "thm:eq-exp-sub-smul-mulVec-add-integral-of-isCTSolutionOn"
  (title := "State response from an initial time $t_0$")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $t_0 \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). If
    $x : \mathbb{R} \to \mathbb{R}^n$ is a solution of $\dot x = Ax + Bu$ on $[t_0, \infty)$
    (\cref{def:isCTSolutionOn}) with $x(t_0) = x_0$, then
    \[
    x(t) = e^{A(t-t_0)}x_0 + \int_{t_0}^t e^{A(t-\tau)}Bu(\tau)\,d\tau,
    \qquad t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~7.1.
  -/)
  (proof := /-- By \cref{thm:isCTSolutionOn-exp-sub-smul-mulVec-add-integral} and
    \cref{thm:exp-sub-smul-mulVec-add-integral-self} the formula is a solution with the same
    value $x_0$ at $t_0$. Two solutions on $[t_0, \infty)$ with the same value at $t_0$ agree on
    $[t_0, \infty)$: as in \cref{thm:eq-finalState-of-isCTSolutionOn},
    $s \mapsto e^{A(t_0 - s)}\bigl(x(s) - y(s)\bigr)$ is continuous with derivative $0$ off the
    finitely many discontinuities of $u$ in $[t_0, T]$, hence constant and equal to $0$. -/)]
theorem eq_exp_sub_smul_mulVec_add_integral_of_isCTSolutionOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B t₀ u x)
    (hx₀ : x t₀ = x₀) :
    ∀ t, t₀ ≤ t → x t = NormedSpace.exp ((t - t₀) • A) *ᵥ x₀ +
      ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ) :=
  (forced_t0 A B t₀ x₀ u hu).2 x hx hx₀

-- Output response of a continuous-time LTI system
/-- For `ẋ = Ax + Bu`, `y = Cx + Du`, `x(t₀) = x₀` with `u` piecewise continuous on `[t₀, ∞)`,
the output is `y(t) = 𝒮(t₀, x₀, u)(t) = Ce^{A(t-t₀)}x₀ + ∫_{t₀}^t Ce^{A(t-τ)}Bu(τ) dτ + Du(t)`
for every `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.4. -/
@[blueprint "thm:output-eq-of-isCTSolutionOn"
  (title := "Output response of a continuous-time LTI system")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, $t_0 \in \mathbb{R}$,
    $x_0 \in \mathbb{R}^n$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Let $x : \mathbb{R} \to \mathbb{R}^n$ be
    a solution of $\dot x = Ax + Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with
    $x(t_0) = x_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = Cx(t) + Du(t)$ for
    all $t \ge t_0$. Then for all $t \ge t_0$
    \[
    y(t) = \mathcal S(t_0, x_0, u)(t)
    = Ce^{A(t-t_0)}x_0 + \int_{t_0}^t Ce^{A(t-\tau)}Bu(\tau)\,d\tau + Du(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.4.
  -/)
  (proof := /-- By \cref{thm:eq-exp-sub-smul-mulVec-add-integral-of-isCTSolutionOn},
    $x(t) = e^{A(t-t_0)}x_0 + \int_{t_0}^t e^{A(t-\tau)}Bu(\tau)\,d\tau$. Multiply by $C$, move
    the constant matrix $C$ inside the integral (the integrand is integrable on $[t_0, t]$), and
    add $Du(t)$. -/)]
theorem output_eq_of_isCTSolutionOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u)
    (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x) (hx₀ : x t₀ = x₀)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    ∀ t, t₀ ≤ t → y t = C *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) +
      (∫ τ in t₀..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t :=
  fun t ht => (response A B C D t₀ x₀ u hu x y hx hx₀ hy t ht).2

-- Change of state variables: z = Px solves the transformed equation
/-- Let `P` be invertible. If `x` solves `ẋ = Ax + Bu` on `[t₀, ∞)` (with `y = Cx + Du` and
`x(t₀) = x₀`), then `z = Px` solves `ż = Âz + B̂u` on `[t₀, ∞)`, where `Â = PAP⁻¹`, `B̂ = PB`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:isCTSolutionOn-conj-mulVec"
  (title := "Change of state variables: $z = Px$ solves the new equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Let
    $x_0 \in \mathbb{R}^n$, let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = Ax + Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(t_0) = x_0$, and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = Cx(t) + Du(t)$ for all $t \ge t_0$. Then
    $z(t) = Px(t)$ is a solution of
    \[
    \dot z = \hat A z + \hat B u \quad \text{on } [t_0, \infty), \qquad
    \hat A = PAP^{-1}, \quad \hat B = PB .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- $z = Px$ is continuous on $[t_0, \infty)$ because $x$ is. Since $P$ is constant,
    wherever $u$ is continuous $\dot z = P\dot x = P(Ax + Bu) = PAP^{-1}(Px) + PBu
    = \hat Az + \hat Bu$. -/)]
theorem isCTSolutionOn_conj_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) (hx₀ : x t₀ = x₀) :
    IsCTSolutionOn (P * A * P⁻¹) (P * B) t₀ u (fun t => P *ᵥ x t) :=
  ((LTI.change_of_basis A B C D P hP t₀ u hu).1 x₀ x y hx hy hx₀).1

-- Change of state variables: the output in the new coordinates
/-- Let `P` be invertible. If `x` solves `ẋ = Ax + Bu` on `[t₀, ∞)`, `x(t₀) = x₀`, and
`y = Cx + Du` on `[t₀, ∞)`, then `y = Ĉz + D̂u` on `[t₀, ∞)` for `z = Px`, where `Ĉ = CP⁻¹`,
`D̂ = D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:output-eq-conj-mulVec"
  (title := "Change of state variables: the output in the new coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Let
    $x_0 \in \mathbb{R}^n$, let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = Ax + Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(t_0) = x_0$, and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = Cx(t) + Du(t)$ for all $t \ge t_0$. Then,
    with $\hat C = CP^{-1}$ and $\hat D = D$,
    \[
    y(t) = \hat C\bigl(Px(t)\bigr) + \hat D u(t) \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- $CP^{-1}(Px(t)) = Cx(t)$ because $P^{-1}P = I$. -/)]
theorem output_eq_conj_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) (hx₀ : x t₀ = x₀) :
    ∀ t, t₀ ≤ t → y t = (C * P⁻¹) *ᵥ (P *ᵥ x t) + D *ᵥ u t :=
  ((LTI.change_of_basis A B C D P hP t₀ u hu).1 x₀ x y hx hy hx₀).2.1

-- Change of state variables: x = P⁻¹z solves the original equation
/-- Let `P` be invertible. If `z` solves the transformed equation `ż = Âz + B̂u` on `[t₀, ∞)`
(`Â = PAP⁻¹`, `B̂ = PB`, with `y = Ĉz + D̂u` and `z(t₀) = Px₀`), then `x = P⁻¹z` solves
`ẋ = Ax + Bu` on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:isCTSolutionOn-inv-mulVec-of-conj"
  (title := "Change of state variables: $x = P^{-1}z$ solves the original equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Write
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$, $\hat D = D$. Let
    $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot z = \hat Az + \hat Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with
    $z(t_0) = Px_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat Cz(t) + \hat Du(t)$ for all $t \ge t_0$. Then $x(t) = P^{-1}z(t)$ is a solution
    of $\dot x = Ax + Bu$ on $[t_0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- $x = P^{-1}z$ is continuous on $[t_0, \infty)$ because $z$ is, and wherever $u$
    is continuous $\dot x = P^{-1}\dot z = P^{-1}(PAP^{-1}z + PBu) = A(P^{-1}z) + Bu$. -/)]
theorem isCTSolutionOn_inv_mulVec_of_conj (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hz : IsCTSolutionOn (P * A * P⁻¹) (P * B) t₀ u z)
    (hy : ∀ t, t₀ ≤ t → y t = (C * P⁻¹) *ᵥ z t + D *ᵥ u t) (hz₀ : z t₀ = P *ᵥ x₀) :
    IsCTSolutionOn A B t₀ u (fun t => P⁻¹ *ᵥ z t) :=
  ((LTI.change_of_basis A B C D P hP t₀ u hu).2.1 x₀ z y hz hy hz₀).1

-- Change of state variables: the output in the original coordinates
/-- Let `P` be invertible. If `z` solves `ż = Âz + B̂u` on `[t₀, ∞)` (`Â = PAP⁻¹`, `B̂ = PB`),
`z(t₀) = Px₀`, and `y = Ĉz + D̂u` on `[t₀, ∞)` (`Ĉ = CP⁻¹`, `D̂ = D`), then `y = Cx + Du` on
`[t₀, ∞)` for `x = P⁻¹z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:output-eq-inv-mulVec-of-conj"
  (title := "Change of state variables: the output in the original coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Write
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$, $\hat D = D$. Let
    $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot z = \hat Az + \hat Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with
    $z(t_0) = Px_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat Cz(t) + \hat Du(t)$ for all $t \ge t_0$. Then
    \[
    y(t) = C\bigl(P^{-1}z(t)\bigr) + Du(t) \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- $\hat Cz(t) = CP^{-1}z(t) = C\bigl(P^{-1}z(t)\bigr)$ and $\hat D = D$. -/)]
theorem output_eq_inv_mulVec_of_conj (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hz : IsCTSolutionOn (P * A * P⁻¹) (P * B) t₀ u z)
    (hy : ∀ t, t₀ ≤ t → y t = (C * P⁻¹) *ᵥ z t + D *ᵥ u t) (hz₀ : z t₀ = P *ᵥ x₀) :
    ∀ t, t₀ ≤ t → y t = C *ᵥ (P⁻¹ *ᵥ z t) + D *ᵥ u t :=
  ((LTI.change_of_basis A B C D P hP t₀ u hu).2.1 x₀ z y hz hy hz₀).2.1

-- Change of state variables: the initial state in the original coordinates
/-- Let `P` be invertible. If `z` solves `ż = Âz + B̂u` on `[t₀, ∞)` (`Â = PAP⁻¹`, `B̂ = PB`,
with `y = Ĉz + D̂u`) and `z(t₀) = Px₀`, then `x = P⁻¹z` starts at `x(t₀) = x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:inv-mulVec-eq-of-conj"
  (title := "Change of state variables: the initial state in the original coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Write
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$, $\hat D = D$. Let
    $x_0 \in \mathbb{R}^n$, let $z : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot z = \hat Az + \hat Bu$ on $[t_0, \infty)$ (\cref{def:isCTSolutionOn}) with
    $z(t_0) = Px_0$, and let $y : \mathbb{R} \to \mathbb{R}^p$ satisfy
    $y(t) = \hat Cz(t) + \hat Du(t)$ for all $t \ge t_0$. Then $P^{-1}z(t_0) = x_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- $P^{-1}z(t_0) = P^{-1}Px_0 = x_0$. -/)]
theorem inv_mulVec_eq_of_conj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hz : IsCTSolutionOn (P * A * P⁻¹) (P * B) t₀ u z)
    (hy : ∀ t, t₀ ≤ t → y t = (C * P⁻¹) *ᵥ z t + D *ᵥ u t) (hz₀ : z t₀ = P *ᵥ x₀) :
    P⁻¹ *ᵥ z t₀ = x₀ :=
  ((LTI.change_of_basis A B C D P hP t₀ u hu).2.1 x₀ z y hz hy hz₀).2.2

-- Change of state variables: the response map is unchanged
/-- Let `P` be invertible and `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`. The response maps
agree, `𝒮̂(t₀, Px₀, u)(t) = 𝒮(t₀, x₀, u)(t)` for every `x₀` and `t ≥ t₀`:
`Ĉe^{Â(t-t₀)}Px₀ + ∫_{t₀}^t Ĉe^{Â(t-τ)}B̂u(τ) dτ + D̂u(t) =
Ce^{A(t-t₀)}x₀ + ∫_{t₀}^t Ce^{A(t-τ)}Bu(τ) dτ + Du(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.5. -/
@[blueprint "thm:response-conj-eq"
  (title := "Change of state variables: the response map is unchanged")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, let $P \in \mathbb{R}^{n\times
    n}$ be invertible, $t_0 \in \mathbb{R}$, and let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuous}). Write
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$, $\hat D = D$, and let
    $\mathcal S$, $\hat{\mathcal S}$ be the response maps of $(A, B, C, D)$ and
    $(\hat A, \hat B, \hat C, \hat D)$,
    $\mathcal S(t_0, x_0, u)(t) = Ce^{A(t-t_0)}x_0 + \int_{t_0}^t Ce^{A(t-\tau)}Bu(\tau)\,d\tau +
    Du(t)$. Then for every $x_0 \in \mathbb{R}^n$ and every $t \ge t_0$
    \[
    \hat{\mathcal S}(t_0, Px_0, u)(t) = \mathcal S(t_0, x_0, u)(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.5.
  -/)
  (proof := /-- Since $e^{\hat As} = Pe^{As}P^{-1}$ for every $s$ (\cref{thm:exp-smul-conj}),
    $\hat Ce^{\hat As}Pv = CP^{-1}Pe^{As}P^{-1}Pv = Ce^{As}v$ for every $v$. Apply this with
    $v = x_0$, $s = t - t_0$ in the first term and with $v = Bu(\tau)$, $s = t - \tau$ (note
    $\hat Bu(\tau) = P\,Bu(\tau)$) inside the integral; the feedthrough terms are equal since
    $\hat D = D$. -/)]
theorem response_conj_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) (x₀ : Fin n → ℝ) (t : ℝ) (ht : t₀ ≤ t) :
    (C * P⁻¹) *ᵥ (NormedSpace.exp ((t - t₀) • (P * A * P⁻¹)) *ᵥ (P *ᵥ x₀)) +
        (∫ τ in t₀..t,
          (C * P⁻¹) *ᵥ (NormedSpace.exp ((t - τ) • (P * A * P⁻¹)) *ᵥ ((P * B) *ᵥ u τ))) +
        D *ᵥ u t =
      C *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ x₀) +
        (∫ τ in t₀..t, C *ᵥ (NormedSpace.exp ((t - τ) • A) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t :=
  (LTI.change_of_basis A B C D P hP t₀ u hu).2.2 x₀ t ht

-- Similarity invariance: the characteristic polynomial at every complex λ
/-- Let `Â = PAP⁻¹` with `P` invertible. Then `χ_Â(λ) = χ_A(λ)` for every complex `λ` (the
characteristic polynomials of the complexifications evaluated at `λ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.5. -/
@[blueprint "thm:eval-charpoly-complexify-conj"
  (title := "Similarity invariance of the characteristic polynomial")
  (statement := /-- Let $A, P \in \mathbb{R}^{n\times n}$ with $P$ invertible, and let
    $\hat A = PAP^{-1}$. Then for every $\lambda \in \mathbb{C}$
    \[
    \chi_{\hat A_{\mathbb C}}(\lambda) = \chi_{A_{\mathbb C}}(\lambda),
    \]
    where $A_{\mathbb C}$, $\hat A_{\mathbb C}$ are the complexifications
    (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.5.
  -/)
  (proof := /-- Over $\mathbb{R}$, $\chi_{PAP^{-1}} = \chi_A$: since
    $\lambda I = P(\lambda I)P^{-1}$,
    \[
    \det(\lambda I - PAP^{-1}) = \det\bigl(P(\lambda I - A)P^{-1}\bigr)
    = \det(P)\det(\lambda I - A)\det(P)^{-1} = \det(\lambda I - A) .
    \]
    The characteristic polynomial of a complexification is the real characteristic polynomial
    with its coefficients mapped into $\mathbb{C}$, so the complexified polynomials agree, and so
    do their values at every $\lambda$. -/)]
theorem eval_charpoly_complexify_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (lam : ℂ) :
    (complexify (P * A * P⁻¹)).charpoly.eval lam = (complexify A).charpoly.eval lam :=
  (similarity_invariance A P hP).2.1 lam

-- Similarity invariance: the eigenvalues
/-- Let `Â = PAP⁻¹` with `P` invertible. Then `A` and `Â` have the same (complex) eigenvalues:
`σ(Â) = σ(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.5. -/
@[blueprint "thm:spectrum-complexify-conj"
  (title := "Similar matrices have the same eigenvalues")
  (latexEnv := "corollary")
  (statement := /-- Let $A, P \in \mathbb{R}^{n\times n}$ with $P$ invertible, and let
    $\hat A = PAP^{-1}$. Then the complexifications (\cref{def:matrix-complexify}) have the same
    spectrum,
    \[
    \sigma(\hat A_{\mathbb C}) = \sigma(A_{\mathbb C}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.5.
  -/)
  (proof := /-- The eigenvalues of a complex matrix are the roots of its characteristic
    polynomial, and $\chi_{\hat A_{\mathbb C}} = \chi_{A_{\mathbb C}}$
    (\cref{thm:eval-charpoly-complexify-conj}). -/)]
theorem spectrum_complexify_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    spectrum ℂ (complexify (P * A * P⁻¹)) = spectrum ℂ (complexify A) :=
  (similarity_invariance A P hP).2.2.1

-- Similarity invariance: the algebraic multiplicities
/-- Let `Â = PAP⁻¹` with `P` invertible. Every complex `μ` has the same algebraic multiplicity
for `Â` as for `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.5. -/
@[blueprint "thm:algMult-complexify-conj"
  (title := "Similar matrices have the same algebraic multiplicities")
  (latexEnv := "corollary")
  (statement := /-- Let $A, P \in \mathbb{R}^{n\times n}$ with $P$ invertible, and let
    $\hat A = PAP^{-1}$. Then for every $\mu \in \mathbb{C}$ the algebraic multiplicity
    (\cref{def:algMult}) of $\mu$ is the same for the complexifications
    (\cref{def:matrix-complexify}) $\hat A_{\mathbb C}$ and $A_{\mathbb C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.5.
  -/)
  (proof := /-- The algebraic multiplicity of $\mu$ is its multiplicity as a root of the
    characteristic polynomial, and $\chi_{\hat A_{\mathbb C}} = \chi_{A_{\mathbb C}}$
    (\cref{thm:eval-charpoly-complexify-conj}). -/)]
theorem algMult_complexify_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (μ : ℂ) :
    algMult (complexify (P * A * P⁻¹)) μ = algMult (complexify A) μ :=
  (similarity_invariance A P hP).2.2.2.1 μ

-- Invariants of a change of variables: e^{Ât} = Pe^{At}P⁻¹
/-- Let `P` be invertible and `Â = PAP⁻¹`. Then `e^{Ât} = Pe^{At}P⁻¹` for every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:exp-smul-conj"
  (title := "Change of variables: $e^{\\hat At} = Pe^{At}P^{-1}$")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Then for every $t \in \mathbb{R}$
    \[
    e^{\hat At} = Pe^{At}P^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- $t\hat A = P(tA)P^{-1}$, and $e^{PMP^{-1}} = Pe^{M}P^{-1}$ for every square $M$,
    since $(PMP^{-1})^k = PM^kP^{-1}$ for every $k$ and multiplication by fixed matrices passes
    through the exponential series. -/)]
theorem exp_smul_conj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    NormedSpace.exp (t • (P * A * P⁻¹)) = P * NormedSpace.exp (t • A) * P⁻¹ :=
  (invariants A B C P hP).1 t

-- Invariants of a change of variables: the Jordan form of `Â`
/-- Let `P` be invertible and `Â = PAP⁻¹`. If `A = MJM⁻¹` over `ℂ` with `M` invertible and `J` in
Jordan form, then `Â = M'JM'⁻¹` for some invertible `M'`: `Â` has the Jordan forms of `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:exists-complexify-conj-eq-of-isJordanForm"
  (title := "Change of variables: the Jordan form of the new matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Let $J \in \mathbb{C}^{n\times n}$ be in Jordan form
    (\cref{def:isJordanForm}) and let $M \in \mathbb{C}^{n\times n}$ be invertible with
    $A_{\mathbb C} = MJM^{-1}$. Then $\hat A_{\mathbb C} = M'JM'^{-1}$ for some invertible
    $M' \in \mathbb{C}^{n\times n}$ (complexifications as in \cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- $\hat A_{\mathbb C} = P_{\mathbb C}A_{\mathbb C}P_{\mathbb C}^{-1}
    = (P_{\mathbb C}M)J(P_{\mathbb C}M)^{-1}$, and $P_{\mathbb C}M$ is invertible. -/)]
theorem exists_complexify_conj_eq_of_isJordanForm (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : IsJordanForm J)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hA : complexify A = M * J * M⁻¹) :
    ∃ M' : Matrix (Fin n) (Fin n) ℂ, IsUnit M'.det ∧ complexify (P * A * P⁻¹) = M' * J * M'⁻¹ :=
  ((invariants A B C P hP).2.1 J hJ).mp ⟨M, hM, hA⟩

-- Invariants of a change of variables: the Jordan form of `A` from that of `Â`
/-- Let `P` be invertible and `Â = PAP⁻¹`. If `Â = M'JM'⁻¹` over `ℂ` with `M'` invertible and
`J` in Jordan form, then `A = MJM⁻¹` for some invertible `M`: `A` has the Jordan forms of `Â`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:exists-complexify-eq-of-conj-of-isJordanForm"
  (title := "Change of variables: the Jordan form of the old matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Let $J \in \mathbb{C}^{n\times n}$ be in Jordan form
    (\cref{def:isJordanForm}) and let $M' \in \mathbb{C}^{n\times n}$ be invertible with
    $\hat A_{\mathbb C} = M'JM'^{-1}$. Then $A_{\mathbb C} = MJM^{-1}$ for some invertible
    $M \in \mathbb{C}^{n\times n}$ (complexifications as in \cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- $A_{\mathbb C} = P_{\mathbb C}^{-1}\hat A_{\mathbb C}P_{\mathbb C}
    = (P_{\mathbb C}^{-1}M')J(P_{\mathbb C}^{-1}M')^{-1}$, and $P_{\mathbb C}^{-1}M'$ is
    invertible. -/)]
theorem exists_complexify_eq_of_conj_of_isJordanForm (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (J : Matrix (Fin n) (Fin n) ℂ) (hJ : IsJordanForm J)
    (M' : Matrix (Fin n) (Fin n) ℂ) (hM' : IsUnit M'.det)
    (hA : complexify (P * A * P⁻¹) = M' * J * M'⁻¹) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ complexify A = M * J * M⁻¹ :=
  ((invariants A B C P hP).2.1 J hJ).mpr ⟨M', hM', hA⟩

-- Invariants of a change of variables: the eigenvalues listed with repetition
/-- Let `P` be invertible and `Â = PAP⁻¹`. If `μ₁, …, μₙ` lists the eigenvalues of `A` with
repetition, `χ_{A_ℂ} = ∏ (X - μᵢ)`, it lists those of `Â` too: `χ_{Â_ℂ} = ∏ (X - μᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:charpoly-complexify-conj-eq-prod"
  (title := "Change of variables: the same eigenvalues with repetition")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Let $\mu_1, \dots, \mu_n \in \mathbb{C}$ with
    $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i)$ (complexification as in
    \cref{def:matrix-complexify}). Then
    \[
    \chi_{\hat A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- $\chi_{\hat A_{\mathbb C}} = \chi_{A_{\mathbb C}}$, as in the proof of
    \cref{thm:eval-charpoly-complexify-conj}. -/)]
theorem charpoly_complexify_conj_eq_prod (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (complexify (P * A * P⁻¹)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) :=
  ((invariants A B C P hP).2.2.1 mu hmu).1

-- Invariants of a change of variables: the modes of e^{At}
/-- If `μ₁, …, μₙ` lists the eigenvalues of `A` with repetition, `χ_{A_ℂ} = ∏ (X - μᵢ)`, every
entry of `e^{At}` is a fixed complex linear combination of the modes `tʲe^{μᵢt}`, `j < n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:exists-exp-smul-apply-eq-sum-pow-mul-cexp"
  (title := "The entries of $e^{At}$ are combinations of the modes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, and let $P \in \mathbb{R}^{n\times n}$ be invertible. Let
    $\mu_1, \dots, \mu_n \in \mathbb{C}$ with
    $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i)$ (complexification as in
    \cref{def:matrix-complexify}), and let $a, b$ be indices. Then there are
    $c_{ij} \in \mathbb{C}$ with
    \[
    \bigl(e^{At}\bigr)_{ab} = \sum_{i=1}^{n} \sum_{j=0}^{n-1} c_{ij}\, t^j e^{\mu_i t}
    \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- Column $b$ of $e^{At}$ is $x(t) = e^{At}e_b$, a solution of $\dot x = Ax$, so its
    entry $a$ is a combination of the functions $t^je^{\mu_it}$, $j < n$, by
    \cref{thm:exists-apply-eq-sum-pow-mul-cexp}. -/)]
theorem exists_exp_smul_apply_eq_sum_pow_mul_cexp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (a b : Fin n) :
    ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (NormedSpace.exp (t • A) a b : ℂ) =
      ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) :=
  (((invariants A B C P hP).2.2.1 mu hmu).2 a b).1

-- Invariants of a change of variables: e^{Ât} has the same modes
/-- Let `P` be invertible and `Â = PAP⁻¹`. If `μ₁, …, μₙ` lists the eigenvalues of `A` with
repetition, `χ_{A_ℂ} = ∏ (X - μᵢ)`, every entry of `e^{Ât}` is a fixed complex linear combination
of the same modes `tʲe^{μᵢt}`, `j < n`, as those of `e^{At}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:exists-exp-smul-conj-apply-eq-sum-pow-mul-cexp"
  (title := "Change of variables: the same modes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Let $\mu_1, \dots, \mu_n \in \mathbb{C}$ with
    $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \mu_i)$ (complexification as in
    \cref{def:matrix-complexify}), and let $a, b$ be indices. Then there are
    $c_{ij} \in \mathbb{C}$ with
    \[
    \bigl(e^{\hat At}\bigr)_{ab} = \sum_{i=1}^{n} \sum_{j=0}^{n-1} c_{ij}\, t^j e^{\mu_i t}
    \qquad \text{for all } t \in \mathbb{R} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- By \cref{thm:charpoly-complexify-conj-eq-prod},
    $\chi_{\hat A_{\mathbb C}}(X) = \prod_i (X - \mu_i)$, so
    \cref{thm:exists-exp-smul-apply-eq-sum-pow-mul-cexp} applies to $\hat A$. -/)]
theorem exists_exp_smul_conj_apply_eq_sum_pow_mul_cexp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (a b : Fin n) :
    ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (NormedSpace.exp (t • (P * A * P⁻¹)) a b : ℂ) =
      ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) :=
  (((invariants A B C P hP).2.2.1 mu hmu).2 a b).2

-- Invariants of a change of variables: the geometric multiplicities
/-- Let `P` be invertible and `Â = PAP⁻¹`. Every complex `μ` has the same geometric
multiplicity for `Â` as for `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:geoMult-complexify-conj"
  (title := "Change of variables: the same geometric multiplicities")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Then for every $\mu \in \mathbb{C}$ the geometric multiplicity
    (\cref{def:geoMult}) of $\mu$ is the same for the complexifications
    (\cref{def:matrix-complexify}) $\hat A_{\mathbb C}$ and $A_{\mathbb C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(i).
  -/)
  (proof := /-- $\hat A_{\mathbb C} - \mu I = P_{\mathbb C}(A_{\mathbb C} - \mu I)
    P_{\mathbb C}^{-1}$, and multiplying by invertible matrices does not change the rank. By
    rank--nullity the geometric multiplicity is $n - \operatorname{rank}(\,\cdot - \mu I)$, so it
    is the same for both. -/)]
theorem geoMult_complexify_conj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (μ : ℂ) :
    geoMult (complexify (P * A * P⁻¹)) μ = geoMult (complexify A) μ :=
  (invariants A B C P hP).2.2.2.1 μ

-- Invariants of a change of variables: the impulse response
/-- Let `P` be invertible and `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`. The impulse response is
unchanged: `Ĉe^{Ât}B̂ = Ce^{At}B` for every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:mul-exp-smul-conj-mul"
  (title := "Change of variables: the same impulse response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$. Then for every $t \in \mathbb{R}$
    \[
    \hat Ce^{\hat At}\hat B = Ce^{At}B .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(ii).
  -/)
  (proof := /-- By \cref{thm:exp-smul-conj},
    $\hat Ce^{\hat At}\hat B = CP^{-1}\cdot Pe^{At}P^{-1}\cdot PB = Ce^{At}B$. -/)]
theorem mul_exp_smul_conj_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    (C * P⁻¹) * NormedSpace.exp (t • (P * A * P⁻¹)) * (P * B) = C * NormedSpace.exp (t • A) * B :=
  (invariants A B C P hP).2.2.2.2.1 t

-- Invariants of a change of variables: the Markov parameters
/-- Let `P` be invertible and `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`. Then `ĈÂᵏB̂ = CAᵏB` for every
`k ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:mul-pow-conj-mul"
  (title := "Change of variables: the same Markov parameters")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$, $\hat B = PB$, $\hat C = CP^{-1}$. Then for every $k \ge 0$
    \[
    \hat C\hat A^k\hat B = CA^kB .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6(iii).
  -/)
  (proof := /-- $(PAP^{-1})^k = PA^kP^{-1}$, so
    $CP^{-1}(PAP^{-1})^kPB = CP^{-1}PA^kP^{-1}PB = CA^kB$. -/)]
theorem mul_pow_conj_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (k : ℕ) :
    (C * P⁻¹) * (P * A * P⁻¹) ^ k * (P * B) = C * A ^ k * B :=
  (invariants A B C P hP).2.2.2.2.2.1 k

-- Invariants of a change of variables: the eigenvectors move to Pv
/-- Let `P` be invertible and `Â = PAP⁻¹`. Over `ℂ`, `Av = μv` if and only if `Â(Pv) = μ(Pv)`:
the eigenvectors of `Â` are the vectors `Pv` for the eigenvectors `v` of `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.6. -/
@[blueprint "thm:complexify-mulVec-eq-smul-iff-conj"
  (title := "Change of variables: the eigenvectors of $\\hat A$ are $Pv$")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $P \in \mathbb{R}^{n\times n}$ be invertible, and let
    $\hat A = PAP^{-1}$. Then for every $\mu \in \mathbb{C}$ and $v \in \mathbb{C}^n$
    \[
    A_{\mathbb C}v = \mu v \iff \hat A_{\mathbb C}(P_{\mathbb C}v) = \mu\,(P_{\mathbb C}v),
    \]
    with complexifications as in \cref{def:matrix-complexify}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.6.
  -/)
  (proof := /-- $\hat A_{\mathbb C}(P_{\mathbb C}v) = P_{\mathbb C}A_{\mathbb C}P_{\mathbb C}^{-1}
    P_{\mathbb C}v = P_{\mathbb C}(A_{\mathbb C}v)$. If $A_{\mathbb C}v = \mu v$ this is
    $\mu P_{\mathbb C}v$; conversely, if it equals $\mu P_{\mathbb C}v$, multiply by
    $P_{\mathbb C}^{-1}$. -/)]
theorem complexify_mulVec_eq_smul_iff_conj (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (μ : ℂ) (v : Fin n → ℂ) :
    complexify A *ᵥ v = μ • v ↔
      complexify (P * A * P⁻¹) *ᵥ (complexify P *ᵥ v) = μ • (complexify P *ᵥ v) :=
  (invariants A B C P hP).2.2.2.2.2.2 μ v

/-! ## The chapter 7 results (lane D), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Sampled-data system: the state
/-- If `ẋ = Ax + Bu`, `y = Cx + Du` on `[0, ∞)` is driven by an input `u` generated by a
zero-order hold with sampling period `T > 0`, the samples `x(kT)` are a trajectory, under the
input samples `u(kT)`, of the discrete-time LTI system with matrices `A_d = e^{AT}`,
`B_d = ∫₀ᵀ e^{As}B ds`, `C_d = C`, `D_d = D`: `x((k+1)T) = A_d x(kT) + B_d u(kT)` for every
`k = 0, 1, 2, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.6. -/
@[blueprint "thm:isTrajectory-sampled-of-isZOH"
  (title := "Sampled-data system: the state")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and $T > 0$. Let
    $u : \mathbb{R} \to \mathbb{R}^m$ be generated by a zero-order hold with sampling period $T$
    (\cref{def:isZOH}) and piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}), let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}), and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = Cx(t) + Du(t)$ for all $t \ge 0$. Then the
    sequence $k \mapsto x(kT)$ is a trajectory (\cref{def:discreteLTV-isTrajectory},
    \cref{def:discreteLTI-toLTV}), under the input $k \mapsto u(kT)$, of the discrete-time LTI
    system (\cref{def:discreteLTI}) with matrices
    \[
    A_d = e^{AT}, \qquad B_d = \int_0^T e^{As}B\,ds, \qquad C_d = C, \qquad D_d = D
    \]
    ($B_d$ as in \cref{def:sampledB}), that is,
    \[
    x\bigl((k+1)T\bigr) = A_d\,x(kT) + B_d\,u(kT), \qquad k = 0, 1, 2, \dots
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.6.
  -/)
  (proof := /-- Fix $k$ and write $a = kT < b = (k+1)T$ and $c = u(kT)$. On $(a, b)$ the input
    is the constant $c$, so $u$ is continuous there and $\dot x = Ax + Bc$; $x$ is continuous on
    $[a, b]$. With $B_d(s) = \int_0^s e^{Ar}B\,dr$, whose derivative is $e^{As}B$ and which
    vanishes at $s = 0$, the function
    \[
    h(\tau) = e^{A(b - \tau)}x(\tau) + B_d(b - \tau)\,c
    \]
    is continuous on $[a, b]$ with derivative
    $-e^{A(b-\tau)}Ax(\tau) + e^{A(b-\tau)}(Ax(\tau) + Bc) - e^{A(b-\tau)}Bc = 0$ on $(a, b)$.
    By the mean value theorem $h(b) = h(a)$, which reads
    $x\bigl((k+1)T\bigr) = e^{AT}x(kT) + B_d(T)\,u(kT)$. -/)]
theorem isTrajectory_sampled_of_isZOH (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (u : ℝ → Fin m → ℝ) (hzoh : IsZOH T u)
    (hu : IsPiecewiseContinuous 0 u) (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 u x)
    (y : ℝ → Fin p → ℝ) (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    (⟨NormedSpace.exp (T • A), sampledB A B T, C, D⟩ :
        DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ).IsTrajectory
      (fun k : ℕ => u (k * T)) (fun k : ℕ => x (k * T)) :=
  (sampled A B C D T hT u hzoh hu x hx y hy).1

-- Sampled-data system: the output
/-- If `ẋ = Ax + Bu`, `y = Cx + Du` on `[0, ∞)` is driven by an input `u` generated by a
zero-order hold with sampling period `T > 0`, the output samples satisfy
`y(kT) = C_d x(kT) + D_d u(kT)` with `C_d = C`, `D_d = D`, for every `k = 0, 1, 2, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.6. -/
@[blueprint "thm:sampled-output-eq-of-isZOH"
  (title := "Sampled-data system: the output")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$ and $T > 0$. Let
    $u : \mathbb{R} \to \mathbb{R}^m$ be generated by a zero-order hold with sampling period $T$
    (\cref{def:isZOH}) and piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}), let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}), and let
    $y : \mathbb{R} \to \mathbb{R}^p$ satisfy $y(t) = Cx(t) + Du(t)$ for all $t \ge 0$. Then
    \[
    y(kT) = C_d\,x(kT) + D_d\,u(kT), \qquad C_d = C, \quad D_d = D, \qquad k = 0, 1, 2, \dots
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.6.
  -/)
  (proof := /-- The output equation holds at every $t \ge 0$, in particular at $t = kT \ge 0$. -/)]
theorem sampled_output_eq_of_isZOH (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (u : ℝ → Fin m → ℝ) (hzoh : IsZOH T u)
    (hu : IsPiecewiseContinuous 0 u) (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 u x)
    (y : ℝ → Fin p → ℝ) (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    ∀ k : ℕ, y (k * T) = C *ᵥ x (k * T) + D *ᵥ u (k * T) :=
  (sampled A B C D T hT u hzoh hu x hx y hy).2.2

-- Computing B_d: the series
/-- With `B_d = ∫₀ᵀ e^{As}B ds`, the series `∑ₖ (T^{k+1}/(k+1)!) AᵏB` converges to `B_d`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.7. -/
@[blueprint "thm:hasSum-sampledB"
  (title := "Computing B_d: the series")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $B_d = \int_0^T e^{As}B\,ds$ (\cref{def:sampledB}). Then the series
    \[
    \sum_{k=0}^\infty \frac{T^{k+1}}{(k+1)!}\,A^k B
    \]
    converges in $\mathbb{R}^{n\times m}$ with sum $B_d$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.7.
  -/)
  (proof := /-- Let $M = \left[\begin{smallmatrix}A & B\\ 0 & 0\end{smallmatrix}\right]$. Its
    powers are $M^{k+1} = \left[\begin{smallmatrix}A^{k+1} & A^kB\\ 0 & 0\end{smallmatrix}\right]$,
    so the top right block of the series $e^{MT} - I = \sum_k \frac{T^{k+1}}{(k+1)!}M^{k+1}$ is
    $\sum_k \frac{T^{k+1}}{(k+1)!}A^kB$. The top right block of $e^{Ms}$ vanishes at $s = 0$ and
    has derivative the top right block of $e^{Ms}M$, which is $e^{As}B$; by the fundamental
    theorem of calculus it equals $\int_0^s e^{Ar}B\,dr$, so at $s = T$ it is $B_d$. -/)]
theorem hasSum_sampledB (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B)
      (sampledB A B T) :=
  (sampledB_formulas A B T hT).1

-- Computing B_d: a matrix series times B
/-- With `B_d = ∫₀ᵀ e^{As}B ds`, `B_d = (TI + T²/2! A + T³/3! A² + ⋯)B`: the series
`∑ₖ (T^{k+1}/(k+1)!) Aᵏ` converges to some `S`, and `B_d = SB`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.7. -/
@[blueprint "thm:exists-hasSum-sampledB-eq-mul"
  (title := "Computing B_d: a matrix series times B")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $B_d = \int_0^T e^{As}B\,ds$ (\cref{def:sampledB}). Then there is
    $S \in \mathbb{R}^{n\times n}$ such that the series
    \[
    \sum_{k=0}^\infty \frac{T^{k+1}}{(k+1)!}\,A^k = TI + \frac{T^2}{2!}A + \frac{T^3}{3!}A^2
    + \dots
    \]
    converges with sum $S$, and $B_d = SB$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.7.
  -/)
  (proof := /-- Take $S$ the top right block of $\exp\bigl(\left[\begin{smallmatrix}A & I\\ 0 &
    0\end{smallmatrix}\right]T\bigr)$, which is the sum of the series by the computation of
    \cref{thm:hasSum-sampledB} with $B = I$. Multiplying on the right by $B$ is continuous and
    linear, so $SB$ is the sum of $\sum_k \frac{T^{k+1}}{(k+1)!}A^kB$, which is $B_d$ by
    \cref{thm:hasSum-sampledB}; sums are unique. -/)]
theorem exists_hasSum_sampledB_eq_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) S ∧
      sampledB A B T = S * B :=
  (sampledB_formulas A B T hT).2.1

-- Computing B_d: invertible A, inverse on the left
/-- With `B_d = ∫₀ᵀ e^{As}B ds`, if `A` is invertible then `B_d = A⁻¹(e^{AT} - I)B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.7. -/
@[blueprint "thm:sampledB-eq-inv-mul-exp-sub-one-mul"
  (title := "Computing B_d: invertible A, inverse on the left")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, $B \in
    \mathbb{R}^{n\times m}$ and $T > 0$, and let $B_d = \int_0^T e^{As}B\,ds$
    (\cref{def:sampledB}). Then
    \[
    B_d = A^{-1}\bigl(e^{AT} - I\bigr)B .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.7.
  -/)
  (proof := /-- By \cref{thm:exists-hasSum-sampledB-eq-mul}, $B_d = SB$ with
    $S = \sum_k \frac{T^{k+1}}{(k+1)!}A^k$. Multiplying the series on the left by $A$ gives
    $AS = \sum_k \frac{T^{k+1}}{(k+1)!}A^{k+1} = e^{AT} - I$, so $S = A^{-1}(e^{AT} - I)$. -/)]
theorem sampledB_eq_inv_mul_exp_sub_one_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hA : IsUnit A.det) :
    sampledB A B T = A⁻¹ * (NormedSpace.exp (T • A) - 1) * B :=
  ((sampledB_formulas A B T hT).2.2.1 hA).1

-- Computing B_d: invertible A, inverse on the right
/-- With `B_d = ∫₀ᵀ e^{As}B ds`, if `A` is invertible then `B_d = (e^{AT} - I)A⁻¹B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.7. -/
@[blueprint "thm:sampledB-eq-exp-sub-one-mul-inv-mul"
  (title := "Computing B_d: invertible A, inverse on the right")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, $B \in
    \mathbb{R}^{n\times m}$ and $T > 0$, and let $B_d = \int_0^T e^{As}B\,ds$
    (\cref{def:sampledB}). Then
    \[
    B_d = \bigl(e^{AT} - I\bigr)A^{-1}B .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.7.
  -/)
  (proof := /-- By \cref{thm:exists-hasSum-sampledB-eq-mul}, $B_d = SB$ with
    $S = \sum_k \frac{T^{k+1}}{(k+1)!}A^k$. Multiplying the series on the right by $A$ gives
    $SA = \sum_k \frac{T^{k+1}}{(k+1)!}A^{k+1} = e^{AT} - I$, so $S = (e^{AT} - I)A^{-1}$. -/)]
theorem sampledB_eq_exp_sub_one_mul_inv_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) (hA : IsUnit A.det) :
    sampledB A B T = (NormedSpace.exp (T • A) - 1) * A⁻¹ * B :=
  ((sampledB_formulas A B T hT).2.2.1 hA).2

-- Computing B_d: the block exponential
/-- With `A_d = e^{AT}` and `B_d = ∫₀ᵀ e^{As}B ds`, for every `A`,
`exp([A B; 0 0]T) = [A_d B_d; 0 I]`, the zero blocks of sizes `m × n` and `m × m`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.7. -/
@[blueprint "thm:exp-smul-fromBlocks-eq-fromBlocks-exp-sampledB"
  (title := "Computing B_d: the block exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $T > 0$, and let $A_d = e^{AT}$ and $B_d = \int_0^T e^{As}B\,ds$ (\cref{def:sampledB}). Then
    \[
    \exp\Bigl(\begin{bmatrix}A & B\\ 0 & 0\end{bmatrix}T\Bigr)
    = \begin{bmatrix}A_d & B_d\\ 0 & I\end{bmatrix},
    \]
    where on the left the zero blocks have sizes $m\times n$ and $m\times m$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.7.
  -/)
  (proof := /-- With $M = \left[\begin{smallmatrix}A & B\\ 0 & 0\end{smallmatrix}\right]$,
    $M^{k+1} = \left[\begin{smallmatrix}A^{k+1} & A^kB\\ 0 & 0\end{smallmatrix}\right]$. Reading
    the series $e^{MT} - I = \sum_k \frac{T^{k+1}}{(k+1)!}M^{k+1}$ block by block, the top left
    block of $e^{MT}$ is $e^{AT}$, the bottom left is $0$ and the bottom right is $I$; the top
    right block is $B_d$, as in the proof of \cref{thm:hasSum-sampledB}. -/)]
theorem exp_smul_fromBlocks_eq_fromBlocks_exp_sampledB (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.fromBlocks (NormedSpace.exp (T • A)) (sampledB A B T) 0 1 :=
  (sampledB_formulas A B T hT).2.2.2

-- Eigenvalues under sampling
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity (the characteristic polynomial of its
complexification is `∏ᵢ (X - λᵢ)`), then `A_d = e^{AT}` has eigenvalues
`e^{λ₁T}, …, e^{λₙT}` with multiplicity: the characteristic polynomial of its complexification
is `∏ᵢ (X - e^{λᵢT})`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.8. -/
@[blueprint "thm:charpoly-complexify-exp-smul-eq-prod"
  (title := "Eigenvalues under sampling")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $\lambda_1, \dots, \lambda_n \in
    \mathbb{C}$ be its eigenvalues with multiplicity: the complexification $A_{\mathbb C}$ of $A$
    (\cref{def:matrix-complexify}) has characteristic polynomial
    $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \lambda_i)$. Let $T > 0$. Then the
    complexification of $A_d = e^{AT}$ has characteristic polynomial
    \[
    \chi_{(e^{AT})_{\mathbb C}}(X) = \prod_{i=1}^n \bigl(X - e^{\lambda_i T}\bigr),
    \]
    that is, $e^{AT}$ has eigenvalues $e^{\lambda_1T}, \dots, e^{\lambda_nT}$ with multiplicity.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.8.
  -/)
  (proof := /-- The complexification commutes with the exponential,
    $(e^{AT})_{\mathbb C} = e^{T A_{\mathbb C}}$. The matrix $TA_{\mathbb C}$ is the polynomial
    $p(X) = TX$ evaluated at $A_{\mathbb C}$, so its eigenvalues with multiplicity are
    $p(\lambda_i) = \lambda_i T$; the exponential of a complex matrix with eigenvalues $\mu_i$ has
    eigenvalues $e^{\mu_i}$ with multiplicity (Corollary~6.3(ii)). -/)]
theorem charpoly_complexify_exp_smul_eq_prod (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (T : ℝ)
    (hT : 0 < T) :
    (complexify (NormedSpace.exp (T • A))).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i * T))) :=
  (sampled_eig A mu hmu T hT).1

-- Eigenvalues under sampling: stability is preserved
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity and `T > 0`, then for every `i`,
`Re λᵢ < 0` if and only if `|e^{λᵢT}| < 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 7.8. -/
@[blueprint "thm:re-neg-iff-norm-cexp-mul-lt-one"
  (title := "Eigenvalues under sampling: stability is preserved")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $\lambda_1, \dots, \lambda_n \in
    \mathbb{C}$ be its eigenvalues with multiplicity: the complexification $A_{\mathbb C}$ of $A$
    (\cref{def:matrix-complexify}) has characteristic polynomial
    $\chi_{A_{\mathbb C}}(X) = \prod_{i=1}^n (X - \lambda_i)$. Let $T > 0$. Then for every $i$,
    \[
    \operatorname{Re}\lambda_i < 0 \iff \bigl|e^{\lambda_i T}\bigr| < 1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~7.8.
  -/)
  (proof := /-- $\bigl|e^{\lambda_i T}\bigr| = e^{\operatorname{Re}(\lambda_i T)} =
    e^{T\operatorname{Re}\lambda_i}$, which is less than $1$ exactly when
    $T\operatorname{Re}\lambda_i < 0$, that is, since $T > 0$, when
    $\operatorname{Re}\lambda_i < 0$. -/)]
theorem re_neg_iff_norm_cexp_mul_lt_one (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (complexify A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (T : ℝ)
    (hT : 0 < T) :
    ∀ i, ((mu i).re < 0 ↔ ‖Complex.exp (mu i * T)‖ < 1) :=
  (sampled_eig A mu hmu T hT).2

end LinearSystems
