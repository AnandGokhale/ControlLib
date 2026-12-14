/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.SingularValueDecomposition
public import ControlLib.LinearSystems.Discrete
public import ControlLib.MatrixAlgebra.Jordan
public import ControlLib.MatrixAlgebra.Complexify
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Algebra.Group.Translate
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Architect

/-!
# Linear systems and functions of a matrix

Chapter 6 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: response
maps of abstract systems (state, memoryless, linear and time-invariant responses, the
zero-input/zero-state decomposition), the response of a discrete-time LTI model, polynomials and
power series of a matrix `f(A) = ∑ cₖ Aᵏ` and their convergence, the matrix exponential, sine and
cosine, `f(A)` under similarity, for block diagonal, diagonalizable and Jordan matrices, the
Cayley–Hamilton theorem and its consequences, Hermite interpolation, the spectral interpolation
formula `f(A) = p(A)`, and the spectral mapping theorem.

George Pappas's statements and proofs, copied from LinearSystems. George's own Jordan-form
construction is kept private: `Matrix.jordan_form` is the public Jordan form theorem.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

@[expose] public section

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## From `Foundations/Matrix.lean` -/

/-- Dictionary entry `IsIndefinite` (book l04:def:pd; module `Foundations/Matrix`): the
quadratic form `xᵀQx` takes both strictly positive and strictly negative values. -/
def IsIndefinite (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (Q *ᵥ x)) ∧ ∃ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) < 0

/-! ## From `Foundations/MatrixExp.lean` -/

/-- The matrix sine `sin A = ∑_{k=0}^∞ (-1)ᵏ A^{2k+1}/(2k+1)!` of a real or complex square
matrix `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "def:matSin"
  (title := "Matrix sine")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. The \emph{matrix sine} of $A$ is
    \[
    \sin A = \sum_{k=0}^\infty \frac{(-1)^k A^{2k+1}}{(2k+1)!}
    = A - \frac{A^3}{3!} + \frac{A^5}{5!} - \dots
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)]
noncomputable def matSin {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  ∑' k : ℕ, ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1)

/-- The matrix cosine `cos A = ∑_{k=0}^∞ (-1)ᵏ A^{2k}/(2k)!` of a real or complex square matrix
`A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "def:matCos"
  (title := "Matrix cosine")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. The \emph{matrix cosine} of $A$ is
    \[
    \cos A = \sum_{k=0}^\infty \frac{(-1)^k A^{2k}}{(2k)!}
    = I - \frac{A^2}{2!} + \frac{A^4}{4!} - \dots
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)]
noncomputable def matCos {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  ∑' k : ℕ, ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)

/-! ## From `Foundations/Spectrum.lean` -/

/-- Helper (no book label, l04:lem:triangular): over a field, `μ ∈ σ(A)` iff `χ_A(μ) = 0`. -/
theorem mem_spectrum_iff_charpoly_eval {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    μ ∈ spectrum K A ↔ A.charpoly.eval μ = 0 :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

/-- `l04:lem:triangular` If `T` is upper or lower triangular, `χ_T = ∏ᵢ (λ - tᵢᵢ)`, so the
eigenvalues are the diagonal entries, with repetition (`λ` has algebraic multiplicity
`#{i | tᵢᵢ = λ}`), and `T` is invertible iff every `tᵢᵢ ≠ 0`. -/
theorem triangular_eigenvalues (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : (∀ i j, j < i → T i j = 0) ∨ (∀ i j, i < j → T i j = 0)) :
    T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (T i i)) ∧
      spectrum ℂ T = Set.range (fun i => T i i) ∧
    (∀ μ : ℂ, algMult T μ = (Finset.univ.filter fun i => T i i = μ).card) ∧
    (IsUnit T.det ↔ ∀ i, T i i ≠ 0) := by
  have hχ : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (T i i)) := by
    rcases hT with h | h
    · exact charpoly_of_isUpperTriangular T fun i j hij => h i j hij
    · rw [← charpoly_transpose]
      exact charpoly_of_isUpperTriangular Tᵀ fun i j hij => h j i hij
  have hdet : T.det = ∏ i, T i i := by
    rcases hT with h | h
    · exact det_of_isUpperTriangular fun i j hij => h i j hij
    · exact det_of_isLowerTriangular T fun i j hij => h i j hij
  refine ⟨hχ, ?_, fun μ => ?_, ?_⟩
  · ext μ
    rw [mem_spectrum_iff_charpoly_eval, hχ, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  · classical
    have hp : ∏ i, (Polynomial.X - Polynomial.C (T i i)) =
        ((Finset.univ.val.map fun i => T i i).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [algMult, ← Polynomial.count_roots, hχ, hp, Polynomial.roots_multiset_prod_X_sub_C,
      Multiset.count_map, Finset.card, Finset.filter_val]
    simp_rw [eq_comm]
  · rw [hdet, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    simp

/-- Helper (no book label, l04:thm:spectral): the Gram matrix of the columns `q j` of
`M = [q₁ ⋯ qₙ]` is `MᵀM`, so `MᵀM = I` iff the `q j` are orthonormal. -/
theorem cols_transpose_mul_self_eq_one_iff {K : Type*} [CommRing K] (q : Fin n → Fin n → K) :
    (Matrix.of fun r j => q j r)ᵀ * (Matrix.of fun r j => q j r) = 1 ↔
      ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp [Matrix.mul_apply, dotProduct, Matrix.one_apply]

/-- Helper (no book label, l04:thm:spectral): `Q qᵢ = λᵢ qᵢ` for all `i` iff `QM = MΛ`. -/
theorem mulVec_eigen_iff_mul_cols_eq {K : Type*} [CommRing K] (Q : Matrix (Fin n) (Fin n) K)
    (q : Fin n → Fin n → K) (lam : Fin n → K) :
    (∀ i, Q *ᵥ q i = lam i • q i) ↔
      Q * (Matrix.of fun r j => q j r) = (Matrix.of fun r j => q j r) * diagonal lam := by
  constructor
  · intro h
    ext r i
    have := congrFun (h i) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal]
    simp [Matrix.mul_apply, this, mul_comm]
  · intro h i
    ext r
    have := congrFun (congrFun h r) i
    rw [Matrix.mul_diagonal] at this
    simp only [Matrix.mul_apply, of_apply] at this
    simp [mulVec, dotProduct, this, mul_comm]

/-- Helper (no book label, l04:thm:spectral): for orthonormal eigenvectors `qᵢ` of `Q`,
`Q = MΛMᵀ` with `M = [q₁ ⋯ qₙ]`. -/
theorem eq_cols_mul_diagonal_mul_transpose {K : Type*} [Field K]
    (Q : Matrix (Fin n) (Fin n) K) (q : Fin n → Fin n → K) (lam : Fin n → K)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (heig : ∀ i, Q *ᵥ q i = lam i • q i) :
    Q = (Matrix.of fun r j => q j r) * diagonal lam * (Matrix.of fun r j => q j r)ᵀ := by
  have h1 := (cols_transpose_mul_self_eq_one_iff q).mpr hq
  have h2 := mul_eq_one_comm.mp h1
  rw [← (mulVec_eigen_iff_mul_cols_eq Q q lam).mp heig, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Helper (no book label, l04:thm:spectral): Mathlib's orthonormal eigenvector basis of a real
symmetric matrix, as columns `q j` with eigenvalues `e j`. -/
theorem exists_orthonormal_eigenvectors_of_symm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    ∃ (q : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ ∀ i, Q *ᵥ q i = e i • q i := by
  have hH : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hQ]
  refine ⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, ?_, hH.mulVec_eigenvectorBasis⟩
  rw [← cols_transpose_mul_self_eq_one_iff]
  have h1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  have hU : (Matrix.of fun r j => (fun j => ⇑(hH.eigenvectorBasis j)) j r) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rfl
  rw [hU]
  exact h1

/-- `l04:def:pd` For symmetric `Q`: `Q > 0` iff `xᵀQx > 0` for `x ≠ 0`; `Q ≥ 0` iff `xᵀQx ≥ 0`;
`Q < 0` iff `xᵀQx < 0` for `x ≠ 0`; `Q ≤ 0` iff `xᵀQx ≤ 0`; indefinite iff `xᵀQx` takes both
strictly positive and strictly negative values.
DECISION: `Q > 0`, `Q ≥ 0` are Mathlib `PosDef`, `PosSemidef` (approved, include symmetry);
`Q < 0`, `Q ≤ 0` are `(-Q).PosDef`, `(-Q).PosSemidef`; indefinite is `IsIndefinite`. -/
theorem definite_spec (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (Q.PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
    (Q.PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) ∧
    ((-Q).PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → x ⬝ᵥ (Q *ᵥ x) < 0) ∧
    ((-Q).PosSemidef ↔ ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
      ∃ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) < 0) := by
  have hS : Q.IsSymm := hQ
  refine ⟨?_, ?_, ?_, ?_, Iff.rfl⟩
  · rw [posDef_iff_dotProduct_mulVec]
    simp [hS]
  · rw [posSemidef_iff_dotProduct_mulVec]
    simp [hS]
  · rw [posDef_iff_dotProduct_mulVec]
    simp [hS, neg_mulVec]
  · rw [posSemidef_iff_dotProduct_mulVec]
    simp [hS, neg_mulVec]

/-- Helper (no book label, l04:thm:pdtest): if `∏ᵢ (X - aᵢ) = ∏ⱼ (X - bⱼ)`, the two lists take
the same values. -/
theorem exists_eq_iff_of_prod_X_sub_C_eq {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (a : ι → K) (b : κ → K)
    (h : ∏ i, (Polynomial.X - Polynomial.C (a i)) = ∏ j, (Polynomial.X - Polynomial.C (b j)))
    (c : K) : (∃ i, a i = c) ↔ ∃ j, b j = c := by
  have := congrArg (Polynomial.eval c) h
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at this
  constructor
  · rintro ⟨i, rfl⟩
    have h0 : ∏ j, (a i - b j) = 0 := by
      rw [← this]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  · rintro ⟨j, rfl⟩
    have h0 : ∏ i, (b j - a i) = 0 := by
      rw [this]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩

/-- Helper (no book label, l04:thm:pdtest): with orthonormal eigenvectors,
`xᵀQx = ∑ᵢ λᵢ (qᵢᵀx)²`. -/
theorem dotProduct_mulVec_eq_sum_eigen (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → Fin n → ℝ)
    (lam : Fin n → ℝ) (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ q i = lam i • q i) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) = ∑ i, lam i * (q i ⬝ᵥ x) ^ 2 := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hQ' : Q = M * diagonal lam * Mᵀ := eq_cols_mul_diagonal_mul_transpose Q q lam hq heig
  have hz : ∀ i, (Mᵀ *ᵥ x) i = q i ⬝ᵥ x := fun i => by simp [hM, mulVec, dotProduct]
  calc x ⬝ᵥ (Q *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (diagonal lam *ᵥ (Mᵀ *ᵥ x)) := by
        rw [hQ', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ i, lam i * (q i ⬝ᵥ x) ^ 2 := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal, hz]
        ring

/-- Helper (no book label, l04:thm:pdtest): a nonzero vector has a nonzero coordinate along some
vector of an orthonormal basis. -/
theorem exists_dotProduct_ne_zero_of_orthonormal {K : Type*} [Field K] (q : Fin n → Fin n → K)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ i, q i ⬝ᵥ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => q j r with hM
  have h2 : M * Mᵀ = 1 := mul_eq_one_comm.mp ((cols_transpose_mul_self_eq_one_iff q).mpr hq)
  have hz : Mᵀ *ᵥ x = 0 := by
    ext i
    rw [Pi.zero_apply, ← h i]
    simp [hM, mulVec, dotProduct]
  rw [← one_mulVec x, ← h2, ← mulVec_mulVec, hz, mulVec_zero]

/-- `l04:thm:pdtest` For symmetric `Q` with eigenvalues `λ₁, …, λₙ`: `Q > 0` iff all `λᵢ > 0`;
`Q ≥ 0` iff all `λᵢ ≥ 0`; `Q < 0` iff all `λᵢ < 0`; `Q ≤ 0` iff all `λᵢ ≤ 0`; `Q` is indefinite
iff it has a positive and a negative eigenvalue.
DECISION: "eigenvalues `λ₁, …, λₙ`" (with repetition) is `χ_Q = ∏ᵢ (X - λᵢ)` in `ℝ[X]`, which
`l04:thm:spectral` (i) makes available. -/
theorem definite_eigenvalue_test (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (lam : Fin n → ℝ) (hlam : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    (Q.PosDef ↔ ∀ i, 0 < lam i) ∧ (Q.PosSemidef ↔ ∀ i, 0 ≤ lam i) ∧
    ((-Q).PosDef ↔ ∀ i, lam i < 0) ∧ ((-Q).PosSemidef ↔ ∀ i, lam i ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ i, 0 < lam i) ∧ ∃ i, lam i < 0) := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm Q hQ
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hQM : Q = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose Q q e hqo heig
  have hQc : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    rw [hQM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  have hr := exists_eq_iff_of_prod_X_sub_C_eq lam e (hlam.symm.trans hQc)
  have hfa : ∀ P : ℝ → Prop, (∀ i, P (lam i)) ↔ ∀ j, P (e j) := fun P =>
    ⟨fun h j => by obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩; rw [← hi]; exact h i,
      fun h i => by obtain ⟨j, hj⟩ := (hr (lam i)).mp ⟨i, rfl⟩; rw [← hj]; exact h j⟩
  have hex : ∀ P : ℝ → Prop, (∃ i, P (lam i)) ↔ ∃ j, P (e j) := fun P =>
    ⟨fun ⟨i, h⟩ => by obtain ⟨j, hj⟩ := (hr (lam i)).mp ⟨i, rfl⟩; exact ⟨j, hj ▸ h⟩,
      fun ⟨j, h⟩ => by obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩; exact ⟨i, hi ▸ h⟩⟩
  have hform := dotProduct_mulVec_eq_sum_eigen Q q e hqo heig
  have hqq : ∀ j, q j ⬝ᵥ (Q *ᵥ q j) = e j := fun j => by
    rw [heig, dotProduct_smul, hqo, ite_eq_left rfl, smul_eq_mul, mul_one]
  have hq0 : ∀ j, q j ≠ 0 := fun j h0 => by
    have := hqo j j
    rw [h0, zero_dotProduct, ite_eq_left rfl] at this
    exact zero_ne_one this
  obtain ⟨h1, h2, h3, h4, h5⟩ := definite_spec Q hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hfa (fun c => 0 < c)]
    refine ⟨fun h j => hqq j ▸ h _ (hq0 j), fun h x hx => ?_⟩
    obtain ⟨i, hi⟩ := exists_dotProduct_ne_zero_of_orthonormal q hqo hx
    rw [hform]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (h i) (sq_pos_iff.mpr hi)⟩
  · rw [h2, hfa (fun c => 0 ≤ c)]
    refine ⟨fun h j => hqq j ▸ h _, fun h x => ?_⟩
    rw [hform]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h j) (sq_nonneg _)
  · rw [h3, hfa (fun c => c < 0)]
    refine ⟨fun h j => hqq j ▸ h _ (hq0 j), fun h x hx => ?_⟩
    obtain ⟨i, hi⟩ := exists_dotProduct_ne_zero_of_orthonormal q hqo hx
    rw [hform]
    have : 0 < ∑ j, -e j * (q j ⬝ᵥ x) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (neg_nonneg.mpr (h j).le) (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (neg_pos.mpr (h i)) (sq_pos_iff.mpr hi)⟩
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    linarith
  · rw [h4, hfa (fun c => c ≤ 0)]
    refine ⟨fun h j => hqq j ▸ h _, fun h x => ?_⟩
    rw [hform]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (sq_nonneg _)
  · rw [h5, hex (fun c => 0 < c), hex (fun c => c < 0)]
    refine and_congr ⟨fun ⟨x, hx⟩ => ?_, fun ⟨j, hj⟩ => ⟨q j, (hqq j).symm ▸ hj⟩⟩
      ⟨fun ⟨x, hx⟩ => ?_, fun ⟨j, hj⟩ => ⟨q j, (hqq j).symm ▸ hj⟩⟩
    · by_contra hc
      push Not at hc
      rw [hform] at hx
      exact absurd hx (not_lt.mpr
        (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hc j) (sq_nonneg _)))
    · by_contra hc
      push Not at hc
      rw [hform] at hx
      exact absurd hx (not_lt.mpr
        (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (sq_nonneg _)))

/-! ## From `Foundations/JordanForm.lean` -/

/-- Dictionary entry `genEigenspace` (book l04:def:geneig; module `Foundations/JordanForm`): the
generalized eigenspace `G_μ = 𝒩((A - μI)ⁿ)`. -/
private def genEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Submodule K (Fin n → K) :=
  LinearMap.ker ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ n).mulVecLin

/-- Dictionary entry `jordanIdx` (book l04:thm:jordan; module `Foundations/JordanForm`): blocks
`b = 0, …, q-1` of sizes `k b` laid out consecutively in `Fin n` (`∑ k b = n`); the position of
the `j`-th row/column of block `b`. -/
private def jordanIdx {q : ℕ} (k : Fin q → ℕ) (h : ∑ b, k b = n) (b : Fin q) (j : Fin (k b)) : Fin
    n :=
  finCongr h (finSigmaFinEquiv ⟨b, j⟩)

/-- Helper (no book label, l04:thm:gendecomp): for a square matrix, `mulVecLin` is the algebra
equivalence `Matrix.toLinAlgEquiv'`. -/
theorem mulVecLin_eq_toLinAlgEquiv' {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    M.mulVecLin = Matrix.toLinAlgEquiv' M := by
  ext v i
  simp [Matrix.toLinAlgEquiv'_apply]

/-- Helper (no book label, l04:thm:gendecomp): `G_μ = 𝒩((A - μI)ⁿ)` is Mathlib's maximal generalized
eigenspace of `A` (as the linear map `Matrix.toLinAlgEquiv' A`). -/
private theorem genEigenspace_eq_maxGenEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n)
    K) (μ :
    K) :
    genEigenspace A μ = Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) μ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
    Module.End.genEigenspace_nat, genEigenspace, mulVecLin_eq_toLinAlgEquiv', map_pow, map_sub,
        map_smul,
    map_one]

/-- Helper (no book label, l04:thm:gendecomp): `(A - λI)^j x = (μ - λ)^j x` when `Ax = μx`. -/
theorem sub_smul_one_pow_mulVec_of_mulVec_eq_smul {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n)
    K) (lam μ : K)
    (x : Fin n → K) (hx : A *ᵥ x = μ • x) (j : ℕ) :
    ((A - lam • (1 : Matrix (Fin n) (Fin n) K)) ^ j) *ᵥ x = (μ - lam) ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hx, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← sub_smul, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- `l04:thm:gendecomp` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`, `Gᵢ = G_{λᵢ}`.
(i) `Gᵢ` is `A`-invariant and `(A - λᵢI)ⁿ = 0` on `Gᵢ`; (ii) the only eigenvalue of `A|_{Gᵢ}` is
`λᵢ`; (iii) `dim Gᵢ = mᵢ`; (iv) every `x ∈ ℂⁿ` is uniquely `x₁ + ⋯ + x_s` with `xᵢ ∈ Gᵢ`.
DECISION: "the only eigenvalue of `A|_{Gᵢ}` is `λᵢ`" is: `λᵢ` has an eigenvector in `Gᵢ`, and
every eigenvector in `Gᵢ` has eigenvalue `λᵢ`. -/
private theorem gen_eigenspace_decomposition (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s →
    ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (∀ i, IsInvariant A.mulVecLin (genEigenspace A (lam i)) ∧
      ∀ x ∈ genEigenspace A (lam i), (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n *ᵥ x = 0) ∧
    (∀ i, (∃ x ∈ genEigenspace A (lam i), x ≠ 0 ∧ A *ᵥ x = lam i • x) ∧
      ∀ (μ : ℂ) (x : Fin n → ℂ), x ∈ genEigenspace A (lam i) → x ≠ 0 → A *ᵥ x = μ • x →
        μ = lam i) ∧
    (∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = algMult A (lam i)) ∧
    ∀ x : Fin n → ℂ, ∃! y : Fin s → Fin n → ℂ,
      (∀ i, y i ∈ genEigenspace A (lam i)) ∧ ∑ i, y i = x := by
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A with hf
  have hfx : ∀ v, f v = A *ᵥ v := fun v => Matrix.toLinAlgEquiv'_apply A v
  have hspec : ∀ μ, μ ∈ spectrum ℂ A ↔ f.HasEigenvalue μ := fun μ => by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, hf, AlgEquiv.spectrum_eq]
  refine ⟨fun i => ⟨fun x hx => ?_, fun x hx => hx⟩, fun i => ⟨?_, fun μ x hx hx0 hAx => ?_⟩,
    fun i => ?_, fun x => ?_⟩
  · -- invariance
    have hc : Commute ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) A :=
      ((Commute.refl A).sub_left ((Commute.one_left A).smul_left (lam i))).pow_left n
    change ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec]
    change A *ᵥ (((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin x) = 0
    rw [hx, Matrix.mulVec_zero]
  · obtain ⟨x, hx⟩ := ((hspec _).mp (hσ ▸ Set.mem_range_self i)).exists_hasEigenvector
    refine ⟨x, ?_, hx.2, ?_⟩
    · rw [genEigenspace_eq_maxGenEigenspace, ← hf]
      exact Module.End.eigenspace_le_maxGenEigenspace hx.1
    · rw [← hfx]
      exact Module.End.mem_eigenspace_iff.mp hx.1
  · have h1 : ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ x = 0 := hx
    rw [sub_smul_one_pow_mulVec_of_mulVec_eq_smul A (lam i) μ x hAx, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h1).1
    · exact absurd h1 hx0
  · rw [genEigenspace_eq_maxGenEigenspace, ← hf, LinearMap.finrank_maxGenEigenspace_eq, algMult, hf,
      ← Matrix.charpoly_toLin']
    rfl
  · have hG : ∀ i, genEigenspace A (lam i) = f.maxGenEigenspace (lam i) := fun i => by
      rw [genEigenspace_eq_maxGenEigenspace, hf]
    have hind : iSupIndep fun i => genEigenspace A (lam i) := by
      simp only [hG]
      exact f.independent_maxGenEigenspace.comp hlam
    have htop : ⨆ i, genEigenspace A (lam i) = ⊤ := by
      rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
      refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ spectrum ℂ A
      · rw [← hσ] at hμ
        obtain ⟨i, rfl⟩ := hμ
        rw [← hG]
        exact le_iSup (fun i => genEigenspace A (lam i)) i
      · have h0 : f.maxGenEigenspace μ = ⊥ := by
          by_contra h
          rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun] at h
          exact hμ ((hspec μ).mpr (Module.End.hasEigenvalue_of_hasGenEigenvalue (k := n) h))
        rw [h0]
        exact bot_le
    have hx : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin s)), genEigenspace A (lam i) := by
      simp [htop]
    obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hx
    refine ⟨fun i => (y i : Fin n → ℂ), ⟨fun i => (y i).2, hy⟩, fun y' hy' => ?_⟩
    funext i
    exact (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ y' (fun i => (y i : Fin n → ℂ))
      (fun i _ => ⟨hy'.1 i, (y i).2⟩) (by rw [hy'.2, hy]) i (Finset.mem_univ i)

/-- Helper (no book label, l04:thm:nilpotent): the powers of an endomorphism map an invariant
submodule into itself. -/
theorem pow_apply_mem_of_invariant {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (N : W
    →ₗ[K] W)
    (U : Submodule K W) (hU : ∀ x ∈ U, N x ∈ U) (e : ℕ) {x : W} (hx : x ∈ U) :
    (N ^ e) x ∈ U := by
  induction e generalizing x with
  | zero => simpa using hx
  | succ e ih => rw [pow_succ, mul_apply_eq_comp]; exact ih (hU x hx)

/-- Helper (no book label, l04:thm:nilpotent): every invariant subspace `U` of a nilpotent `N`
is spanned by chains `w, Nw, …, N^{k-1}w` (`N^k w = 0`) whose total length is `dim U`. -/
theorem exists_chains_span_of_nilpotent {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (N : W →ₗ[K] W) (q : ℕ) (hN : N ^ q = 0) :
    ∀ (d : ℕ) (U : Submodule K W), Module.finrank K U = d → (∀ x ∈ U, N x ∈ U) →
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → W) (k : ι → ℕ),
      (∀ b, w b ∈ U ∧ 1 ≤ k b ∧ (N ^ k b) (w b) = 0) ∧
      Submodule.span K (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) = U ∧
      ∑ b, k b = Module.finrank K U := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro U hd hU
  by_cases hU0 : U = ⊥
  · subst hU0
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun b => b.elim, ?_, ?_⟩
    · rw [Set.range_eq_empty, Submodule.span_empty]
    · simp
  set U' := U.map N with hU'def
  have hU'le : U' ≤ U := Submodule.map_le_iff_le_comap.mpr (fun x hx => hU x hx)
  have hU'inv : ∀ x ∈ U', N x ∈ U' := fun x hx => Submodule.mem_map_of_mem (hU'le hx)
  have hlt : Module.finrank K U' < d := by
    rw [← hd]
    refine lt_of_le_of_ne (Submodule.finrank_mono hU'le) fun heq => hU0 ?_
    have hEq : U' = U := Submodule.eq_of_le_of_finrank_eq hU'le heq
    have hpow : ∀ j, U.map (N ^ j) = U := by
      intro j
      induction j with
      | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
      | succ j ihj => rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, ← hU'def, hEq, ihj]
    rw [← hpow q, hN, Submodule.map_zero]
  obtain ⟨ι', _, w', k', hw', hspan', hcard'⟩ := ih _ hlt U' rfl hU'inv
  have hli' : LinearIndependent K fun c : (Σ b, Fin (k' b)) => (N ^ (c.2 : ℕ)) (w' c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan', Fintype.card_sigma]
    simpa using hcard'
  have hv : ∀ b, ∃ v, v ∈ U ∧ N v = w' b := fun b => Submodule.mem_map.mp (hw' b).1
  choose v hvU hvN using hv
  set g : ι' → W := fun b => (N ^ (k' b - 1)) (w' b) with hg
  have hgli : LinearIndependent K g :=
    hli'.comp (fun b => ⟨b, ⟨k' b - 1, by have := (hw' b).2.1; omega⟩⟩)
      (fun a b h => congrArg Sigma.fst h)
  set S := Submodule.span K (Set.range g) with hS
  set K0 := U ⊓ LinearMap.ker N with hK0
  have hSK0 : S ≤ K0 := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨pow_apply_mem_of_invariant N U hU _ (hU'le (hw' b).1), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hg]
    simp only
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (hw' b).2.1, (hw' b).2.2]
  obtain ⟨C', hC'⟩ := S.exists_isCompl
  set C := C' ⊓ K0 with hC
  have hSC : S ⊔ C = K0 := by
    rw [hC, ← sup_inf_assoc_of_le C' hSK0, hC'.sup_eq_top, top_inf_eq]
  have hSCbot : S ⊓ C = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left _ inf_le_left) hC'.inf_eq_bot.le)
  have hK0rank : Module.finrank K K0 = Fintype.card ι' + Module.finrank K C := by
    have := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hSC, hSCbot, finrank_bot, add_zero, hS, finrank_span_eq_card hgli] at this
    exact this
  have hrn : Module.finrank K U' + Module.finrank K K0 = Module.finrank K U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N.domRestrict U)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
    rw [← h1, hK0, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  let z : Fin (Module.finrank K C) → W := fun i => (Module.finBasis K C i : W)
  have hzspan : Submodule.span K (Set.range z) = C := by
    have h1 : Set.range z = C.subtype '' Set.range (Module.finBasis K C) := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image, (Module.finBasis K C).span_eq, Submodule.map_subtype_top]
  have hzK0 : ∀ i, z i ∈ K0 := fun i => (Module.finBasis K C i).2.2
  let w : ι' ⊕ Fin (Module.finrank K C) → W := Sum.elim v z
  let k : ι' ⊕ Fin (Module.finrank K C) → ℕ := Sum.elim (fun b => k' b + 1) fun _ => 1
  have hwU : ∀ b, w b ∈ U := by
    rintro (b | i)
    · exact hvU b
    · exact (hzK0 i).1
  refine ⟨ι' ⊕ Fin (Module.finrank K C), inferInstance, w, k, ?_, ?_, ?_⟩
  · rintro (b | i)
    · refine ⟨hvU b, Nat.le_add_left 1 _, ?_⟩
      change (N ^ (k' b + 1)) (v b) = 0
      rw [pow_succ, mul_apply_eq_comp, hvN, (hw' b).2.2]
    · refine ⟨(hzK0 i).1, le_rfl, ?_⟩
      change (N ^ 1) (z i) = 0
      rw [pow_one]
      exact (hzK0 i).2
  · set T := Submodule.span K
      (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) with hT
    have hTU : T ≤ U := by
      rw [hT, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact pow_apply_mem_of_invariant N U hU _ (hwU c.1)
    refine le_antisymm hTU fun x hx => ?_
    have hold : U' ≤ T.map N := by
      rw [← hspan', Submodule.span_le]
      rintro _ ⟨⟨b, e⟩, rfl⟩
      refine ⟨(N ^ (e : ℕ)) (v b), Submodule.subset_span
        ⟨⟨Sum.inl b, (⟨e, Nat.lt_succ_of_lt e.2⟩ : Fin (k' b + 1))⟩, rfl⟩, ?_⟩
      simp only
      rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp, hvN]
    obtain ⟨y, hy, hNy⟩ := hold (Submodule.mem_map_of_mem hx)
    have hK0T : K0 ≤ T := by
      rw [← hSC]
      refine sup_le ?_ ?_
      · rw [hS, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        refine Submodule.subset_span
          ⟨⟨Sum.inl b, (⟨k' b, Nat.lt_succ_self _⟩ : Fin (k' b + 1))⟩, ?_⟩
        change (N ^ k' b) (v b) = (N ^ (k' b - 1)) (w' b)
        rw [← hvN, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel (hw' b).2.1]
      · rw [← hzspan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨Sum.inr i, (0 : Fin 1)⟩, ?_⟩
        change (N ^ 0) (z i) = z i
        rw [pow_zero, one_apply_eq_self]
    have hxy : x - y ∈ K0 := ⟨U.sub_mem hx (hTU hy), by simp [LinearMap.mem_ker, hNy]⟩
    simpa using T.add_mem (hK0T hxy) hy
  · rw [Fintype.sum_sum_type]
    simp only [k, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_add_distrib, hcard', ← hrn, hK0rank]
    simp
    omega

/-- `l04:thm:nilpotent` If `W` is finite-dimensional and `N^q = 0` for some `q ≥ 1`, `W` has a basis
that is a union of Jordan chains `N^{k-1}w, …, Nw, w` of `N` for the eigenvalue `0`, with
`Nᵏw = 0` and `N^{k-1}w ≠ 0`.
DECISION: scalars in any field `K`; the basis is the family `(b, j) ↦ N^{k_b - 1 - j} w_b`,
`j < k_b`, indexed by `Σ b, Fin (k b)`, written as linearly independent and spanning
(approved `conv-basis`). -/
theorem nilpotent_chain_basis {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (N : W →ₗ[K] W) (q : ℕ) (hq : 1 ≤ q) (hN : N ^ q = 0) :
    ∃ (p : ℕ) (w : Fin p → W) (k : Fin p → ℕ),
      (∀ b, 1 ≤ k b ∧ (N ^ k b) (w b) = 0 ∧ (N ^ (k b - 1)) (w b) ≠ 0) ∧
      LinearIndependent K (fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) ∧
      Submodule.span K
        (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) = ⊤ := by
  -- `hq` is not needed: `N ^ 0 = 0` only happens on the zero space, where the result holds too.
  have _ := hq
  obtain ⟨ι, _, w, k, hw, hspan, hcard⟩ :=
    exists_chains_span_of_nilpotent N q hN _ ⊤ rfl (fun _ _ => Submodule.mem_top)
  have hli : LinearIndependent K fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, Fintype.card_sigma]
    simpa using hcard
  let e := Fintype.equivFin ι
  let σ : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) ≃ Σ b : ι, Fin (k b) :=
    (Equiv.sigmaCongrRight fun b => Fin.revPerm).trans
      (Equiv.sigmaCongrLeft (β := fun b => Fin (k b)) e.symm)
  have hfam : (fun c : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) =>
      (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1))) =
      (fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) ∘ σ := by
    funext c
    change (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1)) =
      (N ^ ((Fin.rev c.2 : Fin _) : ℕ)) (w (e.symm c.1))
    rw [Fin.val_rev]
    congr 2
    omega
  refine ⟨Fintype.card ι, fun b => w (e.symm b), fun b => k (e.symm b), fun b => ?_, ?_, ?_⟩
  · refine ⟨(hw (e.symm b)).2.1, (hw (e.symm b)).2.2, ?_⟩
    have h1 := (hw (e.symm b)).2.1
    exact hli.ne_zero ⟨e.symm b, ⟨k (e.symm b) - 1, by omega⟩⟩
  · rw [hfam]
    exact hli.comp σ σ.injective
  · rw [hfam, σ.surjective.range_comp, hspan]

/-- Helper (no book label, l04:thm:jordan): a sum over `Fin K` of a function supported where the
index equals the natural number `i`. -/
theorem sum_ite_val_eq_dite {K : ℕ} (i : ℕ) (f : Fin K → ℂ) :
    ∑ t : Fin K, (if (t : ℕ) = i then f t else 0) = if h : i < K then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro t _ ht
      rw [ite_eq_right]
      exact fun h' => ht (Fin.ext h')
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    omega

/-- Helper (no book label, l04:thm:jordan): a matrix `S = EF` factoring through `κ` with
`GSH = 1` (on `κ`) has rank `card κ`. -/
theorem rank_eq_card_of_eq_mul_of_mul_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (F : Matrix κ ι ℂ) (G : Matrix κ ι ℂ)
    (H : Matrix ι κ ℂ) (hEF : S = E * F) (hGH : G * S * H = 1) : S.rank = Fintype.card κ := by
  apply le_antisymm
  · rw [hEF]
    exact (rank_mul_le_left E F).trans (rank_le_card_width E)
  · calc Fintype.card κ = (1 : Matrix κ κ ℂ).rank := rank_one.symm
      _ = (G * S * H).rank := by rw [hGH]
      _ ≤ (G * S).rank := rank_mul_le_left _ _
      _ ≤ S.rank := rank_mul_le_right _ _

/-- Helper (no book label, l04:thm:jordan): the powers of the nilpotent Jordan block are shifts:
`(J_K(0)^j)_{rc} = 1` iff `c = r + j`. -/
theorem jordanBlock_zero_pow_complex (K j : ℕ) :
    (jordanBlock K (0 : ℂ)) ^ j =
      Matrix.of fun r c : Fin K => if (c : ℕ) = r + j then 1 else 0 := by
  induction j with
  | zero =>
    ext r c
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ j ih =>
    ext r c
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [of_apply, jordanBlock, ite_mul, one_mul, zero_mul]
    have : ∀ t : Fin K, (if (t : ℕ) = r + j then
        (if t = c then (0 : ℂ) else if (c : ℕ) = t + 1 then 1 else 0) else 0) =
        if (t : ℕ) = r + j then (if (c : ℕ) = r + j + 1 then 1 else 0) else 0 := by
      intro t
      split_ifs <;> first | rfl | (exfalso; simp_all [Fin.ext_iff])
    rw [Finset.sum_congr rfl fun t _ => this t, sum_ite_val_eq_dite]
    split_ifs <;> first | rfl | omega

/-- Helper (no book label, l04:thm:jordan): `J_K(a)^j` factors as in
    `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`
through `Fin r`, `r = K - j` if `a = 0` and `r = K` otherwise. -/
theorem exists_factor_jordanBlock_pow (K j : ℕ) (a : ℂ) :
    ∃ (E : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ)
      (F : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (G : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (H : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ),
      jordanBlock K a ^ j = E * F ∧ G * jordanBlock K a ^ j * H = 1 := by
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    subst ha
    rw [jordanBlock_zero_pow_complex]
    refine ⟨Matrix.of fun r t => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun t c => if (c : ℕ) = t + j then 1 else 0,
      Matrix.of fun t r => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun c t => if (c : ℕ) = t + j then 1 else 0, ?_, ?_⟩
    · ext r c
      rw [Matrix.mul_apply]
      simp only [of_apply, ite_mul, one_mul, zero_mul]
      have : ∀ t : Fin (K - j), (if (r : ℕ) = t then
          (if (c : ℕ) = t + j then (1 : ℂ) else 0) else 0) =
          if (t : ℕ) = r then (if (c : ℕ) = r + j then 1 else 0) else 0 := by
        intro t
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [Finset.sum_congr rfl fun t _ => this t, sum_ite_val_eq_dite]
      split_ifs <;> first | rfl | omega
    · ext t t'
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
      have h1 : ∀ c : Fin K, (∑ r : Fin K, if (r : ℕ) = t then
          (if (c : ℕ) = r + j then (1 : ℂ) else 0) else 0) =
          if (c : ℕ) = t + j then 1 else 0 := by
        intro c
        rw [sum_ite_val_eq_dite, dite_eq_left (by omega)]
      simp only [h1, ite_mul, one_mul, zero_mul]
      rw [sum_ite_val_eq_dite, Matrix.one_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
      omega
  · rw [ite_eq_right ha]
    have hdet : IsUnit (jordanBlock K a ^ j).det := by
      rw [det_pow, det_of_isUpperTriangular]
      · simp [jordanBlock, ha]
      · intro r c hrc
        simp only [jordanBlock, of_apply]
        rw [ite_eq_right (by rintro rfl; exact lt_irrefl _ hrc), ite_eq_right (by
          intro h; have : (r : ℕ) < c := by omega
          exact absurd hrc (not_lt.2 (Fin.le_iff_val_le_val.2 this.le)))]
    refine ⟨jordanBlock K a ^ j, 1, (jordanBlock K a ^ j)⁻¹, 1, (mul_one _).symm, ?_⟩
    rw [mul_one, nonsing_inv_mul _ hdet]

/-- Helper (no book label, l04:thm:jordan): `J_K(a) - cI = J_K(a - c)`. -/
theorem jordanBlock_sub_smul_one (K : ℕ) (a c : ℂ) :
    jordanBlock K a - c • (1 : Matrix (Fin K) (Fin K) ℂ) = jordanBlock K (a - c) := by
  ext r t
  simp only [jordanBlock, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
      smul_eq_mul]
  split_ifs <;> simp_all

/-- Helper (no book label, l04:thm:jordan): `(J - cI)^j` is the block diagonal matrix of the
`J_{k b}(μ b - c)^j`, reindexed. -/
theorem jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n)
    (c : ℂ) (j : ℕ) :
    (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^
        j =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h)) (finSigmaFinEquiv.trans (finCongr h))
        (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c) ^ j) := by
  have e1 : jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) - c • (1 : Matrix (Fin n) (Fin
      n) ℂ) =
      reindexAlgEquiv ℂ ℂ (finSigmaFinEquiv.trans (finCongr h))
        (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c)) := by
    simp_rw [← jordanBlock_sub_smul_one]
    have : (fun b => jordanBlock (k b) (μ b) - c • (1 : Matrix (Fin (k b)) (Fin (k b)) ℂ)) =
        (fun b => jordanBlock (k b) (μ b)) - c • 1 := rfl
    rw [this, blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one, map_sub, map_smul,
      map_one]
    rfl
  rw [e1, ← map_pow, ← blockDiagonal'_pow]
  rfl

/-- Helper (no book label, l04:thm:jordan): rank of a block diagonal matrix whose blocks factor
through `Fin (r b)` as in `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`. -/
theorem rank_blockDiagonal'_of_factor {q : ℕ} (k r : Fin q → ℕ)
    (S : ∀ b, Matrix (Fin (k b)) (Fin (k b)) ℂ)
    (hS : ∀ b, ∃ (E : Matrix (Fin (k b)) (Fin (r b)) ℂ) (F : Matrix (Fin (r b)) (Fin (k b)) ℂ)
      (G : Matrix (Fin (r b)) (Fin (k b)) ℂ) (H : Matrix (Fin (k b)) (Fin (r b)) ℂ),
      S b = E * F ∧ G * S b * H = 1) :
    (Matrix.blockDiagonal' S).rank = ∑ b, r b := by
  choose E F G H hEF hGH using hS
  rw [rank_eq_card_of_eq_mul_of_mul_mul_eq_one (Matrix.blockDiagonal' S) (Matrix.blockDiagonal' E)
    (Matrix.blockDiagonal' F) (Matrix.blockDiagonal' G) (Matrix.blockDiagonal' H)]
  · simp
  · rw [← blockDiagonal'_mul]
    exact congrArg _ (funext hEF)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext hGH)

/-- Helper (no book label, l04:thm:jordan): `rank (J - cI)^j = ∑_b r_b`, where a block with
eigenvalue `c` of size `k_b` contributes `k_b - j` and any other block contributes `k_b`. -/
theorem rank_jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (c : ℂ) (j : ℕ) :
    ((jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) - c • (1 : Matrix (Fin n) (Fin n) ℂ))
        ^ j).rank =
      ∑ b, if μ b = c then k b - j else k b := by
  rw [jordanMatrix_sub_smul_one_pow, rank_reindex,
    rank_blockDiagonal'_of_factor k (fun b => if μ b - c = 0 then k b - j else k b)]
  · simp [sub_eq_zero]
  · exact fun b => exists_factor_jordanBlock_pow (k b) j (μ b - c)

/-- Helper (no book label, l04:thm:jordan): for `j ≥ 1`, the number of blocks of `J` with
eigenvalue `c` and size `≥ j` plus `rank (J - cI)^j` is `rank (J - cI)^{j-1}`. -/
theorem card_jordanBlocks_add_rank_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (c : ℂ) (j : ℕ) (hj : 1 ≤ j) :
    (Finset.univ.filter fun b => μ b = c ∧ j ≤ k b).card +
        ((jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) - c • (1 : Matrix (Fin n) (Fin n)
            ℂ)) ^ j).rank =
      ((jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) - c • (1 : Matrix (Fin n) (Fin n)
          ℂ)) ^ (j - 1)).rank := by
  rw [rank_jordanMatrix_sub_smul_one_pow, rank_jordanMatrix_sub_smul_one_pow, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all <;> omega

/-- Helper (no book label, l04:thm:jordan): similarity preserves `rank (· - cI)^j`. -/
theorem rank_sub_smul_one_pow_of_conj (A M J : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : M⁻¹ * A * M = J) (c : ℂ) (j : ℕ) :
    ((J - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
      ((A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank := by
  have hconj : ∀ i : ℕ, (J - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ i =
      M⁻¹ * (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ i * M := by
    intro i
    induction i with
    | zero => simp [nonsing_inv_mul _ hM]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ, ← hJ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hM]
  rw [hconj, rank_mul_eq_left_of_isUnit_det _ _ hM,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hM)]

/-- Helper (no book label, l04:thm:jordan): `geoMult A μ + rank (A - μI) = n` (rank–nullity). -/
theorem geoMult_add_rank_sub_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    geoMult A μ + (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = n := by
  rw [geoMult, Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l04:thm:jordan): the block counts (i) and (iii) of a Jordan form
`M⁻¹AM = J` whose block `b` has eigenvalue `lam (ev b)`, `lam` injective. -/
theorem card_jordanBlocks_of_conj (A M : Matrix (Fin n) (Fin n) ℂ) {s q : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
    (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hJ : M⁻¹ * A * M = jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)))
        (i : Fin s) :
    (Finset.univ.filter fun b => ev b = i).card = geoMult A (lam i) ∧
      ∀ j : ℕ, 1 ≤ j →
        (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
          ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  have hiii : ∀ j : ℕ, 1 ≤ j →
      (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
          ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
        ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
    intro j hj
    have h1 := card_jordanBlocks_add_rank_pow (fun b => lam (ev b)) k h (lam i) j hj
    rw [rank_sub_smul_one_pow_of_conj A M _ hM hJ, rank_sub_smul_one_pow_of_conj A M _ hM hJ] at h1
    simpa only [hlam.eq_iff] using h1
  refine ⟨?_, hiii⟩
  have h1 := hiii 1 le_rfl
  have hf : (Finset.univ.filter fun b => ev b = i ∧ 1 ≤ k b) =
      Finset.univ.filter fun b => ev b = i :=
    Finset.filter_congr fun b _ => and_iff_left (hk b)
  rw [hf, pow_one, Nat.sub_self, pow_zero, rank_one, Fintype.card_fin] at h1
  have h2 := geoMult_add_rank_sub_smul_one A (lam i)
  omega

/-- Helper (no book label, l04:thm:jordan): the block index of `finSigmaFinEquiv` is monotone. -/
theorem monotone_finSigmaFinEquiv_symm_fst {s : ℕ} (p : Fin s → ℕ) :
    Monotone fun b : Fin (∑ i, p i) => (finSigmaFinEquiv.symm b).1 := by
  intro b b' hbb'
  by_contra hlt
  rw [not_le] at hlt
  set f : ℕ → ℕ := fun i => if h : i < s then p ⟨i, h⟩ else 0 with hf
  have hpart : ∀ (a : ℕ) (ha : a ≤ s),
      ∑ i : Fin a, p (Fin.castLE ha i) = ∑ i ∈ Finset.range a, f i := by
    intro a ha
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, dite_eq_left (lt_of_lt_of_le i.2 ha)]
    rfl
  have key : ∀ x x' : (Σ i : Fin s, Fin (p i)), x'.1 < x.1 →
      (finSigmaFinEquiv x' : ℕ) < finSigmaFinEquiv x := by
    intro x x' hx
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hpart, hpart]
    have h2 : (x'.2 : ℕ) < f x'.1 := by simp only [hf, dite_eq_left x'.1.2]; exact x'.2.2
    have h3 : ∑ i ∈ Finset.range (x'.1 + 1), f i ≤ ∑ i ∈ Finset.range x.1, f i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [Finset.sum_range_succ] at h3
    omega
  have := key (finSigmaFinEquiv.symm b) (finSigmaFinEquiv.symm b') hlt
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact absurd hbb' (not_le.2 this)

/-- Helper (no book label, l04:thm:jordan): a nilpotent restriction `N` of `A - μI` to a submodule
gives Jordan chains `N^{K-1}w, …, Nw, w`. -/
theorem isJordanChain_of_nilpotent_restrict (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (N : W →ₗ[ℂ] W)
    (hN : ∀ y : W, ((N y : W) : Fin n → ℂ) = (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y)
    (w : W) (K : ℕ) (hK : 1 ≤ K) (h0 : (N ^ K) w = 0) (h1 : (N ^ (K - 1)) w ≠ 0) :
    IsJordanChain A μ (fun j : Fin K => (((N ^ (K - 1 - j)) w : W) : Fin n → ℂ)) := by
  have step : ∀ m : ℕ, (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (((N ^ m) w : W) : Fin n → ℂ) =
      (((N ^ (m + 1)) w : W) : Fin n → ℂ) := by
    intro m
    rw [← hN, pow_succ', mul_apply_eq_comp]
  refine ⟨by omega, fun j hj => ⟨?_, ?_⟩, fun j j' hj => ?_⟩
  · simp only [hj, Nat.sub_zero, ne_eq, Submodule.coe_eq_zero]
    exact h1
  · rw [step, hj, Nat.sub_zero, Nat.sub_add_cancel hK, h0]
    rfl
  · rw [step]
    congr 3
    have := j'.2
    omega

/-- Helper (no book label, l04:thm:jordan): Jordan chains `X b` of lengths `k b` (eigenvalues
`μ b`) whose vectors span `ℂⁿ` (`∑ k b = n`) are the columns of an invertible `M` with
`M⁻¹AM = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))`. -/
private theorem exists_jordanMatrix_conj_of_chains (A : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin
    q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (X : Fin q → ℕ → Fin n → ℂ)
    (hX : ∀ b, IsJordanChain A (μ b) (fun j : Fin (k b) => X b j))
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun y : (Σ b, Fin (k b)) => X y.1 y.2)) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧
      (∀ b, IsJordanChain A (μ b) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) ∧ A = M * jordanMatrix μ
          k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ := by
  let e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => X (e.symm c).1 (e.symm c).2 r
  have hMe : ∀ y r, M r (e y) = X y.1 y.2 r := by
    intro y r
    simp only [M, of_apply]
    rw [Equiv.symm_apply_apply]
  have hli : LinearIndependent ℂ M.col := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have : M.col = (fun y : (Σ b, Fin (k b)) => X y.1 y.2) ∘ e.symm := rfl
      rw [this, EquivLike.range_comp]
      exact hspan
    · simp
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (linearIndependent_col_iff_isUnit.1 hli)
  have hAM : A * M = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) := by
    ext r c
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective c
    have hc := congrFun (congrFun (hX b).mul_eq_mul_jordanBlock r) j
    simp only [Matrix.mul_apply, of_apply] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hMe]
    rw [hc, ← e.sum_comp]
    simp only [hMe]
    rw [Fintype.sum_sigma, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply, hb']
    · simp
  refine ⟨M, hdet, fun b => ?_, ?_, ?_⟩
  · have : (fun (j : Fin (k b)) r => M r (jordanIdx k h b j)) = fun j : Fin (k b) => X b j := by
      funext j r
      exact hMe ⟨b, j⟩ r
    rw [this]
    exact hX b
  · rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [← hAM, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- `l04:thm:jordan` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`. There is an invertible
`M` whose columns are Jordan chains of `A` with `A = MJM⁻¹`,
`J = M⁻¹AM = diag(J^{(1)}, …, J^{(s)})`,
`J^{(i)}` collecting the Jordan blocks of `λᵢ`. For each `λᵢ`: (i) the number of blocks is
`rᵢ`; (ii) the block sizes add up to `mᵢ`; (iii) for every `k ≥ 1`, the number of blocks of size
`≥ k` is `rank (A - λᵢI)^{k-1} - rank (A - λᵢI)^k`.
DECISION: the blocks are `b = 0, …, q-1` with sizes `k b ≥ 1` and eigenvalues `lam (ev b)`;
`ev` monotone puts the blocks of `λ₁` first, then those of `λ₂`, … (the grouping `J^{(i)}`);
`J = jordanMatrix`; the columns of `M` at the positions of block `b` (`jordanIdx`) form a Jordan
chain for `lam (ev b)`. (iii) is stated additively (`#blocks + rank Nᵏ = rank N^{k-1}`), avoiding
truncated subtraction. Uniqueness is `jordan_form_unique`. A book theorem; proved here. -/
private theorem jordan_form (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∃ (q : ℕ) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
      (M : Matrix (Fin n) (Fin n) ℂ),
      Monotone ev ∧ (∀ b, 0 < k b) ∧ IsUnit M.det ∧
      (∀ b, IsJordanChain A (lam (ev b)) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)) ∧
      A = M * jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ ∧
      ∀ i : Fin s,
        (Finset.univ.filter fun b => ev b = i).card = geoMult A (lam i) ∧
        ∑ b ∈ Finset.univ.filter (fun b => ev b = i), k b = algMult A (lam i) ∧
        ∀ j : ℕ, 1 ≤ j →
          (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
              ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  classical
  obtain ⟨-, -, hdim, huniq⟩ :=
    gen_eigenspace_decomposition A lam hlam hσ
  -- the nilpotent parts `N i = (A - λᵢI)|_{Gᵢ}`
  have hinv : ∀ i, ∀ y ∈ genEigenspace A (lam i),
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin y ∈ genEigenspace A (lam i) := by
    intro i y hy
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    rw [mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
  let N : ∀ i, genEigenspace A (lam i) →ₗ[ℂ] genEigenspace A (lam i) := fun i =>
    (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin.restrict (hinv i)
  have hN : ∀ i (y : genEigenspace A (lam i)), ((N i y : genEigenspace A (lam i)) : Fin n → ℂ) =
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y := fun i y => rfl
  have hNpow : ∀ i (m : ℕ) (y : genEigenspace A (lam i)),
      (((N i ^ m) y : genEigenspace A (lam i)) : Fin n → ℂ) =
        ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ y := by
    intro i m y
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, hN, ih, mulVec_mulVec, ← pow_succ']
  have hnil : ∀ i, N i ^ (n + 1) = 0 := by
    intro i
    ext y
    have hy := y.2
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy
    rw [hNpow, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
    rfl
  have hcb := fun i => nilpotent_chain_basis (N i) (n + 1) (by omega)
    (hnil i)
  choose p w kk hprop hli hsp using hcb
  -- dimension count
  have hfr : ∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = ∑ t, kk i t := by
    intro i
    have := finrank_span_eq_card (hli i)
    rw [hsp i, finrank_top] at this
    rw [this, Fintype.card_sigma]
    simp
  have htot : ∑ i, ∑ t, kk i t = n := by
    let L : (∀ i, genEigenspace A (lam i)) →ₗ[ℂ] (Fin n → ℂ) :=
      ∑ i, (genEigenspace A (lam i)).subtype ∘ₗ LinearMap.proj i
    have hL : ∀ y, L y = ∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ) := by
      intro y
      simp [L]
    have hbij : Function.Bijective L := by
      constructor
      · intro y y' hyy
        rw [hL, hL] at hyy
        obtain ⟨z, -, hz⟩ := huniq (∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ))
        have e1 := hz (fun i => y i) ⟨fun i => (y i).2, rfl⟩
        have e2 := hz (fun i => y' i) ⟨fun i => (y' i).2, hyy.symm⟩
        funext i
        exact Subtype.ext (congrFun (e1.trans e2.symm) i)
      · intro x
        obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
        exact ⟨fun i => ⟨z i, hz i⟩, by rw [hL]; exact hsum⟩
    have := (LinearEquiv.ofBijective L hbij).finrank_eq
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
    simp_rw [hfr] at this
    exact this
  -- the blocks
  let σ : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) := finSigmaFinEquiv
  let ev : Fin (∑ i, p i) → Fin s := fun b => (σ.symm b).1
  let kb : Fin (∑ i, p i) → ℕ := fun b => kk (σ.symm b).1 (σ.symm b).2
  have h : ∑ b, kb b = n := by
    rw [← htot]
    exact (σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => kk x.1 x.2)).trans
      (Fintype.sum_sigma _)
  let V : (Σ i, Fin (p i)) → ℕ → Fin n → ℂ := fun x j =>
    (((N x.1 ^ (kk x.1 x.2 - 1 - j)) (w x.1 x.2) : genEigenspace A (lam x.1)) : Fin n → ℂ)
  have hchain : ∀ b, IsJordanChain A (lam (ev b)) (fun j : Fin (kb b) => V (σ.symm b) j) :=
    fun b => isJordanChain_of_nilpotent_restrict A _ _ (N (σ.symm b).1) (hN _) _ _
      (hprop _ _).1 (hprop _ _).2.1 (hprop _ _).2.2
  have hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
    intro x _
    obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hWi : genEigenspace A (lam i) ≤ Submodule.span ℂ
        (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
      rw [← Submodule.map_subtype_top (genEigenspace A (lam i)), ← hsp i, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
      have hkb : kb (σ ⟨i, t⟩) = kk i t := by
        simp only [kb]
        rw [Equiv.symm_apply_apply]
      refine ⟨⟨σ ⟨i, t⟩, ⟨j, by rw [hkb]; exact j.2⟩⟩, ?_⟩
      simp only [V]
      rw [Equiv.symm_apply_apply]
      rfl
    exact hWi (hz i)
  obtain ⟨M, hdet, hMch, hJ, hA⟩ :=
    exists_jordanMatrix_conj_of_chains A (fun b => lam (ev b)) kb h (fun b j => V (σ.symm b) j)
        hchain hspan
  have hkpos : ∀ b, 0 < kb b := fun b => (hprop _ _).1
  refine ⟨∑ i, p i, ev, kb, h, M, monotone_finSigmaFinEquiv_symm_fst p, hkpos, hdet, hMch,
    hJ, hA, fun i => ?_⟩
  obtain ⟨hi, hiii⟩ := card_jordanBlocks_of_conj A M lam hlam ev kb h hkpos hdet hJ i
  refine ⟨hi, ?_, hiii⟩
  rw [← hdim i, hfr i, Finset.sum_filter]
  rw [σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => if x.1 = i then kk x.1 x.2 else 0),
    Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

/-- Helper (no book label): the Jordan form of a complex matrix in George's block layout,
`A = M J M⁻¹` with `J = jordanMatrix (λ ∘ ev) k (finSigmaFinEquiv.trans (finCongr h))`, the block
eigenvalues taken from an injective listing `λ` of the spectrum. -/
theorem exists_eq_mul_jordanMatrix_mul_inv (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ}
    (lam : Fin s → ℂ) (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∃ (q : ℕ) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
      (M : Matrix (Fin n) (Fin n) ℂ), IsUnit M.det ∧
      A = M * jordanMatrix (fun b => lam (ev b)) k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ := by
  obtain ⟨q, ev, k, h, M, -, -, hM, -, -, hA, -⟩ := jordan_form A lam hlam hσ
  exact ⟨q, ev, k, h, M, hM, hA⟩

/-! ## From `Foundations/MatrixFunction.lean` -/

/-- The partial sum `p_N(A) = ∑_{k=0}^{N} cₖ Aᵏ` of the matrix power series with coefficients `c`,
for a real or complex square matrix `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "def:matPartialSum"
  (title := "Partial sums of a matrix power series")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $c_0, c_1, \dots \in
    \mathbb{K}$, and let $A$ be a square matrix over $\mathbb{K}$. The \emph{$N$-th partial sum} of
    the power series $\sum_k c_k A^k$ is
    \[
    p_N(A) = \sum_{k=0}^{N} c_k A^k .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)]
def matPartialSum {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) (N : ℕ) : Matrix ι ι 𝕂 :=
  ∑ k ∈ Finset.range (N + 1), c k • A ^ k

/-- `f(A)` is defined, for `f(x) = ∑ cₖ xᵏ`: the partial sums `p_N(A)` converge entrywise as
`N → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "def:isMatFunDefined"
  (title := "f(A) is defined")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $c_0, c_1, \dots \in
    \mathbb{K}$, let $f(x) = \sum_k c_k x^k$, and let $A$ be a square matrix over $\mathbb{K}$. We
    say that \emph{$f(A)$ is defined}, or that \emph{the series for $f(A)$ converges}, if the
    partial sums $p_N(A) = \sum_{k=0}^{N} c_k A^k$ (\cref{def:matPartialSum}) converge entrywise
    as $N \to \infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)]
def IsMatFunDefined {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) : Prop :=
  ∃ F, Tendsto (matPartialSum c A) atTop (𝓝 F)

/-- The matrix function `f(A) = lim_{N → ∞} p_N(A) = ∑_{k=0}^∞ cₖ Aᵏ` of `f(x) = ∑ cₖ xᵏ`.
Meaningful only when `f(A)` is defined (`IsMatFunDefined c A`); otherwise its value is
unspecified.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "def:matFun"
  (title := "Function of a matrix")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $c_0, c_1, \dots \in
    \mathbb{K}$, let $f(x) = \sum_k c_k x^k$, and let $A$ be a square matrix over $\mathbb{K}$. If
    $f(A)$ is defined (\cref{def:isMatFunDefined}), we set
    \[
    f(A) = \lim_{N\to\infty} p_N(A) = \sum_{k=0}^\infty c_k A^k ,
    \]
    the limit of the partial sums (\cref{def:matPartialSum}). If $f(A)$ is not defined, $f(A)$
    denotes an unspecified matrix.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)]
noncomputable def matFun {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) : Matrix ι ι 𝕂 :=
  limUnder atTop (matPartialSum c A)

/-- The radius of convergence `r ∈ [0, ∞]` of the scalar power series `∑ cₖ xᵏ`. This is to become
an `abbrev` for Mathlib's `(FormalMultilinearSeries.ofScalars 𝕂 c).radius`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "def:powRadius"
  (title := "Radius of convergence")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $c_0, c_1, \dots \in
    \mathbb{K}$. The \emph{radius of convergence} of the power series $\sum_k c_k x^k$ is
    \[
    r = \sup \Bigl\{ \rho \ge 0 : \sup_k |c_k|\,\rho^k < \infty \Bigr\} \in [0, \infty].
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)]
noncomputable abbrev powRadius {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) : ENNReal :=
  (FormalMultilinearSeries.ofScalars 𝕂 c).radius

/-- The scalar function `f(x) = ∑_{k=0}^∞ cₖ xᵏ`, with value `0` where the series is not summable,
so it is meaningful only for `|x| < powRadius c`. This is to become an `abbrev` for the Mathlib
sum `∑' k, c k * x ^ k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "def:powSeriesFun"
  (title := "Sum of a power series")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $c_0, c_1, \dots \in
    \mathbb{K}$. For $x \in \mathbb{K}$,
    \[
    f(x) = \sum_{k=0}^\infty c_k x^k
    \]
    when the series is summable, and $f(x) = 0$ otherwise. Inside the radius of convergence
    (\cref{def:powRadius}), $|x| < r$, the series converges absolutely.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)]
noncomputable abbrev powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (x : 𝕂) : 𝕂 :=
  ∑' k, c k * x ^ k

/-- Helper (no book label, l06:pro:fprops): for upper triangular `A`, `Aᵏ` is upper triangular. -/
theorem upper_triangular_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : ∀ i j : ι, j < i → A i j = 0) (k : ℕ) :
    (∀ i j : ι, j < i → (A ^ k) i j = 0) ∧ ∀ i, (A ^ k) i i = A i i ^ k := by
  have hT : A.BlockTriangular id := fun i j h => hA i j h
  refine ⟨fun i j h => hT.pow k h, fun i => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hT.pow k h, zero_mul]
      · rw [hA l i h, mul_zero]
    · simp

/-- Helper (no book label, l06:pro:polyalgebra, l06:pro:fprops): a linear combination of powers
of an upper triangular `A` is upper triangular with diagonal `∑ aₖ aᵢᵢᵏ`. -/
theorem upper_triangular_sum_smul_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι]
    {A : Matrix ι ι R} (hA : ∀ i j : ι, j < i → A i j = 0) (s : Finset ℕ) (a : ℕ → R) :
    (∀ i j : ι, j < i → (∑ k ∈ s, a k • A ^ k) i j = 0) ∧
    ∀ i, (∑ k ∈ s, a k • A ^ k) i i = ∑ k ∈ s, a k * A i i ^ k := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · simp [Matrix.sum_apply, (upper_triangular_pow hA _).1 i j h]
  · simp [Matrix.sum_apply, (upper_triangular_pow hA _).2 i]

/-- `l06:pro:polyalgebra` `(p + q)(A) = p(A) + q(A)`, `(pq)(A) = p(A)q(A) = q(A)p(A)`; `p(A)`
commutes with `A` and `q(A)`; `p(Aᵀ) = p(A)ᵀ`; for upper triangular `A`, `p(A)` is upper
triangular with diagonal `p(aᵢᵢ)`.
DECISION: real coefficients (the book's `A` is real). -/
private theorem poly_algebra (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A (q + r) = Polynomial.aeval A q + Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A q * Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval A q * A = A * Polynomial.aeval A q ∧
    Polynomial.aeval A q * Polynomial.aeval A r = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ ∧
    ((∀ i j : Fin n, j < i → A i j = 0) →
      (∀ i j : Fin n, j < i → (Polynomial.aeval A q) i j = 0) ∧
      ∀ i, (Polynomial.aeval A q) i i = q.eval (A i i)) := by
  have hqr := ((Commute.all q r).map (Polynomial.aeval A)).eq
  refine ⟨map_add _ _ _, map_mul _ _ _, by rw [map_mul, hqr], ?_, hqr, ?_, fun hU => ?_⟩
  · simpa using ((Commute.all q Polynomial.X).map (Polynomial.aeval A)).eq
  · simp [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_pow]
  · rw [Polynomial.aeval_eq_sum_range]
    refine ⟨(upper_triangular_sum_smul_pow hU _ _).1, fun i => ?_⟩
    rw [(upper_triangular_sum_smul_pow hU _ _).2 i, Polynomial.eval_eq_sum_range]

/-- Helper (no book label, l06:def:function): matrix convergence is entrywise convergence. -/
theorem matrix_tendsto_iff_tendsto_apply {𝕂 ι : Type*} [RCLike 𝕂] {F : ℕ → Matrix ι ι 𝕂}
    {L : Matrix ι ι 𝕂} :
    Tendsto F atTop (𝓝 L) ↔ ∀ i j, Tendsto (fun N => F N i j) atTop (𝓝 (L i j)) := by
  exact tendsto_pi_nhds.trans (forall_congr' fun i => tendsto_pi_nhds)

/-- Helper (no book label, l06:def:function): if `f(A)` is defined, the partial sums converge to
`matFun c A`. -/
theorem tendsto_matPartialSum_matFun {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ →
    𝕂}
    {A : Matrix ι ι 𝕂} (hA : IsMatFunDefined c A) :
    Tendsto (matPartialSum c A) atTop (𝓝 (matFun c A)) :=
  tendsto_nhds_limUnder hA

/-- `l06:def:function` For `f(x) = ∑ cₖxᵏ` with radius `r > 0` and `A` real or complex, `f(A)` is
defined if the partial sums `p_N(A) = ∑_{k≤N} cₖAᵏ` converge entrywise, and then
`f(A) = lim p_N(A)`; the coefficients are `cₖ = f^{(k)}(0)/k!`.
DECISION: scalars `𝕂 = ℝ` or `ℂ` (`RCLike`); `f` is its coefficient sequence. -/
private theorem function_spec {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (hr : 0 < powRadius c)
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    (∀ N, matPartialSum c A N = ∑ k ∈ Finset.range (N + 1), c k • A ^ k) ∧
    (IsMatFunDefined c A ↔ ∃ F : Matrix (Fin n) (Fin n) 𝕂,
      ∀ i j, Tendsto (fun N => matPartialSum c A N i j) atTop (𝓝 (F i j))) ∧
    (IsMatFunDefined c A → Tendsto (matPartialSum c A) atTop (𝓝 (matFun c A))) ∧
    ∀ k, c k = iteratedDeriv k (powSeriesFun c) 0 / (k.factorial : 𝕂) := by
  refine ⟨fun _ => rfl, exists_congr fun _ => matrix_tendsto_iff_tendsto_apply,
      tendsto_matPartialSum_matFun, ?_⟩
  have hp := (FormalMultilinearSeries.ofScalars 𝕂 c).hasFPowerSeriesOnBall hr
  have hsum : (FormalMultilinearSeries.ofScalars 𝕂 c).sum = powSeriesFun c := by
    funext x
    simp [FormalMultilinearSeries.sum, powSeriesFun, mul_comm]
  rw [hsum] at hp
  have h2 := hp.analyticAt.hasFPowerSeriesAt
  have h3 := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries h2
  have h4 := FormalMultilinearSeries.ofScalars_series_injective 𝕂 𝕂 h3
  exact fun k => congrFun h4 k

/-- Helper (no book label, l06:def:function): a limit of the partial sums is `f(A)`. -/
theorem matFun_eq_of_tendsto {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ → 𝕂}
    {A F : Matrix ι ι 𝕂} (h : Tendsto (matPartialSum c A) atTop (𝓝 F)) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  ⟨⟨F, h⟩, h.limUnder_eq⟩

/-- Helper (no book label, l06:thm:similar): a continuous map carrying partial sums to partial
sums carries `f(A)` to `f(B)`. -/
theorem matFun_map_of_continuous {𝕂 𝕂' ι ι' : Type*} [RCLike 𝕂] [RCLike 𝕂'] [Fintype ι] [DecidableEq
    ι]
    [Fintype ι'] [DecidableEq ι'] {c : ℕ → 𝕂} {c' : ℕ → 𝕂'} {A : Matrix ι ι 𝕂}
    {B : Matrix ι' ι' 𝕂'} (f : Matrix ι ι 𝕂 → Matrix ι' ι' 𝕂') (hf : Continuous f)
    (h : ∀ N, f (matPartialSum c A N) = matPartialSum c' B N) (hA : IsMatFunDefined c A) :
    IsMatFunDefined c' B ∧ matFun c' B = f (matFun c A) := by
  apply matFun_eq_of_tendsto
  have := (hf.tendsto _).comp (tendsto_matPartialSum_matFun hA)
  exact this.congr fun N => h N

/-- Helper (no book label, l06:def:function): `complexify` commutes with the partial sums. -/
theorem complexify_matPartialSum (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    complexify (matPartialSum c A N) = matPartialSum (fun k => (c k : ℂ)) (complexify A) N := by
  have hpow : ∀ k, (A.map fun x : ℝ => (x : ℂ)) ^ k = (A ^ k).map fun x : ℝ => (x : ℂ) :=
    fun k => (map_pow (Complex.ofRealHom.mapMatrix (m := Fin n)) A k).symm
  ext i j
  simp [matPartialSum, hpow, Matrix.sum_apply, complexify]

/-- `l06:def:function` (part: real and complex) For a real `A` and real coefficients `cₖ`, `f(A)` is
defined iff the same series is defined for `A` viewed as a complex matrix, and then the two agree:
`complexify (f(A)) = f(complexify A)`. So the statements for complex `A` cover real `A`. -/
private theorem matFun_real_complex (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsMatFunDefined c A ↔ IsMatFunDefined (fun k => (c k : ℂ)) (complexify A)) ∧
    (IsMatFunDefined c A → complexify (matFun c A) = matFun (fun k => (c k : ℂ)) (complexify A)) :=
        by
  have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => complexify X :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hc' : Continuous fun X : Matrix (Fin n) (Fin n) ℂ => X.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have hre : ∀ N, (matPartialSum (fun k => (c k : ℂ)) (complexify A) N).map Complex.re =
      matPartialSum c A N := fun N => by
    rw [← complexify_matPartialSum]
    ext i j
    simp [complexify]
  exact ⟨⟨fun h => (matFun_map_of_continuous _ hc (complexify_matPartialSum c A) h).1,
    fun h => (matFun_map_of_continuous (fun X => X.map Complex.re) hc' hre h).1⟩,
    fun h => (matFun_map_of_continuous _ hc (complexify_matPartialSum c A) h).2.symm⟩

/-- Helper (no book label, l06:pro:convergence): an entry is bounded by the Euclidean operator
norm. -/
theorem norm_apply_le_opNorm_toEuclideanCLM {𝕂 : Type*} [RCLike 𝕂] (B : Matrix (Fin n) (Fin n) 𝕂) (i
    j : Fin n) :
    ‖B i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) B‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := 𝕂) B).le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  rw [Matrix.ofLp_toEuclideanCLM]
  simp

/-- Helper (no book label, l06:pro:convergence): if `‖A‖₂ < r` (Euclidean operator norm), every
entry of `∑ cₖAᵏ` converges absolutely and `f(A)` is defined. -/
theorem isMatFunDefined_of_opNorm_lt_powRadius {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin
    n) (Fin n) 𝕂)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A‖₊ : ENNReal) < powRadius c) :
    (∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖) ∧ IsMatFunDefined c A := by
  have hs := FormalMultilinearSeries.summable_norm_mul_pow
    (FormalMultilinearSeries.ofScalars 𝕂 c) hA
  simp only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at hs
  have hb : ∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖ := by
    intro i j
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    gcongr
    rcases k with _ | k
    · rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    · calc ‖(A ^ (k + 1)) i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) (A ^ (k + 1))‖ :=
            norm_apply_le_opNorm_toEuclideanCLM _ i j
        _ = ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A ^ (k + 1)‖ := by rw [map_pow]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A‖ ^ (k + 1) := norm_pow_le' _ k.succ_pos
  refine ⟨hb, of fun i j => ∑' k, (c k • A ^ k) i j, matrix_tendsto_iff_tendsto_apply.2 fun i j =>
      ?_⟩
  refine ((hb i j).of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun N => ?_
  simp [matPartialSum, Matrix.sum_apply]

/-- Helper (no book label, l06:pro:convergence): the Euclidean operator norm of a real matrix is
at most `matNorm2`. -/
theorem opNorm_toEuclideanCLM_le_matNorm2 (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ matNorm2 A := by
  have hnorm : ∀ y : Fin n → ℝ, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt (y ⬝ᵥ y) := fun y => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  have hratio : ∀ y : Fin n → ℝ, Real.sqrt ((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) / Real.sqrt (y ⬝ᵥ y) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := fun y => by
    rw [← hnorm, ← hnorm]
    have := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).ratio_le_opNorm (WithLp.toLp 2 y)
    simpa [Matrix.toEuclideanCLM_toLp] using this
  have hbdd : BddAbove (Set.range fun x : {x : Fin n → ℝ // x ≠ 0} =>
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) :=
    ⟨_, Set.forall_mem_range.2 fun x => hratio x.1⟩
  have hnn : 0 ≤ matNorm2 A :=
    Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx' : WithLp.ofLp x ≠ 0 := fun h => hx (by simpa using congrArg (WithLp.toLp 2) h)
  have hle := le_ciSup hbdd ⟨WithLp.ofLp x, hx'⟩
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e1 : ‖x‖ = Real.sqrt (WithLp.ofLp x ⬝ᵥ WithLp.ofLp x) := by
    rw [← hnorm]
  have e2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ =
      Real.sqrt ((A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)) := by
    rw [← hnorm]; rfl
  rw [← e1, ← e2] at hle
  rw [div_le_iff₀ hpos] at hle
  exact hle

/-- `l06:pro:convergence` (part: real) If `‖A‖₂ < r`, every entry of `∑ cₖAᵏ` converges
absolutely, so `f(A)` is defined.
DECISION: real `A` and coefficients, `‖A‖₂` the approved `matNorm2`. -/
private theorem convergence (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ENNReal.ofReal (matNorm2 A) < powRadius c) :
    (∀ i j, Summable fun k => |(c k • A ^ k) i j|) ∧ IsMatFunDefined c A := by
  have h : (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ : ENNReal) < powRadius c := by
    refine lt_of_le_of_lt ?_ hA
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (opNorm_toEuclideanCLM_le_matNorm2 A)
  simpa only [Real.norm_eq_abs] using isMatFunDefined_of_opNorm_lt_powRadius c A h

/-- `l06:pro:convergence` (part: complex) The same for a complex `A`, with `‖A‖₂` the operator norm
on `ℂⁿ` with the Euclidean norm (a real `A` with complex coefficients is `complexify A`).
DECISION: `‖A‖₂` is `‖Matrix.toEuclideanCLM A‖`. -/
private theorem convergence_complex (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖₊ : ENNReal) < powRadius c) :
    (∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖) ∧ IsMatFunDefined c A :=
  isMatFunDefined_of_opNorm_lt_powRadius c A hA

/-- Helper (no book label, l06:pro:convergence): coefficients bounded by `1/k!` give an infinite
radius. -/
theorem powRadius_eq_top_of_le_inv_factorial {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (h : ∀ k, ‖c k‖ ≤ ((k.factorial : ℝ))⁻¹) : powRadius c = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial r)
  rw [FormalMultilinearSeries.ofScalars_norm, div_eq_mul_inv, mul_comm]
  gcongr
  exact h k

/-- `l06:pro:convergence` (part: r = ∞) If `r = ∞`, as for `eˣ`, `sin x`, `cos x`, `f(A)` is defined
for every square `A`. -/
private theorem convergence_entire {𝕂 : Type*} [RCLike 𝕂] :
    (∀ c : ℕ → 𝕂, powRadius c = ⊤ → ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) 𝕂),
      IsMatFunDefined c A) ∧
    powRadius (fun k : ℕ => ((k.factorial : 𝕂))⁻¹) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) = ⊤ := by
  refine ⟨fun c hc k A => (isMatFunDefined_of_opNorm_lt_powRadius c A (by rw [hc]; exact
      ENNReal.coe_lt_top)).2,
    ?_, powRadius_eq_top_of_le_inv_factorial _ fun k => ?_, powRadius_eq_top_of_le_inv_factorial _
        fun k => ?_⟩
  · unfold powRadius
    rw [← NormedSpace.expSeries_eq_ofScalars]
    exact NormedSpace.expSeries_radius_eq_top 𝕂 𝕂
  · split_ifs <;> simp [norm_div]
  · split_ifs <;> simp [norm_div]

/-- Helper (no book label, l06:def:expm): a sum of the series `∑ cₖAᵏ` is `f(A)`. -/
theorem matFun_eq_of_hasSum {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ → 𝕂}
    {A F : Matrix ι ι 𝕂} (h : HasSum (fun k => c k • A ^ k) F) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  matFun_eq_of_tendsto (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- `l06:def:expm` `e^A = ∑ Aᵏ/k!`, `sin A = ∑ (-1)ᵏA^{2k+1}/(2k+1)!`, `cos A = ∑ (-1)ᵏA^{2k}/(2k)!`
for real or complex `A`; all three series converge, and they are `f(A)` for `f = exp, sin, cos`.
DECISION: `e^A` is Mathlib's `NormedSpace.exp A` (the approved `expm A t` is `exp (t • A)`). -/
private theorem expm_spec {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    HasSum (fun k => ((k.factorial : 𝕂))⁻¹ • A ^ k) (NormedSpace.exp A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)) (matCos A) ∧
    IsMatFunDefined (fun k => ((k.factorial : 𝕂))⁻¹) A ∧
    matFun (fun k => ((k.factorial : 𝕂))⁻¹) A = NormedSpace.exp A ∧
    IsMatFunDefined (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A ∧
    matFun (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A = matSin A ∧
    IsMatFunDefined (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A ∧
    matFun (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A = matCos A := by
  have hexp : HasSum (fun k => ((k.factorial : 𝕂))⁻¹ • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) A
  have hE := NormedSpace.norm_expSeries_summable' (𝕂 := 𝕂) A
  have hsin : HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) := by
    refine (Summable.of_norm_bounded (hE.comp_injective
      (fun a b h => by simp only at h; omega : Function.Injective fun k : ℕ => 2 * k + 1))
      fun k => ?_).hasSum
    simp [norm_smul, norm_div]
  have hcos : HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k))
      (matCos A) := by
    refine (Summable.of_norm_bounded (hE.comp_injective
      (fun a b h => by simp only at h; omega : Function.Injective fun k : ℕ => 2 * k))
      fun k => ?_).hasSum
    simp [norm_smul, norm_div]
  have hsin' : HasSum (fun k => (if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) • A ^ k)
      (matSin A) := by
    have h := HasSum.even_add_odd
      (f := fun k => (if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) • A ^ k)
      (m := 0) (m' := matSin A) ?_ ?_
    · simpa using h
    · simp
    · convert hsin using 2 with k
      have hk : (2 * k + 1) / 2 = k := by omega
      simp [hk]
  have hcos' : HasSum (fun k => (if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) • A ^ k)
      (matCos A) := by
    have h := HasSum.even_add_odd
      (f := fun k => (if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) • A ^ k)
      (m := matCos A) (m' := 0) ?_ ?_
    · simpa using h
    · convert hcos using 2 with k
      have hk : 2 * k / 2 = k := by omega
      simp [hk]
    · simp
  obtain ⟨e1, e2⟩ := matFun_eq_of_hasSum hexp
  obtain ⟨s1, s2⟩ := matFun_eq_of_hasSum hsin'
  obtain ⟨c1, c2⟩ := matFun_eq_of_hasSum hcos'
  exact ⟨hexp, hsin, hcos, e1, e2, s1, s2, c1, c2⟩

/-- Helper (no book label, l06:pro:fprops): inside the disc of convergence the scalar series
converges to `powSeriesFun c x`. -/
theorem hasSum_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {x : 𝕂}
    (hx : (‖x‖₊ : ENNReal) < powRadius c) :
    HasSum (fun k => c k * x ^ k) (powSeriesFun c x) := by
  have h := FormalMultilinearSeries.summable_norm_mul_pow
    (FormalMultilinearSeries.ofScalars 𝕂 c) hx
  simp only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at h
  have h2 : Summable fun k => ‖c k * x ^ k‖ := by
    simpa only [norm_mul, norm_pow] using h
  exact h2.of_norm.hasSum

/-- Helper (no book label, l06:pro:fprops): the scalar partial sums `∑_{k ≤ N} cₖxᵏ` converge to
`powSeriesFun c x` inside the disc of convergence. -/
theorem tendsto_partialSum_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {x : 𝕂}
    (hx : (‖x‖₊ : ENNReal) < powRadius c) :
    Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), c k * x ^ k) atTop
      (𝓝 (powSeriesFun c x)) :=
  (hasSum_powSeriesFun c hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- `l06:pro:fprops` If `f(A)` is defined: (i) `f(A)` commutes with `A` and with every defined
`g(A)`; (ii) `f(Aᵀ) = f(A)ᵀ`; (iii) `Ax = λx`, `x ≠ 0`, `|λ| < r` give `f(A)x = f(λ)x`;
(iv) for upper triangular `A` with each `|aᵢᵢ| < r`, `f(A)` is upper triangular with diagonal
`f(aᵢᵢ)`.
DECISION: `𝕂 = ℝ` or `ℂ` (complex eigenvalues of a real `A` via `complexify A`); (ii) includes that
`f(Aᵀ)` is defined. -/
private theorem fprops {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A * A = A * matFun c A ∧
    (∀ d : ℕ → 𝕂, IsMatFunDefined d A → matFun c A * matFun d A = matFun d A * matFun c A) ∧
    IsMatFunDefined c Aᵀ ∧ matFun c Aᵀ = (matFun c A)ᵀ ∧
    (∀ (x : Fin n → 𝕂) (μ : 𝕂), x ≠ 0 → A *ᵥ x = μ • x → (‖μ‖₊ : ENNReal) < powRadius c →
      matFun c A *ᵥ x = powSeriesFun c μ • x) ∧
    ((∀ i j : Fin n, j < i → A i j = 0) → (∀ i, (‖A i i‖₊ : ENNReal) < powRadius c) →
      (∀ i j : Fin n, j < i → matFun c A i j = 0) ∧
      ∀ i, matFun c A i i = powSeriesFun c (A i i)) := by
  have hT := tendsto_matPartialSum_matFun hA
  have hcomm : ∀ (d : ℕ → 𝕂) N M, Commute (matPartialSum c A N) (matPartialSum d A M) :=
    fun d N M => Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
      ((Commute.pow_pow_self A k l).smul_left _).smul_right _
  have hcommA : ∀ N, Commute (matPartialSum c A N) A := fun N =>
    Commute.sum_left _ _ _ fun k _ => (Commute.pow_left (Commute.refl A) k).smul_left _
  have htr : ∀ N, (matPartialSum c A N)ᵀ = matPartialSum c Aᵀ N := fun N => by
    simp [matPartialSum, transpose_sum, transpose_pow]
  have htr' := matFun_map_of_continuous transpose continuous_id.matrix_transpose htr hA
  refine ⟨?_, ?_, htr'.1, htr'.2, ?_, ?_⟩
  · exact tendsto_nhds_unique (hT.mul_const A)
      ((hT.const_mul A).congr fun N => (hcommA N).eq.symm)
  · intro d hd
    have hTd := tendsto_matPartialSum_matFun hd
    have h1 : ∀ M, matFun c A * matPartialSum d A M = matPartialSum d A M * matFun c A :=
      fun M => tendsto_nhds_unique (hT.mul_const _)
        ((hT.const_mul _).congr fun N => (hcomm d N M).eq.symm)
    exact tendsto_nhds_unique (hTd.const_mul _) ((hTd.mul_const _).congr fun M => (h1 M).symm)
  · intro x μ _ hx hμ
    have hpow : ∀ k, A ^ k *ᵥ x = μ ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mulVec_mulVec, hx, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have hN : ∀ N, matPartialSum c A N *ᵥ x = (∑ k ∈ Finset.range (N + 1), c k * μ ^ k) • x := by
      intro N
      simp [matPartialSum, sum_mulVec, smul_mulVec, hpow, Finset.sum_smul, smul_smul]
    have h1 : Tendsto (fun N => matPartialSum c A N *ᵥ x) atTop (𝓝 (matFun c A *ᵥ x)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hT
    exact tendsto_nhds_unique h1
      (((tendsto_partialSum_powSeriesFun c hμ).smul_const x).congr fun N => (hN N).symm)
  · intro hU hd
    have hE := matrix_tendsto_iff_tendsto_apply.1 hT
    exact ⟨fun i j hij => tendsto_nhds_unique (hE i j) (tendsto_const_nhds.congr fun N =>
        ((upper_triangular_sum_smul_pow hU _ c).1 i j hij).symm),
      fun i => tendsto_nhds_unique (hE i i) ((tendsto_partialSum_powSeriesFun c (hd i)).congr fun
          N =>
        ((upper_triangular_sum_smul_pow hU _ c).2 i).symm)⟩

/-- Helper (no book label, l06:thm:similar): conjugation commutes with powers. -/
theorem conj_pow_of_mul_eq_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P Q X : Matrix ι ι R) (hQP : Q * P = 1) (k : ℕ) :
    (P * X * Q) ^ k = P * X ^ k * Q := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  induction k with
  | zero => simpa using hPQ.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * X ^ k * Q * (P * X * Q) = P * X ^ k * (Q * P) * X * Q := by noncomm_ring
      _ = P * (X ^ k * X) * Q := by rw [hQP]; noncomm_ring

/-- Helper (no book label, l06:thm:similar): conjugation commutes with the partial sums. -/
theorem matPartialSum_conj {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (P Q X : Matrix ι ι 𝕂) (hQP : Q * P = 1) (N : ℕ) :
    matPartialSum c (P * X * Q) N = P * matPartialSum c X N * Q := by
  simp only [matPartialSum, conj_pow_of_mul_eq_one P Q X hQP, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- `l06:thm:similar` If `A₂ = MA₁M⁻¹` with `M` invertible, `f(A₂)` is defined iff `f(A₁)` is, and
then `f(A₂) = Mf(A₁)M⁻¹`. -/
private theorem fun_similar {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A₁ A₂ M : Matrix (Fin n) (Fin n) 𝕂)
    (hM : IsUnit M.det) (hA : A₂ = M * A₁ * M⁻¹) :
    (IsMatFunDefined c A₂ ↔ IsMatFunDefined c A₁) ∧
    (IsMatFunDefined c A₁ → matFun c A₂ = M * matFun c A₁ * M⁻¹) := by
  have hc : Continuous fun X : Matrix (Fin n) (Fin n) 𝕂 => M * X * M⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hc' : Continuous fun X : Matrix (Fin n) (Fin n) 𝕂 => M⁻¹ * X * M :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h12 : ∀ N, M * matPartialSum c A₁ N * M⁻¹ = matPartialSum c A₂ N := fun N => by
    rw [hA, matPartialSum_conj c M M⁻¹ A₁ (nonsing_inv_mul M hM)]
  have hA' : A₁ = M⁻¹ * A₂ * M := by
    rw [hA, ← mul_assoc, ← mul_assoc, nonsing_inv_mul M hM, one_mul, mul_assoc,
      nonsing_inv_mul M hM, mul_one]
  have h21 : ∀ N, M⁻¹ * matPartialSum c A₂ N * M = matPartialSum c A₁ N := fun N => by
    rw [hA', matPartialSum_conj c M⁻¹ M A₂ (mul_nonsing_inv M hM)]
  exact ⟨⟨fun h => (matFun_map_of_continuous _ hc' h21 h).1, fun h => (matFun_map_of_continuous _ hc
      h12 h).1⟩,
    fun h => (matFun_map_of_continuous _ hc h12 h).2⟩

/-- `l06:lem:blockdiag` For `A = diag(A₁, …, A_q)` with square blocks, `f(A)` is defined iff each
`f(Aᵢ)` is, and then `f(A) = diag(f(A₁), …, f(A_q))`.
DECISION: the block-diagonal matrix is `Matrix.blockDiagonal'`, indexed by `Σ b, Fin (k b)`. -/
private theorem fun_blockdiag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} {k : Fin q → ℕ}
    (A : (b : Fin q) → Matrix (Fin (k b)) (Fin (k b)) 𝕂) :
    (IsMatFunDefined c (blockDiagonal' A) ↔ ∀ b, IsMatFunDefined c (A b)) ∧
    ((∀ b, IsMatFunDefined c (A b)) →
      matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b)) := by
  have hpS : ∀ N, blockDiagonal' (fun b => matPartialSum c (A b) N) =
      matPartialSum c (blockDiagonal' A) N := fun N => by
    simp only [matPartialSum, ← blockDiagonal'_pow, ← blockDiagonal'_smul]
    rw [show (fun b => ∑ k ∈ Finset.range (N + 1), c k • A b ^ k) =
        ∑ k ∈ Finset.range (N + 1), c k • A ^ k from by ext b : 1; simp [Finset.sum_apply]]
    exact map_sum (blockDiagonal'AddMonoidHom _ _ _) _ _
  have hback : (∀ b, IsMatFunDefined c (A b)) → IsMatFunDefined c (blockDiagonal' A) ∧
      matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b) := fun h => by
    apply matFun_eq_of_tendsto
    have hT : Tendsto (fun N b => matPartialSum c (A b) N) atTop
        (𝓝 fun b => matFun c (A b)) := tendsto_pi_nhds.2 fun b => tendsto_matPartialSum_matFun (h b)
    exact ((continuous_id.matrix_blockDiagonal').tendsto _).comp hT |>.congr hpS
  refine ⟨⟨fun h b => ?_, fun h => (hback h).1⟩, fun h => (hback h).2⟩
  refine (matFun_map_of_continuous (fun X => X.submatrix (Sigma.mk b) (Sigma.mk b))
    (continuous_id.matrix_submatrix _ _) (fun N => ?_) h).1
  rw [← hpS]
  ext i j
  simp [blockDiagonal'_apply_eq]

/-- `l06:thm:diag` If `A = MΛM⁻¹`, `Λ = diag(λᵢ)`, and `|λᵢ| < r` for all `i`, then `f(A)` is
defined and `f(A) = Mf(Λ)M⁻¹ = M diag(f(λᵢ)) M⁻¹`.
DECISION: `M` invertible (the book writes `M⁻¹`). -/
private theorem fun_diag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A M : Matrix (Fin n) (Fin n) 𝕂)
    (d : Fin n → 𝕂) (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹)
    (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (diagonal d) * M⁻¹ ∧
    matFun c A = M * diagonal (fun i => powSeriesFun c (d i)) * M⁻¹ := by
  have hdiag : ∀ N, matPartialSum c (diagonal d) N =
      diagonal fun i => ∑ k ∈ Finset.range (N + 1), c k * d i ^ k := by
    intro N
    ext i j
    rcases eq_or_ne i j with rfl | hij <;>
      simp [matPartialSum, Matrix.sum_apply, diagonal_pow, diagonal_apply_ne, *]
  have hT : Tendsto (matPartialSum c (diagonal d)) atTop
      (𝓝 (diagonal fun i => powSeriesFun c (d i))) :=
    (((continuous_id.matrix_diagonal).tendsto _).comp
      (tendsto_pi_nhds.2 fun i => tendsto_partialSum_powSeriesFun c (hr i))).congr fun N => (hdiag
          N).symm
  obtain ⟨hdef, heq⟩ := matFun_eq_of_tendsto hT
  obtain ⟨h1, h2⟩ := fun_similar c (diagonal d) A M hM hA
  exact ⟨h1.2 hdef, h2 hdef, by rw [h2 hdef, heq]⟩

/-- Helper (no book label, l06:cor:powers): a polynomial of degree `< n` evaluated at `A` is
`∑_{i<n} qᵢAⁱ`. -/
theorem aeval_matrix_eq_sum_of_degree_lt {K : Type*} [CommRing K] [Nontrivial K]
    (A : Matrix (Fin n) (Fin n) K) (q : Polynomial K) (hq : q.degree < n) :
    Polynomial.aeval A q = ∑ i ∈ Finset.range n, q.coeff i • A ^ i := by
  by_cases h0 : q = 0
  · subst h0; simp
  have : q.natDegree < n := by
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hq
  rw [Polynomial.aeval_eq_sum_range' this]

/-- Helper (no book label, l06:cor:powers): `∑_{i<n} aᵢAⁱ ∈ span{I, …, A^{n-1}}`. -/
theorem sum_smul_pow_mem_span_pow {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (a : ℕ → K) :
    ∑ i ∈ Finset.range n, a i • A ^ i ∈
      Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

/-- Helper (no book label, l06:cor:powers): a polynomial of degree `< n` evaluated at `A` lies in
`span{I, …, A^{n-1}}`. -/
theorem aeval_mem_span_pow_of_degree_lt {K : Type*} [CommRing K] [Nontrivial K]
    (A : Matrix (Fin n) (Fin n) K) (q : Polynomial K) (hq : q.degree < n) :
    Polynomial.aeval A q ∈ Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  rw [aeval_matrix_eq_sum_of_degree_lt A q hq]
  exact sum_smul_pow_mem_span_pow A _

/-- `l06:cor:powers` `Aᵖ ∈ span{I, A, …, A^{n-1}}` for every `p ≥ 0`; if `A` is invertible,
`A⁻¹ ∈ span{I, …, A^{n-1}}`, `a₀ = (-1)ⁿ det A` and
`A⁻¹ = -(1/a₀)(A^{n-1} + a_{n-1}A^{n-2} + ⋯ + a₁I)`.
DECISION: `aᵢ = χ_A.coeff i`, `a_n = 1`, so the bracket is `∑_{i<n} a_{i+1}Aⁱ`. -/
private theorem cayley_powers (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ k : ℕ, A ^ k ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ))) ∧
    (IsUnit A.det →
      A⁻¹ ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
      A.charpoly.coeff 0 = (-1) ^ n * A.det ∧
      A⁻¹ = -(A.charpoly.coeff 0)⁻¹ •
        ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i) := by
  have hmon := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := by simp
  have hc0 : A.charpoly.coeff 0 = (-1) ^ n * A.det := by
    rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨fun k => ?_, fun hA => ?_⟩
  · rw [pow_eq_aeval_mod_charpoly]
    refine aeval_mem_span_pow_of_degree_lt A _ ?_
    have := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hmon
    rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
  have ha0 : A.charpoly.coeff 0 ≠ 0 := by
    rw [hc0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.ne_zero
  have hinv : A⁻¹ = -(A.charpoly.coeff 0)⁻¹ •
      ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i := by
    refine inv_eq_right_inv ?_
    have hCH := aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ'] at hCH
    rw [mul_smul_comm, Finset.mul_sum]
    have : ∑ i ∈ Finset.range n, A * (A.charpoly.coeff (i + 1) • A ^ i) =
        ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, pow_succ']
    rw [this, eq_neg_of_add_eq_zero_left hCH, pow_zero, smul_neg, neg_smul, neg_neg,
      smul_smul, inv_mul_cancel₀ ha0, one_smul]
  exact ⟨hinv ▸ Submodule.smul_mem _ _ (sum_smul_pow_mem_span_pow A _), hc0, hinv⟩

/-- Helper (no book label, l06:lem:hermite): a polynomial of degree `< ∑ mᵢ` whose derivatives of
order `< mᵢ` vanish at distinct points `λᵢ` is zero. -/
theorem eq_zero_of_degree_lt_of_iterate_derivative_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    {s : ℕ} (lam : Fin s → K)
    (hlam : Function.Injective lam) (mult : Fin s → ℕ) (q : Polynomial K)
    (hq : q.degree < ∑ i, mult i)
    (h0 : ∀ i, ∀ l < mult i, (Polynomial.derivative^[l] q).eval (lam i) = 0) : q = 0 := by
  by_contra hq0
  have hdvd : ∀ i ∈ Finset.univ, (Polynomial.X - Polynomial.C (lam i)) ^ mult i ∣ q := by
    intro i _
    rw [← Polynomial.le_rootMultiplicity_iff hq0]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [h]; exact Nat.zero_le _
    · have := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (t := lam i)
        (n := mult i - 1) hq0).mpr fun l hl => h0 i l (by omega)
      omega
  have hcop : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).Pairwise
      (Function.onFun IsCoprime fun i => (Polynomial.X - Polynomial.C (lam i)) ^ mult i) := by
    intro i _ j _ hij
    exact ((Polynomial.pairwise_coprime_X_sub_C hlam) hij).pow
  have hP := Finset.prod_dvd_of_coprime hcop hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hP hq0
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _]
    at hdeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt] at hq
  omega

/-- Hermite interpolation: for distinct `λ₁, …, λ_s`, positive `m₁, …, m_s` with `∑ mᵢ = n` and
any values `v_{i,l}`, there is a unique polynomial `p` of degree at most `n - 1` with
`p⁽ˡ⁾(λᵢ) = v_{i,l}` for `l < mᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 6.2. -/
@[blueprint "thm:hermite"
  (title := "Hermite interpolation")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. Let $\lambda_1, \dots,
    \lambda_s \in \mathbb{K}$ be distinct and $m_1, \dots, m_s$ positive integers with $\sum_i m_i
    = n$. For any prescribed values $v_{i,l} \in \mathbb{K}$, $i = 1, \dots, s$, $l = 0, \dots,
    m_i - 1$, there exists a unique polynomial $p \in \mathbb{K}[\lambda]$ of degree at most $n -
    1$ with
    \[
    p^{(l)}(\lambda_i) = v_{i,l}, \qquad i = 1, \dots, s,\quad l = 0, \dots, m_i - 1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.), Lemma
    6.2.
  -/)
  (proof := /-- \emph{Uniqueness.} If $p$ and $q$ both qualify, $d = p - q$ has degree at most
    $n - 1$ and $d^{(l)}(\lambda_i) = 0$ for $l < m_i$, so $(\lambda - \lambda_i)^{m_i}$ divides
    $d$ for each $i$. These factors are pairwise coprime, so their product, of degree $n$, divides
    $d$, forcing $d = 0$.

    \emph{Existence.} The linear map $L$ sending a polynomial of degree at most $n - 1$ to the
    list of its $n$ values $p^{(l)}(\lambda_i)$ is injective by uniqueness, and goes between
    spaces of the same dimension $n$, so it is surjective. -/)]
theorem hermite {𝕂 : Type*} [RCLike 𝕂] {s : ℕ} (lam : Fin s → 𝕂)
    (hlam : Function.Injective lam) (mult : Fin s → ℕ) (hm : ∀ i, 0 < mult i)
    (hn : ∑ i, mult i = n) (v : (i : Fin s) → Fin (mult i) → 𝕂) :
    ∃! q : Polynomial 𝕂, q.degree < n ∧
      ∀ i (l : Fin (mult i)), (Polynomial.derivative^[l] q).eval (lam i) = v i l := by
  -- `hm` (positive multiplicities) is not needed: a zero multiplicity imposes no condition
  have _ := hm
  -- the evaluation map on polynomials of degree `< n`
  let Φ : Polynomial.degreeLT 𝕂 n →ₗ[𝕂] ((Σ i, Fin (mult i)) → 𝕂) :=
    LinearMap.pi fun x => Polynomial.leval (lam x.1) ∘ₗ
      (Polynomial.derivative ^ (x.2 : ℕ)) ∘ₗ (Polynomial.degreeLT 𝕂 n).subtype
  have hΦ : ∀ (q : Polynomial.degreeLT 𝕂 n) (x : Σ i, Fin (mult i)),
      Φ q x = (Polynomial.derivative^[x.2] (q : Polynomial 𝕂)).eval (lam x.1) := by
    intro q x
    simp [Φ, pow_apply_eq_iterate]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have hq' := (Polynomial.mem_degreeLT).mp q.2
    refine Subtype.ext (eq_zero_of_degree_lt_of_iterate_derivative_eval_eq_zero lam hlam mult _ (hn
        ▸ hq') fun i l hl => ?_)
    rw [← hΦ q ⟨i, ⟨l, hl⟩⟩, hq]
    rfl
  have hdim : Module.finrank 𝕂 (Polynomial.degreeLT 𝕂 n) =
      Module.finrank 𝕂 ((Σ i, Fin (mult i)) → 𝕂) := by
    rw [(Polynomial.degreeLTEquiv 𝕂 n).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp [hn]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨q, hq⟩ := hsurj fun x => v x.1 x.2
  refine ⟨q, ⟨Polynomial.mem_degreeLT.mp q.2, fun i l => ?_⟩, ?_⟩
  · rw [← hΦ q ⟨i, l⟩, hq]
  · rintro r ⟨hr, hrv⟩
    have hrm : r ∈ Polynomial.degreeLT 𝕂 n := Polynomial.mem_degreeLT.mpr hr
    have : Φ ⟨r, hrm⟩ = Φ q := by
      rw [hq]
      funext x
      rw [hΦ]
      exact hrv x.1 x.2
    exact congrArg Subtype.val (hinj this)

/-- Helper (no book label, l06:pro:finitesum): `Aᵏ ∈ span{I, …, A^{n-1}}` over any field
(Cayley–Hamilton). -/
theorem pow_mem_span_pow_fin {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    A ^ k ∈ Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  have hmon := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := by simp
  rw [pow_eq_aeval_mod_charpoly]
  refine aeval_mem_span_pow_of_degree_lt A _ ?_
  have := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hmon
  rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this

/-- `l06:pro:finitesum` If `f(A)` is defined, `f(A) ∈ span{I, A, …, A^{n-1}}`: there are scalars
`α₀, …, α_{n-1}` (depending on `f` and `A`) with `f(A) = ∑ αᵢAⁱ`.
DECISION: `𝕂 = ℝ` or `ℂ` (the book's `A` is real; complex coefficients use `complexify A`). -/
private theorem fun_finite_sum {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A ∈ Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
    ∃ α : Fin n → 𝕂, matFun c A = ∑ i, α i • A ^ (i : ℕ) := by
  set S := Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ))
  obtain ⟨F, hF⟩ := hA
  have hm : matFun c A = F := hF.limUnder_eq
  have hmem : matFun c A ∈ S := by
    rw [hm]
    refine S.isClosed_of_finiteDimensional.mem_of_tendsto hF (Eventually.of_forall fun N => ?_)
    exact S.sum_mem fun k _ => S.smul_mem _ (pow_mem_span_pow_fin A k)
  refine ⟨hmem, ?_⟩
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp hmem
  exact ⟨α, hα.symm⟩

/-- Helper (no book label, l06:thm:jordanblock): `f = ∑ cₖxᵏ` has the power series `c` on the
ball of radius `r`. -/
theorem hasFPowerSeriesOnBall_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (hr : 0 < powRadius
    c) :
    HasFPowerSeriesOnBall (powSeriesFun c) (FormalMultilinearSeries.ofScalars 𝕂 c) 0
      (powRadius c) := by
  have h := (FormalMultilinearSeries.ofScalars 𝕂 c).hasFPowerSeriesOnBall hr
  have he : powSeriesFun c = (FormalMultilinearSeries.ofScalars 𝕂 c).sum := by
    funext x
    simp [FormalMultilinearSeries.sum, powSeriesFun, mul_comm]
  rw [he]
  exact h

/-- Helper (no book label, l06:thm:jordanblock): the Taylor coefficients of `f` at `|λ| < r`:
`f^{(l)}(λ)/l! = ∑_m C(l+m, m) c_{l+m} λᵐ`. -/
theorem hasSum_iteratedDeriv_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) (l : ℕ) :
    HasSum (fun m => (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m)
      (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) := by
  set P := FormalMultilinearSeries.ofScalars 𝕂 c
  have hr : 0 < powRadius c := pos_of_gt hμ
  have hP := hasFPowerSeriesOnBall_powSeriesFun c hr
  have hQ := hP.changeOrigin hμ
  rw [zero_add] at hQ
  have huniq := hQ.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hQ.analyticAt.hasFPowerSeriesAt
  have hrad : (‖μ‖₊ : ENNReal) < (P.changeOriginSeries l).radius :=
    hμ.trans_le (P.le_changeOriginSeries_radius l)
  have hs := (P.changeOriginSeries l).hasSum (x := μ)
    (by rw [Metric.mem_eball, edist_zero_right]; exact hrad)
  have hs2 := hs.mapL (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
  have hval : (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
      ((P.changeOriginSeries l).sum μ) =
        iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂) := by
    change P.changeOrigin μ l (fun _ => 1) = _
    rw [huniq, FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  rw [hval] at hs2
  have hterm : ∀ m, (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
      (P.changeOriginSeries l m (fun _ => μ)) =
        (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m := by
    intro m
    simp only [ContinuousMultilinearMap.apply_apply, FormalMultilinearSeries.changeOriginSeries,
      _root_.sum_apply, FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    have hx : ∀ x : {s : Finset (Fin (l + m)) // s.card = m},
        P (l + m) ((x : Finset (Fin (l + m))).piecewise (fun _ => μ) fun _ => 1) =
          c (l + m) * μ ^ m := by
      rintro ⟨s, hs⟩
      simp only [P, FormalMultilinearSeries.ofScalars, _root_.smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
      congr 1
      simp [Finset.piecewise, Finset.prod_ite_mem, hs]
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  simp only [hterm] at hs2
  exact hs2

/-- Helper (no book label, l06:thm:jordanblock): powers of the nilpotent Jordan block are shifts,
`(J_k(0)ʲ)_{rc} = 1` iff `c = r + j`. -/
theorem jordanBlock_zero_pow {R : Type*} [CommRing R] (k j : ℕ) :
    (jordanBlock k (0 : R)) ^ j =
      Matrix.of fun r c : Fin k => if (c : ℕ) = r + j then 1 else 0 := by
  induction j with
  | zero =>
    ext r c
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ j ih =>
    ext r c
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [of_apply, jordanBlock, ite_mul, one_mul, zero_mul]
    by_cases hc : (c : ℕ) = r + (j + 1)
    · rw [ite_eq_left hc, Finset.sum_eq_single ⟨r + j, by have := c.isLt; omega⟩]
      · simp [Fin.ext_iff, hc, add_assoc]
      · intro t _ ht
        rw [ite_eq_right]
        intro h
        exact ht (Fin.ext h)
      · simp
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp_all [Fin.ext_iff]; omega)

/-- Helper (no book label, l06:thm:jordanblock): `J_k(λ) = λI + J_k(0)`. -/
theorem jordanBlock_eq_smul_one_add {R : Type*} [CommRing R] (k : ℕ) (μ : R) :
    jordanBlock k μ = μ • (1 : Matrix (Fin k) (Fin k) R) + jordanBlock k 0 := by
  ext i j
  simp only [jordanBlock, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
      smul_eq_mul]
  split_ifs <;> simp_all

/-- Helper (no book label, l06:thm:jordanblock): `J_k(0)ʲ = 0` for `j ≥ k`. -/
theorem jordanBlock_zero_pow_eq_zero {R : Type*} [CommRing R] (k j : ℕ) (hj : k ≤ j) :
    (jordanBlock k (0 : R)) ^ j = 0 := by
  rw [jordanBlock_zero_pow]
  ext r c
  simp only [of_apply, Matrix.zero_apply]
  rw [ite_eq_right]
  have := c.isLt
  omega

/-- Helper (no book label, l06:thm:jordanblock): entries of `∑_{l<k} aₗ J_k(0)ˡ`, the upper
triangular Toeplitz matrix with `l`th superdiagonal `aₗ`. -/
theorem sum_smul_jordanBlock_zero_pow_apply {R : Type*} [CommRing R] (k : ℕ) (a : ℕ → R) (i j : Fin
    k) :
    (∑ l ∈ Finset.range k, a l • (jordanBlock k (0 : R)) ^ l) i j =
      if i ≤ j then a ((j : ℕ) - i) else 0 := by
  rw [Matrix.sum_apply]
  simp only [jordanBlock_zero_pow, Matrix.smul_apply, of_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with hij
  · rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [ite_eq_left]
      rw [Fin.le_iff_val_le_val] at hij
      omega
    · intro l _ hl
      rw [ite_eq_right]
      omega
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    rw [Fin.le_iff_val_le_val] at hij
    omega

/-- Helper (no book label, l06:thm:jordanblock): binomial expansion
`J_k(λ)ʲ = ∑_{l<k} C(j,l) λ^{j-l} J_k(0)ˡ`. -/
theorem jordanBlock_pow_eq_sum {R : Type*} [CommRing R] (k : ℕ) (μ : R) (j : ℕ) :
    (jordanBlock k μ) ^ j = ∑ l ∈ Finset.range k,
      ((j.choose l : R) * μ ^ (j - l)) • (jordanBlock k (0 : R)) ^ l := by
  set N := jordanBlock k (0 : R)
  have hc : Commute N (μ • (1 : Matrix (Fin k) (Fin k) R)) :=
    (Commute.one_right N).smul_right μ
  rw [jordanBlock_eq_smul_one_add, add_comm, hc.add_pow]
  set F : ℕ → Matrix (Fin k) (Fin k) R := fun l => ((j.choose l : R) * μ ^ (j - l)) • N ^ l
  have hF : ∀ l, N ^ l * (μ • (1 : Matrix (Fin k) (Fin k) R)) ^ (j - l) *
      ((j.choose l : ℕ) : Matrix (Fin k) (Fin k) R) =
      F l := by
    intro l
    rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
  have hz : ∀ l, (j < l ∨ k ≤ l) → F l = 0 := by
    rintro l (hl | hl)
    · simp [F, Nat.choose_eq_zero_of_lt hl]
    · simp [F, N, jordanBlock_zero_pow_eq_zero k l hl]
  rw [Finset.sum_congr rfl fun l _ => hF l,
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left (j + 1) k)) fun l _ hl =>
      hz l (Or.inl (by simp at hl; omega))]
  exact (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right (j + 1) k))
    fun l _ hl => hz l (Or.inr (by simpa using hl))).symm

/-- Helper (no book label, l06:def:function): if the partial sums converge to `F`, then `f(A)` is
defined and equals `F`. -/
theorem matFun_eq_of_tendsto' {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (c : ℕ → 𝕂) (A F : Matrix ι ι 𝕂) (h : Tendsto (matPartialSum c A) atTop (𝓝 F)) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  ⟨⟨F, h⟩, h.limUnder_eq⟩

/-- Helper (no book label, l06:thm:jordanblock): `∑_j cⱼ C(j,l) λ^{j-l} = f^{(l)}(λ)/l!` for
`|λ| < r`. -/
theorem hasSum_choose_iteratedDeriv_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) (l : ℕ) :
    HasSum (fun j => c j * ((j.choose l : 𝕂) * μ ^ (j - l)))
      (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) := by
  refine (hasSum_nat_add_iff' l).mp ?_
  have h0 : ∑ i ∈ Finset.range l, c i * ((i.choose l : 𝕂) * μ ^ (i - l)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  have he : (fun m => c (m + l) * (((m + l).choose l : ℕ) * μ ^ (m + l - l))) =
      fun m => (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m := by
    funext m
    rw [Nat.add_sub_cancel, add_comm m l, Nat.choose_symm_add]
    ring
  rw [he]
  exact hasSum_iteratedDeriv_powSeriesFun c μ hμ l

/-- `l06:thm:jordanblock` If `|λ| < r`, `f(J_k(λ))` is defined and
`f(J_k(λ)) = ∑_{j<k} f^{(j)}(λ)/j! Sʲ` (`S = J_k(0)`), the upper triangular Toeplitz matrix whose
`j`th superdiagonal is `f^{(j)}(λ)/j!`. -/
private theorem fun_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanBlock k μ) ∧
    matFun c (jordanBlock k μ) = ∑ j ∈ Finset.range k,
      (iteratedDeriv j (powSeriesFun c) μ / (j.factorial : 𝕂)) • jordanBlock k (0 : 𝕂) ^ j ∧
    ∀ i j : Fin k, matFun c (jordanBlock k μ) i j =
      if i ≤ j then iteratedDeriv ((j : ℕ) - i) (powSeriesFun c) μ /
        (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  have hpart : ∀ M, matPartialSum c (jordanBlock k μ) M = ∑ l ∈ Finset.range k,
      (∑ j ∈ Finset.range (M + 1), c j * ((j.choose l : 𝕂) * μ ^ (j - l))) •
        jordanBlock k (0 : 𝕂) ^ l := by
    intro M
    unfold matPartialSum
    rw [Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (jordanBlock_pow_eq_sum k μ j)]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have htend : Tendsto (matPartialSum c (jordanBlock k μ)) atTop
      (𝓝 (∑ l ∈ Finset.range k, (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) •
        jordanBlock k (0 : 𝕂) ^ l)) := by
    rw [funext hpart]
    exact tendsto_finsetSum _ fun l _ =>
      (((hasSum_choose_iteratedDeriv_powSeriesFun c μ hμ l).tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)).smul_const _
  obtain ⟨hdef, heq⟩ := matFun_eq_of_tendsto' c _ _ htend
  exact ⟨hdef, heq, fun i j => by rw [heq, sum_smul_jordanBlock_zero_pow_apply]⟩

/-- Helper (no book label, l06:thm:jordanfunction): partial sums commute with reindexing. -/
theorem matPartialSum_reindex {𝕂 ι κ : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : ℕ → 𝕂) (e : ι ≃ κ) (A : Matrix ι ι 𝕂) (N : ℕ) :
    matPartialSum c (reindex e e A) N = reindex e e (matPartialSum c A N) := by
  have h : ∀ B : Matrix ι ι 𝕂, reindex e e B = reindexAlgEquiv 𝕂 𝕂 e B := fun B => rfl
  simp only [matPartialSum, h, map_sum, map_smul, map_pow]

/-- Helper (no book label, l06:thm:jordanfunction): if `f(A)` is defined, so is `f` of a
reindexed `A`, and it is the reindexed `f(A)`. -/
theorem matFun_reindex {𝕂 ι κ : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : ℕ → 𝕂) (e : ι ≃ κ) (A : Matrix ι ι 𝕂)
    (hA : IsMatFunDefined c A) :
    IsMatFunDefined c (reindex e e A) ∧ matFun c (reindex e e A) = reindex e e (matFun c A) := by
  obtain ⟨F, hF⟩ := hA
  have hm : matFun c A = F := hF.limUnder_eq
  rw [hm]
  refine matFun_eq_of_tendsto' c _ _ ?_
  rw [funext (matPartialSum_reindex c e A)]
  exact ((continuous_id.matrix_reindex e e).tendsto F).comp hF

/-- Helper (no book label, l06:thm:jordanfunction): for a Jordan matrix whose eigenvalues lie
inside the radius, `f(J)` is defined and is the block diagonal of the `f(J_{k_b}(λ_b))`. -/
theorem matFun_jordanMatrix {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} (μ : Fin q → 𝕂)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hr : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) ∧
    matFun c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) := by
  obtain ⟨h1, h2⟩ := fun_blockdiag c (fun b => jordanBlock (k b) (μ b))
  have hb : ∀ b, IsMatFunDefined c (jordanBlock (k b) (μ b)) :=
    fun b => (fun_jordanBlock c (k b) (μ b) (hr b)).1
  have hdef := h1.mpr hb
  obtain ⟨hJ, hJeq⟩ := matFun_reindex c (finSigmaFinEquiv.trans (finCongr h)) _ hdef
  refine ⟨hJ, ?_⟩
  unfold jordanMatrix
  rw [hJeq, h2 hb]

/-- Helper (no book label, l06:thm:jordanfunction): the eigenvalue of a nonempty Jordan block of
`A = MJM⁻¹` is an eigenvalue of `A`. -/
theorem mem_spectrum_of_jordanMatrix_conj (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹) (b : Fin q) (hb : 0
        < k b) :
    μ b ∈ spectrum ℂ A := by
  set σ := finSigmaFinEquiv.trans (finCongr h)
  set e : Fin n → ℂ := Pi.single (σ ⟨b, ⟨0, hb⟩⟩) 1
  have hJe : jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) *ᵥ e = μ b • e := by
    funext r
    obtain ⟨x, rfl⟩ := σ.surjective r
    simp only [e, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
    unfold jordanMatrix
    rw [reindex_apply, submatrix_apply]
    change blockDiagonal' (fun b => jordanBlock (k b) (μ b)) (σ.symm (σ x))
      (σ.symm (σ ⟨b, ⟨0, hb⟩⟩)) = μ b * (Pi.single (σ ⟨b, ⟨0, hb⟩⟩) (1 : ℂ) : Fin n → ℂ) (σ x)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨b', i⟩
    by_cases hbb : b' = b
    · subst hbb
      rw [blockDiagonal'_apply_eq]
      by_cases hi : i = ⟨0, hb⟩
      · subst hi
        simp [jordanBlock]
      · have hne : σ ⟨b', i⟩ ≠ σ ⟨b', ⟨0, hb⟩⟩ := fun heq => hi (by
          have := σ.injective heq
          simpa using this)
        rw [Pi.single_eq_of_ne hne, mul_zero]
        simp only [jordanBlock, of_apply]
        rw [ite_eq_right hi, ite_eq_right (by simp)]
    · rw [blockDiagonal'_apply_ne _ _ _ hbb]
      have hne : σ ⟨b', i⟩ ≠ σ ⟨b, ⟨0, hb⟩⟩ := fun heq => hbb (by
        have := σ.injective heq
        exact congrArg Sigma.fst this)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hx : A *ᵥ (M *ᵥ e) = μ b • (M *ᵥ e) := by
    rw [hA, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hMinv, Matrix.mul_one,
      ← mulVec_mulVec, hJe, mulVec_smul]
  have hne : M *ᵥ e ≠ 0 := by
    intro h0
    have : M⁻¹ *ᵥ (M *ᵥ e) = e := by rw [mulVec_mulVec, hMinv, one_mulVec]
    rw [h0, mulVec_zero] at this
    have h1 : e (σ ⟨b, ⟨0, hb⟩⟩) = 1 := by simp [e]
    rw [← this] at h1
    simp at h1
  exact mem_spectrum_of_mulVec_eq_smul A hne hx

/-- `l06:thm:jordanfunction` For the Jordan decomposition `A = MJM⁻¹` (`l04:thm:jordan`) with
`|λᵢ| < r` for every eigenvalue, `f(A)` is defined, `f(A) = Mf(J)M⁻¹`, `f(J)` is the block
diagonal of the `f(J_{k}(λ))`, each given by `l06:thm:jordanblock`.
DECISION: the blocks are listed flat (`jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))`,
sizes `k b ≥ 1`); the book's
two-level `diag(f(J^{(i)}))`, `f(J^{(i)}) = diag(f(J_{k_{i,j}}(λᵢ)))` is this flat block
diagonal, reindexed to `Fin n` as in `jordanMatrix`. -/
private theorem fun_jordan (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (jordanMatrix μ k (finSigmaFinEquiv.trans
        (finCongr h))) * M⁻¹ ∧
    IsMatFunDefined c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) ∧
    matFun c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) ∧
    ∀ b, matFun c (jordanBlock (k b) (μ b)) = ∑ j ∈ Finset.range (k b),
      (iteratedDeriv j (powSeriesFun c) (μ b) / (j.factorial : ℂ)) •
        jordanBlock (k b) (0 : ℂ) ^ j := by
  have hμ : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c :=
    fun b => hr _ (mem_spectrum_of_jordanMatrix_conj A M μ k h hM hA b (hk b))
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h hμ
  obtain ⟨hs1, hs2⟩ := fun_similar c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) A M
      hM hA
  exact ⟨hs1.mpr hJ, hs2 hJ, hJ, hJeq, fun b => (fun_jordanBlock c (k b) (μ b) (hμ b)).2.1⟩

/-- `l06:thm:jordanfunction` (part: r = ∞) If `r = ∞`, `f(A)` is defined for every `A` and depends
only on the values of `f` and its first `k - 1` derivatives at each eigenvalue (`k` the largest
block size for it).
DECISION: "depends only on" is: a second `g` with `r = ∞` agreeing in these values gives
`g(A) = f(A)`; per-block conditions `j < k b` (equivalent to the largest block). -/
private theorem fun_jordan_entire (c : ℕ → ℂ) (hc : powRadius c = ⊤) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, IsMatFunDefined c A) ∧
    ∀ (c' : ℕ → ℂ), powRadius c' = ⊤ → ∀ (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
      (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n), IsUnit M.det →
      A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹ →
      (∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
        iteratedDeriv j (powSeriesFun c') (μ b)) →
      matFun c A = matFun c' A := by
  refine ⟨fun A => (convergence_entire (𝕂 := ℂ)).1 c hc n A, ?_⟩
  intro c' hc' A M q μ k h hM hA hder
  have hμ : ∀ (d : ℕ → ℂ), powRadius d = ⊤ → ∀ b, (‖μ b‖₊ : ENNReal) < powRadius d :=
    fun d hd b => hd ▸ ENNReal.coe_lt_top
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h (hμ c hc)
  obtain ⟨hJ', hJeq'⟩ := matFun_jordanMatrix c' μ k h (hμ c' hc')
  rw [(fun_similar c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) A M hM hA).2 hJ,
    (fun_similar c' (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) A M hM hA).2 hJ',
        hJeq, hJeq']
  congr 4
  funext b
  rw [(fun_jordanBlock c (k b) (μ b) (hμ c hc b)).2.1,
    (fun_jordanBlock c' (k b) (μ b) (hμ c' hc' b)).2.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hder b j (Finset.mem_range.mp hj)]

/-- Helper (no book label, l06:thm:interp): a polynomial has infinite radius. -/
theorem powRadius_coeff_eq_top {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) :
    powRadius (fun j => q.coeff j) = ⊤ :=
  FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ (q.natDegree + 1)
    fun m => FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero _
      (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper (no book label, l06:thm:interp): for a polynomial, `f(X)` is defined and is
`p(X)`. -/
theorem matFun_coeff_eq_aeval {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (q : Polynomial 𝕂) (X : Matrix ι ι 𝕂) :
    IsMatFunDefined (fun j => q.coeff j) X ∧
      matFun (fun j => q.coeff j) X = Polynomial.aeval X q := by
  refine matFun_eq_of_tendsto' _ _ _ (tendsto_atTop_of_eventually_const (i₀ := q.natDegree)
    fun N hN => ?_)
  rw [matPartialSum, Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega)]

/-- Helper (no book label, l06:thm:interp): for a polynomial, the scalar function is
evaluation. -/
theorem powSeriesFun_coeff_eq_eval {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) :
    powSeriesFun (fun j => q.coeff j) = fun x => q.eval x := by
  funext x
  rw [powSeriesFun, tsum_eq_sum (s := Finset.range (q.natDegree + 1)),
    Polynomial.eval_eq_sum_range]
  intro j hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), zero_mul]

/-- Helper (no book label, l06:thm:interp): derivatives of a polynomial function. -/
theorem iteratedDeriv_polynomial_eval {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) (l : ℕ) :
    iteratedDeriv l (fun x => q.eval x) = fun x => (Polynomial.derivative^[l] q).eval x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- Helper (no book label, l06:thm:jordanfunction): two functions whose derivatives of order
`< k_b` agree at the eigenvalue of each Jordan block of `A` give the same `f(A)`. -/
theorem matFun_eq_of_iteratedDeriv_eq_jordan (c c' : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
    (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c) (hr' : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c')
    (hder : ∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
      iteratedDeriv j (powSeriesFun c') (μ b)) :
    IsMatFunDefined c A ∧ matFun c A = matFun c' A := by
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h hr
  obtain ⟨hJ', hJeq'⟩ := matFun_jordanMatrix c' μ k h hr'
  obtain ⟨hs1, hs2⟩ := fun_similar c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) A M
      hM hA
  refine ⟨hs1.mpr hJ, ?_⟩
  rw [hs2 hJ, (fun_similar c' (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) A M hM hA).2
      hJ',
    hJeq, hJeq']
  congr 4
  funext b
  rw [(fun_jordanBlock c (k b) (μ b) (hr b)).2.1, (fun_jordanBlock c' (k b) (μ b) (hr' b)).2.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hder b j (Finset.mem_range.mp hj)]

/-- `l06:thm:interp` For real `A` with distinct eigenvalues `λᵢ` of algebraic multiplicities `mᵢ`
and `r > |λᵢ|`, the unique `p` of degree at most `n - 1` with `p^{(l)}(λᵢ) = f^{(l)}(λᵢ)`
(`l < mᵢ`) gives `f(A) = p(A) = α_{n-1}A^{n-1} + ⋯ + α₀I`.
DECISION: `f(A)` is `matFun c (complexify A)` (for real coefficients this is `complexify` of the
real `f(A)`,
`matFun_real_complex`); the theorem also states that `p` exists uniquely. -/
private theorem spectral_interp (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, ∀ l < algMult (complexify A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) ∧
    ∀ q : Polynomial ℂ, q.degree < n →
      (∀ i, ∀ l < algMult (complexify A) (lam i),
        (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) →
      IsMatFunDefined c (complexify A) ∧ matFun c (complexify A) = Polynomial.aeval (complexify A)
          q ∧
      Polynomial.aeval (complexify A) q = ∑ i ∈ Finset.range n, q.coeff i • complexify A ^ i := by
  set B := complexify A
  have hsum := sum_algMult_eq B lam hlam hspec
  have hpos : ∀ i, 0 < algMult B (lam i) := by
    intro i
    have hi : lam i ∈ spectrum ℂ B := hspec ▸ Set.mem_range_self i
    rw [mem_spectrum_iff_charpoly_eval] at hi
    exact (Polynomial.rootMultiplicity_pos B.charpoly_monic.ne_zero).mpr hi
  refine ⟨?_, ?_⟩
  · obtain ⟨q, ⟨hq1, hq2⟩, hu⟩ := hermite lam hlam (fun i => algMult B (lam i)) hpos hsum
      (fun i l => iteratedDeriv l (powSeriesFun c) (lam i))
    exact ⟨q, ⟨hq1, fun i l hl => hq2 i ⟨l, hl⟩⟩,
      fun r ⟨hr1, hr2⟩ => hu r ⟨hr1, fun i l => hr2 i l l.2⟩⟩
  · intro q hq hcond
    obtain ⟨Q, ev, k, h, M, -, -, hM, -, -, hA, hcount⟩ := jordan_form B lam hlam hspec
    have hkle : ∀ b, k b ≤ algMult B (lam (ev b)) := by
      intro b
      rw [← (hcount (ev b)).2.1]
      exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    obtain ⟨hdef, heq⟩ := matFun_eq_of_iteratedDeriv_eq_jordan c (fun j => q.coeff j) B M
      (fun b => lam (ev b)) k h hM hA (fun b => hr _)
      (fun b => by rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top)
      (fun b j hj => by
        rw [powSeriesFun_coeff_eq_eval, iteratedDeriv_polynomial_eval]
        exact (hcond (ev b) j (lt_of_lt_of_le hj (hkle b))).symm)
    exact ⟨hdef, heq.trans (matFun_coeff_eq_aeval q B).2, aeval_matrix_eq_sum_of_degree_lt B q hq⟩

/-- `l06:cor:interpdistinct` With `n` distinct eigenvalues, `f(A) = p(A)` for the unique `p` of
degree at most `n - 1` with `p(λᵢ) = f(λᵢ)`; in Lagrange form `f(A) = ∑ f(λᵢ)Pᵢ`, `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`; `Pᵢ² = Pᵢ`, `PᵢPⱼ = 0` (`i ≠ j`), `∑ Pᵢ = I`,
`∑ λᵢPᵢ = A`.
DECISION: `f` as in `l06:thm:interp` (`r > |λᵢ|`, the radius comes from the theorem); `Pᵢ` defined
without `f`. -/
private theorem spectral_interp_distinct (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, q.eval (lam i) = powSeriesFun c (lam i)) ∧
    (∀ q : Polynomial ℂ, q.degree < n → (∀ i, q.eval (lam i) = powSeriesFun c (lam i)) →
      IsMatFunDefined c (complexify A) ∧ matFun c (complexify A) = Polynomial.aeval (complexify A)
          q) ∧
    matFun c (complexify A) = ∑ i, powSeriesFun c (lam i) • P i ∧
    (∀ i, P i * P i = P i) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 ∧
    ∑ i, lam i • P i = complexify A := by
  intro ℓ P
  set B := complexify A
  -- every eigenvalue is simple
  have hsum := sum_algMult_eq B lam hlam hspec
  have hpos : ∀ i, 0 < algMult B (lam i) := by
    intro i
    have hi : lam i ∈ spectrum ℂ B := hspec ▸ Set.mem_range_self i
    rw [mem_spectrum_iff_charpoly_eval] at hi
    exact (Polynomial.rootMultiplicity_pos B.charpoly_monic.ne_zero).mpr hi
  have hm1 : ∀ i, algMult B (lam i) = 1 := by
    have h1 : ∑ i : Fin n, (1 : ℕ) = ∑ i, algMult B (lam i) := by simp [hsum]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hpos i).mp h1 i (Finset.mem_univ i)).symm
  have hcond : ∀ (d : ℕ → ℂ) (q : Polynomial ℂ),
      (∀ i, ∀ l < algMult B (lam i), (Polynomial.derivative^[l] q).eval (lam i) =
        iteratedDeriv l (powSeriesFun d) (lam i)) ↔
      ∀ i, q.eval (lam i) = powSeriesFun d (lam i) := by
    intro d q
    constructor
    · intro h i
      simpa using h i 0 (hpos i)
    · intro h i l hl
      rw [hm1] at hl
      obtain rfl : l = 0 := by omega
      simpa using h i
  -- Lagrange interpolation
  have hinj : Set.InjOn lam (Finset.univ : Finset (Fin n)) := hlam.injOn
  have hℓ : ∀ i, ℓ i = Lagrange.basis Finset.univ lam i := fun i => rfl
  have hδ : ∀ i m, (ℓ i).eval (lam m) = if i = m then 1 else 0 := by
    intro i m
    rw [hℓ]
    split_ifs with h
    · subst h
      exact Lagrange.eval_basis_self hinj (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  have hdeg : ∀ y : Fin n → ℂ, (Lagrange.interpolate Finset.univ lam y).degree < n := by
    intro y
    have := Lagrange.degree_interpolate_lt (r := y) hinj
    simpa using this
  have heval : ∀ (y : Fin n → ℂ) m, (Lagrange.interpolate Finset.univ lam y).eval (lam m) = y m :=
    fun y m => Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ m)
  have haeval : ∀ y : Fin n → ℂ,
      Polynomial.aeval B (Lagrange.interpolate Finset.univ lam y) = ∑ i, y i • P i := by
    intro y
    rw [Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, Algebra.smul_def, ← hℓ]
  have hSI := spectral_interp A lam hlam hspec c hr
  -- every polynomial evaluated at `A` is `∑ g(λᵢ)Pᵢ`
  have hpoly : ∀ g : Polynomial ℂ, Polynomial.aeval B g = ∑ i, g.eval (lam i) • P i := by
    intro g
    have hg := (spectral_interp A lam hlam hspec (fun j => g.coeff j) fun i => by
      rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top).2
      (Lagrange.interpolate Finset.univ lam fun i => g.eval (lam i)) (hdeg _)
      ((hcond _ _).mpr fun i => by rw [heval, powSeriesFun_coeff_eq_eval])
    rw [← (matFun_coeff_eq_aeval g B).2, hg.2.1, haeval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, ⟨h1, h2⟩, hu⟩ := hSI.1
    exact ⟨q, ⟨h1, (hcond c q).mp h2⟩, fun r ⟨hr1, hr2⟩ => hu r ⟨hr1, (hcond c r).mpr hr2⟩⟩
  · intro q hq hev
    have := hSI.2 q hq ((hcond c q).mpr hev)
    exact ⟨this.1, this.2.1⟩
  · have := hSI.2 _ (hdeg fun i => powSeriesFun c (lam i))
      ((hcond c _).mpr fun i => heval _ i)
    rw [this.2.1, haeval]
  · intro i
    change Polynomial.aeval B (ℓ i) * Polynomial.aeval B (ℓ i) = Polynomial.aeval B (ℓ i)
    rw [← map_mul, hpoly]
    simp only [Polynomial.eval_mul, hδ, mul_ite, mul_one, mul_zero, ite_smul, one_smul,
      zero_smul]
    simp [P]
    rfl
  · intro i j hij
    change Polynomial.aeval B (ℓ i) * Polynomial.aeval B (ℓ j) = 0
    rw [← map_mul, hpoly]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Polynomial.eval_mul, hδ, hδ]
    split_ifs with h1 h2 <;> simp_all
  · have := hpoly 1
    simpa using this.symm
  · have := hpoly Polynomial.X
    simpa using this.symm

/-- Helper (no book label, l06:thm:spectralmap): `z ∈ σ(B)` iff `z` is one of the listed
eigenvalues. -/
theorem mem_spectrum_iff_of_charpoly_eq_prod {K : Type*} [Field K] (B : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (hB : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (v i))) (z : K) :
    z ∈ spectrum K B ↔ ∃ i, v i = z := by
  rw [mem_spectrum_iff_charpoly_eval, hB, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Helper (no book label, l06:thm:spectralmap): the spectrum of a complex matrix is listed by an
injective `Fin s`-family. -/
theorem exists_injective_range_eq_spectrum (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (s : ℕ) (lam : Fin s → ℂ), Function.Injective lam ∧ Set.range lam = spectrum ℂ A := by
  classical
  set S := A.charpoly.roots.toFinset
  refine ⟨S.card, fun i => (S.equivFin.symm i : ℂ),
    Subtype.val_injective.comp S.equivFin.symm.injective, ?_⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have := (S.equivFin.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero] at this
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr this
  · intro hz
    have hS : z ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    exact ⟨S.equivFin ⟨z, hS⟩, by simp⟩

/-- Helper (no book label, l06:thm:spectralmap): if every eigenvalue of a complex `A` lies inside
the radius, `f(A)` is defined (via the Jordan form). -/
theorem isMatFunDefined_of_spectrum_lt_powRadius (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) : IsMatFunDefined c A := by
  obtain ⟨s, lam, hlam, hσ⟩ := exists_injective_range_eq_spectrum A
  obtain ⟨Q, ev, k, h, M, -, -, hM, -, -, hA, -⟩ := jordan_form A lam hlam hσ
  have hJ := (matFun_jordanMatrix c (fun b => lam (ev b)) k h
    fun b => hr _ (hσ ▸ Set.mem_range_self _)).1
  exact (fun_similar c _ A M hM hA).1.mpr hJ

/-- `l06:thm:spectralmap` If `A` (real or complex) has eigenvalues `λ₁, …, λₙ` with multiplicity
and `r > |λᵢ|`, the eigenvalues of `f(A)` with multiplicity are `f(λ₁), …, f(λₙ)`:
`χ_{f(A)}(μ) = ∏ (μ - f(λᵢ))`, `σ(f(A)) = f(σ(A))`.
Stated for complex `A`; a real `A` with real coefficients is covered by `matFun_real_complex`
(`f(complexify A) = complexify f(A)`). DECISION: the theorem includes that `f(A)` is defined. -/
private theorem spectral_mapping (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧
    (matFun c A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) ∧
    spectrum ℂ (matFun c A) = powSeriesFun c '' spectrum ℂ A := by
  have hspecA := mem_spectrum_iff_of_charpoly_eq_prod A mu hmu
  have hdef : IsMatFunDefined c A := isMatFunDefined_of_spectrum_lt_powRadius c A fun z hz => by
    obtain ⟨i, rfl⟩ := (hspecA z).mp hz
    exact hr i
  obtain ⟨U, hUU, hT, hTd⟩ := schur_triangularization_rclike n A mu hmu
  set T := Uᴴ * A * U
  have hUdet : IsUnit U.det := isUnit_det_of_left_inverse hUU
  have hUinv : U⁻¹ = Uᴴ := inv_eq_left_inv hUU
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hAT : A = U * T * U⁻¹ := by
    rw [hUinv]
    simp only [T, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  obtain ⟨hs1, hs2⟩ := fun_similar c T A U hUdet hAT
  have hTdef := hs1.mp hdef
  have hfT := (fprops c T hTdef).2.2.2.2.2 hT
    fun i => by rw [hTd]; exact hr i
  have hchar : (matFun c A).charpoly = (matFun c T).charpoly := by
    rw [hs2 hTdef, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
      nonsing_inv_mul U hUdet, Matrix.mul_one]
  have hchar' : (matFun c A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) := by
    rw [hchar, (triangular_eigenvalues (matFun c T) (Or.inl hfT.1)).1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfT.2, hTd]
  refine ⟨hdef, hchar', ?_⟩
  ext z
  rw [mem_spectrum_iff_of_charpoly_eq_prod _ _ hchar' z]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨mu i, (hspecA _).mpr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := (hspecA w).mp hw
    exact ⟨i, rfl⟩

/-- Helper (no book label, l06:cor:spectralmap): the eigenvalues of `g(A)` for a polynomial `g`
are the `g(λᵢ)`. -/
theorem charpoly_aeval_eq_prod (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (g : Polynomial ℂ) :
    (Polynomial.aeval A g).charpoly = ∏ i, (Polynomial.X - Polynomial.C (g.eval (mu i))) := by
  have h := (spectral_mapping A mu hmu (fun j => g.coeff j) fun i => by
    rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top).2.1
  rwa [(matFun_coeff_eq_aeval g A).2, powSeriesFun_coeff_eq_eval] at h

/-- Helper (no book label, l06:cor:spectralmap): an invertible matrix has `A⁻¹ = p(A)` for a
polynomial `p` with `p(z) = z⁻¹` at every eigenvalue `z`. -/
theorem exists_inv_eq_aeval {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) :
    ∃ p : Polynomial K, A⁻¹ = Polynomial.aeval A p ∧
      ∀ z, A.charpoly.eval z = 0 → p.eval z = z⁻¹ := by
  have ha₀ : A.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have := det_eq_sign_charpoly_coeff A
    rw [h0, mul_zero] at this
    exact hA.ne_zero this
  have hX := Polynomial.X_mul_divX_add A.charpoly
  refine ⟨Polynomial.C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX, ?_, fun z hz => ?_⟩
  · refine (inv_eq_right_inv ?_)
    have h1 := congrArg (Polynomial.aeval A) hX
    rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h1
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ ha₀, neg_smul, neg_neg, one_smul]
  · have h1 := congrArg (Polynomial.eval z) hX
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hz] at h1
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [zero_mul, zero_add] at h1
      exact ha₀ h1
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
    linear_combination -h1

/-- Helper (no book label, l06:cor:spectralmap): the roots of `∏ (X - vᵢ)` are the `vᵢ`. -/
theorem roots_prod_X_sub_C_fin {K : Type*} [Field K] (v : Fin n → K) :
    (∏ i, (Polynomial.X - Polynomial.C (v i))).roots = Finset.univ.val.map v := by
  have h : Multiset.map (fun i => Polynomial.X - Polynomial.C (v i)) Finset.univ.val =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Finset.univ.val.map v) := by
    rw [Multiset.map_map]
    rfl
  rw [Finset.prod_eq_multiset_prod, h, Polynomial.roots_multiset_prod_X_sub_C]

/-- `l06:cor:spectralmap` (part: (i)–(iii)) (i) the eigenvalues of `Aᵏ` are `λᵢᵏ` for `k ≥ 0`, and
for `k < 0` if `A` is invertible; (ii) those of `e^A` are `e^{λᵢ}`, `e^A` is invertible with
`(e^A)⁻¹ = e^{-A}`; (iii) `det e^A = e^{tr A}` and `tr f(A) = ∑ f(λᵢ)`.
Stated for complex `A`; a real `A` is covered by `matFun_real_complex` and `complexify`.
DECISION: in (iii) `f` as in `l06:thm:spectralmap` (`r > |λᵢ|`). -/
private theorem spectral_mapping_cor (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (∀ k : ℕ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (IsUnit A.det →
      ∀ k : ℤ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (NormedSpace.exp A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i))) ∧
    IsUnit (NormedSpace.exp A).det ∧ (NormedSpace.exp A)⁻¹ = NormedSpace.exp (-A) ∧
    (NormedSpace.exp A).det = Complex.exp A.trace ∧
    ∀ c : ℕ → ℂ, (∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) →
      (matFun c A).trace = ∑ i, powSeriesFun c (mu i) := by
  have hpow : ∀ k : ℕ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k)) := by
    intro k
    have := charpoly_aeval_eq_prod A mu hmu (Polynomial.X ^ k)
    simpa using this
  have hroot : ∀ i, A.charpoly.eval (mu i) = 0 := fun i =>
    (mem_spectrum_iff_charpoly_eval A (mu i)).mp ((mem_spectrum_iff_of_charpoly_eq_prod A mu hmu
        _).mpr ⟨i, rfl⟩)
  -- the exponential
  set ce : ℕ → ℂ := fun k => ((k.factorial : ℂ))⁻¹
  have hce : powRadius ce = ⊤ := (convergence_entire (𝕂 := ℂ)).2.1
  have hexpA : matFun ce A = NormedSpace.exp A :=
    (expm_spec (𝕂 := ℂ) A).2.2.2.2.1
  have hexpf : powSeriesFun ce = Complex.exp := by
    funext z
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    simp [powSeriesFun, ce, smul_eq_mul]
  have hSM := spectral_mapping A mu hmu ce fun i => hce ▸ ENNReal.coe_lt_top
  rw [hexpA, hexpf] at hSM
  have hexpchar := hSM.2.1
  refine ⟨hpow, ?_, hexpchar, ?_, (Matrix.exp_neg A).symm, ?_, ?_⟩
  · intro hA k
    obtain ⟨p, hp, hpz⟩ := exists_inv_eq_aeval A hA
    rcases k with m | m
    · simpa using hpow m
    · rw [zpow_negSucc, ← inv_pow', hp, ← map_pow, charpoly_aeval_eq_prod A mu hmu]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_pow, hpz _ (hroot i), zpow_negSucc, inv_pow]
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)
  · rw [det_eq_prod_roots_charpoly, hexpchar, roots_prod_X_sub_C_fin, trace_eq_sum_roots_charpoly,
      hmu,
      roots_prod_X_sub_C_fin, ← Finset.prod_eq_multiset_prod, ← Finset.sum_eq_multiset_sum,
      Complex.exp_sum]
  · intro c hc
    rw [trace_eq_sum_roots_charpoly, (spectral_mapping A mu hmu c hc).2.1, roots_prod_X_sub_C_fin,
      ← Finset.sum_eq_multiset_sum]

/-- `l06:cor:spectralmap` (part: (iv)) For real symmetric `A` and real `f` (`r > |λᵢ|`), `f(A)` is
symmetric, and positive definite iff `f(λᵢ) > 0` for all `i`.
DECISION: the (real) eigenvalues listed with multiplicity, `χ_A = ∏ (X - λᵢ)` over `ℝ`. -/
private theorem spectral_mapping_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (mu : Fin n → ℝ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℝ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A)ᵀ = matFun c A ∧ ((matFun c A).PosDef ↔ ∀ i, 0 < powSeriesFun c (mu i)) := by
  obtain ⟨U, hUU, hT, hTd⟩ := schur_triangularization_rclike n A mu hmu
  rw [conjTranspose_eq_transpose_of_trivial] at hUU hT hTd
  set T := Uᵀ * A * U
  have hUdet : IsUnit U.det := isUnit_det_of_left_inverse hUU
  have hUinv : U⁻¹ = Uᵀ := inv_eq_left_inv hUU
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hUU
  have hTsym : Tᵀ = T := by
    simp only [T, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hTdiag : T = diagonal mu := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [diagonal_apply_ne _ (ne_of_lt h), ← hTsym, transpose_apply]
      exact hT j i h
    · rw [diagonal_apply_eq, hTd]
    · rw [diagonal_apply_ne _ (ne_of_gt h)]
      exact hT i j h
  have hAeq : A = U * diagonal mu * U⁻¹ := by
    rw [← hTdiag, hUinv]
    simp only [T, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  obtain ⟨-, -, hf⟩ := fun_diag c A U mu hUdet hAeq hr
  have hsym : (matFun c A)ᵀ = matFun c A := by
    rw [hf, hUinv, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine ⟨hsym, ?_⟩
  have hchar : (matFun c A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) := by
    rw [hf, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul U hUdet,
      Matrix.mul_one, charpoly_diagonal]
  exact (definite_eigenvalue_test (matFun c A) hsym _ hchar).1

/-! ## From `Model/DT.lean` -/

/-- State of `x(t+1) = Ax(t) + Bu(t)` after `N` steps. -/
private def dtState {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → ι → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ dtState A B x₀ u t + B *ᵥ u t

/-- Helper: closed form `x_N = A^N x₀ + ∑_{k<N} A^{N-1-k} B u_k`. -/
private lemma dtState_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    dtState A B x₀ u N = (A ^ N) *ᵥ x₀ + ∑ k : Fin N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
  induction N with
  | zero => simp [dtState]
  | succ N ih =>
    rw [dtState, ih, Fin.sum_univ_castSucc, mulVec_add, mulVec_mulVec, ← pow_succ',
      mulVec_sum]
    simp only [Fin.val_castSucc, Fin.val_last, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have : ∀ k : Fin N, A ^ (N - 1 - k + 1) = A ^ (N + 1 - 1 - k) := by
      intro k; congr 1; have := k.isLt; omega
    simp only [this, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    abel

/-! ## From `Model/System.lean` -/

/-- Dictionary entry `IsLinearResponse` (book l06:def:linear; module `Model/System`): the
response map `S` (from `t₀`, inputs in the vector space `U`) satisfies the superposition principle
`𝒮(α₁x₁ + α₂x₂, α₁u₁ + α₂u₂) = α₁𝒮(x₁, u₁) + α₂𝒮(x₂, u₂)` as output signals on `[t₀, ∞)`. -/
@[blueprint "def:isLinearResponse"
  (title := "Linear system")
  (statement := /-- Let $\mathbb T$ be a time set with an order ($\mathbb Z$ or $\mathbb R$), let
    $t_0 \in \mathbb T$, let $\mathcal U$ be a subspace of input signals $u : \mathbb T \to
    \mathbb{R}^m$, and let $\mathcal S$ map an initial state $x_0 \in \mathbb{R}^n$ and an input
    signal $u$ to an output signal $\mathcal S(x_0, u) : \mathbb T \to \mathbb{R}^p$ (as in
    \cref{def:isStateResponse}). The system is \emph{linear} if the \emph{superposition
    principle}
    \[
    \mathcal S\bigl(\alpha_1 x_1 + \alpha_2 x_2,\ \alpha_1 u_1 + \alpha_2 u_2\bigr)(t)
    = \alpha_1 \mathcal S(x_1, u_1)(t) + \alpha_2 \mathcal S(x_2, u_2)(t)
    \]
    holds for all scalars $\alpha_1, \alpha_2 \in \mathbb{R}$, all initial states $x_1, x_2 \in
    \mathbb{R}^n$, all inputs $u_1, u_2 \in \mathcal U$ and all $t \ge t_0$: an identity between
    output signals on $[t_0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.2.
  -/)]
def IsLinearResponse {𝕋 : Type*} [LE 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ), ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
    S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t

/-- Dictionary entry `IsTimeInvariantResponse` (book l06:def:ti; module `Model/System`): the
response
map `S t₀ x₀ u` (initial time `t₀`) is time-invariant for initial states in `X₀` and inputs in `U`:
`𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = 𝒮(t₀, x₀, u)(t)` for every `t₀`, every shift `T` and every `t ≥ t₀`.
Time-invariant is `X₀ = U = univ`; the zero-state response is time-invariant for `X₀ = {0}`, the
zero-input response for `U = {0}`. -/
@[blueprint "def:isTimeInvariantResponse"
  (title := "Time-invariant system")
  (statement := /-- Let $\mathbb T$ be an additive group of times with an order ($\mathbb Z$ or
    $\mathbb R$), and let $\mathcal S$ map an initial time $t_0 \in \mathbb T$, an initial state
    $x_0 \in \mathbb{R}^n$ and an input signal $u : \mathbb T \to \mathbb{R}^m$ to an output signal
    $\mathcal S(t_0, x_0, u) : \mathbb T \to \mathbb{R}^p$. For a shift $T \in \mathbb T$ write
    $(\mathcal D_T u)(t) = u(t - T)$ for the delayed signal. Given a set $X_0 \subseteq
    \mathbb{R}^n$ of initial states and a set $\mathcal U$ of inputs, $\mathcal S$ is
    \emph{time-invariant} on $X_0$ and $\mathcal U$ if
    \[
    \mathcal S\bigl(t_0 + T,\ x_0,\ \mathcal D_T u\bigr)(t + T) = \mathcal S(t_0, x_0, u)(t)
    \]
    for all $t_0, T \in \mathbb T$, $x_0 \in X_0$, $u \in \mathcal U$ and $t \ge t_0$. The system
    is \emph{time-invariant} if this holds with $X_0 = \mathbb{R}^n$ and $\mathcal U$ all inputs,
    and \emph{time-varying} otherwise; its \emph{zero-state response} is time-invariant if this
    holds with $X_0 = \{0\}$ and $\mathcal U$ all inputs, and its \emph{zero-input response} if it
    holds with $X_0 = \mathbb{R}^n$ and $\mathcal U = \{0\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.4.
  -/)]
def IsTimeInvariantResponse {𝕋 : Type*} [AddCommGroup 𝕋] [LE 𝕋] (X₀ : Set (Fin n → ℝ))
    (U : Set (𝕋 → Fin m → ℝ)) (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    Prop :=
  ∀ t₀ T : 𝕋, ∀ x₀ ∈ X₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (t₀ + T) x₀ (translate T u) (t + T) = S t₀ x₀ u t

/-- Helper (no book label, l06:pro:dtresponse): a solution of `x(t+1) = Ax(t) + Bu(t)` is
`dtState A B (x 0) u`. -/
private theorem isTrajectory_eq_dtState (s : DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (hx : s.IsTrajectory u x) (t : ℕ) :
    x t = dtState s.A s.B (x 0) u t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx t, ih, dtState]; rfl

/-- Helper (no book label, l06:pro:dtresponse): the closed form of `dtState` as a sum over
`Finset.range`. -/
private theorem dtState_eq_sum_range (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    dtState A B x₀ u t =
      A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k := by
  rw [dtState_eq, Fin.sum_univ_eq_sum_range (fun k => (A ^ (t - 1 - k) * B) *ᵥ u k)]

/-- `l06:pro:dtresponse` For `x(t+1) = Ax(t) + Bu(t)`, `y = Cx`, `x(0) = x₀`: for every `t ≥ 0`,
`x(t) = Aᵗx₀ + ∑_{k<t} A^{t-1-k}Bu(k)` and `y(t) = 𝒮(x₀, u)(t) = CAᵗx₀ + ∑_{k<t} CA^{t-1-k}Bu(k)`
(empty sum zero); `x₀` and `u(0), …, u(t-1)` determine `y(t)`.
DECISION: `x` is any solution (`IsDTSolution`) with `x 0 = x₀`; it equals the approved
`dtState`. -/
private theorem dt_response (s : DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (hx : s.IsTrajectory u x) (h0 : x 0 = x₀) :
    (∀ t, x t = s.A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (s.A ^ (t - 1 - k) * s.B) *ᵥ u k) ∧
    (∀ t, s.C *ᵥ x t =
      (s.C * s.A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (s.C * s.A ^ (t - 1 - k) * s.B) *ᵥ u k) ∧
    ∀ (t : ℕ) (u' : ℕ → Fin m → ℝ) (x' : ℕ → Fin n → ℝ),
      s.IsTrajectory u' x' → x' 0 = x₀ → (∀ k < t, u' k = u k) →
        s.C *ᵥ x' t = s.C *ᵥ x t := by
  set A := s.A
  set B := s.B
  set C := s.C
  have hS : ∀ t, x t = dtState A B x₀ u t := fun t =>
    h0 ▸ isTrajectory_eq_dtState s u x hx t
  have hF : ∀ t, x t = A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k :=
    fun t => (hS t).trans (dtState_eq_sum_range A B x₀ u t)
  refine ⟨hF, fun t => ?_, fun t u' x' hx' h0' hu => ?_⟩
  · rw [hF t, mulVec_add, mulVec_mulVec, mulVec_sum]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  · have hx't := isTrajectory_eq_dtState s u' x' hx' t
    rw [h0'] at hx't
    rw [hF t, hx't, dtState_eq_sum_range]
    congr 2
    exact Finset.sum_congr rfl fun k hk => by rw [hu k (Finset.mem_range.mp hk)]

/-- `l06:pro:linearity` Linear iff additive and homogeneous (all states, inputs, scalars); then
`𝒮(0, 0) = 0`. -/
private theorem linearity {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S ↔
      (∀ x₁ x₂, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
        S (x₁ + x₂) (u₁ + u₂) t = S x₁ u₁ t + S x₂ u₂ t) ∧
      ∀ (α : ℝ) x, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (α • x) (α • u) t = α • S x u t) ∧
    (IsLinearResponse U t₀ S → ∀ t, t₀ ≤ t → S 0 0 t = 0) := by
  refine ⟨⟨fun h => ⟨fun x₁ x₂ u₁ hu₁ u₂ hu₂ t ht => ?_, fun α x u hu t ht => ?_⟩,
    fun ⟨ha, hh⟩ α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t ht => ?_⟩, fun h t ht => ?_⟩
  · simpa using h 1 1 x₁ x₂ u₁ hu₁ u₂ hu₂ t ht
  · simpa using h α 0 x 0 u hu 0 U.zero_mem t ht
  · rw [ha _ _ _ (U.smul_mem α₁ hu₁) _ (U.smul_mem α₂ hu₂) t ht, hh α₁ x₁ u₁ hu₁ t ht,
      hh α₂ x₂ u₂ hu₂ t ht]
  · simpa using h 0 0 0 0 0 U.zero_mem 0 U.zero_mem t ht

/-- `l06:thm:decomposition` If the system is linear, `𝒮_zi(x₀) = 𝒮(x₀, 0)` and `𝒮_zs(u) = 𝒮(0, u)`
are linear maps `ℝⁿ → 𝒴`, `𝒰 → 𝒴` and `𝒮(x₀, u) = 𝒮_zi(x₀) + 𝒮_zs(u)`; conversely a response
`L₁x₀ + L₂u` with `L₁`, `L₂` linear is linear.
DECISION: `𝒴` is the space of signals on `[t₀, ∞)`, `Set.Ici t₀ → Fin p → ℝ`. -/
private theorem decomposition {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S →
      (∃ L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ x₀ (t : Set.Ici t₀), L₁ x₀ t = S x₀ 0 t) ∧
      (∃ L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ (u : U) (t : Set.Ici t₀), L₂ u t = S 0 (u : 𝕋 → Fin m → ℝ) t) ∧
      ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = S x₀ 0 t + S 0 u t) ∧
    ∀ (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)) (L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)),
      (∀ x₀ (u : U) (t : Set.Ici t₀), S x₀ (u : 𝕋 → Fin m → ℝ) t = L₁ x₀ t + L₂ u t) →
        IsLinearResponse U t₀ S := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun L₁ L₂ hS => ?_⟩
  · refine ⟨{ toFun := fun x₀ t => S x₀ 0 t, map_add' := ?_, map_smul' := ?_ }, fun _ _ => rfl⟩
    · intro x y
      funext t
      simpa using h 1 1 x y 0 U.zero_mem 0 U.zero_mem t t.2
    · intro c x
      funext t
      simpa using h c 0 x 0 0 U.zero_mem 0 U.zero_mem t t.2
  · refine ⟨{ toFun := fun u t => S 0 u.1 t, map_add' := ?_, map_smul' := ?_ },
      fun _ _ => rfl⟩
    · intro u v
      funext t
      simpa using h 1 1 0 0 u u.2 v v.2 t t.2
    · intro c u
      funext t
      simpa using h c 0 0 0 u u.2 0 U.zero_mem t t.2
  · intro x₀ u hu t ht
    simpa using h 1 1 x₀ 0 0 U.zero_mem u hu t ht
  · intro α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t ht
    have h1 : S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = L₁ (α₁ • x₁ + α₂ • x₂) ⟨t, ht⟩ +
        L₂ (α₁ • (⟨u₁, hu₁⟩ : U) + α₂ • (⟨u₂, hu₂⟩ : U)) ⟨t, ht⟩ :=
      hS (α₁ • x₁ + α₂ • x₂) (α₁ • ⟨u₁, hu₁⟩ + α₂ • ⟨u₂, hu₂⟩) ⟨t, ht⟩
    rw [h1, hS x₁ ⟨u₁, hu₁⟩ ⟨t, ht⟩, hS x₂ ⟨u₂, hu₂⟩ ⟨t, ht⟩, map_add, map_smul, map_add,
      map_smul, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    abel

/-- `l06:def:ti` Time-invariant: `𝒮(t₀ + T, x₀, 𝒟_T u) = 𝒟_T 𝒮(t₀, x₀, u)` (on `[t₀ + T, ∞)`),
i.e. `𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = 𝒮(t₀, x₀, u)(t)` for `t ≥ t₀`, for every `t₀`, `T`, `x₀`,
`u`; otherwise time-varying; the zero-state response is time-invariant if this holds for
`x₀ = 0`, the zero-input response if it holds for `u ≡ 0`.
DECISION: time set an ordered additive group (`ℤ` or `ℝ`). -/
private theorem ti_spec {𝕋 : Type*} [AddCommGroup 𝕋] [PartialOrder 𝕋] [IsOrderedAddMonoid 𝕋]
    (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsTimeInvariantResponse Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u t, t₀ ≤ t → S (t₀ + T) x₀ (translate T u) (t + T) = S t₀ x₀ u t) ∧
    (IsTimeInvariantResponse Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u s, t₀ + T ≤ s → S (t₀ + T) x₀ (translate T u) s = translate T (S t₀ x₀ u) s) ∧
    (IsTimeInvariantResponse {0} Set.univ S ↔
      ∀ t₀ T u t, t₀ ≤ t → S (t₀ + T) 0 (translate T u) (t + T) = S t₀ 0 u t) ∧
    (IsTimeInvariantResponse Set.univ {0} S ↔
      ∀ t₀ T x₀ t, t₀ ≤ t → S (t₀ + T) x₀ 0 (t + T) = S t₀ x₀ 0 t) := by
  have h1 : IsTimeInvariantResponse Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u t, t₀ ≤ t → S (t₀ + T) x₀ (translate T u) (t + T) = S t₀ x₀ u t := by
    simp [IsTimeInvariantResponse]
  refine ⟨h1, h1.trans ⟨fun h t₀ T x₀ u s hs => ?_, fun h t₀ T x₀ u t ht => ?_⟩, ?_, ?_⟩
  · have := h t₀ T x₀ u (s - T) (le_sub_iff_add_le.mpr hs)
    rwa [sub_add_cancel] at this
  · have := h t₀ T x₀ u (t + T) (add_le_add ht le_rfl)
    rw [this, translate_apply, add_sub_cancel_right]
  · simp [IsTimeInvariantResponse]
  · constructor
    · intro h t₀ T x₀ t ht
      have := h t₀ T x₀ trivial 0 rfl t ht
      rwa [translate_zero_right] at this
    · intro h t₀ T x₀ _ u hu t ht
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact h t₀ T x₀ t ht

/-! ## The chapter 6 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

/-! ## State response maps and memoryless systems

George's two definitions for Definition 6.1, copied from `Model/System.lean`. -/

/-- Dictionary entry `IsStateResponse` (book l06:def:response; module `Model/System`): `S` is a
system response map from time `t₀` with state space `ℝⁿ` and input class `U`,
`y(t) = 𝒮(x(t₀), u)(t)` for `t ≥ t₀`: it takes the pair (initial state, input signal on
`[t₀, ∞)`), so the output on `[t₀, ∞)` depends on the input only through its values on `[t₀, ∞)`.
DECISION: signals are functions on all of `𝕋`; only their values at `t ≥ t₀` matter. The book's
"minimal information" is not encoded (an informal remark). -/
@[blueprint "def:isStateResponse"
  (title := "State and system response map")
  (statement := /-- Let $\mathbb T$ be a time set with an order ($\mathbb Z$ or $\mathbb R$), let
    $t_0 \in \mathbb T$, let $\mathcal U$ be a set of input signals $u : \mathbb T \to
    \mathbb{R}^m$, and let $\mathcal S$ map an initial state $x_0 \in \mathbb{R}^n$ and an input
    signal $u$ to an output signal $\mathcal S(x_0, u) : \mathbb T \to \mathbb{R}^p$. Then
    $\mathcal S$ is a \emph{system response map} from $t_0$, with state $x(t_0) = x_0$ and
    $y(t) = \mathcal S(x(t_0), u)(t)$ for $t \ge t_0$, if the output on $[t_0, \infty)$ depends on
    the input only through its values on $[t_0, \infty)$: for every $x_0 \in \mathbb{R}^n$ and all
    $u, u' \in \mathcal U$ with $u(t) = u'(t)$ for all $t \ge t_0$,
    \[
    \mathcal S(x_0, u)(t) = \mathcal S(x_0, u')(t), \qquad t \ge t_0 .
    \]
    The book's requirement that the state be the \emph{minimal} such information is not part of
    the definition.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.1.
  -/)]
def IsStateResponse {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∀ x₀, ∀ u ∈ U, ∀ u' ∈ U, (∀ t, t₀ ≤ t → u t = u' t) → ∀ t, t₀ ≤ t → S x₀ u t = S x₀ u' t

/-- Dictionary entry `IsMemoryless` (book l06:def:response; module `Model/System`): the system
with response map `S` (from `t₀`, inputs in `U`) is memoryless: `y(t) = g(t, u(t))` for `t ≥ t₀` and
every input `u ∈ U`, for some `g`, whatever the initial state. -/
@[blueprint "def:isMemoryless"
  (title := "Memoryless system")
  (statement := /-- Let $\mathbb T$ be a time set with an order ($\mathbb Z$ or $\mathbb R$), let
    $t_0 \in \mathbb T$, let $\mathcal U$ be a set of input signals $u : \mathbb T \to
    \mathbb{R}^m$, and let $\mathcal S$ map an initial state $x_0 \in \mathbb{R}^n$ and an input
    signal $u$ to an output signal $\mathcal S(x_0, u) : \mathbb T \to \mathbb{R}^p$ (as in
    \cref{def:isStateResponse}). The system is \emph{memoryless} if its output at time $t$ is
    determined by $t$ and $u(t)$ alone: there is a map $g : \mathbb T \times \mathbb{R}^m \to
    \mathbb{R}^p$ with
    \[
    \mathcal S(x_0, u)(t) = g\bigl(t, u(t)\bigr)
    \]
    for every initial state $x_0 \in \mathbb{R}^n$, every input $u \in \mathcal U$ and every
    $t \ge t_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.1.
  -/)]
def IsMemoryless {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∃ g : 𝕋 → (Fin m → ℝ) → Fin p → ℝ, ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = g t (u t)

/-! ## The chapter 6 results (lane A), one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Discrete-time response: the state
/-- For the discrete-time LTI system `x(t+1) = Ax(t) + Bu(t)` with `x(0) = x₀`, every trajectory
satisfies `x(t) = Aᵗx₀ + ∑_{k<t} A^{t-1-k}Bu(k)` for every `t ≥ 0`, the empty sum being zero.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.1. -/
@[blueprint "thm:discreteLTI-eq-pow-mulVec-add-sum-of-isTrajectory"
  (title := "Discrete-time response: the state")
  (latexEnv := "lemma")
  (statement := /-- Let $s$ be a discrete-time LTI system (\cref{def:discreteLTI}) with matrices
    $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let $u(0), u(1), \dots \in
    \mathbb{R}^m$ be an input, and let $x$ be a trajectory of $s$ under $u$,
    $x(t+1) = Ax(t) + Bu(t)$ for all $t \ge 0$, with $x(0) = x_0$. Then for every $t \ge 0$,
    \[
    x(t) = A^t x_0 + \sum_{k=0}^{t-1} A^{t-1-k} B u(k),
    \]
    where an empty sum is zero.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.1.
  -/)
  (proof := /-- Induction on $t$. For $t = 0$ the right-hand side is $A^0 x_0 = x_0$. If the
    formula holds at $t$, then
    \[
    x(t+1) = Ax(t) + Bu(t) = A^{t+1} x_0 + \sum_{k=0}^{t-1} A^{t-k} B u(k) + A^0 B u(t)
    = A^{t+1} x_0 + \sum_{k=0}^{t} A^{t-k} B u(k),
    \]
    which is the formula at $t + 1$. -/)]
theorem DiscreteLTI.eq_pow_mulVec_add_sum_of_isTrajectory
    (s : DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (hx : s.IsTrajectory u x) (h0 : x 0 = x₀) :
    ∀ t, x t = s.A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (s.A ^ (t - 1 - k) * s.B) *ᵥ u k :=
  (dt_response s x₀ u x hx h0).1

-- Discrete-time response: the output
/-- For the discrete-time LTI system `x(t+1) = Ax(t) + Bu(t)` with `x(0) = x₀`, every trajectory
satisfies `Cx(t) = CAᵗx₀ + ∑_{k<t} CA^{t-1-k}Bu(k)` for every `t ≥ 0`: the book's response
`y(t) = 𝒮(x₀, u)(t)` of `y = Cx`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.1. -/
@[blueprint "thm:discreteLTI-C-mulVec-eq-pow-mulVec-add-sum-of-isTrajectory"
  (title := "Discrete-time response: the output")
  (latexEnv := "lemma")
  (statement := /-- Let $s$ be a discrete-time LTI system (\cref{def:discreteLTI}) with matrices
    $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and $C \in
    \mathbb{R}^{p\times n}$, let $u(0), u(1), \dots \in \mathbb{R}^m$ be an input, and let $x$ be
    a trajectory of $s$ under $u$, $x(t+1) = Ax(t) + Bu(t)$ for all $t \ge 0$, with $x(0) = x_0$.
    Then the output $y = Cx$ is, for every $t \ge 0$,
    \[
    y(t) = Cx(t) = CA^t x_0 + \sum_{k=0}^{t-1} CA^{t-1-k} B u(k),
    \]
    where an empty sum is zero.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.1.
  -/)
  (proof := /-- Multiply the formula for $x(t)$
    (\cref{thm:discreteLTI-eq-pow-mulVec-add-sum-of-isTrajectory}) by $C$. -/)]
theorem DiscreteLTI.C_mulVec_eq_pow_mulVec_add_sum_of_isTrajectory
    (s : DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (hx : s.IsTrajectory u x) (h0 : x 0 = x₀) :
    ∀ t, s.C *ᵥ x t =
      (s.C * s.A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (s.C * s.A ^ (t - 1 - k) * s.B) *ᵥ u k :=
  (dt_response s x₀ u x hx h0).2.1

-- Discrete-time response: the output depends only on past inputs
/-- For the discrete-time LTI system `x(t+1) = Ax(t) + Bu(t)`, `y = Cx`, `x(0) = x₀`, the
initial state `x₀` and the inputs `u(0), …, u(t-1)` determine `y(t)`: a second trajectory from
`x₀` whose input agrees with `u` before `t` has the same output at `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.1. -/
@[blueprint "thm:discreteLTI-C-mulVec-eq-of-isTrajectory-of-forall-lt"
  (title := "Discrete-time response: the output depends only on past inputs")
  (latexEnv := "lemma")
  (statement := /-- Let $s$ be a discrete-time LTI system (\cref{def:discreteLTI}) with matrices
    $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and $C \in
    \mathbb{R}^{p\times n}$, let $u$ be an input, and let $x$ be a trajectory of $s$ under $u$,
    $x(t+1) = Ax(t) + Bu(t)$ for all $t \ge 0$, with $x(0) = x_0$. Let $t \ge 0$, and let $x'$ be
    a trajectory of $s$ under another input $u'$ with $x'(0) = x_0$ and $u'(k) = u(k)$ for all
    $k < t$. Then
    \[
    Cx'(t) = Cx(t) .
    \]
    That is, $x_0$ together with $u(0), \dots, u(t-1)$ determines the output $y(t) = Cx(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.1.
  -/)
  (proof := /-- By \cref{thm:discreteLTI-eq-pow-mulVec-add-sum-of-isTrajectory}, $x(t)$ and
    $x'(t)$ are both $A^t x_0 + \sum_{k=0}^{t-1} A^{t-1-k} B u(k)$, since the sum only involves
    $u(k)$ for $k < t$, where $u'$ and $u$ agree. Multiply by $C$. -/)]
theorem DiscreteLTI.C_mulVec_eq_of_isTrajectory_of_forall_lt
    (s : DiscreteLTI (Fin n) (Fin m) (Fin p) ℝ) (x₀ : Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (hx : s.IsTrajectory u x) (h0 : x 0 = x₀) :
    ∀ (t : ℕ) (u' : ℕ → Fin m → ℝ) (x' : ℕ → Fin n → ℝ),
      s.IsTrajectory u' x' → x' 0 = x₀ → (∀ k < t, u' k = u k) →
        s.C *ᵥ x' t = s.C *ᵥ x t :=
  (dt_response s x₀ u x hx h0).2.2

-- Linearity is additivity and homogeneity
/-- A response map `S` (from `t₀`, inputs in the subspace `U`) is linear if and only if it is
additive, `𝒮(x₁ + x₂, u₁ + u₂) = 𝒮(x₁, u₁) + 𝒮(x₂, u₂)`, and homogeneous,
`𝒮(αx, αu) = α𝒮(x, u)`, as output signals on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.2. -/
@[blueprint "thm:isLinearResponse-iff"
  (title := "Linearity is additivity and homogeneity")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. Then $\mathcal S$ is linear (\cref{def:isLinearResponse}) if and
    only if, for all $t \ge t_0$,
    \begin{enumerate}[label=(\roman*)]
    \item $\mathcal S(x_1 + x_2, u_1 + u_2)(t) = \mathcal S(x_1, u_1)(t) + \mathcal S(x_2, u_2)(t)$
          for all $x_1, x_2 \in \mathbb{R}^n$ and $u_1, u_2 \in \mathcal U$ \hfill (additivity),
    \item $\mathcal S(\alpha x, \alpha u)(t) = \alpha\, \mathcal S(x, u)(t)$ for all $\alpha \in
          \mathbb{R}$, $x \in \mathbb{R}^n$ and $u \in \mathcal U$ \hfill (homogeneity).
    \end{enumerate}

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.2.
  -/)
  (proof := /-- If $\mathcal S$ is linear, (i) is the superposition principle with $\alpha_1 =
    \alpha_2 = 1$ and (ii) is the case $\alpha_1 = \alpha$, $x_2 = 0$, $u_2 = 0$. Conversely,
    \[
    \mathcal S(\alpha_1 x_1 + \alpha_2 x_2, \alpha_1 u_1 + \alpha_2 u_2)
    = \mathcal S(\alpha_1 x_1, \alpha_1 u_1) + \mathcal S(\alpha_2 x_2, \alpha_2 u_2)
    = \alpha_1 \mathcal S(x_1, u_1) + \alpha_2 \mathcal S(x_2, u_2),
    \]
    by (i), with $\alpha_1 u_1, \alpha_2 u_2 \in \mathcal U$, and then (ii) twice. -/)]
theorem isLinearResponse_iff {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ))
    (t₀ : 𝕋) (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    IsLinearResponse U t₀ S ↔
      (∀ x₁ x₂, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
        S (x₁ + x₂) (u₁ + u₂) t = S x₁ u₁ t + S x₂ u₂ t) ∧
      ∀ (α : ℝ) x, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (α • x) (α • u) t = α • S x u t :=
  (linearity U t₀ S).1

-- A linear system responds to zero with zero
/-- If the response map `S` is linear, the response to the zero initial state and the zero input
is the zero output: `𝒮(0, 0)(t) = 0` for `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.2. -/
@[blueprint "thm:isLinearResponse-map-zero"
  (title := "A linear system responds to zero with zero")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. If $\mathcal S$ is linear (\cref{def:isLinearResponse}), then
    \[
    \mathcal S(0, 0)(t) = 0, \qquad t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.2.
  -/)
  (proof := /-- The superposition principle with $\alpha_1 = \alpha_2 = 0$ and $x_1 = x_2 = 0$,
    $u_1 = u_2 = 0$ gives $\mathcal S(0, 0) = 0 \cdot \mathcal S(0, 0) + 0 \cdot \mathcal S(0, 0)
    = 0$. -/)]
theorem IsLinearResponse.map_zero {𝕋 : Type*} [Preorder 𝕋] {U : Submodule ℝ (𝕋 → Fin m → ℝ)}
    {t₀ : 𝕋} {S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ}
    (h : IsLinearResponse U t₀ S) :
    ∀ t, t₀ ≤ t → S 0 0 t = 0 :=
  (linearity U t₀ S).2 h

-- The zero-input response of a linear system is linear
/-- If the response map `S` is linear, its zero-input response `𝒮_zi(x₀) = 𝒮(x₀, 0)` is a linear
map from initial states to output signals on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.1. -/
@[blueprint "thm:isLinearResponse-exists-zeroInput-linearMap"
  (title := "The zero-input response of a linear system is linear")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. Let $\mathcal Y$ be the space of output signals $[t_0, \infty) \to
    \mathbb{R}^p$. If $\mathcal S$ is linear (\cref{def:isLinearResponse}), there is a linear map
    $\mathcal S_{\rm zi} : \mathbb{R}^n \to \mathcal Y$, the \emph{zero-input response}, with
    \[
    \mathcal S_{\rm zi}(x_0)(t) = \mathcal S(x_0, 0)(t)
    \]
    for all $x_0 \in \mathbb{R}^n$ and $t \ge t_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.1.
  -/)
  (proof := /-- Take $\mathcal S_{\rm zi}(x_0) = \mathcal S(x_0, 0)$ restricted to $[t_0, \infty)$.
    The superposition principle with $u_1 = u_2 = 0$ gives
    $\mathcal S(\alpha_1 x_1 + \alpha_2 x_2, 0) = \alpha_1 \mathcal S(x_1, 0) + \alpha_2
    \mathcal S(x_2, 0)$ on $[t_0, \infty)$, which is additivity ($\alpha_1 = \alpha_2 = 1$) and
    homogeneity ($\alpha_2 = 0$, $x_2 = 0$). -/)]
theorem IsLinearResponse.exists_zeroInput_linearMap {𝕋 : Type*} [Preorder 𝕋]
    {U : Submodule ℝ (𝕋 → Fin m → ℝ)} {t₀ : 𝕋}
    {S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ} (h : IsLinearResponse U t₀ S) :
    ∃ L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
      ∀ x₀ (t : Set.Ici t₀), L₁ x₀ t = S x₀ 0 t :=
  ((decomposition U t₀ S).1 h).1

-- The zero-state response of a linear system is linear
/-- If the response map `S` is linear, its zero-state response `𝒮_zs(u) = 𝒮(0, u)` is a linear
map from the input space `U` to output signals on `[t₀, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.1. -/
@[blueprint "thm:isLinearResponse-exists-zeroState-linearMap"
  (title := "The zero-state response of a linear system is linear")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. Let $\mathcal Y$ be the space of output signals $[t_0, \infty) \to
    \mathbb{R}^p$. If $\mathcal S$ is linear (\cref{def:isLinearResponse}), there is a linear map
    $\mathcal S_{\rm zs} : \mathcal U \to \mathcal Y$, the \emph{zero-state response}, with
    \[
    \mathcal S_{\rm zs}(u)(t) = \mathcal S(0, u)(t)
    \]
    for all $u \in \mathcal U$ and $t \ge t_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.1.
  -/)
  (proof := /-- Take $\mathcal S_{\rm zs}(u) = \mathcal S(0, u)$ restricted to $[t_0, \infty)$.
    The superposition principle with $x_1 = x_2 = 0$ gives
    $\mathcal S(0, \alpha_1 u_1 + \alpha_2 u_2) = \alpha_1 \mathcal S(0, u_1) + \alpha_2
    \mathcal S(0, u_2)$ on $[t_0, \infty)$, which is additivity ($\alpha_1 = \alpha_2 = 1$) and
    homogeneity ($\alpha_2 = 0$, $u_2 = 0$). -/)]
theorem IsLinearResponse.exists_zeroState_linearMap {𝕋 : Type*} [Preorder 𝕋]
    {U : Submodule ℝ (𝕋 → Fin m → ℝ)} {t₀ : 𝕋}
    {S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ} (h : IsLinearResponse U t₀ S) :
    ∃ L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
      ∀ (u : U) (t : Set.Ici t₀), L₂ u t = S 0 (u : 𝕋 → Fin m → ℝ) t :=
  ((decomposition U t₀ S).1 h).2.1

-- The response of a linear system is zero-input plus zero-state
/-- If the response map `S` is linear, it is the sum of its zero-input and zero-state responses,
`𝒮(x₀, u) = 𝒮(x₀, 0) + 𝒮(0, u)` on `[t₀, ∞)`, for every initial state and every input in `U`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.1. -/
@[blueprint "thm:isLinearResponse-eq-zeroInput-add-zeroState"
  (title := "The response of a linear system is zero-input plus zero-state")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. If $\mathcal S$ is linear (\cref{def:isLinearResponse}), then
    \[
    \mathcal S(x_0, u)(t) = \mathcal S(x_0, 0)(t) + \mathcal S(0, u)(t)
    \]
    for all $x_0 \in \mathbb{R}^n$, $u \in \mathcal U$ and $t \ge t_0$: the response is the
    zero-input response plus the zero-state response.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.1.
  -/)
  (proof := /-- Write $(x_0, u) = (x_0, 0) + (0, u)$ and apply the superposition principle with
    $\alpha_1 = \alpha_2 = 1$, $x_1 = x_0$, $u_1 = 0$, $x_2 = 0$, $u_2 = u$. -/)]
theorem IsLinearResponse.eq_zeroInput_add_zeroState {𝕋 : Type*} [Preorder 𝕋]
    {U : Submodule ℝ (𝕋 → Fin m → ℝ)} {t₀ : 𝕋}
    {S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ} (h : IsLinearResponse U t₀ S) :
    ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = S x₀ 0 t + S 0 u t :=
  ((decomposition U t₀ S).1 h).2.2

-- A response that is a sum of linear maps is linear
/-- If the response map `S` is `𝒮(x₀, u) = L₁x₀ + L₂u` on `[t₀, ∞)` for linear maps `L₁` on
initial states and `L₂` on the input space `U`, then `S` is linear.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.1. -/
@[blueprint "thm:isLinearResponse-of-eq-add"
  (title := "A response that is a sum of linear maps is linear")
  (statement := /-- Let $\mathbb T$ be a preordered time set, $t_0 \in \mathbb T$, $\mathcal U$ a
    subspace of input signals $\mathbb T \to \mathbb{R}^m$, and $\mathcal S$ a response map taking
    $x_0 \in \mathbb{R}^n$ and an input signal $u$ to an output signal $\mathcal S(x_0, u) :
    \mathbb T \to \mathbb{R}^p$. Let $\mathcal Y$ be the space of output signals $[t_0, \infty) \to
    \mathbb{R}^p$, and let $L_1 : \mathbb{R}^n \to \mathcal Y$ and $L_2 : \mathcal U \to
    \mathcal Y$ be linear maps with
    \[
    \mathcal S(x_0, u)(t) = (L_1 x_0)(t) + (L_2 u)(t)
    \]
    for all $x_0 \in \mathbb{R}^n$, $u \in \mathcal U$ and $t \ge t_0$. Then $\mathcal S$ is
    linear (\cref{def:isLinearResponse}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.1.
  -/)
  (proof := /-- On $[t_0, \infty)$, by linearity of $L_1$ and $L_2$,
    \[
    \mathcal S(\alpha_1 x_1 + \alpha_2 x_2, \alpha_1 u_1 + \alpha_2 u_2)
    = \alpha_1 L_1 x_1 + \alpha_2 L_1 x_2 + \alpha_1 L_2 u_1 + \alpha_2 L_2 u_2
    = \alpha_1 \mathcal S(x_1, u_1) + \alpha_2 \mathcal S(x_2, u_2),
    \]
    which is the superposition principle. -/)]
theorem isLinearResponse_of_eq_add {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ))
    (t₀ : 𝕋) (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ)
    (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)) (L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ))
    (hS : ∀ x₀ (u : U) (t : Set.Ici t₀), S x₀ (u : 𝕋 → Fin m → ℝ) t = L₁ x₀ t + L₂ u t) :
    IsLinearResponse U t₀ S :=
  (decomposition U t₀ S).2 L₁ L₂ hS

-- Time invariance as commuting with the delay
/-- A response map `S` is time-invariant if and only if it commutes with the delay:
`𝒮(t₀ + T, x₀, 𝒟_T u) = 𝒟_T 𝒮(t₀, x₀, u)` on `[t₀ + T, ∞)`, for every `t₀`, `T`, `x₀` and
`u`. Here `translate T` is the delay operator `𝒟_T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.4. -/
@[blueprint "thm:isTimeInvariantResponse-univ-iff-translate"
  (title := "Time invariance as commuting with the delay")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb T$ be an ordered additive group of times ($\mathbb Z$ or
    $\mathbb R$), and let $\mathcal S$ map an initial time $t_0 \in \mathbb T$, an initial state
    $x_0 \in \mathbb{R}^n$ and an input signal $u : \mathbb T \to \mathbb{R}^m$ to an output signal
    $\mathcal S(t_0, x_0, u) : \mathbb T \to \mathbb{R}^p$. Write $(\mathcal D_T u)(t) = u(t - T)$
    for the delay by $T$. Then $\mathcal S$ is time-invariant
    (\cref{def:isTimeInvariantResponse}, for all initial states and all inputs) if and only if
    \[
    \mathcal S\bigl(t_0 + T,\ x_0,\ \mathcal D_T u\bigr)(s) = \bigl(\mathcal D_T\, \mathcal S(t_0,
    x_0, u)\bigr)(s)
    \]
    for all $t_0, T \in \mathbb T$, $x_0 \in \mathbb{R}^n$, inputs $u$ and $s \ge t_0 + T$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.4.
  -/)
  (proof := /-- Substitute $s = t + T$: the condition $s \ge t_0 + T$ is $t \ge t_0$, and
    $(\mathcal D_T\, \mathcal S(t_0, x_0, u))(t + T) = \mathcal S(t_0, x_0, u)(t)$. -/)]
theorem isTimeInvariantResponse_univ_iff_translate {𝕋 : Type*} [AddCommGroup 𝕋] [PartialOrder 𝕋]
    [IsOrderedAddMonoid 𝕋] (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    IsTimeInvariantResponse Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u s, t₀ + T ≤ s → S (t₀ + T) x₀ (translate T u) s = translate T (S t₀ x₀ u) s :=
  (ti_spec S).2.1

-- Time invariance of the zero-input response
/-- The zero-input response of `S` is time-invariant if and only if
`𝒮(t₀ + T, x₀, 0)(t + T) = 𝒮(t₀, x₀, 0)(t)` for every `t₀`, `T`, `x₀` and `t ≥ t₀`: the delay of
the zero input is the zero input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.4. -/
@[blueprint "thm:isTimeInvariantResponse-univ-zero-iff"
  (title := "Time invariance of the zero-input response")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb T$ be an ordered additive group of times ($\mathbb Z$ or
    $\mathbb R$), and let $\mathcal S$ map an initial time $t_0 \in \mathbb T$, an initial state
    $x_0 \in \mathbb{R}^n$ and an input signal $u : \mathbb T \to \mathbb{R}^m$ to an output signal
    $\mathcal S(t_0, x_0, u) : \mathbb T \to \mathbb{R}^p$. The zero-input response of $\mathcal S$
    is time-invariant (\cref{def:isTimeInvariantResponse}, for all initial states and the input
    $u \equiv 0$ only) if and only if
    \[
    \mathcal S(t_0 + T, x_0, 0)(t + T) = \mathcal S(t_0, x_0, 0)(t)
    \]
    for all $t_0, T \in \mathbb T$, $x_0 \in \mathbb{R}^n$ and $t \ge t_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.4.
  -/)
  (proof := /-- The only input is $u \equiv 0$, and its delay $\mathcal D_T 0$ is again $0$. -/)]
theorem isTimeInvariantResponse_univ_zero_iff {𝕋 : Type*} [AddCommGroup 𝕋] [PartialOrder 𝕋]
    [IsOrderedAddMonoid 𝕋] (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    IsTimeInvariantResponse Set.univ {0} S ↔
      ∀ t₀ T x₀ t, t₀ ≤ t → S (t₀ + T) x₀ 0 (t + T) = S t₀ x₀ 0 t :=
  (ti_spec S).2.2.2

-- Polynomials in A: the product can be evaluated in either order
/-- For real polynomials `q`, `r` and a real square matrix `A`, `(qr)(A) = r(A) q(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-mul-rev"
  (title := "A product of polynomials in A in either order")
  (latexEnv := "lemma")
  (statement := /-- For polynomials $q, r$ with real coefficients and $A \in \mathbb{R}^{n\times
      n}$,
    \[
    (qr)(A) = r(A)\,q(A).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- Polynomial multiplication is commutative and evaluation at $A$ is multiplicative,
    so $(qr)(A) = (rq)(A) = r(A)\,q(A)$. -/)]
theorem aeval_mul_rev {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A (q * r) = Polynomial.aeval A r * Polynomial.aeval A q :=
  (poly_algebra A q r).2.2.1

-- A polynomial in A commutes with A
/-- For a real polynomial `q` and a real square matrix `A`, `q(A) A = A q(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-mul-eq-mul-aeval"
  (title := "A polynomial in A commutes with A")
  (latexEnv := "lemma")
  (statement := /-- For a polynomial $q$ with real coefficients and $A \in \mathbb{R}^{n\times n}$,
    \[
    q(A)\,A = A\,q(A).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- Evaluation at $A$ is multiplicative and sends $x$ to $A$, so
    $q(A)\,A = (q\,x)(A) = (x\,q)(A) = A\,q(A)$. -/)]
theorem aeval_mul_eq_mul_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval A q * A = A * Polynomial.aeval A q :=
  (poly_algebra A q 0).2.2.2.1

-- Two polynomials in A commute
/-- For real polynomials `q`, `r` and a real square matrix `A`, `q(A) r(A) = r(A) q(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-mul-aeval-comm"
  (title := "Two polynomials in A commute")
  (latexEnv := "lemma")
  (statement := /-- For polynomials $q, r$ with real coefficients and $A \in \mathbb{R}^{n\times
      n}$,
    \[
    q(A)\,r(A) = r(A)\,q(A).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- Both sides equal $(qr)(A) = (rq)(A)$, since evaluation at $A$ is multiplicative and
    polynomial multiplication is commutative. -/)]
theorem aeval_mul_aeval_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A q * Polynomial.aeval A r = Polynomial.aeval A r * Polynomial.aeval A q :=
  (poly_algebra A q r).2.2.2.2.1

-- A polynomial in the transpose
/-- For a real polynomial `q` and a real square matrix `A`, `q(Aᵀ) = q(A)ᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-transpose"
  (title := "A polynomial in the transpose")
  (latexEnv := "lemma")
  (statement := /-- For a polynomial $q$ with real coefficients and $A \in \mathbb{R}^{n\times n}$,
    \[
    q(A^{\mathsf{T}}) = q(A)^{\mathsf{T}}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- Write $q(x) = \sum_k c_k x^k$. Since $(A^k)^{\mathsf{T}} = (A^{\mathsf{T}})^k$ and
    transposition is linear, $q(A)^{\mathsf{T}} = \sum_k c_k (A^{\mathsf{T}})^k =
    q(A^{\mathsf{T}})$. -/)]
theorem aeval_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ :=
  (poly_algebra A q 0).2.2.2.2.2.1

-- A polynomial in an upper triangular matrix is upper triangular
/-- If `A` is real and upper triangular, so is `q(A)` for every real polynomial `q`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-apply-eq-zero-of-upper-triangular"
  (title := "A polynomial in an upper triangular matrix is upper triangular")
  (latexEnv := "lemma")
  (statement := /-- Let $q$ be a polynomial with real coefficients and let $A \in
    \mathbb{R}^{n\times n}$ be upper triangular, $a_{ij} = 0$ whenever $j < i$. Then $q(A)$ is
    upper triangular: $q(A)_{ij} = 0$ whenever $j < i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- Products and sums of upper triangular matrices are upper triangular, so every
    $A^k$ is, and so is $q(A) = \sum_k c_k A^k$. -/)]
theorem aeval_apply_eq_zero_of_upper_triangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Polynomial ℝ) (hA : ∀ i j : Fin n, j < i → A i j = 0) :
    ∀ i j : Fin n, j < i → (Polynomial.aeval A q) i j = 0 :=
  ((poly_algebra A q 0).2.2.2.2.2.2 hA).1

-- The diagonal of a polynomial in an upper triangular matrix
/-- If `A` is real and upper triangular, the diagonal entries of `q(A)` are `q(aᵢᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.3. -/
@[blueprint "thm:aeval-apply-self-of-upper-triangular"
  (title := "The diagonal of a polynomial in an upper triangular matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $q$ be a polynomial with real coefficients and let $A \in
    \mathbb{R}^{n\times n}$ be upper triangular, $a_{ij} = 0$ whenever $j < i$. Then the diagonal
    entries of $q(A)$ are $q(A)_{ii} = q(a_{ii})$ for every $i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.3.
  -/)
  (proof := /-- The diagonal entries of a product of upper triangular matrices are the products of
    their diagonal entries, so the diagonal of $A^k$ is $(a_{ii}^k)_i$. Summing,
    $q(A)_{ii} = \sum_k c_k a_{ii}^k = q(a_{ii})$. -/)]
theorem aeval_apply_self_of_upper_triangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Polynomial ℝ) (hA : ∀ i j : Fin n, j < i → A i j = 0) :
    ∀ i, (Polynomial.aeval A q) i i = q.eval (A i i) :=
  ((poly_algebra A q 0).2.2.2.2.2.2 hA).2

-- The coefficients of a power series are its Taylor coefficients
/-- If `f(x) = ∑ cₖ xᵏ` has radius of convergence `r > 0`, then `cₖ = f⁽ᵏ⁾(0)/k!` for every `k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "thm:eq-iteratedDeriv-powSeriesFun-div-factorial"
  (title := "Taylor coefficients of a power series")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $c_0, c_1, \dots \in
    \mathbb{K}$, and let $f(x) = \sum_{k=0}^\infty c_k x^k$ (\cref{def:powSeriesFun}) have radius
    of convergence $r > 0$ (\cref{def:powRadius}). Then for every $k$,
    \[
    c_k = \frac{f^{(k)}(0)}{k!}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)
  (proof := /-- On the disc $|x| < r$ the series $\sum_k c_k x^k$ is a power series expansion of
    $f$ at $0$. Since $f$ is analytic at $0$, its Taylor series $\sum_k f^{(k)}(0)\,x^k / k!$ is
    also a power series expansion of $f$ at $0$, and power series expansions at a point are
    unique, so the coefficients agree. -/)]
theorem eq_iteratedDeriv_powSeriesFun_div_factorial {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (hr : 0 < powRadius c) :
    ∀ k, c k = iteratedDeriv k (powSeriesFun c) 0 / (k.factorial : 𝕂) :=
  (function_spec c hr (0 : Matrix (Fin 0) (Fin 0) 𝕂)).2.2.2

-- f(A) for real A is defined iff it is defined for A viewed as complex
/-- For real coefficients `cₖ` and a real square matrix `A`, `f(A)` is defined iff `f(A_ℂ)` is
defined, where `A_ℂ = complexify A` and the coefficients are viewed as complex numbers.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "thm:isMatFunDefined-complexify-iff"
  (title := "A real f(A) is defined iff its complexification is")
  (latexEnv := "lemma")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{R}$, let $f(x) = \sum_k c_k x^k$, and let $A
    \in \mathbb{R}^{n\times n}$ with complexification $A_{\mathbb{C}} \in \mathbb{C}^{n\times n}$
    (\cref{def:matrix-complexify}). Then $f(A)$ is defined (\cref{def:isMatFunDefined}) if and only
    if $f(A_{\mathbb{C}})$ is defined, the coefficients $c_k$ being viewed as complex numbers.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)
  (proof := /-- Complexification sends the partial sum $p_N(A)$ (\cref{def:matPartialSum}) to
    $p_N(A_{\mathbb{C}})$, and taking real parts entrywise sends $p_N(A_{\mathbb{C}})$ back to
    $p_N(A)$. Both maps are continuous, so one sequence of partial sums converges if and only if
    the other does. -/)]
theorem isMatFunDefined_complexify_iff {n : ℕ} (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    IsMatFunDefined c A ↔ IsMatFunDefined (fun k => (c k : ℂ)) (complexify A) :=
  (matFun_real_complex c A).1

-- f(A) for real A agrees with f(A) for A viewed as complex
/-- For real coefficients `cₖ` and a real square matrix `A` with `f(A)` defined, the
complexification of `f(A)` is `f(A_ℂ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.6. -/
@[blueprint "thm:complexify-matFun"
  (title := "Complexification commutes with f")
  (latexEnv := "lemma")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{R}$, let $f(x) = \sum_k c_k x^k$, and let $A
    \in \mathbb{R}^{n\times n}$ with complexification $A_{\mathbb{C}}$
    (\cref{def:matrix-complexify}). If $f(A)$ is defined (\cref{def:isMatFunDefined}), then
    \[
    f(A)_{\mathbb{C}} = f(A_{\mathbb{C}}),
    \]
    with $f(A)$ as in \cref{def:matFun} and the coefficients $c_k$ viewed as complex numbers on the
    right.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.6.
  -/)
  (proof := /-- Complexification is continuous and sends the partial sum $p_N(A)$ to
    $p_N(A_{\mathbb{C}})$, so it sends the limit $f(A)$ of the first sequence to a limit of the
    second, which is $f(A_{\mathbb{C}})$. -/)]
theorem complexify_matFun {n : ℕ} (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsMatFunDefined c A) :
    complexify (matFun c A) = matFun (fun k => (c k : ℂ)) (complexify A) :=
  (matFun_real_complex c A).2 h

-- Below the radius, the entries of a real matrix power series converge absolutely
/-- If `‖A‖₂ < r`, the radius of convergence of `∑ cₖ xᵏ` (real `A` and `cₖ`), every entry of
`∑ cₖ Aᵏ` converges absolutely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:summable-abs-apply-of-matNorm2-lt-powRadius"
  (title := "Absolute convergence of the entries below the radius")
  (latexEnv := "lemma")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{R}$ and let $f(x) = \sum_k c_k x^k$ have
    radius of convergence $r \in [0, \infty]$ (\cref{def:powRadius}). If $A \in
    \mathbb{R}^{n\times n}$ satisfies $\|A\|_2 < r$ (\cref{def:matNorm2}), then for all $i, j$
    the series
    \[
    \sum_{k=0}^\infty \bigl|(c_k A^k)_{ij}\bigr|
    \]
    converges.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- For any matrix $X$, $|x_{ij}| = |e_i^{\mathsf{T}} X e_j| \le \|X e_j\|_2 \le
    \|X\|_2$. With $X = A^k$ and submultiplicativity of $\|\cdot\|_2$,
    $|(c_k A^k)_{ij}| \le |c_k|\,\|A\|_2^k$, and $\sum_k |c_k|\,\|A\|_2^k$ converges because
    $\|A\|_2 < r$. Conclude by comparison. -/)]
theorem summable_abs_apply_of_matNorm2_lt_powRadius {n : ℕ} (c : ℕ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ENNReal.ofReal (matNorm2 A) < powRadius c) :
    ∀ i j, Summable fun k => |(c k • A ^ k) i j| :=
  (convergence c A hA).1

-- Below the radius, f(A) is defined (real case)
/-- If `‖A‖₂ < r`, the radius of convergence of `f(x) = ∑ cₖ xᵏ` (real `A` and `cₖ`), then
`f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:isMatFunDefined-of-matNorm2-lt-powRadius"
  (title := "Below the radius, f(A) is defined")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{R}$ and let $f(x) = \sum_k c_k x^k$ have
    radius of convergence $r \in [0, \infty]$ (\cref{def:powRadius}). If $A \in
    \mathbb{R}^{n\times n}$ satisfies $\|A\|_2 < r$ (\cref{def:matNorm2}), then $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- Every entry of $\sum_k c_k A^k$ converges absolutely, hence converges, so the
    partial sums $p_N(A)$ (\cref{def:matPartialSum}) converge entrywise. -/)]
theorem isMatFunDefined_of_matNorm2_lt_powRadius {n : ℕ} (c : ℕ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ENNReal.ofReal (matNorm2 A) < powRadius c) :
    IsMatFunDefined c A :=
  (convergence c A hA).2

-- Below the radius, the entries of a complex matrix power series converge absolutely
/-- If `‖A‖₂ < r`, the radius of convergence of `∑ cₖ xᵏ` (complex `A` and `cₖ`, `‖A‖₂` the
operator norm on `ℂⁿ` with the Euclidean norm), every entry of `∑ cₖ Aᵏ` converges absolutely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:summable-norm-apply-of-complex-opNorm-lt-powRadius"
  (title := "Absolute convergence of the entries below the radius, complex case")
  (latexEnv := "lemma")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{C}$ and let $f(x) = \sum_k c_k x^k$ have
    radius of convergence $r \in [0, \infty]$ (\cref{def:powRadius}). Let $A \in
    \mathbb{C}^{n\times n}$ and let $\|A\|_2 = \sup_{x \ne 0} \|Ax\|_2 / \|x\|_2$, the supremum
    over $x \in \mathbb{C}^n$ with the Euclidean norm. If $\|A\|_2 < r$, then for all $i, j$ the
    series
    \[
    \sum_{k=0}^\infty \bigl|(c_k A^k)_{ij}\bigr|
    \]
    converges.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- For any complex matrix $X$, $|x_{ij}| \le \|X e_j\|_2 \le \|X\|_2$. With $X = A^k$
    and submultiplicativity of $\|\cdot\|_2$, $|(c_k A^k)_{ij}| \le |c_k|\,\|A\|_2^k$, and
    $\sum_k |c_k|\,\|A\|_2^k$ converges because $\|A\|_2 < r$. Conclude by comparison. -/)]
theorem summable_norm_apply_of_complex_opNorm_lt_powRadius {n : ℕ} (c : ℕ → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖₊ : ENNReal) < powRadius c) :
    ∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖ :=
  (convergence_complex c A hA).1

-- Below the radius, f(A) is defined (complex case)
/-- If `‖A‖₂ < r`, the radius of convergence of `f(x) = ∑ cₖ xᵏ` (complex `A` and `cₖ`, `‖A‖₂`
the operator norm on `ℂⁿ` with the Euclidean norm), then `f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:isMatFunDefined-of-complex-opNorm-lt-powRadius"
  (title := "Below the radius, f(A) is defined, complex case")
  (statement := /-- Let $c_0, c_1, \dots \in \mathbb{C}$ and let $f(x) = \sum_k c_k x^k$ have
    radius of convergence $r \in [0, \infty]$ (\cref{def:powRadius}). Let $A \in
    \mathbb{C}^{n\times n}$ and let $\|A\|_2 = \sup_{x \ne 0} \|Ax\|_2 / \|x\|_2$, the supremum
    over $x \in \mathbb{C}^n$ with the Euclidean norm. If $\|A\|_2 < r$, then $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- Every entry of $\sum_k c_k A^k$ converges absolutely, hence converges, so the
    partial sums $p_N(A)$ (\cref{def:matPartialSum}) converge entrywise. -/)]
theorem isMatFunDefined_of_complex_opNorm_lt_powRadius {n : ℕ} (c : ℕ → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A :=
  (convergence_complex c A hA).2

-- Infinite radius: f(A) is defined for every A
/-- If `f(x) = ∑ cₖ xᵏ` has infinite radius of convergence, `f(A)` is defined for every square
matrix `A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:isMatFunDefined-of-powRadius-eq-top"
  (title := "Infinite radius: f(A) is always defined")
  (latexEnv := "corollary")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $c_0, c_1, \dots \in
    \mathbb{K}$, and let $f(x) = \sum_k c_k x^k$ have radius of convergence $r = \infty$
    (\cref{def:powRadius}). Then $f(A)$ is defined (\cref{def:isMatFunDefined}) for every
    $m$ and every $A \in \mathbb{K}^{m\times m}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- Every matrix has finite operator norm $\|A\|_2 < \infty = r$, so the partial sums
    converge entrywise by the convergence part of the proposition. -/)]
theorem isMatFunDefined_of_powRadius_eq_top {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (hc : powRadius c = ⊤) (k : ℕ) (A : Matrix (Fin k) (Fin k) 𝕂) :
    IsMatFunDefined c A :=
  (convergence_entire (𝕂 := 𝕂)).1 c hc k A

-- The sine series has infinite radius
/-- The Taylor series of `sin x` has infinite radius of convergence.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:powRadius-sin-series-eq-top"
  (title := "The sine series has infinite radius")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $s_k = 0$ for even
    $k$ and $s_k = (-1)^{(k-1)/2}/k!$ for odd $k$, so that $\sin x = \sum_k s_k x^k$. The radius of
    convergence (\cref{def:powRadius}) of $\sum_k s_k x^k$ over $\mathbb{K}$ is $\infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- $|s_k| \le 1/k!$, and $\sum_k \rho^k/k!$ converges for every $\rho \ge 0$, so
    $\sum_k |s_k| \rho^k$ converges for every $\rho \ge 0$. -/)]
theorem powRadius_sin_series_eq_top {𝕂 : Type*} [RCLike 𝕂] :
    powRadius (fun k : ℕ => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) = ⊤ :=
  (convergence_entire (𝕂 := 𝕂)).2.2.1

-- The cosine series has infinite radius
/-- The Taylor series of `cos x` has infinite radius of convergence.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.4. -/
@[blueprint "thm:powRadius-cos-series-eq-top"
  (title := "The cosine series has infinite radius")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let $d_k = (-1)^{k/2}/k!$
    for even $k$ and $d_k = 0$ for odd $k$, so that $\cos x = \sum_k d_k x^k$. The radius of
    convergence (\cref{def:powRadius}) of $\sum_k d_k x^k$ over $\mathbb{K}$ is $\infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.4.
  -/)
  (proof := /-- $|d_k| \le 1/k!$, and $\sum_k \rho^k/k!$ converges for every $\rho \ge 0$, so
    $\sum_k |d_k| \rho^k$ converges for every $\rho \ge 0$. -/)]
theorem powRadius_cos_series_eq_top {𝕂 : Type*} [RCLike 𝕂] :
    powRadius (fun k : ℕ => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) = ⊤ :=
  (convergence_entire (𝕂 := 𝕂)).2.2.2

-- The sine series of a matrix converges to sin A
/-- For every real or complex square matrix `A`, the series `∑ (-1)ᵏ A^{2k+1}/(2k+1)!` converges
to `sin A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:hasSum-matSin"
  (title := "The matrix sine series converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. The series
    \[
    \sum_{k=0}^\infty \frac{(-1)^k A^{2k+1}}{(2k+1)!}
    \]
    is summable (its terms may be added in any order), with sum $\sin A$ (\cref{def:matSin}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- For a submultiplicative matrix norm, the $k$-th term has norm at most
    $\|A\|^{2k+1}/(2k+1)!$, a term of the convergent series $\sum_j \|A\|^j/j!$. So the series
    converges absolutely, hence is summable, and its sum is $\sin A$ by definition. -/)]
theorem hasSum_matSin {n : ℕ} {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) :=
  (expm_spec A).2.1

-- The cosine series of a matrix converges to cos A
/-- For every real or complex square matrix `A`, the series `∑ (-1)ᵏ A^{2k}/(2k)!` converges to
`cos A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:hasSum-matCos"
  (title := "The matrix cosine series converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. The series
    \[
    \sum_{k=0}^\infty \frac{(-1)^k A^{2k}}{(2k)!}
    \]
    is summable (its terms may be added in any order), with sum $\cos A$ (\cref{def:matCos}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- For a submultiplicative matrix norm, the $k$-th term has norm at most
    $\|A\|^{2k}/(2k)!$, a term of the convergent series $\sum_j \|A\|^j/j!$. So the series
    converges absolutely, hence is summable, and its sum is $\cos A$ by definition. -/)]
theorem hasSum_matCos {n : ℕ} {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)) (matCos A) :=
  (expm_spec A).2.2.1

-- f(A) is defined for f = exp
/-- For every real or complex square matrix `A`, `f(A)` is defined for `f(x) = eˣ = ∑ xᵏ/k!`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:isMatFunDefined-exp-series"
  (title := "The exponential of a matrix is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. For $f(x) = e^x = \sum_k x^k/k!$, $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The series $\sum_k A^k/k!$ converges to $e^A$, so its partial sums $p_N(A)$
    (\cref{def:matPartialSum}) converge. -/)]
theorem isMatFunDefined_exp_series {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    IsMatFunDefined (fun k => ((k.factorial : 𝕂))⁻¹) A :=
  (expm_spec A).2.2.2.1

-- f(A) = e^A for f = exp
/-- For every real or complex square matrix `A`, `f(A) = e^A` for `f(x) = eˣ = ∑ xᵏ/k!`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:matFun-exp-series-eq-exp"
  (title := "The exponential series gives e^A")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. For $f(x) = e^x = \sum_k x^k/k!$,
    \[
    f(A) = e^A = \sum_{k=0}^\infty \frac{A^k}{k!},
    \]
    with $f(A)$ as in \cref{def:matFun}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The series $\sum_k A^k/k!$ converges to $e^A$, so its partial sums $p_N(A)$
    converge to $e^A$, which is therefore their limit $f(A)$. -/)]
theorem matFun_exp_series_eq_exp {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    matFun (fun k => ((k.factorial : 𝕂))⁻¹) A = NormedSpace.exp A :=
  (expm_spec A).2.2.2.2.1

-- f(A) is defined for f = sin
/-- For every real or complex square matrix `A`, `f(A)` is defined for `f(x) = sin x`, written as
the power series `∑ sₖ xᵏ` with `sₖ = 0` for even `k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:isMatFunDefined-sin-series"
  (title := "The sine of a matrix is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. Let $s_k = 0$ for even $k$ and $s_k = (-1)^{(k-1)/2}/k!$ for odd $k$,
    so that $\sin x = \sum_k s_k x^k$. For $f(x) = \sum_k s_k x^k$, $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The even terms of $\sum_k s_k A^k$ vanish and its odd terms form the series
    $\sum_k (-1)^k A^{2k+1}/(2k+1)!$, which converges to $\sin A$. So $\sum_k s_k A^k$ converges
    to $\sin A$, and its partial sums $p_N(A)$ (\cref{def:matPartialSum}) converge. -/)]
theorem isMatFunDefined_sin_series {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    IsMatFunDefined (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A :=
  (expm_spec A).2.2.2.2.2.1

-- f(A) = sin A for f = sin
/-- For every real or complex square matrix `A`, `f(A) = sin A` for `f(x) = sin x`, written as the
power series `∑ sₖ xᵏ` with `sₖ = 0` for even `k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:matFun-sin-series-eq-matSin"
  (title := "The sine series gives sin A")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. Let $s_k = 0$ for even $k$ and $s_k = (-1)^{(k-1)/2}/k!$ for odd $k$.
    For $f(x) = \sum_k s_k x^k$,
    \[
    f(A) = \sin A,
    \]
    with $f(A)$ as in \cref{def:matFun} and $\sin A$ as in \cref{def:matSin}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The even terms of $\sum_k s_k A^k$ vanish and its odd terms form the series
    $\sum_k (-1)^k A^{2k+1}/(2k+1)!$, which converges to $\sin A$. So the partial sums $p_N(A)$
    converge to $\sin A$, which is therefore their limit $f(A)$. -/)]
theorem matFun_sin_series_eq_matSin {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    matFun (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A = matSin A :=
  (expm_spec A).2.2.2.2.2.2.1

-- f(A) is defined for f = cos
/-- For every real or complex square matrix `A`, `f(A)` is defined for `f(x) = cos x`, written as
the power series `∑ dₖ xᵏ` with `dₖ = 0` for odd `k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:isMatFunDefined-cos-series"
  (title := "The cosine of a matrix is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. Let $d_k = (-1)^{k/2}/k!$ for even $k$ and $d_k = 0$ for odd $k$, so
    that $\cos x = \sum_k d_k x^k$. For $f(x) = \sum_k d_k x^k$, $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The odd terms of $\sum_k d_k A^k$ vanish and its even terms form the series
    $\sum_k (-1)^k A^{2k}/(2k)!$, which converges to $\cos A$. So $\sum_k d_k A^k$ converges to
    $\cos A$, and its partial sums $p_N(A)$ (\cref{def:matPartialSum}) converge. -/)]
theorem isMatFunDefined_cos_series {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    IsMatFunDefined (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A :=
  (expm_spec A).2.2.2.2.2.2.2.1

-- f(A) = cos A for f = cos
/-- For every real or complex square matrix `A`, `f(A) = cos A` for `f(x) = cos x`, written as the
power series `∑ dₖ xᵏ` with `dₖ = 0` for odd `k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 6.7. -/
@[blueprint "thm:matFun-cos-series-eq-matCos"
  (title := "The cosine series gives cos A")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{n\times n}$. Let $d_k = (-1)^{k/2}/k!$ for even $k$ and $d_k = 0$ for odd $k$.
    For $f(x) = \sum_k d_k x^k$,
    \[
    f(A) = \cos A,
    \]
    with $f(A)$ as in \cref{def:matFun} and $\cos A$ as in \cref{def:matCos}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~6.7.
  -/)
  (proof := /-- The odd terms of $\sum_k d_k A^k$ vanish and its even terms form the series
    $\sum_k (-1)^k A^{2k}/(2k)!$, which converges to $\cos A$. So the partial sums $p_N(A)$
    converge to $\cos A$, which is therefore their limit $f(A)$. -/)]
theorem matFun_cos_series_eq_matCos {n : ℕ} {𝕂 : Type*} [RCLike 𝕂]
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    matFun (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A = matCos A :=
  (expm_spec A).2.2.2.2.2.2.2.2

/-! ## The chapter 6 results on f(A), one theorem per part (lane C)

Each theorem below is one part of one of George's results above (`fprops`, `fun_similar`,
`fun_blockdiag`, `fun_diag`, `fun_jordanBlock`, `fun_jordan`, `fun_jordan_entire`,
`fun_finite_sum`), stated as he states it and proved from it. -/

-- f(A) commutes with A
/-- If `f(A)` is defined, `f(A)` commutes with `A`: `f(A)A = Af(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-mul-eq-mul-matFun"
  (title := "$f(A)$ commutes with $A$")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A \in \mathbb K^{n\times n}$ be such that $f(A)$
    (\cref{def:matFun}) is defined (\cref{def:isMatFunDefined}). Then
    \[
    f(A)\,A = A\,f(A) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(i).
  -/)
  (proof := /-- Each partial sum $p_N(A) = \sum_{k \le N} c_k A^k$ (\cref{def:matPartialSum})
    commutes with $A$. Multiplication by the fixed matrix $A$ on either side is continuous, so
    $p_N(A)A \to f(A)A$ and $Ap_N(A) \to Af(A)$; the two sequences are equal, so the limits
    agree. -/)]
theorem matFun_mul_eq_mul_matFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) :
    matFun c A * A = A * matFun c A :=
  (fprops c A hA).1

-- f(A) commutes with every defined g(A)
/-- If `f(A)` and `g(A)` are both defined, they commute: `f(A)g(A) = g(A)f(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-mul-matFun-comm"
  (title := "$f(A)$ commutes with $g(A)$")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ and $g(x) = \sum_{k \ge 0} d_k x^k$ with $c_k, d_k \in \mathbb K$, and let $A \in
    \mathbb K^{n\times n}$ be such that $f(A)$ and $g(A)$ (\cref{def:matFun}) are both defined
    (\cref{def:isMatFunDefined}). Then
    \[
    f(A)\,g(A) = g(A)\,f(A) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(i).
  -/)
  (proof := /-- Let $p_N$ and $q_M$ be the partial sums (\cref{def:matPartialSum}) of $f$ and
    $g$. Any two polynomials in $A$ commute, so $p_N(A)q_M(A) = q_M(A)p_N(A)$. Letting
    $N \to \infty$ with $M$ fixed gives $f(A)q_M(A) = q_M(A)f(A)$, by continuity of
    multiplication by a fixed matrix; letting $M \to \infty$ gives $f(A)g(A) = g(A)f(A)$. -/)]
theorem matFun_mul_matFun_comm {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) (d : ℕ → 𝕂)
    (hd : IsMatFunDefined d A) :
    matFun c A * matFun d A = matFun d A * matFun c A :=
  (fprops c A hA).2.1 d hd

-- f(Aᵀ) is defined when f(A) is
/-- If `f(A)` is defined, so is `f(Aᵀ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:isMatFunDefined-transpose"
  (title := "$f(A^{\\mathsf{T}})$ is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A \in \mathbb K^{n\times n}$ be such that $f(A)$ is
    defined (\cref{def:isMatFunDefined}). Then $f(A^{\mathsf{T}})$ is defined.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(ii).
  -/)
  (proof := /-- The partial sums (\cref{def:matPartialSum}) satisfy $p_N(A^{\mathsf{T}}) =
    p_N(A)^{\mathsf{T}}$, since $(A^k)^{\mathsf{T}} = (A^{\mathsf{T}})^k$. Transposition is
    continuous, so $p_N(A^{\mathsf{T}}) \to f(A)^{\mathsf{T}}$ converges. -/)]
theorem isMatFunDefined_transpose {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) :
    IsMatFunDefined c Aᵀ :=
  (fprops c A hA).2.2.1

-- f(Aᵀ) = f(A)ᵀ
/-- If `f(A)` is defined, `f(Aᵀ) = f(A)ᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-transpose"
  (title := "$f(A^{\\mathsf{T}}) = f(A)^{\\mathsf{T}}$")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A \in \mathbb K^{n\times n}$ be such that $f(A)$
    (\cref{def:matFun}) is defined (\cref{def:isMatFunDefined}). Then
    \[
    f(A^{\mathsf{T}}) = f(A)^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(ii).
  -/)
  (proof := /-- The partial sums (\cref{def:matPartialSum}) satisfy $p_N(A^{\mathsf{T}}) =
    p_N(A)^{\mathsf{T}}$, since $(A^k)^{\mathsf{T}} = (A^{\mathsf{T}})^k$. Transposition is
    continuous, so $p_N(A^{\mathsf{T}}) \to f(A)^{\mathsf{T}}$, and the limit is
    $f(A^{\mathsf{T}})$. -/)]
theorem matFun_transpose {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) :
    matFun c Aᵀ = (matFun c A)ᵀ :=
  (fprops c A hA).2.2.2.1

-- Eigenvectors of A are eigenvectors of f(A)
/-- If `f(A)` is defined, `Ax = λx` with `x ≠ 0`, and `|λ| < r`, then `f(A)x = f(λ)x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-mulVec-eq-smul-of-mulVec-eq-smul"
  (title := "Eigenvectors of $A$ are eigenvectors of $f(A)$")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A \in \mathbb K^{n\times n}$ be such that $f(A)$ (\cref{def:matFun}) is defined
    (\cref{def:isMatFunDefined}). If $x \in \mathbb K^n$, $x \ne 0$, $Ax = \lambda x$ and
    $\left|\lambda\right| < r$, then
    \[
    f(A)\,x = f(\lambda)\,x ,
    \]
    where $f(\lambda) = \sum_{k \ge 0} c_k \lambda^k$ (\cref{def:powSeriesFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(iii).
  -/)
  (proof := /-- From $Ax = \lambda x$, $A^kx = \lambda^kx$ for every $k$, so the partial sums
    (\cref{def:matPartialSum}) satisfy $p_N(A)x = p_N(\lambda)x$. As $N \to \infty$ the left side
    tends to $f(A)x$, since evaluation at $x$ is continuous, and the right side tends to
    $f(\lambda)x$, since $\left|\lambda\right| < r$. -/)]
theorem matFun_mulVec_eq_smul_of_mulVec_eq_smul {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) (x : Fin n → 𝕂) (μ : 𝕂)
    (hx0 : x ≠ 0) (hx : A *ᵥ x = μ • x) (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    matFun c A *ᵥ x = powSeriesFun c μ • x :=
  (fprops c A hA).2.2.2.2.1 x μ hx0 hx hμ

-- f of an upper triangular matrix is upper triangular
/-- If `f(A)` is defined, `A` is upper triangular and each `|aᵢᵢ| < r`, then `f(A)` is upper
triangular.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-apply-eq-zero-of-lt"
  (title := "$f$ of an upper triangular matrix is upper triangular")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A \in \mathbb K^{n\times n}$ be such that $f(A)$ (\cref{def:matFun}) is defined
    (\cref{def:isMatFunDefined}). If $A$ is upper triangular ($a_{ij} = 0$ for $j < i$) and
    $\left|a_{ii}\right| < r$ for every $i$, then $f(A)$ is upper triangular: $f(A)_{ij} = 0$
    for $j < i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(iv).
  -/)
  (proof := /-- Powers of an upper triangular matrix are upper triangular, so every partial sum
    $p_N(A)$ (\cref{def:matPartialSum}) has $p_N(A)_{ij} = 0$ for $j < i$. Convergence is
    entrywise, so the limit $f(A)$ has the same zero entries. -/)]
theorem matFun_apply_eq_zero_of_lt {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A)
    (hU : ∀ i j : Fin n, j < i → A i j = 0) (hr : ∀ i, (‖A i i‖₊ : ENNReal) < powRadius c) :
    ∀ i j : Fin n, j < i → matFun c A i j = 0 :=
  ((fprops c A hA).2.2.2.2.2 hU hr).1

-- The diagonal of f of an upper triangular matrix
/-- If `f(A)` is defined, `A` is upper triangular and each `|aᵢᵢ| < r`, then the diagonal of
`f(A)` is `f(a₁₁), …, f(aₙₙ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.6. -/
@[blueprint "thm:matFun-apply-self-of-upperTriangular"
  (title := "The diagonal of $f$ of an upper triangular matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A \in \mathbb K^{n\times n}$ be such that $f(A)$ (\cref{def:matFun}) is defined
    (\cref{def:isMatFunDefined}). If $A$ is upper triangular ($a_{ij} = 0$ for $j < i$) and
    $\left|a_{ii}\right| < r$ for every $i$, then
    \[
    f(A)_{ii} = f(a_{ii}) \qquad \text{for every } i,
    \]
    where $f(a_{ii}) = \sum_{k \ge 0} c_k a_{ii}^k$ (\cref{def:powSeriesFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.6(iv).
  -/)
  (proof := /-- For upper triangular $A$, $(A^k)_{ii} = a_{ii}^k$, so the diagonal of the
    partial sum $p_N(A)$ (\cref{def:matPartialSum}) is $(p_N(a_{11}), \dots, p_N(a_{nn}))$.
    Convergence is entrywise, and $p_N(a_{ii}) \to f(a_{ii})$ because $\left|a_{ii}\right| < r$.
    -/)]
theorem matFun_apply_self_of_upperTriangular {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A)
    (hU : ∀ i j : Fin n, j < i → A i j = 0) (hr : ∀ i, (‖A i i‖₊ : ENNReal) < powRadius c) :
    ∀ i, matFun c A i i = powSeriesFun c (A i i) :=
  ((fprops c A hA).2.2.2.2.2 hU hr).2

-- f(A₂) is defined iff f(A₁) is, for similar A₁, A₂
/-- If `A₂ = MA₁M⁻¹` with `M` invertible, `f(A₂)` is defined if and only if `f(A₁)` is.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.2. -/
@[blueprint "thm:isMatFunDefined-conj-iff"
  (title := "$f$ is defined at similar matrices together")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A_1, A_2, M \in \mathbb K^{n\times n}$ with $M$
    invertible and $A_2 = M A_1 M^{-1}$. Then $f(A_2)$ is defined if and only if $f(A_1)$ is
    defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.2.
  -/)
  (proof := /-- The inner factors $M^{-1}M$ cancel, so $A_2^k = M A_1^k M^{-1}$ and the partial
    sums (\cref{def:matPartialSum}) satisfy $p_N(A_2) = M\,p_N(A_1)\,M^{-1}$, and conversely
    $p_N(A_1) = M^{-1}p_N(A_2)M$. Multiplication by fixed matrices is continuous, so either
    sequence converges if the other does. -/)]
theorem isMatFunDefined_conj_iff {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A₁ A₂ M : Matrix (Fin n) (Fin n) 𝕂) (hM : IsUnit M.det) (hA : A₂ = M * A₁ * M⁻¹) :
    IsMatFunDefined c A₂ ↔ IsMatFunDefined c A₁ :=
  (fun_similar c A₁ A₂ M hM hA).1

-- Functions of similar matrices
/-- If `A₂ = MA₁M⁻¹` with `M` invertible and `f(A₁)` is defined, then `f(A₂) = Mf(A₁)M⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.2. -/
@[blueprint "thm:matFun-conj"
  (title := "Functions of similar matrices")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A_1, A_2, M \in \mathbb K^{n\times n}$ with $M$
    invertible and $A_2 = M A_1 M^{-1}$. If $f(A_1)$ is defined (\cref{def:isMatFunDefined}), then
    \[
    f(A_2) = M\, f(A_1)\, M^{-1}
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.2.
  -/)
  (proof := /-- The inner factors $M^{-1}M$ cancel, so $A_2^k = M A_1^k M^{-1}$ and the partial
    sums (\cref{def:matPartialSum}) satisfy $p_N(A_2) = M\,p_N(A_1)\,M^{-1}$. If $p_N(A_1) \to
    f(A_1)$ then, since multiplication by the fixed matrices $M$ and $M^{-1}$ is continuous,
    $p_N(A_2) \to Mf(A_1)M^{-1}$. -/)]
theorem matFun_conj {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A₁ A₂ M : Matrix (Fin n) (Fin n) 𝕂) (hM : IsUnit M.det) (hA : A₂ = M * A₁ * M⁻¹)
    (h₁ : IsMatFunDefined c A₁) :
    matFun c A₂ = M * matFun c A₁ * M⁻¹ :=
  (fun_similar c A₁ A₂ M hM hA).2 h₁

-- f is defined at a block diagonal matrix iff at each block
/-- For `A = diag(A₁, …, A_q)` with square blocks, `f(A)` is defined if and only if each `f(Aᵢ)`
is.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 6.1. -/
@[blueprint "thm:isMatFunDefined-blockDiagonal-iff"
  (title := "$f$ is defined at a block diagonal matrix iff at each block")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A_0, \dots, A_{q-1}$ be square matrices over
    $\mathbb K$, $A_b$ of size $k_b \times k_b$. Then $f\bigl(\operatorname{Diag}(A_0, \dots,
    A_{q-1})\bigr)$ is defined if and only if $f(A_b)$ is defined for every $b$
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~6.1.
  -/)
  (proof := /-- Sums and products of block diagonal matrices with the same block structure are
    computed block by block, so the partial sums (\cref{def:matPartialSum}) satisfy
    $p_N(\operatorname{Diag}(A_0, \dots, A_{q-1})) = \operatorname{Diag}(p_N(A_0), \dots,
    p_N(A_{q-1}))$. Entrywise convergence of the left side is entrywise convergence of every
    block. -/)]
theorem isMatFunDefined_blockDiagonal'_iff {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ}
    {k : Fin q → ℕ} (A : (b : Fin q) → Matrix (Fin (k b)) (Fin (k b)) 𝕂) :
    IsMatFunDefined c (blockDiagonal' A) ↔ ∀ b, IsMatFunDefined c (A b) :=
  (fun_blockdiag c A).1

-- Functions of block diagonal matrices
/-- For `A = diag(A₁, …, A_q)` with square blocks, if each `f(Aᵢ)` is defined then
`f(A) = diag(f(A₁), …, f(A_q))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 6.1. -/
@[blueprint "thm:matFun-blockDiagonal"
  (title := "Functions of block diagonal matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A_0, \dots, A_{q-1}$ be square matrices over
    $\mathbb K$, $A_b$ of size $k_b \times k_b$. If $f(A_b)$ is defined
    (\cref{def:isMatFunDefined}) for every $b$, then
    \[
    f\bigl(\operatorname{Diag}(A_0, \dots, A_{q-1})\bigr)
    = \operatorname{Diag}\bigl(f(A_0), \dots, f(A_{q-1})\bigr)
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~6.1.
  -/)
  (proof := /-- Sums and products of block diagonal matrices with the same block structure are
    computed block by block, so the partial sums (\cref{def:matPartialSum}) satisfy
    $p_N(\operatorname{Diag}(A_0, \dots, A_{q-1})) = \operatorname{Diag}(p_N(A_0), \dots,
    p_N(A_{q-1}))$. Forming the block diagonal matrix is continuous, so the right side tends to
    $\operatorname{Diag}(f(A_0), \dots, f(A_{q-1}))$. -/)]
theorem matFun_blockDiagonal' {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} {k : Fin q → ℕ}
    (A : (b : Fin q) → Matrix (Fin (k b)) (Fin (k b)) 𝕂) (hA : ∀ b, IsMatFunDefined c (A b)) :
    matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b) :=
  (fun_blockdiag c A).2 hA

-- f is defined at a diagonalizable matrix inside the radius
/-- If `A = MΛM⁻¹` with `M` invertible, `Λ = diag(λᵢ)` and `|λᵢ| < r` for all `i`, then `f(A)`
is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.3. -/
@[blueprint "thm:isMatFunDefined-of-eq-conj-diagonal"
  (title := "$f$ is defined at a diagonalizable matrix")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A = M\Lambda M^{-1}$ with $M \in \mathbb K^{n\times n}$ invertible and $\Lambda =
    \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$. If $\left|\lambda_i\right| < r$ for every
    $i$, then $f(A)$ is defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.3.
  -/)
  (proof := /-- The partial sums (\cref{def:matPartialSum}) of a diagonal matrix are
    $p_N(\Lambda) = \operatorname{Diag}(p_N(\lambda_1), \dots, p_N(\lambda_n))$, and
    $p_N(\lambda_i) \to f(\lambda_i)$ because $\left|\lambda_i\right| < r$, so $f(\Lambda)$ is
    defined. By \cref{thm:isMatFunDefined-conj-iff}, so is $f(A)$. -/)]
theorem isMatFunDefined_of_eq_conj_diagonal {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂) (hM : IsUnit M.det)
    (hA : A = M * diagonal d * M⁻¹) (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A :=
  (fun_diag c A M d hM hA hr).1

-- f(A) = M f(Λ) M⁻¹ for a diagonalizable matrix
/-- If `A = MΛM⁻¹` with `M` invertible, `Λ = diag(λᵢ)` and `|λᵢ| < r` for all `i`, then
`f(A) = Mf(Λ)M⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.3. -/
@[blueprint "thm:matFun-eq-conj-matFun-diagonal"
  (title := "$f(A) = M f(\\Lambda) M^{-1}$")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A = M\Lambda M^{-1}$ with $M \in \mathbb K^{n\times n}$ invertible and $\Lambda =
    \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$. If $\left|\lambda_i\right| < r$ for every
    $i$, then
    \[
    f(A) = M\, f(\Lambda)\, M^{-1}
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.3.
  -/)
  (proof := /-- The partial sums (\cref{def:matPartialSum}) of a diagonal matrix are
    $p_N(\Lambda) = \operatorname{Diag}(p_N(\lambda_1), \dots, p_N(\lambda_n))$, and
    $p_N(\lambda_i) \to f(\lambda_i)$ because $\left|\lambda_i\right| < r$, so $f(\Lambda)$ is
    defined. Apply \cref{thm:matFun-conj} with $A_1 = \Lambda$ and $A_2 = A$. -/)]
theorem matFun_eq_conj_matFun_diagonal {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂) (hM : IsUnit M.det)
    (hA : A = M * diagonal d * M⁻¹) (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    matFun c A = M * matFun c (diagonal d) * M⁻¹ :=
  (fun_diag c A M d hM hA hr).2.1

-- Functions of diagonalizable matrices
/-- If `A = MΛM⁻¹` with `M` invertible, `Λ = diag(λᵢ)` and `|λᵢ| < r` for all `i`, then
`f(A) = M diag(f(λ₁), …, f(λₙ)) M⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.3. -/
@[blueprint "thm:matFun-eq-conj-diagonal"
  (title := "Functions of diagonalizable matrices")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $A = M\Lambda M^{-1}$ with $M \in \mathbb K^{n\times n}$ invertible and $\Lambda =
    \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$. If $\left|\lambda_i\right| < r$ for every
    $i$, then
    \[
    f(A) = M \begin{bmatrix}f(\lambda_1) & & \\ & \ddots & \\ & & f(\lambda_n)\end{bmatrix} M^{-1}
    \]
    (\cref{def:matFun}), where $f(\lambda_i) = \sum_{k \ge 0} c_k \lambda_i^k$
    (\cref{def:powSeriesFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.3.
  -/)
  (proof := /-- The partial sums (\cref{def:matPartialSum}) of a diagonal matrix are
    $p_N(\Lambda) = \operatorname{Diag}(p_N(\lambda_1), \dots, p_N(\lambda_n))$, and
    $p_N(\lambda_i) \to f(\lambda_i)$ because $\left|\lambda_i\right| < r$, so $f(\Lambda) =
    \operatorname{Diag}(f(\lambda_1), \dots, f(\lambda_n))$. Apply \cref{thm:matFun-conj} with
    $A_1 = \Lambda$ and $A_2 = A$. -/)]
theorem matFun_eq_conj_diagonal {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂) (hM : IsUnit M.det)
    (hA : A = M * diagonal d * M⁻¹) (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    matFun c A = M * diagonal (fun i => powSeriesFun c (d i)) * M⁻¹ :=
  (fun_diag c A M d hM hA hr).2.2

-- f is defined at a Jordan block inside the radius
/-- If `|λ| < r`, `f(J_k(λ))` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.4. -/
@[blueprint "thm:isMatFunDefined-jordanBlock"
  (title := "$f$ is defined at a Jordan block")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$ and radius of convergence $r$ (\cref{def:powRadius}), and let
    $\lambda \in \mathbb K$ with $\left|\lambda\right| < r$. Then $f(J_k(\lambda))$ is defined
    (\cref{def:isMatFunDefined}), where $J_k(\lambda)$ is the Jordan block
    (\cref{def:jordanBlock}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.4.
  -/)
  (proof := /-- Write $J_k(\lambda) = \lambda I + S$ with $S = J_k(0)$. Since $\lambda I$ commutes
    with $S$ and $S^j = 0$ for $j \ge k$, the binomial theorem gives $J_k(\lambda)^m =
    \sum_{j<k} \binom{m}{j}\lambda^{m-j}S^j$. Exchanging the two finite sums, the partial sums
    (\cref{def:matPartialSum}) are $p_N(J_k(\lambda)) = \sum_{j<k} \bigl(\sum_{m \le N} c_m
    \binom{m}{j}\lambda^{m-j}\bigr) S^j$, and each inner sum converges, to $f^{(j)}(\lambda)/j!$,
    because $\left|\lambda\right| < r$ and a power series may be differentiated term by term
    inside its radius of convergence. -/)]
theorem isMatFunDefined_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanBlock k μ) :=
  (fun_jordanBlock c k μ hμ).1

-- Functions of Jordan blocks
/-- If `|λ| < r`, `f(J_k(λ)) = ∑_{j<k} f^{(j)}(λ)/j! Sʲ` with `S = J_k(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.4. -/
@[blueprint "thm:matFun-jordanBlock"
  (title := "Functions of Jordan blocks")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ (\cref{def:powSeriesFun}) with $c_k \in \mathbb K$ and radius of convergence $r$
    (\cref{def:powRadius}), and let $\lambda \in \mathbb K$ with $\left|\lambda\right| < r$. Then
    \[
    f\bigl(J_k(\lambda)\bigr) = \sum_{j=0}^{k-1} \frac{f^{(j)}(\lambda)}{j!}\, S^j ,
    \qquad S = J_k(0),
    \]
    where $J_k(\lambda)$ is the Jordan block (\cref{def:jordanBlock}) and $f(J_k(\lambda))$ is as
    in \cref{def:matFun}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.4.
  -/)
  (proof := /-- Write $J_k(\lambda) = \lambda I + S$. Since $\lambda I$ commutes with $S$ and $S^j
    = 0$ for $j \ge k$, the binomial theorem gives $J_k(\lambda)^m = \sum_{j<k}
    \binom{m}{j}\lambda^{m-j}S^j$. Exchanging the two finite sums, the partial sums
    (\cref{def:matPartialSum}) are
    \[
    p_N\bigl(J_k(\lambda)\bigr) = \sum_{j=0}^{k-1} \Bigl(\sum_{m=0}^{N} c_m
    \binom{m}{j}\lambda^{m-j}\Bigr) S^j .
    \]
    The inner sum is $p_N^{(j)}(\lambda)/j!$, and it tends to $f^{(j)}(\lambda)/j!$ because
    $\left|\lambda\right| < r$ and a power series may be differentiated term by term inside its
    radius of convergence. -/)]
theorem matFun_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    matFun c (jordanBlock k μ) = ∑ j ∈ Finset.range k,
      (iteratedDeriv j (powSeriesFun c) μ / (j.factorial : 𝕂)) • jordanBlock k (0 : 𝕂) ^ j :=
  (fun_jordanBlock c k μ hμ).2.1

-- The entries of f of a Jordan block
/-- If `|λ| < r`, `f(J_k(λ))` is the upper triangular Toeplitz matrix whose `j`th superdiagonal
is `f^{(j)}(λ)/j!`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.4. -/
@[blueprint "thm:matFun-jordanBlock-apply"
  (title := "The entries of $f$ of a Jordan block")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ (\cref{def:powSeriesFun}) with $c_k \in \mathbb K$ and radius of convergence $r$
    (\cref{def:powRadius}), and let $\lambda \in \mathbb K$ with $\left|\lambda\right| < r$. Then
    for all $i, j < k$
    \[
    f\bigl(J_k(\lambda)\bigr)_{ij} =
    \begin{cases} \dfrac{f^{(j-i)}(\lambda)}{(j-i)!} & i \le j,\\[1ex] 0 & i > j, \end{cases}
    \]
    that is,
    \[
    f\bigl(J_k(\lambda)\bigr)
    = \begin{bmatrix}f(\lambda) & f'(\lambda) & \dfrac{f''(\lambda)}{2!} & \cdots &
    \dfrac{f^{(k-1)}(\lambda)}{(k-1)!}\\[1ex]
     & f(\lambda) & f'(\lambda) & \ddots & \vdots\\
     & & f(\lambda) & \ddots & \dfrac{f''(\lambda)}{2!}\\
     & & & \ddots & f'(\lambda)\\
     & & & & f(\lambda)\end{bmatrix} ,
    \]
    where $J_k(\lambda)$ is the Jordan block (\cref{def:jordanBlock}) and $f(J_k(\lambda))$ is as
    in \cref{def:matFun}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.4.
  -/)
  (proof := /-- By \cref{thm:matFun-jordanBlock}, $f(J_k(\lambda)) = \sum_{l<k}
    \frac{f^{(l)}(\lambda)}{l!} S^l$ with $S = J_k(0)$. The matrix $S^l$ has ones on the $l$th
    superdiagonal ($S^l_{ij} = 1$ exactly when $j = i + l$) and zeros elsewhere, so the $(i, j)$
    entry of the sum is $f^{(j-i)}(\lambda)/(j-i)!$ when $i \le j$ and $0$ otherwise. -/)]
theorem matFun_jordanBlock_apply {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    ∀ i j : Fin k, matFun c (jordanBlock k μ) i j =
      if i ≤ j then iteratedDeriv ((j : ℕ) - i) (powSeriesFun c) μ /
        (((j : ℕ) - i).factorial : 𝕂) else 0 :=
  (fun_jordanBlock c k μ hμ).2.2

-- f(A) is defined when every eigenvalue lies inside the radius
/-- For a Jordan decomposition `A = MJM⁻¹` with `|λ| < r` for every eigenvalue `λ` of `A`,
`f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:isMatFunDefined-of-eq-conj-jordanMatrix"
  (title := "$f(A)$ is defined when the eigenvalues lie inside the radius")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ with $c_k \in \mathbb C$ and radius of
    convergence $r$ (\cref{def:powRadius}). Let $J = \operatorname{Diag}\bigl(J_{k_0}(\mu_0),
    \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    of sizes $k_b \ge 1$, $k_0 + \dots + k_{q-1} = n$, placed consecutively along the diagonal, and
    let $A = MJM^{-1}$ with $M \in \mathbb C^{n\times n}$ invertible. If $\left|\lambda\right| < r$
    for every eigenvalue $\lambda$ of $A$, then $f(A)$ is defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- Each $\mu_b$ is an eigenvalue of $J$, hence of $A$, so $\left|\mu_b\right| < r$.
    By \cref{thm:isMatFunDefined-jordanBlock} every $f(J_{k_b}(\mu_b))$ is defined, so by
    \cref{thm:isMatFunDefined-blockDiagonal-iff} $f(J)$ is defined (reindexing the rows and
    columns commutes with the partial sums), and by \cref{thm:isMatFunDefined-conj-iff} so is
    $f(A)$. -/)]
theorem isMatFunDefined_of_eq_conj_jordanMatrix (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ)
    {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b)
    (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A :=
  (fun_jordan c A M μ k h hk hM hA hr).1

-- f(A) = M f(J) M⁻¹ for the Jordan decomposition
/-- For a Jordan decomposition `A = MJM⁻¹` with `|λ| < r` for every eigenvalue `λ` of `A`,
`f(A) = Mf(J)M⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:matFun-eq-conj-matFun-jordanMatrix"
  (title := "$f(A) = M f(J) M^{-1}$")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ with $c_k \in \mathbb C$ and radius of
    convergence $r$ (\cref{def:powRadius}). Let $J = \operatorname{Diag}\bigl(J_{k_0}(\mu_0),
    \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    of sizes $k_b \ge 1$, $k_0 + \dots + k_{q-1} = n$, placed consecutively along the diagonal, and
    let $A = MJM^{-1}$ with $M \in \mathbb C^{n\times n}$ invertible. If $\left|\lambda\right| < r$
    for every eigenvalue $\lambda$ of $A$, then
    \[
    f(A) = M\, f(J)\, M^{-1}
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- Each $\mu_b$ is an eigenvalue of $J$, hence of $A$, so $\left|\mu_b\right| < r$.
    By \cref{thm:isMatFunDefined-jordanBlock} and \cref{thm:isMatFunDefined-blockDiagonal-iff},
    $f(J)$ is defined, and \cref{thm:matFun-conj} gives $f(A) = Mf(J)M^{-1}$. -/)]
theorem matFun_eq_conj_matFun_jordanMatrix (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ)
    {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b)
    (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    matFun c A = M * matFun c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) * M⁻¹ :=
  (fun_jordan c A M μ k h hk hM hA hr).2.1

-- f(J) is defined for the Jordan matrix of A
/-- For a Jordan decomposition `A = MJM⁻¹` with `|λ| < r` for every eigenvalue `λ` of `A`,
`f(J)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:isMatFunDefined-jordanMatrix-of-eq-conj"
  (title := "$f(J)$ is defined")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ with $c_k \in \mathbb C$ and radius of
    convergence $r$ (\cref{def:powRadius}). Let $J = \operatorname{Diag}\bigl(J_{k_0}(\mu_0),
    \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    of sizes $k_b \ge 1$, $k_0 + \dots + k_{q-1} = n$, placed consecutively along the diagonal, and
    let $A = MJM^{-1}$ with $M \in \mathbb C^{n\times n}$ invertible. If $\left|\lambda\right| < r$
    for every eigenvalue $\lambda$ of $A$, then $f(J)$ is defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- Each $\mu_b$ is an eigenvalue of $J$, hence of $A$, so $\left|\mu_b\right| < r$.
    By \cref{thm:isMatFunDefined-jordanBlock} every $f(J_{k_b}(\mu_b))$ is defined, so by
    \cref{thm:isMatFunDefined-blockDiagonal-iff} $f$ of the block diagonal matrix is defined, and
    reindexing rows and columns commutes with the partial sums (\cref{def:matPartialSum}). -/)]
theorem isMatFunDefined_jordanMatrix_of_eq_conj (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ)
    {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b)
    (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) :=
  (fun_jordan c A M μ k h hk hM hA hr).2.2.1

-- f(J) is the block diagonal of the f(J_k(λ))
/-- For a Jordan decomposition `A = MJM⁻¹` with `|λ| < r` for every eigenvalue `λ` of `A`,
`f(J)` is the block diagonal matrix of the `f(J_{k_b}(λ_b))`, laid out as `J`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:matFun-jordanMatrix-eq-reindex-blockDiagonal"
  (title := "$f(J)$ is block diagonal")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ with $c_k \in \mathbb C$ and radius of
    convergence $r$ (\cref{def:powRadius}). Let $J = \operatorname{Diag}\bigl(J_{k_0}(\mu_0),
    \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    of sizes $k_b \ge 1$, $k_0 + \dots + k_{q-1} = n$, placed consecutively along the diagonal, and
    let $A = MJM^{-1}$ with $M \in \mathbb C^{n\times n}$ invertible. If $\left|\lambda\right| < r$
    for every eigenvalue $\lambda$ of $A$, then
    \[
    f(J) = \operatorname{Diag}\Bigl(f\bigl(J_{k_0}(\mu_0)\bigr), \dots,
    f\bigl(J_{k_{q-1}}(\mu_{q-1})\bigr)\Bigr)
    \]
    (\cref{def:matFun}), with the blocks placed as in $J$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- Each $\mu_b$ is an eigenvalue of $J$, hence of $A$, so $\left|\mu_b\right| < r$,
    and every $f(J_{k_b}(\mu_b))$ is defined by \cref{thm:isMatFunDefined-jordanBlock}.
    \cref{thm:matFun-blockDiagonal} computes $f$ of the block diagonal matrix block by block, and
    reindexing rows and columns commutes with the partial sums (\cref{def:matPartialSum}) and is
    continuous, hence commutes with $f$. -/)]
theorem matFun_jordanMatrix_eq_reindex_blockDiagonal' (c : ℕ → ℂ)
    (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    matFun c (jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h))) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) :=
  (fun_jordan c A M μ k h hk hM hA hr).2.2.2.1

-- The Jordan blocks of A: f(J_k(λ)) by Taylor coefficients
/-- For a Jordan decomposition `A = MJM⁻¹` with `|λ| < r` for every eigenvalue `λ` of `A`,
each block of `f(J)` is `f(J_{k_b}(λ_b)) = ∑_{j<k_b} f^{(j)}(λ_b)/j! Sʲ`, `S = J_{k_b}(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:matFun-jordanBlock-of-eq-conj-jordanMatrix"
  (title := "The blocks of $f(J)$")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) with $c_k \in
    \mathbb C$ and radius of convergence $r$ (\cref{def:powRadius}). Let $J =
    \operatorname{Diag}\bigl(J_{k_0}(\mu_0), \dots, J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan
    matrix (\cref{def:jordanMatrix}) with blocks of sizes $k_b \ge 1$, $k_0 + \dots + k_{q-1} =
    n$, placed consecutively along the diagonal, and let $A = MJM^{-1}$ with $M \in \mathbb
    C^{n\times n}$ invertible. If $\left|\lambda\right| < r$ for every eigenvalue $\lambda$ of
    $A$, then for every block $b$
    \[
    f\bigl(J_{k_b}(\mu_b)\bigr) = \sum_{j=0}^{k_b-1} \frac{f^{(j)}(\mu_b)}{j!}\, S^j ,
    \qquad S = J_{k_b}(0)
    \]
    (\cref{def:matFun}, \cref{def:jordanBlock}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- Each $\mu_b$ is an eigenvalue of $J$ (with eigenvector the first basis vector of
    its block), hence of $A$, so $\left|\mu_b\right| < r$; apply
    \cref{thm:matFun-jordanBlock}. -/)]
theorem matFun_jordanBlock_of_eq_conj_jordanMatrix (c : ℕ → ℂ)
    (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    ∀ b, matFun c (jordanBlock (k b) (μ b)) = ∑ j ∈ Finset.range (k b),
      (iteratedDeriv j (powSeriesFun c) (μ b) / (j.factorial : ℂ)) •
        jordanBlock (k b) (0 : ℂ) ^ j :=
  (fun_jordan c A M μ k h hk hM hA hr).2.2.2.2

-- For entire f, f(A) depends only on derivatives at the eigenvalues
/-- If `f` and `g` have infinite radius of convergence and, at the eigenvalue `λ_b` of each Jordan
block of `A = MJM⁻¹`, their derivatives of order `< k_b` agree, then `f(A) = g(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.5. -/
@[blueprint "thm:matFun-eq-of-iteratedDeriv-eq-of-powRadius-eq-top"
  (title := "For entire $f$, $f(A)$ depends only on derivatives at the eigenvalues")
  (statement := /-- Let $f(x) = \sum_{k \ge 0} c_k x^k$ and $g(x) = \sum_{k \ge 0} c'_k x^k$
    (\cref{def:powSeriesFun}) with $c_k, c'_k \in \mathbb C$, both with radius of convergence
    $r = \infty$ (\cref{def:powRadius}). Let $J = \operatorname{Diag}\bigl(J_{k_0}(\mu_0), \dots,
    J_{k_{q-1}}(\mu_{q-1})\bigr)$ be a Jordan matrix (\cref{def:jordanMatrix}) with blocks of
    sizes $k_b$, $k_0 + \dots + k_{q-1} = n$, placed consecutively along the diagonal, and let $A
    = MJM^{-1}$ with $M \in \mathbb C^{n\times n}$ invertible. If
    \[
    f^{(j)}(\mu_b) = g^{(j)}(\mu_b) \qquad \text{for every block } b \text{ and every } j < k_b,
    \]
    then $f(A) = g(A)$ (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.5.
  -/)
  (proof := /-- With $r = \infty$ every $\left|\mu_b\right| < r$. By \cref{thm:matFun-conj},
    \cref{thm:matFun-blockDiagonal} and reindexing, $f(A) = M f(J) M^{-1}$ with $f(J)$ the block
    diagonal matrix of the $f(J_{k_b}(\mu_b))$, and likewise for $g$. By
    \cref{thm:matFun-jordanBlock}, $f(J_{k_b}(\mu_b)) = \sum_{j<k_b} f^{(j)}(\mu_b)/j!\,S^j$
    involves only the derivatives of order $j < k_b$ at $\mu_b$, which agree with those of $g$.
    -/)]
theorem matFun_eq_of_iteratedDeriv_eq_of_powRadius_eq_top (c : ℕ → ℂ) (hc : powRadius c = ⊤)
    (c' : ℕ → ℂ) (hc' : powRadius c' = ⊤) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
    (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k (finSigmaFinEquiv.trans (finCongr h)) * M⁻¹)
    (hder : ∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
      iteratedDeriv j (powSeriesFun c') (μ b)) :
    matFun c A = matFun c' A :=
  (fun_jordan_entire c hc).2 c' hc' A M μ k h hM hA hder

-- f(A) lies in the span of I, A, …, A^{n-1}
/-- If `f(A)` is defined, `f(A) ∈ span{I, A, …, A^{n-1}}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.7. -/
@[blueprint "thm:matFun-mem-span-pow"
  (title := "$f(A)$ lies in the span of the first $n$ powers")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A \in \mathbb K^{n\times n}$ be such that $f(A)$
    (\cref{def:matFun}) is defined (\cref{def:isMatFunDefined}). Then
    \[
    f(A) \in \operatorname{span}_{\mathbb K}\{I, A, \dots, A^{n-1}\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.7.
  -/)
  (proof := /-- By the Cayley--Hamilton theorem every power $A^k$ lies in $V =
    \operatorname{span}\{I, A, \dots, A^{n-1}\}$, so every partial sum $p_N(A)$
    (\cref{def:matPartialSum}) lies in $V$. A subspace of the finite-dimensional space $\mathbb
    K^{n\times n}$ is closed, so the limit $f(A)$ lies in $V$. -/)]
theorem matFun_mem_span_pow {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) :
    matFun c A ∈ Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ)) :=
  (fun_finite_sum c A hA).1

-- From infinite to finite sums
/-- If `f(A)` is defined, there are scalars `α₀, …, α_{n-1}` with `f(A) = ∑ αᵢAⁱ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 6.7. -/
@[blueprint "thm:exists-matFun-eq-sum-smul-pow"
  (title := "From infinite to finite sums")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $f(x) = \sum_{k \ge 0} c_k
    x^k$ with $c_k \in \mathbb K$, and let $A \in \mathbb K^{n\times n}$ be such that $f(A)$
    (\cref{def:matFun}) is defined (\cref{def:isMatFunDefined}). Then there exist scalars
    $\alpha_0, \dots, \alpha_{n-1} \in \mathbb K$ (depending on $f$ and $A$) such that
    \[
    f(A) = \alpha_{n-1}A^{n-1} + \dots + \alpha_1 A + \alpha_0 I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~6.7.
  -/)
  (proof := /-- By \cref{thm:matFun-mem-span-pow}, $f(A) \in \operatorname{span}\{I, A, \dots,
    A^{n-1}\}$; an element of the span of finitely many vectors is a linear combination of them.
    -/)]
theorem exists_matFun_eq_sum_smul_pow {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (A : Matrix (Fin n) (Fin n) 𝕂) (hA : IsMatFunDefined c A) :
    ∃ α : Fin n → 𝕂, matFun c A = ∑ i, α i • A ^ (i : ℕ) :=
  (fun_finite_sum c A hA).2

/-! ## Lane D: chapter 6 results (Corollary 6.1, Theorems 6.7–6.8, Corollaries 6.2–6.3),
one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

/-! ### Corollary 6.1 (`cayley_powers`) -/

-- Powers of A lie in span{I, A, …, Aⁿ⁻¹}
/-- Every power `Aᵏ` of a real `n × n` matrix lies in `span{I, A, …, Aⁿ⁻¹}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.1. -/
@[blueprint "thm:pow-mem-span-pow"
  (title := "Powers of A")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$. Then for every integer $k \ge 0$,
    \[
    A^k \in \operatorname{span}\{I, A, A^2, \dots, A^{n-1}\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.1.
  -/)
  (proof := /-- Divide $\lambda^k$ by the characteristic polynomial: $\lambda^k = q(\lambda)
    \chi_A(\lambda) + \rho(\lambda)$ with $\deg \rho < n$. By the Cayley--Hamilton theorem
    $\chi_A(A) = 0$, so $A^k = \rho(A)$, a linear combination of $I, A, \dots, A^{n-1}$. -/)]
theorem pow_mem_span_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    A ^ k ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ)) :=
  (cayley_powers A).1 k

-- The inverse lies in span{I, A, …, Aⁿ⁻¹}
/-- If `A` is invertible, `A⁻¹` lies in `span{I, A, …, Aⁿ⁻¹}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.1. -/
@[blueprint "thm:inv-mem-span-pow"
  (title := "The inverse is a polynomial in A")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible. Then
    \[
    A^{-1} \in \operatorname{span}\{I, A, A^2, \dots, A^{n-1}\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.1.
  -/)
  (proof := /-- By \cref{thm:inv-eq-neg-smul-sum-charpoly-coeff}, $A^{-1}$ is a scalar multiple of
    $\sum_{i=0}^{n-1} a_{i+1} A^i$, which lies in the span. -/)]
theorem inv_mem_span_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    A⁻¹ ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ)) :=
  ((cayley_powers A).2 hA).1

-- The constant coefficient of the characteristic polynomial
/-- If `A` is invertible and `χ_A(λ) = λⁿ + aₙ₋₁λⁿ⁻¹ + ⋯ + a₀`, then `a₀ = (-1)ⁿ det A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.1. -/
@[blueprint "thm:charpoly-coeff-zero-eq"
  (title := "The constant coefficient of the characteristic polynomial")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, with characteristic
    polynomial $\chi_A(\lambda) = \lambda^n + a_{n-1}\lambda^{n-1} + \dots + a_1\lambda + a_0$.
    Then
    \[
    a_0 = (-1)^n \det A .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.1.
  -/)
  (proof := /-- $a_0 = \chi_A(0) = \det(0 \cdot I - A) = \det(-A) = (-1)^n \det A$. -/)]
theorem charpoly_coeff_zero_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    A.charpoly.coeff 0 = (-1) ^ n * A.det :=
  ((cayley_powers A).2 hA).2.1

-- The inverse from the characteristic polynomial
/-- If `A` is invertible and `χ_A(λ) = λⁿ + aₙ₋₁λⁿ⁻¹ + ⋯ + a₀`, then
`A⁻¹ = -(1/a₀)(Aⁿ⁻¹ + aₙ₋₁Aⁿ⁻² + ⋯ + a₁I)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.1. -/
@[blueprint "thm:inv-eq-neg-smul-sum-charpoly-coeff"
  (title := "The inverse from the characteristic polynomial")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be invertible, with characteristic
    polynomial $\chi_A(\lambda) = \lambda^n + a_{n-1}\lambda^{n-1} + \dots + a_1\lambda + a_0$
    (so $a_n = 1$). Then
    \[
    A^{-1} = -\frac{1}{a_0} \sum_{i=0}^{n-1} a_{i+1} A^i
    = -\frac{1}{a_0}\bigl(A^{n-1} + a_{n-1}A^{n-2} + \dots + a_1 I\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.1.
  -/)
  (proof := /-- Since $A$ is invertible, $a_0 = (-1)^n\det A \ne 0$
    (\cref{thm:charpoly-coeff-zero-eq}). The Cayley--Hamilton identity $\chi_A(A) = 0$ reads
    $A\bigl(\sum_{i=0}^{n-1} a_{i+1}A^i\bigr) = -a_0 I$; dividing by $-a_0$ exhibits a right
    inverse of $A$, which is therefore $A^{-1}$. -/)]
theorem inv_eq_neg_smul_sum_charpoly_coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) :
    A⁻¹ = -(A.charpoly.coeff 0)⁻¹ • ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i :=
  ((cayley_powers A).2 hA).2.2

/-! ### Theorem 6.7 (`spectral_interp`) -/

-- The spectral interpolating polynomial exists and is unique
/-- Let `A` be real, `λ₁, …, λ_s` the distinct eigenvalues of its complexification with
algebraic multiplicities `mᵢ`, and `f` with radius of convergence `r > |λᵢ|`. There is a unique
polynomial `p` of degree at most `n - 1` with `p⁽ˡ⁾(λᵢ) = f⁽ˡ⁾(λᵢ)` for `l < mᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.7. -/
@[blueprint "thm:exists-unique-spectral-interp"
  (title := "The spectral interpolating polynomial exists and is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $A_{\mathbb C}$ be its
    complexification (\cref{def:matrix-complexify}), let $\lambda_1, \dots, \lambda_s$ be distinct
    with $\sigma(A_{\mathbb C}) = \{\lambda_1, \dots, \lambda_s\}$, and let $m_i$ be the algebraic
    multiplicity (\cref{def:algMult}) of $\lambda_i$ as an eigenvalue of $A_{\mathbb C}$. Let $f(x)
    = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then there is a unique
    polynomial $p \in \mathbb{C}[\lambda]$ of degree at most $n - 1$ satisfying the spectral
    conditions
    \[
    p^{(l)}(\lambda_i) = f^{(l)}(\lambda_i), \qquad i = 1, \dots, s, \quad l = 0, \dots, m_i - 1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.7.
  -/)
  (proof := /-- Every $\lambda_i$ is an eigenvalue, so $m_i \ge 1$, and $\sum_i m_i = n$ because
    the $\lambda_i$ are all the eigenvalues of $A_{\mathbb C}$. Apply Hermite interpolation
    (\cref{thm:hermite}) with the values $v_{i,l} = f^{(l)}(\lambda_i)$. -/)]
theorem exists_unique_spectral_interp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ}
    (lam : Fin s → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    ∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, ∀ l < algMult (complexify A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i) :=
  (spectral_interp A lam hlam hspec c hr).1

-- The spectral conditions make f(A) defined
/-- In the setting of the spectral interpolating polynomial, if some polynomial `p` of degree at
most `n - 1` satisfies the spectral conditions, then `f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.7. -/
@[blueprint "thm:isMatFunDefined-of-spectral-interp"
  (title := "f(A) is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $A_{\mathbb C}$ be its
    complexification (\cref{def:matrix-complexify}), let $\lambda_1, \dots, \lambda_s$ be distinct
    with $\sigma(A_{\mathbb C}) = \{\lambda_1, \dots, \lambda_s\}$, and let $m_i$ be the algebraic
    multiplicity (\cref{def:algMult}) of $\lambda_i$. Let $f(x) = \sum_{k \ge 0} c_k x^k$
    (\cref{def:powSeriesFun}) have radius of convergence $r$ (\cref{def:powRadius}) with
    $|\lambda_i| < r$ for every $i$. If $p \in \mathbb{C}[\lambda]$ has degree at most $n - 1$ and
    $p^{(l)}(\lambda_i) = f^{(l)}(\lambda_i)$ for all $i$ and $l < m_i$, then $f(A_{\mathbb C})$
    is defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.7.
  -/)
  (proof := /-- Write $A_{\mathbb C} = MJM^{-1}$ in Jordan form. Every Jordan block has an
    eigenvalue $\lambda_i$ with $|\lambda_i| < r$, so $f(J)$ is defined block by block, and hence
    so is $f(A_{\mathbb C}) = Mf(J)M^{-1}$. -/)]
theorem isMatFunDefined_of_spectral_interp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ}
    (lam : Fin s → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c)
    (q : Polynomial ℂ) (hq : q.degree < n)
    (hcond : ∀ i, ∀ l < algMult (complexify A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) :
    IsMatFunDefined c (complexify A) :=
  ((spectral_interp A lam hlam hspec c hr).2 q hq hcond).1

-- Spectral interpolation: f(A) = p(A)
/-- If `p` has degree at most `n - 1` and matches `f` and its derivatives of order `< mᵢ` at
every eigenvalue `λᵢ` of `A` (algebraic multiplicity `mᵢ`), then `f(A) = p(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.7. -/
@[blueprint "thm:matFun-eq-aeval-of-spectral-interp"
  (title := "Spectral interpolating polynomial")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $A_{\mathbb C}$ be its
    complexification (\cref{def:matrix-complexify}), let $\lambda_1, \dots, \lambda_s$ be distinct
    with $\sigma(A_{\mathbb C}) = \{\lambda_1, \dots, \lambda_s\}$, and let $m_i$ be the algebraic
    multiplicity (\cref{def:algMult}) of $\lambda_i$. Let $f(x) = \sum_{k \ge 0} c_k x^k$
    (\cref{def:powSeriesFun}) have radius of convergence $r$ (\cref{def:powRadius}) with
    $|\lambda_i| < r$ for every $i$. If $p \in \mathbb{C}[\lambda]$ has degree at most $n - 1$ and
    satisfies the spectral conditions
    \[
    p^{(l)}(\lambda_i) = f^{(l)}(\lambda_i), \qquad i = 1, \dots, s, \quad l = 0, \dots, m_i - 1 ,
    \]
    then $f(A_{\mathbb C}) = p(A_{\mathbb C})$ (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.7.
  -/)
  (proof := /-- Let $A_{\mathbb C} = MJM^{-1}$ be the Jordan decomposition. Applied once to $f$
    and once to $p$ (whose series is finite), $f(A_{\mathbb C}) = Mf(J)M^{-1}$ and
    $p(A_{\mathbb C}) = Mp(J)M^{-1}$, so it suffices to show $f(J_k(\lambda_i)) =
    p(J_k(\lambda_i))$ for each Jordan block. The block $f(J_k(\lambda_i))$ is built from
    $f(\lambda_i), \dots, f^{(k-1)}(\lambda_i)$ and $p(J_k(\lambda_i))$ from the same derivatives
    of $p$. The block size satisfies $k \le m_i$, so the spectral conditions make the two blocks
    coincide. -/)]
theorem matFun_eq_aeval_of_spectral_interp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ}
    (lam : Fin s → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c)
    (q : Polynomial ℂ) (hq : q.degree < n)
    (hcond : ∀ i, ∀ l < algMult (complexify A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) :
    matFun c (complexify A) = Polynomial.aeval (complexify A) q :=
  ((spectral_interp A lam hlam hspec c hr).2 q hq hcond).2.1

-- p(A) in coefficients
/-- In the setting of the spectral interpolating polynomial,
`p(A) = αₙ₋₁Aⁿ⁻¹ + ⋯ + α₁A + α₀I` where `αᵢ` are the coefficients of `p`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.7. -/
@[blueprint "thm:aeval-eq-sum-of-spectral-interp"
  (title := "The interpolating polynomial in coefficients")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $A_{\mathbb C}$ be its
    complexification (\cref{def:matrix-complexify}), let $\lambda_1, \dots, \lambda_s$ be distinct
    with $\sigma(A_{\mathbb C}) = \{\lambda_1, \dots, \lambda_s\}$, and let $m_i$ be the algebraic
    multiplicity (\cref{def:algMult}) of $\lambda_i$. Let $f(x) = \sum_{k \ge 0} c_k x^k$
    (\cref{def:powSeriesFun}) have radius of convergence $r$ (\cref{def:powRadius}) with
    $|\lambda_i| < r$ for every $i$. If $p(\lambda) = \alpha_{n-1}\lambda^{n-1} + \dots +
    \alpha_1\lambda + \alpha_0$ has degree at most $n - 1$ and $p^{(l)}(\lambda_i) =
    f^{(l)}(\lambda_i)$ for all $i$ and $l < m_i$, then
    \[
    p(A_{\mathbb C}) = \alpha_{n-1}A_{\mathbb C}^{n-1} + \dots + \alpha_1 A_{\mathbb C} + \alpha_0
    I .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.7.
  -/)
  (proof := /-- Since $\deg p < n$, the coefficients $\alpha_k$ with $k \ge n$ vanish, and
    $p(A_{\mathbb C}) = \sum_{k=0}^{n-1} \alpha_k A_{\mathbb C}^k$. -/)]
theorem aeval_eq_sum_of_spectral_interp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ}
    (lam : Fin s → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c)
    (q : Polynomial ℂ) (hq : q.degree < n)
    (hcond : ∀ i, ∀ l < algMult (complexify A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) :
    Polynomial.aeval (complexify A) q = ∑ i ∈ Finset.range n, q.coeff i • complexify A ^ i :=
  ((spectral_interp A lam hlam hspec c hr).2 q hq hcond).2.2

/-! ### Corollary 6.2 (`spectral_interp_distinct`) -/

-- Distinct eigenvalues: the interpolating polynomial exists and is unique
/-- If `A` has `n` distinct eigenvalues `λᵢ` and `f` has radius of convergence `r > |λᵢ|`, there
is a unique polynomial `p` of degree at most `n - 1` with `p(λᵢ) = f(λᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:exists-unique-interp-distinct"
  (title := "Distinct eigenvalues: the interpolating polynomial")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$. Let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then there is a unique
    polynomial $p \in \mathbb{C}[\lambda]$ of degree at most $n - 1$ with $p(\lambda_i) =
    f(\lambda_i)$ for every $i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- The $n$ distinct eigenvalues each have algebraic multiplicity at least $1$ and
    the multiplicities add up to $n$, so every $m_i = 1$ and the spectral conditions reduce to
    $p(\lambda_i) = f(\lambda_i)$. Apply \cref{thm:exists-unique-spectral-interp}. -/)]
theorem exists_unique_interp_distinct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    ∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, q.eval (lam i) = powSeriesFun c (lam i) :=
  (spectral_interp_distinct A lam hlam hspec c hr).1

-- Distinct eigenvalues: f(A) is defined
/-- If `A` has `n` distinct eigenvalues `λᵢ`, `f` has radius of convergence `r > |λᵢ|`, and some
`p` of degree at most `n - 1` has `p(λᵢ) = f(λᵢ)`, then `f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:isMatFunDefined-of-interp-distinct"
  (title := "Distinct eigenvalues: f(A) is defined")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$. Let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. If $p \in \mathbb{C}[\lambda]$
    has degree at most $n - 1$ and $p(\lambda_i) = f(\lambda_i)$ for every $i$, then
    $f(A_{\mathbb C})$ is defined (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- With all multiplicities equal to $1$ the hypothesis on $p$ is the spectral
    condition; apply \cref{thm:isMatFunDefined-of-spectral-interp}. -/)]
theorem isMatFunDefined_of_interp_distinct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c)
    (q : Polynomial ℂ) (hq : q.degree < n) (hev : ∀ i, q.eval (lam i) = powSeriesFun c (lam i)) :
    IsMatFunDefined c (complexify A) :=
  ((spectral_interp_distinct A lam hlam hspec c hr).2.1 q hq hev).1

-- Distinct eigenvalues: f(A) = p(A)
/-- If `A` has `n` distinct eigenvalues `λᵢ`, `f` has radius of convergence `r > |λᵢ|`, and `p`
has degree at most `n - 1` with `p(λᵢ) = f(λᵢ)`, then `f(A) = p(A)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:matFun-eq-aeval-of-interp-distinct"
  (title := "Distinct eigenvalues: f(A) = p(A)")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$. Let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. If $p \in \mathbb{C}[\lambda]$
    has degree at most $n - 1$ and $p(\lambda_i) = f(\lambda_i)$ for every $i$, then
    $f(A_{\mathbb C}) = p(A_{\mathbb C})$ (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- With all multiplicities equal to $1$ the hypothesis on $p$ is the spectral
    condition; apply \cref{thm:matFun-eq-aeval-of-spectral-interp}. -/)]
theorem matFun_eq_aeval_of_interp_distinct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c)
    (q : Polynomial ℂ) (hq : q.degree < n) (hev : ∀ i, q.eval (lam i) = powSeriesFun c (lam i)) :
    matFun c (complexify A) = Polynomial.aeval (complexify A) q :=
  ((spectral_interp_distinct A lam hlam hspec c hr).2.1 q hq hev).2

-- Distinct eigenvalues: Lagrange form of f(A)
/-- If `A` has `n` distinct eigenvalues `λᵢ` and `f` has radius of convergence `r > |λᵢ|`, then
`f(A) = ∑ f(λᵢ) Pᵢ` with `Pᵢ = ℓᵢ(A)`, `ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:matFun-eq-sum-smul-lagrange-proj"
  (title := "Distinct eigenvalues: Lagrange form of f(A)")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$. Let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Let
    \[
    \ell_i(\lambda) = \prod_{j \ne i}\frac{\lambda - \lambda_j}{\lambda_i - \lambda_j},
    \qquad P_i = \ell_i(A_{\mathbb C}) .
    \]
    Then
    \[
    f(A_{\mathbb C}) = \sum_{i=0}^{n-1} f(\lambda_i)\, P_i
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- Since $\ell_i(\lambda_j) = \delta_{ij}$, the polynomial $p = \sum_i
    f(\lambda_i)\ell_i$ has degree at most $n - 1$ and $p(\lambda_i) = f(\lambda_i)$. By
    \cref{thm:matFun-eq-aeval-of-interp-distinct}, $f(A_{\mathbb C}) = p(A_{\mathbb C}) = \sum_i
    f(\lambda_i)\ell_i(A_{\mathbb C})$. -/)]
theorem matFun_eq_sum_smul_lagrange_proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    matFun c (complexify A) = ∑ i, powSeriesFun c (lam i) • P i :=
  (spectral_interp_distinct A lam hlam hspec c hr).2.2.1

-- Distinct eigenvalues: Pᵢ² = Pᵢ
/-- If `A` has `n` distinct eigenvalues `λᵢ`, the matrices `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`, are idempotent: `Pᵢ² = Pᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:lagrange-proj-mul-self"
  (title := "Distinct eigenvalues: the projections are idempotent")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$, and let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Let
    \[
    \ell_i(\lambda) = \prod_{j \ne i}\frac{\lambda - \lambda_j}{\lambda_i - \lambda_j},
    \qquad P_i = \ell_i(A_{\mathbb C}) .
    \]
    Then $P_i^2 = P_i$ for every $i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- Every polynomial $g$ satisfies $g(A_{\mathbb C}) = \sum_m g(\lambda_m) P_m$ (the
    Lagrange form applied to the finite series $g$). Take $g = \ell_i^2$: since $\ell_i(\lambda_m)
    = \delta_{im}$, $P_i^2 = \ell_i^2(A_{\mathbb C}) = P_i$. -/)]
theorem lagrange_proj_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    ∀ i, P i * P i = P i :=
  (spectral_interp_distinct A lam hlam hspec c hr).2.2.2.1

-- Distinct eigenvalues: PᵢPⱼ = 0
/-- If `A` has `n` distinct eigenvalues `λᵢ`, the matrices `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`, satisfy `PᵢPⱼ = 0` for `i ≠ j`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:lagrange-proj-mul-of-ne"
  (title := "Distinct eigenvalues: the projections are orthogonal")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$, and let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Let
    \[
    \ell_i(\lambda) = \prod_{j \ne i}\frac{\lambda - \lambda_j}{\lambda_i - \lambda_j},
    \qquad P_i = \ell_i(A_{\mathbb C}) .
    \]
    Then $P_i P_j = 0$ whenever $i \ne j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- Every polynomial $g$ satisfies $g(A_{\mathbb C}) = \sum_m g(\lambda_m) P_m$. Take
    $g = \ell_i\ell_j$ with $i \ne j$: $\ell_i(\lambda_m)\ell_j(\lambda_m) = \delta_{im}\delta_{jm}
    = 0$ for every $m$, so $P_iP_j = 0$. -/)]
theorem lagrange_proj_mul_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    ∀ i j, i ≠ j → P i * P j = 0 :=
  (spectral_interp_distinct A lam hlam hspec c hr).2.2.2.2.1

-- Distinct eigenvalues: ∑ Pᵢ = I
/-- If `A` has `n` distinct eigenvalues `λᵢ`, the matrices `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`, add up to the identity: `∑ Pᵢ = I`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:sum-lagrange-proj"
  (title := "Distinct eigenvalues: the projections add up to I")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$, and let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Let
    \[
    \ell_i(\lambda) = \prod_{j \ne i}\frac{\lambda - \lambda_j}{\lambda_i - \lambda_j},
    \qquad P_i = \ell_i(A_{\mathbb C}) .
    \]
    Then $\sum_{i=0}^{n-1} P_i = I$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- Every polynomial $g$ satisfies $g(A_{\mathbb C}) = \sum_m g(\lambda_m) P_m$; take
    $g = 1$. -/)]
theorem sum_lagrange_proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    ∑ i, P i = 1 :=
  (spectral_interp_distinct A lam hlam hspec c hr).2.2.2.2.2.1

-- Distinct eigenvalues: ∑ λᵢPᵢ = A
/-- If `A` has `n` distinct eigenvalues `λᵢ`, the matrices `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`, satisfy `∑ λᵢPᵢ = A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.2. -/
@[blueprint "thm:sum-smul-lagrange-proj"
  (title := "Distinct eigenvalues: spectral decomposition of A")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let its complexification $A_{\mathbb
    C}$ (\cref{def:matrix-complexify}) have $n$ distinct eigenvalues $\lambda_0, \dots,
    \lambda_{n-1}$, $\sigma(A_{\mathbb C}) = \{\lambda_0, \dots, \lambda_{n-1}\}$, and let $f(x) =
    \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Let
    \[
    \ell_i(\lambda) = \prod_{j \ne i}\frac{\lambda - \lambda_j}{\lambda_i - \lambda_j},
    \qquad P_i = \ell_i(A_{\mathbb C}) .
    \]
    Then $\sum_{i=0}^{n-1} \lambda_i P_i = A_{\mathbb C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.2.
  -/)
  (proof := /-- Every polynomial $g$ satisfies $g(A_{\mathbb C}) = \sum_m g(\lambda_m) P_m$; take
    $g(\lambda) = \lambda$. -/)]
theorem sum_smul_lagrange_proj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (hspec : Set.range lam = spectrum ℂ (complexify A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (complexify A) (ℓ i)
    ∑ i, lam i • P i = complexify A :=
  (spectral_interp_distinct A lam hlam hspec c hr).2.2.2.2.2.2

/-! ### Theorem 6.8 (`spectral_mapping`) -/

-- Spectral mapping: f(A) is defined
/-- If the eigenvalues `λᵢ` of a complex `A`, listed with multiplicity, all satisfy
`|λᵢ| < r`, the radius of convergence of `f`, then `f(A)` is defined.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.8. -/
@[blueprint "thm:isMatFunDefined-of-charpoly-eq-prod"
  (title := "f(A) is defined inside the radius of convergence")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu - \lambda_i)$,
    and let $f(x) = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence
    $r$ (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then $f(A)$ is defined
    (\cref{def:isMatFunDefined}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.8.
  -/)
  (proof := /-- Write $A = MJM^{-1}$ in Jordan form. Each Jordan block has an eigenvalue
    $\lambda_i$ with $|\lambda_i| < r$, so $f$ of each block is defined, hence $f(J)$, hence
    $f(A) = Mf(J)M^{-1}$. -/)]
theorem isMatFunDefined_of_charpoly_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (mu : Fin n → ℂ) (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (c : ℕ → ℂ) (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A :=
  (spectral_mapping A mu hmu c hr).1

-- Spectral mapping: the characteristic polynomial of f(A)
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity and `f` has radius of convergence
`r > |λᵢ|`, the eigenvalues of `f(A)` with multiplicity are `f(λ₁), …, f(λₙ)`:
`χ_{f(A)}(μ) = ∏ (μ - f(λᵢ))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.8. -/
@[blueprint "thm:charpoly-matFun"
  (title := "Spectral mapping")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu - \lambda_i)$,
    and let $f(x) = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence
    $r$ (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then the eigenvalues of
    $f(A)$ (\cref{def:matFun}), listed with algebraic multiplicity, are $f(\lambda_1), \dots,
    f(\lambda_n)$:
    \[
    \chi_{f(A)}(\mu) = \prod_{i=1}^n\bigl(\mu - f(\lambda_i)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.8.
  -/)
  (proof := /-- By Schur triangularization $A = UTU^{-1}$ with $U$ unitary and $T$ upper
    triangular with diagonal $\lambda_1, \dots, \lambda_n$. Then $f(A) = Uf(T)U^{-1}$ has the same
    characteristic polynomial as $f(T)$, and $f(T)$ is upper triangular with diagonal entries
    $f(\lambda_1), \dots, f(\lambda_n)$, so $\chi_{f(T)}(\mu) = \prod_i(\mu - f(\lambda_i))$. -/)]
theorem charpoly_matFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) :=
  (spectral_mapping A mu hmu c hr).2.1

-- Spectral mapping: σ(f(A)) = f(σ(A))
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity and `f` has radius of convergence
`r > |λᵢ|`, then `σ(f(A)) = f(σ(A))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 6.8. -/
@[blueprint "thm:spectrum-matFun"
  (title := "Spectral mapping for the spectrum")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu - \lambda_i)$,
    and let $f(x) = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of convergence
    $r$ (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then
    \[
    \sigma\bigl(f(A)\bigr) = f\bigl(\sigma(A)\bigr)
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~6.8.
  -/)
  (proof := /-- By \cref{thm:charpoly-matFun} the roots of $\chi_{f(A)}$ are the $f(\lambda_i)$,
    and the roots of $\chi_A$ are the $\lambda_i$. -/)]
theorem spectrum_matFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    spectrum ℂ (matFun c A) = powSeriesFun c '' spectrum ℂ A :=
  (spectral_mapping A mu hmu c hr).2.2

/-! ### Corollary 6.3 (`spectral_mapping_cor`, `spectral_mapping_symm`) -/

-- Eigenvalues of powers
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity, the eigenvalues of `Aᵏ` (`k ≥ 0`) are
`λ₁ᵏ, …, λₙᵏ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:charpoly-pow-eq-prod"
  (title := "Eigenvalues of powers")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu -
    \lambda_i)$. Then for every integer $k \ge 0$,
    \[
    \chi_{A^k}(\mu) = \prod_{i=1}^n\bigl(\mu - \lambda_i^k\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- Apply \cref{thm:charpoly-matFun} to the polynomial $f(\lambda) = \lambda^k$, whose
    radius of convergence is infinite. -/)]
theorem charpoly_pow_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (k : ℕ) :
    (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k)) :=
  (spectral_mapping_cor A mu hmu).1 k

-- Eigenvalues of integer powers
/-- If `A` is invertible with eigenvalues `λ₁, …, λₙ` with multiplicity, the eigenvalues of `Aᵏ`
for every integer `k` are `λ₁ᵏ, …, λₙᵏ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:charpoly-zpow-eq-prod"
  (title := "Eigenvalues of integer powers")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ be invertible with eigenvalues $\lambda_1,
    \dots, \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu -
    \lambda_i)$. Then for every integer $k \in \mathbb{Z}$,
    \[
    \chi_{A^k}(\mu) = \prod_{i=1}^n\bigl(\mu - \lambda_i^k\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- For $k \ge 0$ this is \cref{thm:charpoly-pow-eq-prod}. For $k < 0$, write $A^{-1}
    = p(A)$ for a polynomial $p$ with $p(z) = z^{-1}$ at every eigenvalue $z$ (from the
    Cayley--Hamilton theorem, since $\chi_A(0) \ne 0$); then $A^k = (p^{|k|})(A)$, and
    \cref{thm:charpoly-matFun} applied to the polynomial $p^{|k|}$ gives eigenvalues
    $p(\lambda_i)^{|k|} = \lambda_i^k$. -/)]
theorem charpoly_zpow_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (hA : IsUnit A.det)
    (k : ℤ) :
    (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k)) :=
  (spectral_mapping_cor A mu hmu).2.1 hA k

-- Eigenvalues of the exponential
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity, the eigenvalues of `e^A` are
`e^{λ₁}, …, e^{λₙ}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:charpoly-exp-eq-prod"
  (title := "Eigenvalues of the exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu -
    \lambda_i)$. Then
    \[
    \chi_{e^{A}}(\mu) = \prod_{i=1}^n\bigl(\mu - e^{\lambda_i}\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- The exponential is $f(A)$ for $c_k = 1/k!$, whose radius of convergence is
    infinite and whose scalar function is $e^\lambda$; apply \cref{thm:charpoly-matFun}. -/)]
theorem charpoly_exp_eq_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (NormedSpace.exp A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i))) :=
  (spectral_mapping_cor A mu hmu).2.2.1

-- det e^A = e^{tr A}
/-- For a complex matrix `A` with eigenvalues `λ₁, …, λₙ` listed with multiplicity,
`det e^A = e^{tr A}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:det-exp-eq-exp-trace"
  (title := "The determinant of the exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu -
    \lambda_i)$. Then
    \[
    \det e^{A} = e^{\operatorname{tr} A} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- The determinant is the product of the eigenvalues and the trace their sum, so by
    \cref{thm:charpoly-exp-eq-prod}, $\det e^A = \prod_i e^{\lambda_i} = e^{\sum_i \lambda_i} =
    e^{\operatorname{tr} A}$. -/)]
theorem det_exp_eq_exp_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (NormedSpace.exp A).det = Complex.exp A.trace :=
  (spectral_mapping_cor A mu hmu).2.2.2.2.2.1

-- tr f(A) = ∑ f(λᵢ)
/-- If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity and `f` has radius of convergence
`r > |λᵢ|`, then `tr f(A) = ∑ f(λᵢ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:trace-matFun-eq-sum"
  (title := "The trace of f(A)")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have eigenvalues $\lambda_1, \dots,
    \lambda_n$ listed with algebraic multiplicity, $\chi_A(\mu) = \prod_{i=1}^n(\mu -
    \lambda_i)$, and let $f(x) = \sum_{k \ge 0} c_k x^k$ (\cref{def:powSeriesFun}) have radius of
    convergence $r$ (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then
    \[
    \operatorname{tr} f(A) = \sum_{i=1}^n f(\lambda_i)
    \]
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- The trace is the sum of the eigenvalues listed with multiplicity, and those of
    $f(A)$ are the $f(\lambda_i)$ by \cref{thm:charpoly-matFun}. -/)]
theorem trace_matFun_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hc : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A).trace = ∑ i, powSeriesFun c (mu i) :=
  (spectral_mapping_cor A mu hmu).2.2.2.2.2.2 c hc

-- f of a symmetric matrix is symmetric
/-- If `A` is real symmetric with (real) eigenvalues `λ₁, …, λₙ` and the real power series `f`
has radius of convergence `r > |λᵢ|`, then `f(A)` is symmetric.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:transpose-matFun-eq-self"
  (title := "f of a symmetric matrix is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be symmetric, $A^{\mathsf T} = A$, with
    eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{R}$ listed with algebraic multiplicity,
    $\chi_A(\mu) = \prod_{i=1}^n(\mu - \lambda_i)$, and let $f(x) = \sum_{k \ge 0} c_k x^k$
    (\cref{def:powSeriesFun}) with real coefficients have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then $f(A)^{\mathsf T} = f(A)$
    (\cref{def:matFun}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- Diagonalize $A = U\Lambda U^{\mathsf T}$ with $U$ orthogonal and $\Lambda =
    \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$. Then $f(A) = U f(\Lambda) U^{\mathsf T}$
    with $f(\Lambda) = \operatorname{Diag}(f(\lambda_1), \dots, f(\lambda_n))$, which is
    symmetric. -/)]
theorem transpose_matFun_eq_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (mu : Fin n → ℝ) (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (c : ℕ → ℝ) (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A)ᵀ = matFun c A :=
  (spectral_mapping_symm A hA mu hmu c hr).1

-- f of a symmetric matrix: positive definiteness
/-- If `A` is real symmetric with (real) eigenvalues `λ₁, …, λₙ` and the real power series `f`
has radius of convergence `r > |λᵢ|`, then `f(A)` is positive definite iff `f(λᵢ) > 0` for all
`i`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 6.3. -/
@[blueprint "thm:posDef-matFun-iff"
  (title := "Positive definiteness of f(A)")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be symmetric, $A^{\mathsf T} = A$, with
    eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{R}$ listed with algebraic multiplicity,
    $\chi_A(\mu) = \prod_{i=1}^n(\mu - \lambda_i)$, and let $f(x) = \sum_{k \ge 0} c_k x^k$
    (\cref{def:powSeriesFun}) with real coefficients have radius of convergence $r$
    (\cref{def:powRadius}) with $|\lambda_i| < r$ for every $i$. Then $f(A)$ (\cref{def:matFun})
    is positive definite if and only if $f(\lambda_i) > 0$ for every $i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~6.3.
  -/)
  (proof := /-- $f(A)$ is symmetric (\cref{thm:transpose-matFun-eq-self}) and, from $f(A) = U
    \operatorname{Diag}(f(\lambda_1), \dots, f(\lambda_n)) U^{\mathsf T}$, its eigenvalues listed
    with multiplicity are the real numbers $f(\lambda_i)$. The eigenvalue test for positive
    definiteness gives the claim. -/)]
theorem posDef_matFun_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (mu : Fin n → ℝ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℝ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A).PosDef ↔ ∀ i, 0 < powSeriesFun c (mu i) :=
  (spectral_mapping_symm A hA mu hmu c hr).2

end LinearSystems
