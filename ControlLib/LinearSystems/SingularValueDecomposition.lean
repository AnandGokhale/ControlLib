/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.MatrixDecompositions
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Architect

/-!
# The singular value decomposition

Results of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Chapter 4, on the singular value decomposition of a real matrix: existence and uniqueness of the
singular values, rank, range and null space, and the 2-norm and Frobenius norm. The statements
and proofs are George Pappas's, from his LinearSystems library.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `rectDiag` (book l04:thm:svd; module `Foundations/SVD`): the `m × n` matrix
with `σ₁, …, σ_{min(m,n)}` on its diagonal and `0` elsewhere. -/
@[blueprint "def:rectDiag"
  (title := "Rectangular diagonal matrix")
  (statement := /-- For $p = \min(m, n)$ and numbers $\sigma_{1}, \dots, \sigma_{p}$, the
    rectangular diagonal matrix $\Sigma \in \mathbb{R}^{m \times n}$ has entries
    $\Sigma_{ii} = \sigma_{i}$ for $i = 1, \dots, p$ and $\Sigma_{ij} = 0$ for $i \ne j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)]
def rectDiag {m k : ℕ} (σ : Fin (min m k) → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j => if h : (i : ℕ) = j then σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ else 0

/-- Dictionary entry `IsSVD` (book l04:thm:svd; module `Foundations/SVD`): `A = UΣVᵀ` is a
singular value decomposition: `U`, `V` orthogonal (`UᵀU = I`, `VᵀV = I`), `Σ = rectDiag σ` with `σ₁
≥ σ₂ ≥ … ≥ σ_{min(m,n)} ≥ 0`. -/
@[blueprint "def:isSVD"
  (title := "Singular value decomposition")
  (statement := /-- Let $A \in \mathbb{R}^{m \times n}$ and $p = \min(m, n)$. A \emph{singular value
    decomposition} of $A$ is a factorization $A = U \Sigma V^\top$ where
    $U \in \mathbb{R}^{m \times m}$ and $V \in \mathbb{R}^{n \times n}$ are orthogonal
    ($U^\top U = I$, $V^\top V = I$) and $\Sigma \in \mathbb{R}^{m \times n}$ is the rectangular
    diagonal matrix (\cref{def:rectDiag}) of the \emph{singular values}
    $\sigma_{1} \ge \sigma_{2} \ge \dots \ge \sigma_{p} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)]
def IsSVD {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m k) → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧ A = U * rectDiag σ * Vᵀ

/-- Dictionary entry `matNorm2` (book l04:def:matnorm; module `Foundations/SVD`): the induced
Euclidean norm `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂ / ‖x‖₂`, Euclidean norms as dot products (a real
`⨆`; `0` when there is no `x ≠ 0`). -/
@[blueprint "def:matNorm2"
  (title := "Induced 2-norm of a matrix")
  (statement := /-- The \emph{induced 2-norm} of $A \in \mathbb{R}^{m \times n}$ is
    \[
    \|A\|_2 = \sup_{x \ne 0} \frac{\|Ax\|_2}{\|x\|_2},
    \]
    where $\|x\|_2 = (x^\top x)^{1/2}$ is the Euclidean norm; it is $0$ when $n = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.7.
  -/)]
noncomputable def matNorm2 {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ⨆ x : {x : Fin k → ℝ // x ≠ 0},
    Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)

/-- Dictionary entry `frobNorm` (book l04:def:matnorm; module `Foundations/SVD`): the Frobenius
norm `‖A‖_F = (∑ᵢ ∑ⱼ a_{ij}²)^{1/2}`. -/
@[blueprint "def:frobNorm"
  (title := "Frobenius norm of a matrix")
  (statement := /-- The \emph{Frobenius norm} of $A = (a_{ij}) \in \mathbb{R}^{m \times n}$ is
    \[
    \|A\|_F = \Bigl(\sum_{i=1}^{m} \sum_{j=1}^{n} a_{ij}^2\Bigr)^{1/2}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.7.
  -/)]
noncomputable def frobNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- Helper (no book label, l04:thm:svd): the columns of `M * rectDiag σ`. -/
theorem mul_rectDiag_apply {k : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (σ : Fin (min m k) → ℝ) (a : Fin p) (j : Fin k) :
    (M * rectDiag σ) a j =
      if h : (j : ℕ) < min m k then M a ⟨j, (lt_min_iff.mp h).1⟩ * σ ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, (lt_min_iff.mp h).1⟩]
    · simp [rectDiag]
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun h' => hb (Fin.ext h')
      simp [rectDiag, this]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : (i : ℕ) ≠ j := fun h' => h (lt_min_iff.mpr ⟨h' ▸ i.2, j.2⟩)
    simp [rectDiag, this]

/-- Helper (no book label, l04:thm:svd): `rectDiag σ` acting on a vector. -/
theorem rectDiag_mulVec_apply {k : ℕ} (σ : Fin (min m k) → ℝ) (y : Fin k → ℝ) (i : Fin m) :
    (rectDiag σ *ᵥ y) i =
      if h : (i : ℕ) < min m k then σ ⟨i, h⟩ * y ⟨i, (lt_min_iff.mp h).2⟩ else 0 := by
  simp only [mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, (lt_min_iff.mp h).2⟩]
    · simp [rectDiag]
    · intro b _ hb
      have : (i : ℕ) ≠ b := fun h' => hb (Fin.ext h'.symm)
      simp [rectDiag, this]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : (i : ℕ) ≠ j := fun h' => h (lt_min_iff.mpr ⟨i.2, h' ▸ j.2⟩)
    simp [rectDiag, this]

/-- Helper (no book label, l04:thm:svd): matrix consequences of an SVD `A = UΣVᵀ`. -/
theorem isSVD_matrix_identities {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {U : Matrix (Fin m) (Fin m)
    ℝ}
    {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} (h : IsSVD A U σ V) :
    U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧ A * V = U * rectDiag σ ∧ Uᵀ * A = rectDiag σ * Vᵀ ∧
    Aᵀ * A = V * ((rectDiag σ)ᵀ * rectDiag σ) * Vᵀ := by
  obtain ⟨hU, hV, -, -, hA⟩ := h
  refine ⟨mul_eq_one_comm.mp hU, mul_eq_one_comm.mp hV, ?_, ?_, ?_⟩
  · rw [hA, Matrix.mul_assoc, hV, Matrix.mul_one]
  · rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  · rw [hA]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- Helper (no book label, l04:pro:svdrank): `A vⱼ = σⱼ uⱼ` (`0` for `j ≥ min(m,n)`). -/
theorem mulVec_col_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) (j : Fin k) :
    A *ᵥ (fun r => V r j) = fun a =>
      if hj : (j : ℕ) < min m k then U a ⟨j, (lt_min_iff.mp hj).1⟩ * σ ⟨j, hj⟩ else 0 := by
  funext a
  rw [← mul_rectDiag_apply, ← (isSVD_matrix_identities h).2.2.1]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `l04:pro:svdrank` If `A = UΣVᵀ` is an SVD with `r` nonzero singular values, then `rank A = r`,
`ℛ(A) = span{u₁, …, u_r}` and `𝒩(A) = span{v_{r+1}, …, vₙ}`.
DECISION: "`r` nonzero singular values" is `r ≤ min(m,n)` and `σᵢ ≠ 0 ↔ i < r` (the nonzero
ones come first since `σ` is antitone). -/
private theorem svd_rank {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V) (r : ℕ)
    (hrle : r ≤ min m n) (hr : ∀ i : Fin (min m n), ((i : ℕ) < r ↔ σ i ≠ 0)) :
    A.rank = r ∧
    LinearMap.range A.mulVecLin =
      Submodule.span ℝ ((fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r}) ∧
    LinearMap.ker A.mulVecLin =
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) := by
  obtain ⟨hUU, hVV, -, hUA, -⟩ := isSVD_matrix_identities h
  have hσ0 : ∀ i : Fin (min m n), r ≤ (i : ℕ) → σ i = 0 := fun i hi => by
    by_contra h0
    have := (hr i).mpr h0
    omega
  have hrange : LinearMap.range A.mulVecLin =
      Submodule.span ℝ ((fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r}) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hx : A *ᵥ x = U *ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← h.2.2.2.2]
      rw [hx]
      set z := rectDiag σ *ᵥ (Vᵀ *ᵥ x)
      have hz : U *ᵥ z = ∑ i, z i • fun r' => U r' i := by
        ext a
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hz]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hzi : z i = 0 := by
          simp only [z, rectDiag_mulVec_apply]
          split_ifs with hk
          · rw [hσ0 _ (not_lt.mp hi), zero_mul]
          · rfl
        rw [hzi, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hik : (i : ℕ) < min m n := lt_of_lt_of_le hi hrle
      have hin : (i : ℕ) < n := (lt_min_iff.mp hik).2
      have hne := (hr ⟨i, hik⟩).mp hi
      refine ⟨(σ ⟨i, hik⟩)⁻¹ • fun r' => V r' ⟨i, hin⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_smul, mulVec_col_of_isSVD h]
      funext a
      simp only [hik, dite_eq_left, Pi.smul_apply, smul_eq_mul]
      field_simp
  have hker : LinearMap.ker A.mulVecLin =
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      set y := Vᵀ *ᵥ x
      have hy : rectDiag σ *ᵥ y = 0 := by
        have : Uᵀ *ᵥ (A *ᵥ x) = rectDiag σ *ᵥ y := by
          rw [mulVec_mulVec, hUA, ← mulVec_mulVec]
        rw [← this, hx, mulVec_zero]
      have hxy : x = ∑ j, y j • fun r' => V r' j := by
        have : x = V *ᵥ y := by rw [mulVec_mulVec, hVV, one_mulVec]
        conv_lhs => rw [this]
        ext a
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hxy]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : r ≤ (j : ℕ)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · push Not at hj
        have hjk : (j : ℕ) < min m n := lt_of_lt_of_le hj hrle
        have hjm : (j : ℕ) < m := (lt_min_iff.mp hjk).1
        have h1 := congrFun hy ⟨j, hjm⟩
        rw [rectDiag_mulVec_apply, dite_eq_left hjk] at h1
        have hne := (hr ⟨j, hjk⟩).mp hj
        have hyj : y j = 0 := (mul_eq_zero.mp h1).resolve_left hne
        rw [hyj, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        mulVec_col_of_isSVD h]
      funext a
      split_ifs with hjk
      · rw [hσ0 ⟨j, hjk⟩ hj, mul_zero]
        rfl
      · rfl
  refine ⟨?_, hrange, hker⟩
  have hrm : r ≤ m := hrle.trans (min_le_left m n)
  have himg : (fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r} =
      Set.range (U.col ∘ Fin.castLE hrm) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, i.2, rfl⟩
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (Matrix.isUnit_det_of_left_inverse h.1)
  have hli : LinearIndependent ℝ U.col := linearIndependent_col_iff_isUnit.mpr hunit
  rw [Matrix.rank, hrange, himg, finrank_span_eq_card (hli.comp _ (Fin.castLE_injective hrm)),
    Fintype.card_fin]

/-- Helper (no book label, l04:thm:svd): a product over `Fin m` of a function that is `f` on the
first `k` indices and `c` afterwards. -/
theorem prod_dite_lt_eq_mul_pow {M : Type*} [CommMonoid M] {k m : ℕ} (hk : k ≤ m) (f : Fin k → M)
    (c : M) :
    ∏ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else c) = (∏ i, f i) * c ^ (m - k) := by
  let g : ℕ → M := fun j => if h : j < k then f ⟨j, h⟩ else c
  have h1 : ∏ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else c) =
      ∏ j ∈ Finset.range m, g j :=
    Fin.prod_univ_eq_prod_range g m
  have h2 : ∏ i, f i = ∏ j ∈ Finset.range k, g j := by
    rw [← Fin.prod_univ_eq_prod_range g k]
    exact Finset.prod_congr rfl fun i _ => by simp [g]
  rw [h1, h2, ← Finset.prod_range_mul_prod_Ico g hk]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => dite_eq_right (by simp at hj; omega)), Finset.prod_const,
    Nat.card_Ico]

/-- Helper (no book label, l04:thm:svd): `Σᵀ Σ` is diagonal with entries `σᵢ²` (then `0`). -/
theorem transpose_rectDiag_mul_rectDiag {k : ℕ} (σ : Fin (min m k) → ℝ) :
    (rectDiag σ)ᵀ * rectDiag σ =
      diagonal fun j : Fin k => if h : (j : ℕ) < min m k then σ ⟨j, h⟩ ^ 2 else 0 := by
  ext i j
  rw [mul_rectDiag_apply]
  by_cases h : (j : ℕ) < min m k
  · rw [dite_eq_left h]
    by_cases hij : i = j
    · subst hij
      have hm : (i : ℕ) < m := (lt_min_iff.mp h).1
      simp [rectDiag, sq, hm]
    · have : (j : ℕ) ≠ i := fun h' => hij (Fin.ext h'.symm)
      simp [rectDiag, hij, this]
  · rw [dite_eq_right h]
    by_cases hij : i = j
    · subst hij
      have hm : ¬ (i : ℕ) < m := fun hm => h (lt_min_iff.mpr ⟨hm, i.2⟩)
      simp [hm]
    · simp [hij]

/-- Helper (no book label, l04:thm:svd): `x ⬝ᵥ x ≥ 0`. -/
theorem dotProduct_self_nonneg_real {k : ℕ} (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Helper (no book label, l04:thm:svd): the characteristic polynomial of `AᵀA` from an SVD. -/
theorem charpoly_transpose_mul_self_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) :
    (Aᵀ * A).charpoly =
      Polynomial.X ^ (k - min m k) * ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
  rw [(isSVD_matrix_identities h).2.2.2.2, charpoly_mul_comm, ← Matrix.mul_assoc, h.2.1,
    Matrix.one_mul, transpose_rectDiag_mul_rectDiag, charpoly_diagonal]
  have hf : ∀ j : Fin k,
      (Polynomial.X - Polynomial.C (if h : (j : ℕ) < min m k then σ ⟨j, h⟩ ^ 2 else 0)) =
        if h : (j : ℕ) < min m k then Polynomial.X - Polynomial.C (σ ⟨j, h⟩ ^ 2)
        else Polynomial.X := by
    intro j
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => hf j), prod_dite_lt_eq_mul_pow (min_le_right m k)
    (fun i => Polynomial.X - Polynomial.C (σ i ^ 2)) Polynomial.X, mul_comm]

/-- Helper (no book label, l04:pro:svdrank): a nonnegative antitone sequence is nonzero exactly
on an initial segment. -/
theorem exists_lt_iff_ne_zero_of_antitone {k : ℕ} (σ : Fin k → ℝ) (hanti : Antitone σ)
    (hnn : ∀ i, 0 ≤ σ i) : ∃ r ≤ k, ∀ i : Fin k, ((i : ℕ) < r ↔ σ i ≠ 0) := by
  classical
  have hP : ∃ j, j = k ∨ ∃ h : j < k, σ ⟨j, h⟩ = 0 := ⟨k, Or.inl rfl⟩
  refine ⟨Nat.find hP, Nat.find_min' hP (Or.inl rfl), fun i => ⟨fun hi h0 => ?_, fun hi => ?_⟩⟩
  · exact Nat.find_min hP hi (Or.inr ⟨i.2, h0⟩)
  · by_contra hle
    push Not at hle
    rcases Nat.find_spec hP with heq | ⟨hlt, h0⟩
    · have := i.2
      omega
    · apply hi
      have := hanti (show (⟨Nat.find hP, hlt⟩ : Fin k) ≤ i from Fin.le_iff_val_le_val.mpr hle)
      exact le_antisymm (h0 ▸ this) (hnn i)

/-- Helper (no book label, l04:thm:svd): two nonnegative antitone sequences with the same
`∏ (X - σᵢ²)` coincide. -/
theorem eq_of_prod_X_sub_C_sq_eq_of_antitone {k : ℕ} (σ σ' : Fin k → ℝ) (ha : Antitone σ) (ha' :
    Antitone σ')
    (hn : ∀ i, 0 ≤ σ i) (hn' : ∀ i, 0 ≤ σ' i)
    (h : ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) =
      ∏ i, (Polynomial.X - Polynomial.C (σ' i ^ 2))) : σ = σ' := by
  have hsq : ∀ s : Fin k → ℝ, Antitone s → (∀ i, 0 ≤ s i) → Antitone fun i => s i ^ 2 :=
    fun s hs hs0 i j hij => pow_le_pow_left₀ (hs0 j) (hs hij) 2
  have hr : ∀ s : Fin k → ℝ,
      (∏ i, (Polynomial.X - Polynomial.C (s i))).roots = Multiset.map s Finset.univ.val := by
    intro s
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h1 : (∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2))).roots =
      Multiset.map (fun i => σ i ^ 2) Finset.univ.val := hr _
  have h2 : (∏ i, (Polynomial.X - Polynomial.C (σ' i ^ 2))).roots =
      Multiset.map (fun i => σ' i ^ 2) Finset.univ.val := hr _
  have hroots := congrArg Polynomial.roots h
  rw [h1, h2, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hroots
  have hl := hroots.eq_of_sortedGE (hsq σ ha hn).sortedGE_ofFn (hsq σ' ha' hn').sortedGE_ofFn
  have hf := List.ofFn_injective hl
  funext i
  have := congrFun hf i
  exact (pow_left_inj₀ (hn i) (hn' i) two_ne_zero).mp this

/-- Helper (no book label, l04:thm:svd): `(Ax)ᵀ(Ay) = xᵀ(AᵀA)y`. -/
theorem mulVec_dotProduct_mulVec {k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (x y : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- Helper (no book label, l04:thm:svd): the columns of the matrix of an orthonormal basis of
`ℝᵏ` are orthonormal (`MᵀM = I`). -/
theorem transpose_mul_self_of_orthonormalBasis {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    (Matrix.of fun r j => (b j).ofLp r)ᵀ * (Matrix.of fun r j => (b j).ofLp r) = 1 := by
  ext i j
  have := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [Matrix.mul_apply, Matrix.one_apply, ← this]
  simp only [transpose_apply, of_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Helper (no book label, l04:thm:svd): every real matrix has an SVD. -/
theorem exists_isSVD {k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m k) → ℝ) (V : Matrix (Fin k) (Fin k) ℝ),
      IsSVD A U σ V := by
  have hH : (Aᵀ * A).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hT : (Aᵀ * A).toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn
  set lam := hT.eigenvalues hn
  have hanti : Antitone lam := hT.eigenvalues_antitone hn
  let v : Fin k → Fin k → ℝ := fun j => (b j).ofLp
  have hVV : (Matrix.of fun r j => v j r)ᵀ * (Matrix.of fun r j => v j r) = 1 :=
    transpose_mul_self_of_orthonormalBasis b
  have hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hVV i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, dotProduct]
    rfl
  have heig : ∀ j, (Aᵀ * A) *ᵥ v j = lam j • v j := by
    intro j
    have := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn j)
    rw [WithLp.ofLp_smul] at this
    exact this
  have hAv : ∀ i j, (A *ᵥ v i) ⬝ᵥ (A *ᵥ v j) = if i = j then lam j else 0 := by
    intro i j
    rw [mulVec_dotProduct_mulVec, heig, dotProduct_smul, hv, smul_eq_mul]
    split_ifs <;> simp
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    have := hAv j j
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact dotProduct_self_nonneg_real _
  have hAv0 : ∀ j, lam j = 0 → A *ᵥ v j = 0 := fun j hj =>
    dotProduct_self_eq_zero.mp (by rw [hAv, ite_eq_left rfl, hj])
  have hlam_m : ∀ j : Fin k, 0 < lam j → (j : ℕ) < m := by
    intro j hj
    have hjk : (j : ℕ) + 1 ≤ k := j.2
    let w : Fin ((j : ℕ) + 1) → (Fin m → ℝ) := fun i => A *ᵥ v (Fin.castLE hjk i)
    have hw : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congrArg (fun z => (A *ᵥ v (Fin.castLE hjk i)) ⬝ᵥ z) hg
      simp only [dotProduct_sum, dotProduct_smul, w, hAv, dotProduct_zero, smul_eq_mul] at h1
      rw [Finset.sum_eq_single i] at h1
      · have hpos : 0 < lam (Fin.castLE hjk i) :=
          lt_of_lt_of_le hj (hanti (Fin.le_iff_val_le_val.mpr (by simp; omega)))
        simp only at h1
        exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
      · intro x _ hx
        have : Fin.castLE hjk i ≠ Fin.castLE hjk x := fun h' => hx (Fin.castLE_injective _ h').symm
        simp [this]
      · simp
    have := hw.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  have hkn : min m k ≤ k := min_le_right m k
  let σ : Fin (min m k) → ℝ := fun i => Real.sqrt (lam (Fin.castLE hkn i))
  let s : Set (Fin m) := {i | ∃ h : (i : ℕ) < k, 0 < lam ⟨i, h⟩}
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun i =>
    if h : (i : ℕ) < k then WithLp.toLp 2 ((Real.sqrt (lam ⟨i, h⟩))⁻¹ • (A *ᵥ v ⟨i, h⟩)) else 0
  have hu : Orthonormal ℝ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi, hpi⟩ ⟨j, hj, hpj⟩
    simp only [Set.domRestrict, u, dite_eq_left hi, dite_eq_left hj, EuclideanSpace.inner_toLp_toLp,
      star_trivial, smul_dotProduct, dotProduct_smul, hAv, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hs : 0 < Real.sqrt (lam ⟨i, hi⟩) := Real.sqrt_pos.mpr hpi
      have e := Real.mul_self_sqrt hpi.le
      simp only [↓reduceIte]
      field_simp
      linarith
    · have h1 : (⟨j, hj⟩ : Fin k) ≠ ⟨i, hi⟩ := fun h' => hij (Fin.ext (by simpa using h'.symm))
      have h2 : (⟨i, ⟨hi, hpi⟩⟩ : s) ≠ ⟨j, ⟨hj, hpj⟩⟩ := fun h' => hij (congrArg Subtype.val h')
      simp [h1, h2]
  obtain ⟨ub, hub⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r i => (ub i).ofLp r
  let V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j => v j r
  have hUU : Uᵀ * U = 1 := transpose_mul_self_of_orthonormalBasis ub
  refine ⟨U, σ, V, hUU, hVV, ?_, fun i => Real.sqrt_nonneg _, ?_⟩
  · intro i j hij
    exact Real.sqrt_le_sqrt (hanti (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)))
  have hAV : A * V = U * rectDiag σ := by
    ext a j
    rw [mul_rectDiag_apply]
    have hL : (A * V) a j = (A *ᵥ v j) a := by
      simp [Matrix.mul_apply, mulVec, dotProduct, V]
    rw [hL]
    rcases (hlam0 j).eq_or_lt with h0 | hpos
    · rw [hAv0 j h0.symm]
      split_ifs with hjk
      · have : σ ⟨j, hjk⟩ = 0 := by
          simp only [σ]
          rw [show Fin.castLE hkn ⟨j, hjk⟩ = j from rfl, ← h0, Real.sqrt_zero]
        rw [this, mul_zero]
        rfl
      · rfl
    · have hjm := hlam_m j hpos
      have hjk : (j : ℕ) < min m k := lt_min_iff.mpr ⟨hjm, j.2⟩
      rw [dite_eq_left hjk]
      have hmem : (⟨j, hjm⟩ : Fin m) ∈ s := ⟨j.2, hpos⟩
      have hU : U a ⟨j, hjm⟩ = (Real.sqrt (lam j))⁻¹ * (A *ᵥ v j) a := by
        simp only [U, of_apply, hub _ hmem, u, dite_eq_left j.2]
        rfl
      have hσ : σ ⟨j, hjk⟩ = Real.sqrt (lam j) := rfl
      rw [hU, hσ]
      have hs : 0 < Real.sqrt (lam j) := Real.sqrt_pos.mpr hpos
      field_simp
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hVV
  calc A = A * V * Vᵀ := by rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    _ = U * rectDiag σ * Vᵀ := by rw [hAV]

/-- `l04:thm:svd` Every `A ∈ ℝ^{m×n}` of rank `r` has `A = UΣVᵀ` with `U`, `V` orthogonal,
`Σ = [Σ_r 0; 0 0]`, `σ₁ ≥ ⋯ ≥ σ_r > 0` (and `σ_{r+1} = ⋯ = σ_{min(m,n)} = 0`). The singular
values are uniquely determined by `A`: in every SVD, `σᵢ > 0` exactly for `i < r`, the
`σᵢ²` with `n - r` zeros are the eigenvalues of `AᵀA`
(`χ_{AᵀA} = X^{n - min(m,n)} ∏ᵢ (X - σᵢ²)`), and any two SVDs have the same `σ`.
DECISION: an SVD is `IsSVD` (`Σ = rectDiag σ`, `σ : Fin (min m n) → ℝ` antitone,
nonnegative); the `n - r` zeros are the `min(m,n) - r` zero `σᵢ` and the factor
`X^{n - min(m,n)}`. -/
private theorem svd {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVD A U σ V ∧ ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i)) ∧
    ∀ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVD A U σ V →
      (∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i)) ∧
      (Aᵀ * A).charpoly =
        Polynomial.X ^ (n - min m n) * ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) ∧
      ∀ (U' : Matrix (Fin m) (Fin m) ℝ) (σ' : Fin (min m n) → ℝ)
        (V' : Matrix (Fin n) (Fin n) ℝ), IsSVD A U' σ' V' → σ' = σ := by
  have hgen : ∀ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ), IsSVD A U σ V →
      ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i) := by
    intro U σ V h
    obtain ⟨r, hrle, hr⟩ := exists_lt_iff_ne_zero_of_antitone σ h.2.2.1 h.2.2.2.1
    rw [(svd_rank A U σ V h r hrle hr).1]
    intro i
    rw [hr i]
    exact ⟨fun h' => lt_of_le_of_ne (h.2.2.2.1 i) (Ne.symm h'), ne_of_gt⟩
  obtain ⟨U, σ, V, h⟩ := exists_isSVD A
  refine ⟨⟨U, σ, V, h, hgen U σ V h⟩, fun U σ V h =>
    ⟨hgen U σ V h, charpoly_transpose_mul_self_of_isSVD h, fun U' σ' V' h' => ?_⟩⟩
  have e := (charpoly_transpose_mul_self_of_isSVD h').symm.trans
      (charpoly_transpose_mul_self_of_isSVD h)
  have e2 := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) e
  exact eq_of_prod_X_sub_C_sq_eq_of_antitone σ' σ h'.2.2.1 h.2.2.1 h'.2.2.2.1 h.2.2.2.1 e2

/-- Helper (no book label, l04:thm:svd): a sum over `Fin m` of a function that is `f` on the
first `k` indices and `0` afterwards. -/
theorem sum_dite_lt_eq_sum {M : Type*} [AddCommMonoid M] {k m : ℕ} (hk : k ≤ m) (f : Fin k → M) :
    ∑ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else 0) = ∑ i, f i := by
  let g : ℕ → M := fun j => if h : j < k then f ⟨j, h⟩ else 0
  have h1 : ∑ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else 0) =
      ∑ j ∈ Finset.range m, g j :=
    Fin.sum_univ_eq_sum_range g m
  have h2 : ∑ i, f i = ∑ j ∈ Finset.range k, g j := by
    rw [← Fin.sum_univ_eq_sum_range g k]
    exact Finset.sum_congr rfl fun i _ => by simp [g]
  rw [h1, h2, ← Finset.sum_range_add_sum_Ico g hk]
  have h3 : ∑ j ∈ Finset.Ico k m, g j = 0 :=
    Finset.sum_eq_zero fun j hj => dite_eq_right (by simp at hj; omega)
  rw [h3, add_zero]

/-- Helper (no book label, l04:pro:svdnorms): `‖Ax‖₂² ≤ σ₁² ‖x‖₂²` for an SVD. -/
theorem mulVec_dotProduct_self_le_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) (h0 : 0 < min m k) (x : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ σ ⟨0, h0⟩ ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨-, hVV, -, -, -⟩ := isSVD_matrix_identities h
  have hx : A *ᵥ x = U *ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← h.2.2.2.2]
  have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
      (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
    rw [hx, mulVec_dotProduct_mulVec, h.1, one_mulVec]
  have h2 : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [mulVec_dotProduct_mulVec, transpose_transpose, hVV, one_mulVec]
  let y := Vᵀ *ᵥ x
  let f : Fin (min m k) → ℝ := fun l => y ⟨l, (lt_min_iff.mp l.2).2⟩ ^ 2
  have h3 : (rectDiag σ *ᵥ y) ⬝ᵥ (rectDiag σ *ᵥ y) ≤ σ ⟨0, h0⟩ ^ 2 * ∑ l, f l := by
    rw [← sum_dite_lt_eq_sum (m := m) (min_le_left m k) f, Finset.mul_sum, dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rectDiag_mulVec_apply]
    split_ifs with hi
    · have hle : σ ⟨i, hi⟩ ≤ σ ⟨0, h0⟩ :=
        h.2.2.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      have hnn := h.2.2.2.1 ⟨i, hi⟩
      have hsq : σ ⟨i, hi⟩ ^ 2 ≤ σ ⟨0, h0⟩ ^ 2 := pow_le_pow_left₀ hnn hle 2
      simp only [f]
      nlinarith [sq_nonneg (y ⟨i, (lt_min_iff.mp hi).2⟩)]
    · simp
  have h4 : ∑ l, f l ≤ y ⬝ᵥ y := by
    rw [← sum_dite_lt_eq_sum (m := k) (min_le_right m k) f, dotProduct]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp [f, sq]
    · exact mul_self_nonneg _
  rw [h1, ← h2]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))

/-- `l04:pro:svdnorms` For every `A` with SVD `UΣVᵀ`: `‖A‖₂ = σ₁`, `‖A‖_F = (∑_{i ≤ r} σᵢ²)^{1/2}`,
and the supremum defining `‖A‖₂` is attained at `x = v₁`.
DECISION: stated for any SVD (the singular values do not depend on it, `svd`); `min(m,n) ≥ 1`
so that `σ₁` and `v₁` exist (singular values `σ₁, …, σ_{min(m,n)}` per `l04:thm:svd`). -/
private theorem svd_norms {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    matNorm2 A = σ ⟨0, h0⟩ ∧
    frobNorm A = Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) => (i : ℕ) < A.rank),
      σ i ^ 2) ∧
    (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ≠ 0 ∧
    Real.sqrt ((A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) /
      Real.sqrt ((fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) = matNorm2 A := by
  have hmn := lt_min_iff.mp h0
  have hnn0 := h.2.2.2.1 ⟨0, h0⟩
  have hv0 : (fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (fun r => V r ⟨0, hmn.2⟩) = 1 := by
    have := congrFun (congrFun h.2.1 ⟨0, hmn.2⟩) ⟨0, hmn.2⟩
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this, dotProduct]
    rfl
  have hu0 : (fun r => U r ⟨0, hmn.1⟩) ⬝ᵥ (fun r => U r ⟨0, hmn.1⟩) = 1 := by
    have := congrFun (congrFun h.1 ⟨0, hmn.1⟩) ⟨0, hmn.1⟩
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this, dotProduct]
    rfl
  have hv0ne : (fun r => V r ⟨0, hmn.2⟩) ≠ 0 := by
    intro h'
    rw [h', zero_dotProduct] at hv0
    exact zero_ne_one hv0
  have hAv0 : A *ᵥ (fun r => V r ⟨0, hmn.2⟩) = σ ⟨0, h0⟩ • fun r => U r ⟨0, hmn.1⟩ := by
    rw [mulVec_col_of_isSVD h]
    funext a
    simp [h0, mul_comm]
  have hratio : Real.sqrt ((A *ᵥ fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (A *ᵥ fun r => V r ⟨0, hmn.2⟩)) /
      Real.sqrt ((fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (fun r => V r ⟨0, hmn.2⟩)) = σ ⟨0, h0⟩ := by
    rw [hAv0, hv0, smul_dotProduct, dotProduct_smul, hu0, Real.sqrt_one, div_one, smul_eq_mul,
      smul_eq_mul, mul_one, Real.sqrt_mul_self hnn0]
  have hnorm : matNorm2 A = σ ⟨0, h0⟩ := by
    unfold matNorm2
    have hle : ∀ x : {x : Fin n → ℝ // x ≠ 0},
        Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1) ≤ σ ⟨0, h0⟩ := by
      rintro ⟨x, hx⟩
      have hpos : 0 < x ⬝ᵥ x :=
        lt_of_le_of_ne (dotProduct_self_nonneg_real x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
      calc Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ Real.sqrt (σ ⟨0, h0⟩ ^ 2 * (x ⬝ᵥ x)) :=
            Real.sqrt_le_sqrt (mulVec_dotProduct_self_le_of_isSVD h h0 x)
        _ = σ ⟨0, h0⟩ * Real.sqrt (x ⬝ᵥ x) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn0]
    have : Nonempty {x : Fin n → ℝ // x ≠ 0} := ⟨⟨_, hv0ne⟩⟩
    refine le_antisymm (ciSup_le hle) ?_
    calc σ ⟨0, h0⟩ = _ := hratio.symm
      _ ≤ _ := le_ciSup (f := fun x : {x : Fin n → ℝ // x ≠ 0} =>
          Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1))
          ⟨σ ⟨0, h0⟩, Set.forall_mem_range.mpr hle⟩ ⟨_, hv0ne⟩
  refine ⟨hnorm, ?_, hv0ne, by rw [hratio, hnorm]⟩
  have hfrob : ∑ i, ∑ j, A i j ^ 2 = ∑ i, σ i ^ 2 := by
    have e1 : ∑ i, ∑ j, A i j ^ 2 = (Aᵀ * A).trace := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, sq]
    rw [e1, (isSVD_matrix_identities h).2.2.2.2, trace_mul_comm, ← Matrix.mul_assoc, h.2.1,
      Matrix.one_mul, transpose_rectDiag_mul_rectDiag, trace_diagonal,
      sum_dite_lt_eq_sum (min_le_right m n) (fun l => σ l ^ 2)]
  unfold frobNorm
  rw [hfrob]
  congr 1
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hne
  exact ((svd A).2 U σ V h).1 i |>.mpr
    (lt_of_le_of_ne (h.2.2.2.1 i) (Ne.symm fun h' => hne (by rw [h']; ring)))

/-! ## The singular value decomposition results, one theorem per part -/

-- Every real matrix has a singular value decomposition
/-- Every `A ∈ ℝ^{m×n}` has an SVD `A = UΣVᵀ`, and its singular values are positive exactly in
the first `rank A` positions.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:exists-svd"
  (title := "Existence of the SVD")
  (statement := /-- Every $A \in \mathbb{R}^{m \times n}$ has a singular value decomposition
    $A = U \Sigma V^\top$ (\cref{def:isSVD}), and in it $\sigma_{i} > 0$ exactly for
    $i \le \operatorname{rank} A$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)
  (proof := /-- Diagonalize the symmetric matrix $A^\top A$ by an orthonormal
    eigenbasis $v_{1}, \dots, v_{n}$ with eigenvalues $\lambda_{1} \ge \dots \ge \lambda_{n}$;
    these are nonnegative because $\lambda_{j} = \|Av_{j}\|_2^2$, and the vectors $Av_{j}$ are
    orthogonal, so at most $m$ of the $\lambda_{j}$ are positive. Put
    $\sigma_{i} = \sqrt{\lambda_{i}}$, $u_{i} = Av_{i}/\sigma_{i}$ for $\sigma_{i} > 0$, extend
    these orthonormal $u_{i}$ to an orthonormal basis of $\mathbb{R}^m$, and check
    $AV = U\Sigma$. The positive singular values come first since they are nonincreasing, and
    there are $\operatorname{rank} A$ of them by \cref{thm:svd-rank-eq}. -/)]
theorem exists_svd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVD A U σ V ∧ ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i) :=
  (svd A).1

-- In every SVD the positive singular values come first, rank A of them
/-- In every SVD `A = UΣVᵀ`, `σᵢ > 0` exactly for `i < rank A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:svd-lt-rank-iff"
  (title := "Positive singular values and rank")
  (statement := /-- If $A = U \Sigma V^\top$ is a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$, then $\sigma_{i} > 0$ if and only if
    $i \le \operatorname{rank} A$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)
  (proof := /-- The singular values are nonnegative and nonincreasing, so the
    nonzero ones are $\sigma_{1}, \dots, \sigma_{r}$ for some $r \le \min(m, n)$, and they are
    positive. By \cref{thm:svd-rank-eq}, $r = \operatorname{rank} A$. -/)]
theorem svd_lt_rank_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V) :
    ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i) :=
  ((svd A).2 U σ V h).1

-- The squared singular values are the eigenvalues of AᵀA
/-- In every SVD `A = UΣVᵀ`, the characteristic polynomial of `AᵀA` is
`X^{n - min(m,n)} ∏ᵢ (X - σᵢ²)`: the eigenvalues of `AᵀA` are the `σᵢ²` and `n - min(m,n)`
zeros.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:svd-charpoly-transpose-mul-self"
  (title := "The squared singular values are the eigenvalues of $A^\\top A$")
  (statement := /-- If $A = U \Sigma V^\top$ is a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ and $p = \min(m, n)$, then
    \[
    \det(sI - A^\top A) = s^{\,n - p} \prod_{i=1}^{p} (s - \sigma_{i}^2),
    \]
    so the eigenvalues of $A^\top A$ are $\sigma_{1}^2, \dots, \sigma_{p}^2$ together with
    $n - p$ zeros.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)
  (proof := /-- From $U^\top U = I$ we get $A^\top A = V \Sigma^\top \Sigma V^\top$.
    Since $MN$ and $NM$ have the same characteristic polynomial and $V^\top V = I$, the
    characteristic polynomial of $A^\top A$ is that of $\Sigma^\top \Sigma$, the diagonal matrix
    with entries $\sigma_{1}^2, \dots, \sigma_{p}^2$ followed by $n - p$ zeros. -/)]
theorem svd_charpoly_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V) :
    (Aᵀ * A).charpoly =
      Polynomial.X ^ (n - min m n) * ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) :=
  ((svd A).2 U σ V h).2.1

-- The singular values do not depend on the SVD
/-- Any two SVDs of `A` have the same singular values.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:svd-unique"
  (title := "Uniqueness of the singular values")
  (statement := /-- If $A = U \Sigma V^\top$ and $A = U' \Sigma' V'^\top$ are two singular value
    decompositions of $A \in \mathbb{R}^{m \times n}$, then they have the same singular values:
    $\sigma'_{i} = \sigma_{i}$ for $i = 1, \dots, \min(m, n)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.13.
  -/)
  (proof := /-- By \cref{thm:svd-charpoly-transpose-mul-self} both decompositions express
    the characteristic polynomial of $A^\top A$; cancelling the factor $s^{\,n-\min(m,n)}$ gives
    $\prod_{i} (s - \sigma_{i}^2) = \prod_{i} (s - \sigma_{i}'^2)$, so the two lists of squares
    agree as multisets. Both lists are nonincreasing, hence equal, and taking nonnegative square
    roots gives $\sigma' = \sigma$. -/)]
theorem svd_unique {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U U' : Matrix (Fin m) (Fin m) ℝ)
    (σ σ' : Fin (min m n) → ℝ) (V V' : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (h' : IsSVD A U' σ' V') :
    σ' = σ :=
  ((svd A).2 U σ V h).2.2 U' σ' V' h'

-- The SVD gives the rank
/-- If `A = UΣVᵀ` is an SVD with `r` nonzero singular values, then `rank A = r`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.3. -/
@[blueprint "thm:svd-rank-eq"
  (title := "The SVD gives the rank")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $r \le \min(m, n)$ nonzero singular values, that is,
    $\sigma_{i} \ne 0$ exactly for $i \le r$. Then $\operatorname{rank} A = r$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.3.
  -/)
  (proof := /-- The range of $A$ is spanned by the first $r$ columns
    $u_{1}, \dots, u_{r}$ of $U$ (\cref{thm:svd-range-eq}). These are linearly independent
    because $U$ is orthogonal, hence invertible, so the range has dimension $r$. -/)]
theorem svd_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (r : ℕ)
    (hrle : r ≤ min m n)
    (hr : ∀ i : Fin (min m n), ((i : ℕ) < r ↔ σ i ≠ 0)) :
    A.rank = r :=
  (svd_rank A U σ V h r hrle hr).1

-- The SVD gives the range
/-- If `A = UΣVᵀ` is an SVD with `r` nonzero singular values, the range of `A` is spanned by the
first `r` columns of `U`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.3. -/
@[blueprint "thm:svd-range-eq"
  (title := "The SVD gives the range")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $r \le \min(m, n)$ nonzero singular values, that is,
    $\sigma_{i} \ne 0$ exactly for $i \le r$. Then
    $\mathcal{R}(A) = \operatorname{span}\{u_{1}, \dots, u_{r}\}$, where $u_{i}$ is the $i$-th
    column of $U$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.3.
  -/)
  (proof := /-- For any $x$, $Ax = U(\Sigma V^\top x)$ is a combination of the columns
    of $U$, and the coefficient of $u_{i}$ vanishes for $i > r$ because $\sigma_{i} = 0$.
    Conversely $AV = U\Sigma$ gives $Av_{i} = \sigma_{i} u_{i}$, so
    $u_{i} = A(v_{i}/\sigma_{i})$ lies in the range for $i \le r$. -/)]
theorem svd_range_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (r : ℕ)
    (hrle : r ≤ min m n)
    (hr : ∀ i : Fin (min m n), ((i : ℕ) < r ↔ σ i ≠ 0)) :
    LinearMap.range A.mulVecLin =
      Submodule.span ℝ ((fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r}) :=
  (svd_rank A U σ V h r hrle hr).2.1

-- The SVD gives the null space
/-- If `A = UΣVᵀ` is an SVD with `r` nonzero singular values, the null space of `A` is spanned
by the last `n - r` columns of `V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.3. -/
@[blueprint "thm:svd-ker-eq"
  (title := "The SVD gives the null space")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $r \le \min(m, n)$ nonzero singular values, that is,
    $\sigma_{i} \ne 0$ exactly for $i \le r$. Then
    $\mathcal{N}(A) = \operatorname{span}\{v_{r+1}, \dots, v_{n}\}$, where $v_{j}$ is the $j$-th
    column of $V$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.3.
  -/)
  (proof := /-- If $Ax = 0$, put $y = V^\top x$; then $\Sigma y = U^\top A x = 0$, so
    $y_{j} = 0$ for $j \le r$ since $\sigma_{j} \ne 0$, and $x = Vy$ is a combination of
    $v_{r+1}, \dots, v_{n}$. Conversely, for $j > r$ column $j$ of $\Sigma$ is zero, so
    $AV = U\Sigma$ gives $Av_{j} = 0$. -/)]
theorem svd_ker_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (r : ℕ)
    (hrle : r ≤ min m n)
    (hr : ∀ i : Fin (min m n), ((i : ℕ) < r ↔ σ i ≠ 0)) :
    LinearMap.ker A.mulVecLin =
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) :=
  (svd_rank A U σ V h r hrle hr).2.2

-- The 2-norm is the largest singular value
/-- For every SVD `A = UΣVᵀ`, `‖A‖₂ = σ₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "thm:svd-matNorm2-eq"
  (title := "The 2-norm is the largest singular value")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $\min(m, n) \ge 1$. Then $\|A\|_2 = \sigma_{1}$
    (\cref{def:matNorm2}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.4.
  -/)
  (proof := /-- For every $x$,
    $\|Ax\|_2^2 = \|\Sigma V^\top x\|_2^2 \le \sigma_{1}^2 \|V^\top x\|_2^2
    = \sigma_{1}^2 \|x\|_2^2$,
    because $U$ and $V$ are orthogonal and every $\sigma_{i} \le \sigma_{1}$; so
    $\|A\|_2 \le \sigma_{1}$. The bound is reached at the unit vector $v_{1}$, since
    $Av_{1} = \sigma_{1} u_{1}$ with $\|u_{1}\|_2 = 1$. -/)]
theorem svd_matNorm2_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    matNorm2 A = σ ⟨0, h0⟩ :=
  (svd_norms A U σ V h h0).1

-- The Frobenius norm from the singular values
/-- For every SVD `A = UΣVᵀ`, `‖A‖_F = (∑_{i < rank A} σᵢ²)^{1/2}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "thm:svd-frobNorm-eq"
  (title := "The Frobenius norm from the singular values")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $\min(m, n) \ge 1$, and let $r = \operatorname{rank} A$.
    Then
    \[
    \|A\|_F = \Bigl(\sum_{i=1}^{r} \sigma_{i}^2\Bigr)^{1/2}
    \]
    (\cref{def:frobNorm}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.4.
  -/)
  (proof := /-- The sum $\sum_{i,j} a_{ij}^2$ is the trace of $A^\top A = V \Sigma^\top
    \Sigma V^\top$, which equals the trace of $\Sigma^\top \Sigma$, that is
    $\sum_{i} \sigma_{i}^2$. The terms with $i > r$ vanish because $\sigma_{i} > 0$ exactly for
    $i \le \operatorname{rank} A$ (\cref{thm:svd-lt-rank-iff}). -/)]
theorem svd_frobNorm_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    frobNorm A = Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) => (i : ℕ) < A.rank),
      σ i ^ 2) :=
  (svd_norms A U σ V h h0).2.1

-- The first right singular vector is nonzero
/-- For every SVD `A = UΣVᵀ`, the first column `v₁` of `V` is nonzero.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "thm:svd-first-col-ne-zero"
  (title := "The first right singular vector is nonzero")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $\min(m, n) \ge 1$. Then the first column $v_{1}$ of
    $V$ is nonzero.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.4.
  -/)
  (proof := /-- Since $V^\top V = I$, $v_{1}^\top v_{1} = 1$, so $v_{1} \ne 0$. -/)]
theorem svd_first_col_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ≠ 0 :=
  (svd_norms A U σ V h h0).2.2.1

-- The 2-norm is attained at the first right singular vector
/-- For every SVD `A = UΣVᵀ`, the supremum defining `‖A‖₂` is attained at `x = v₁`, the first
column of `V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "thm:svd-matNorm2-attained"
  (title := "The 2-norm is attained at the first right singular vector")
  (statement := /-- Let $A = U \Sigma V^\top$ be a singular value decomposition of
    $A \in \mathbb{R}^{m \times n}$ with $\min(m, n) \ge 1$, and let $v_{1}$ be the first column
    of $V$. Then the supremum defining $\|A\|_2$ is attained at $x = v_{1}$:
    \[
    \frac{\|Av_{1}\|_2}{\|v_{1}\|_2} = \|A\|_2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.4.
  -/)
  (proof := /-- From $AV = U\Sigma$, $Av_{1} = \sigma_{1} u_{1}$ with
    $\|u_{1}\|_2 = \|v_{1}\|_2 = 1$, so the ratio equals $\sigma_{1}$, which is $\|A\|_2$ by
    \cref{thm:svd-matNorm2-eq}. -/)]
theorem svd_matNorm2_attained {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    Real.sqrt ((A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) /
      Real.sqrt ((fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) = matNorm2 A :=
  (svd_norms A U σ V h h0).2.2.2

end LinearSystems
