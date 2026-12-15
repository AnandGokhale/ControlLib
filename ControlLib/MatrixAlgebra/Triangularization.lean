/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Architect

/-!
# Triangularization over `ℂ`

Schur's theorem: every complex square matrix is unitarily similar to an upper triangular one. The
eigenvalues can be put on the diagonal in any prescribed order, and a real matrix whose
characteristic polynomial splits over `ℝ` is orthogonally similar to an upper triangular one
(`Matrix.schur_triangularization_of_charpoly_eq_prod`).
The diagonal of the triangular form lists the eigenvalues with their algebraic multiplicities
(Mathlib's `Matrix.charpoly_of_isUpperTriangular`, with the characteristic polynomial unchanged
by similarity). A real matrix with nonreal eigenvalues is triangularized through its
complexification.

Upper triangularity is Mathlib's `Matrix.IsUpperTriangular`, for a linearly ordered index type.

The scaled diagonal matrix `scaledDiagonal δ = diag(δ, δ², …, δⁿ)` makes the strictly upper
triangular part of a triangular form small: similarity by it scales the entry `(i, j)` by
`δ^(j - i)`.

## Implementation notes

The proof on `Fin d` is ported from the `LinearSystems` library (`Foundations/Spectrum.lean`,
sorry-free): induction on `d`, splitting off a unit eigenvector as the first column of a unitary
matrix. Those steps are private.

Reference: standard linear algebra.
-/

@[expose] public section

namespace Matrix

open Polynomial

section Fin

/-- A unitary matrix whose first column is a given eigenvector direction of `A` for `μ`. -/
private theorem exists_unitary_first_col_eigenvector {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (μ : 𝕜) (hμ : A.charpoly.IsRoot μ) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, Wᴴ * W = 1 ∧ ∀ r, (A * W) r 0 = μ * W r 0 := by
  have hspec : μ ∈ spectrum 𝕜 A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace 𝕜 (Fin (n + 1)), WithLp.ofLp x = v :=
    ⟨WithLp.toLp 2 v, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [WithLp.ofLp_zero] at hx
    exact hv0 hx.symm
  have hw1 : ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
  have hon : Orthonormal 𝕜 (({0} : Set (Fin (n + 1))).domRestrict
      fun _ => ((‖x‖ : 𝕜))⁻¹ • x) :=
    ⟨fun _ => hw1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ((‖x‖ : 𝕜))⁻¹ • x := hb 0 rfl
  have hWu := (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hWu
  refine ⟨_, hWu, fun r => ?_⟩
  have hWr : ∀ r, (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toBasis.toMatrix (⇑b) r 0 =
      ((‖x‖ : 𝕜))⁻¹ * v r := fun r => by
    change WithLp.ofLp (b 0) r = _
    rw [hb0, WithLp.ofLp_smul, hx]
    rfl
  have := congrFun hAv r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, hWr]
  simp only [hWr]
  calc ∑ k, A r k * (((‖x‖ : 𝕜))⁻¹ * v k) = ((‖x‖ : 𝕜))⁻¹ * ∑ k, A r k * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [this]; ring

/-- A matrix whose first column is `(c, 0, …, 0)` has characteristic polynomial `(X - c) χ`, with
`χ` the characteristic polynomial of the lower right block. -/
private theorem charpoly_eq_mul_of_first_col_zero {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hB : ∀ i, B (Fin.succ i) 0 = 0) :
    B.charpoly = (X - C (B 0 0)) * (B.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have hs : (charmatrix B).submatrix (Fin.succAbove 0) Fin.succ =
      charmatrix (B.submatrix Fin.succ Fin.succ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hz : ∀ i : Fin n, (charmatrix B) i.succ 0 = 0 := fun i => by
    simp [hB, (Fin.succ_ne_zero i)]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Fin.val_zero,
    pow_zero, one_mul, Matrix.charpoly]
  simp

/-- Schur triangularization on `Fin d` with prescribed diagonal: if `χ_A = ∏ᵢ (X - λᵢ)` there is a
unitary `U` with `Uᴴ A U` upper triangular with diagonal `λ`. -/
private theorem schur_triangularization_fin {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) (lam : Fin n → 𝕜),
      A.charpoly = ∏ i, (X - C (lam i)) →
      ∃ U : Matrix (Fin n) (Fin n) 𝕜, Uᴴ * U = 1 ∧
        (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i := by
  intro n
  induction n with
  | zero =>
    intro A lam _
    exact ⟨1, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A lam hA
    have hroot : A.charpoly.IsRoot (lam 0) := by
      rw [hA, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    obtain ⟨W, hW, hAW⟩ := exists_unitary_first_col_eigenvector A (lam 0) hroot
    have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
    set B := Wᴴ * A * W with hBdef
    have hB0 : ∀ i, B i 0 = lam 0 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i 0 := by
      intro i
      rw [hBdef, Matrix.mul_assoc, Matrix.mul_apply, ← hW, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [hAW]; ring
    have hBs : ∀ i : Fin n, B i.succ 0 = 0 := fun i => by
      rw [hB0, one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    have hB00 : B 0 0 = lam 0 := by rw [hB0, one_apply_eq, mul_one]
    have hcB : B.charpoly = A.charpoly := by
      rw [hBdef, charpoly_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    set A' := B.submatrix Fin.succ Fin.succ with hA'
    have hcA' : A'.charpoly = ∏ i : Fin n, (X - C (lam i.succ)) := by
      have h1 := charpoly_eq_mul_of_first_col_zero B hBs
      rw [hcB, hA, Fin.prod_univ_succ, hB00] at h1
      exact (mul_left_cancel₀ (X_sub_C_ne_zero _) h1).symm
    obtain ⟨U', hU', htri, hdiag⟩ := ih A' (fun i => lam i.succ) hcA'
    set V : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      Matrix.of (vecCons (vecCons 1 0) fun i => vecCons 0 (U' i)) with hV
    have hV00 : V 0 0 = 1 := rfl
    have hV0s : ∀ j : Fin n, V 0 j.succ = 0 := fun _ => rfl
    have hVs0 : ∀ i : Fin n, V i.succ 0 = 0 := fun _ => rfl
    have hVss : ∀ i j : Fin n, V i.succ j.succ = U' i j := fun _ _ => rfl
    have hz : ∀ j : Fin n, ¬ (0 : Fin (n + 1)) = j.succ := fun j h => Fin.succ_ne_zero j h.symm
    have hVV : Vᴴ * V = 1 := by
      ext i j
      have hU'ij : ∀ i j, ∑ k, (starRingEnd 𝕜) (U' k i) * U' k j = if i = j then 1 else 0 :=
        fun i j => by
          have := congrFun (congrFun hU' i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hU'ij,
          Matrix.one_apply, Fin.succ_ne_zero, hz]
    have hC : Wᴴ * W * V = V := by rw [hW, Matrix.one_mul]
    refine ⟨W * V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hC, hVV]
    have hUAU : (W * V)ᴴ * A * (W * V) = Vᴴ * B * V := by
      rw [hBdef, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hUAU]
    have hCs0 : ∀ i : Fin n, (Vᴴ * B * V) i.succ 0 = 0 := fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hBs]
    have hCss : ∀ i j : Fin n, (Vᴴ * B * V) i.succ j.succ = (U'ᴴ * A' * U') i j := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV0s, hVss, hA']
    have hC00 : (Vᴴ * B * V) 0 0 = lam 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hVs0, hB00]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hCs0 i
        | succ j => rw [hCss]; exact htri i j (Fin.succ_lt_succ_iff.mp hij)
    · induction i using Fin.cases with
      | zero => exact hC00
      | succ i => rw [hCss]; exact hdiag i

end Fin

/-- Over an algebraically closed field the eigenvalues of a square matrix can be listed with
repetition: `χ_A = ∏ᵢ (X - λᵢ)` for some `λ` indexed like the rows of `A`. -/
@[blueprint "lem:exists-charpoly-eq-prod-X-sub-C"
  (title := "Listing the eigenvalues with repetition")
  (latexEnv := "lemma")
  (statement := /-- Let $A$ be an $n \times n$ matrix over an algebraically closed field. There are
    scalars $\lambda_i$, one for each row index $i$ of $A$, such that the characteristic polynomial
    of $A$ is $\prod_i (s - \lambda_i)$. -/)
  (proof := /-- The characteristic polynomial is monic of degree $n$, and over an algebraically
    closed field it has $n$ roots counted with multiplicity and is the product of the corresponding
    linear factors. Label these $n$ roots by the $n$ row indices. -/)]
theorem exists_charpoly_eq_prod_X_sub_C {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [IsAlgClosed K] (A : Matrix n n K) :
    ∃ lam : n → K, A.charpoly = ∏ i, (X - C (lam i)) := by
  have hcard : A.charpoly.roots.card = Fintype.card n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim]
  have hl : A.charpoly.roots.toList.length = Fintype.card n := by
    rw [Multiset.length_toList, hcard]
  have hprod : (A.charpoly.roots.toList.map fun a => X - C a).prod = A.charpoly := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic
      (by rw [hcard, charpoly_natDegree_eq_dim])
  let e : n ≃ Fin A.charpoly.roots.toList.length :=
    (Fintype.equivFin n).trans (finCongr hl.symm)
  refine ⟨fun i => A.charpoly.roots.toList.get (e i), hprod.symm.trans ?_⟩
  rw [← Fin.prod_univ_fun_getElem]
  exact (e.prod_comp fun j => X - C (A.charpoly.roots.toList.get j)).symm

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

/-- **Schur triangularization with prescribed diagonal.** Let `A` be a square matrix over `ℝ` or
`ℂ` whose characteristic polynomial splits, `χ_A = ∏ᵢ (X - λᵢ)`. Then `Uᴴ A U` is upper triangular
with diagonal `λ`, in the given order, for a unitary `U` (orthogonal over `ℝ`). -/
@[blueprint "thm:schur-triangularization-of-charpoly-eq-prod"
  (title := "Schur triangularization with prescribed diagonal")
  (statement := /-- Let $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, let
    $A \in \mathbb{K}^{n \times n}$, with $n$ linearly ordered, and suppose that the characteristic
    polynomial of $A$ is $\prod_i (s - \lambda_i)$ with $\lambda_i \in \mathbb{K}$. Then there is a
    unitary $U \in \mathbb{K}^{n \times n}$, orthogonal if $\mathbb{K} = \mathbb{R}$, such that
    $U^{*} A U$ is upper triangular with diagonal entries $(U^{*} A U)_{ii} = \lambda_i$. -/)
  (proof := /-- Induction on the dimension. Extend a unit eigenvector for the first eigenvalue
    $\lambda_1$ to an orthonormal basis and let $W$ be the unitary matrix with these columns, the
    eigenvector first. Then the first column of $W^{*} A W$ is $\lambda_1 e_1$, so the
    characteristic polynomial of its lower right block is $\prod_{i > 1} (s - \lambda_i)$.
    Triangularize this block by a unitary $U'$ of one size less, with diagonal
    $\lambda_2, \dots, \lambda_n$, and take $U = W \operatorname{diag}(1, U')$. A general linearly
    ordered index set is reduced to $\{0, \dots, n-1\}$ by the order isomorphism, which preserves
    unitarity, upper triangularity and the diagonal. -/)]
theorem schur_triangularization_of_charpoly_eq_prod {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜)
    (lam : n → 𝕜) (h : A.charpoly = ∏ i, (X - C (lam i))) :
    ∃ U ∈ Matrix.unitaryGroup n 𝕜, (star U * A * U).IsUpperTriangular ∧
      ∀ i, (star U * A * U) i i = lam i := by
  set o : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  set e : n ≃ Fin (Fintype.card n) := o.toEquiv
  have hcp : (A.submatrix e.symm e.symm).charpoly = ∏ i, (X - C (lam (e.symm i))) := by
    rw [← reindex_apply, charpoly_reindex, h]
    exact (e.symm.prod_comp fun i => X - C (lam i)).symm
  obtain ⟨U', hU', htri, hdiag⟩ := schur_triangularization_fin _ _ _ hcp
  have hUAU : star (U'.submatrix e e) * A * U'.submatrix e e =
      (U'ᴴ * A.submatrix e.symm e.symm * U').submatrix e e := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.submatrix_mul_equiv _ _ e e e,
      Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]
  refine ⟨U'.submatrix e e, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, hU', Matrix.submatrix_one_equiv]
  · intro i j hij
    rw [hUAU]
    exact htri (e i) (e j) (o.lt_iff_lt.2 hij)
  · rw [hUAU, Matrix.submatrix_apply, hdiag, Equiv.symm_apply_apply]

/-- **Schur triangularization.** Every complex square matrix is unitarily similar to an upper
triangular matrix: `Uᴴ A U` is upper triangular for a unitary `U`. -/
@[blueprint "thm:schur-triangularization"
  (title := "Schur triangularization")
  (statement := /-- For every $A \in \mathbb{C}^{n \times n}$, with $n$ linearly ordered, there
    is a unitary $U \in \mathbb{C}^{n \times n}$ such that $U^{*} A U$ is upper triangular. -/)
  (proof := /-- Induction on the dimension. An eigenvalue $\mu$ exists since $\mathbb{C}$ is
    algebraically closed; extend a unit eigenvector to an orthonormal basis and let $W$ be the
    unitary matrix with these columns, the eigenvector first. Then the first column of
    $W^{*} A W$ is $\mu e_1$; triangularize the lower right block by a unitary $U'$ of one size
    less, and take $U = W \operatorname{diag}(1, U')$. A general linearly ordered index set is
    reduced to $\{0, \dots, n-1\}$ by the order isomorphism, which preserves both unitarity and
    upper triangularity. -/)]
theorem schur_triangularization (A : Matrix n n ℂ) :
    ∃ U ∈ Matrix.unitaryGroup n ℂ, (star U * A * U).IsUpperTriangular := by
  obtain ⟨lam, hlam⟩ := A.exists_charpoly_eq_prod_X_sub_C
  obtain ⟨U, hU, htri, -⟩ := schur_triangularization_of_charpoly_eq_prod A lam hlam
  exact ⟨U, hU, htri⟩

/-! ### The scaled diagonal matrix -/

section ScaledDiagonal

variable {K : Type*} {n : ℕ}

/-- **The scaled diagonal matrix** `diag(δ, δ², …, δⁿ)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.42). -/
@[blueprint "ctds:eq:scaled-diagonal"
  (title := "Scaled diagonal matrix")
  (statement := /-- Given a scalar $\delta$ and a dimension $n \in \mathbb{N}$, the
    \emph{scaled diagonal matrix} is
    $\operatorname{sdg}(\delta) = \operatorname{diag}(\delta, \delta^2, \dots, \delta^n)
    \in \mathbb{K}^{n \times n}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.42). -/)]
def scaledDiagonal [Semiring K] (δ : K) : Matrix (Fin n) (Fin n) K :=
  diagonal fun i => δ ^ ((i : ℕ) + 1)

variable [Field K]

/-- **The scaled diagonal matrix is invertible** for `δ ≠ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.42). -/
@[blueprint "ctds:eq:scaled-diagonal:isUnit"
  (title := "The scaled diagonal matrix is invertible")
  (statement := /-- For $\delta \neq 0$, the scaled diagonal matrix
    $\operatorname{sdg}(\delta)$ (\cref{ctds:eq:scaled-diagonal}) is invertible.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.42). -/)
  (proof := /-- Its diagonal entries $\delta, \dots, \delta^n$ are nonzero. -/)]
theorem isUnit_scaledDiagonal {δ : K} (hδ : δ ≠ 0) : IsUnit (scaledDiagonal (n := n) δ) :=
  isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => (pow_ne_zero _ hδ).isUnit)

/-- **The inverse of the scaled diagonal matrix**: `sdg(δ)⁻¹ = sdg(δ⁻¹)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.42). -/
@[blueprint "ctds:eq:scaled-diagonal:inv"
  (title := "Inverse of the scaled diagonal matrix")
  (statement := /-- For $\delta \neq 0$, the scaled diagonal matrix
    (\cref{ctds:eq:scaled-diagonal}) satisfies
    $\operatorname{sdg}(\delta)^{-1} = \operatorname{sdg}(\delta^{-1})$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.42). -/)
  (proof := /-- The inverse of an invertible diagonal matrix is the diagonal matrix of the
    inverses of its entries, and $(\delta^{k})^{-1} = (\delta^{-1})^{k}$. -/)]
theorem inv_scaledDiagonal {δ : K} (hδ : δ ≠ 0) :
    (scaledDiagonal (n := n) δ)⁻¹ = scaledDiagonal δ⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [scaledDiagonal, scaledDiagonal, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hδ)]

/-- **Similarity by the scaled diagonal matrix** scales the entry `(i, j)` by `δ^(j - i)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (3.43). -/
@[blueprint "ctds:eq:scaled-diagonal-similarity"
  (title := "Similarity by the scaled diagonal matrix")
  (statement := /-- For $\delta \neq 0$ and every $A \in \mathbb{K}^{n \times n}$, the scaled
    diagonal matrix (\cref{ctds:eq:scaled-diagonal}) satisfies
    \[ \bigl(\operatorname{sdg}(\delta^{-1}) A \operatorname{sdg}(\delta)\bigr)_{ij}
      = \delta^{j-i} a_{ij}. \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(3.43). -/)
  (proof := /-- Multiplying by a diagonal matrix on the left scales the rows, on the right the
    columns: the entry is $\delta^{-(i+1)} a_{ij} \delta^{j+1} = \delta^{j-i} a_{ij}$. -/)]
theorem scaledDiagonal_inv_mul_mul_scaledDiagonal_apply {δ : K} (hδ : δ ≠ 0)
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (scaledDiagonal δ⁻¹ * A * scaledDiagonal δ : Matrix (Fin n) (Fin n) K) i j =
      δ ^ ((j : ℤ) - (i : ℤ)) * A i j := by
  -- the entry is `δ⁻¹ ^ (i + 1) * a_ij * δ ^ (j + 1)`
  rw [scaledDiagonal, scaledDiagonal, mul_diagonal, diagonal_mul,
    show (j : ℤ) - i = (((j : ℕ) + 1 : ℕ) : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_sub₀ hδ, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  ring

end ScaledDiagonal

end Matrix
