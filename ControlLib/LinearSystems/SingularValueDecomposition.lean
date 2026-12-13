/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import ControlLib.MatrixAlgebra.SingularValues
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Architect

/-!
# The singular value decomposition

Results of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Chapter 4, on the singular value decomposition: the decomposition of a linear map and of a
matrix, the range and kernel in terms of the singular vectors, and the induced 2-norm and the
Frobenius norm in terms of the singular values. The singular values themselves are Mathlib's
`LinearMap.singularValues`.
-/

@[expose] public section

section svd

/-!
## The singular value decomposition

Pappas, Theorem 4.13 (`l04:thm:svd`) and Proposition 4.3 (`l04:pro:svdrank`), for a linear map
`T : E →ₗ[𝕜] F` between finite-dimensional inner product spaces over `𝕜 = ℝ` or `ℂ`, with Mathlib's
singular values `T.singularValues` (indexed from `0`, decreasing, the first `rank T` positive).

The singular values themselves, and the facts about them that the book proves along with the
decomposition, are already in Mathlib and are not restated here:
* `σᵢ²` are the eigenvalues of `T* T`: `LinearMap.sq_singularValues_fin`;
* `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0`: `LinearMap.singularValues_antitone`, `LinearMap.singularValues_nonneg`;
* `rank T` is the number of nonzero singular values: `LinearMap.card_support_singularValues`,
  `LinearMap.support_singularValues`, `LinearMap.singularValues_pos_iff_lt_finrank_range`.
-/

namespace LinearMap

open Module Submodule

/-- Only the first `rank T` singular values are nonzero; in particular a nonzero singular value
`σⱼ` has `j < rank T ≤ min(dim E, dim F)`. -/
private lemma lt_finrank_range_of_singularValues_ne_zero
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {j : ℕ}
    (hj : T.singularValues j ≠ 0) :
    j < finrank 𝕜 (range T) :=
  T.singularValues_pos_iff_lt_finrank_range.mp ((T.singularValues_pos_iff_ne_zero j).mpr hj)

/-- **Singular value decomposition.** A linear map `T : E → F` between finite-dimensional inner
product spaces of dimensions `n` and `m` has an orthonormal basis `v` of `E` and an orthonormal
basis `u` of `F` with `T vᵢ = σᵢ uᵢ` for `i < min(m, n)` and `T vᵢ = 0` for `m ≤ i < n`, where
`σ₀ ≥ σ₁ ≥ ⋯ ≥ 0` are the singular values of `T` (indexed from `0`). In matrix terms this is the
factorization `T = U Σ V*`, with `U`, `V` the unitary matrices whose columns are the `uᵢ`, `vᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:linear-map-exists-orthonormalBasis-apply-eq-singularValues-smul"
  (title := "Singular value decomposition")
  (statement := /-- Let $T : E \to F$ be a linear map between finite-dimensional inner product
    spaces over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, with $\dim E = n$ and $\dim F = m$,
    and let $\sigma_0 \ge \sigma_1 \ge \dots \ge 0$ be its singular values ($\sigma_0^2, \dots,
    \sigma_{n-1}^2$ are the eigenvalues of $T^{*}T$ in decreasing order, and $\sigma_i = 0$ for
    $i \ge n$). Then there are an orthonormal basis $v_0, \dots, v_{n-1}$ of $E$ and an
    orthonormal basis $u_0, \dots, u_{m-1}$ of $F$ such that
    \[
    T v_i = \sigma_i u_i \quad (i < \min(m, n)),
    \qquad
    T v_i = 0 \quad (m \le i < n).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.13.
  -/)
  (proof := /-- The map $T^{*}T$ is self-adjoint and positive semidefinite, so by the spectral
    theorem it has an orthonormal eigenbasis $v_0, \dots, v_{n-1}$ with eigenvalues
    $\sigma_0^2 \ge \dots \ge \sigma_{n-1}^2 \ge 0$. For $\sigma_i \ne 0$ put
    $u_i = \sigma_i^{-1} T v_i$; these are orthonormal, since
    $\langle T v_i, T v_j\rangle = \langle v_i, T^{*}T v_j\rangle = \sigma_j^2 \delta_{ij}$.
    For $\sigma_i = 0$, $\lVert T v_i\rVert^2 = \langle v_i, T^{*}T v_i\rangle = 0$, so
    $T v_i = 0$. Extend the $u_i$ with $\sigma_i \ne 0$ to an orthonormal basis
    $u_0, \dots, u_{m-1}$ of $F$; there are at most $m$ of them, as there are
    $\operatorname{rank} T \le m$ nonzero singular values. -/)]
theorem exists_orthonormalBasis_apply_eq_singularValues_smul
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n m : ℕ}
    (hn : finrank 𝕜 E = n)
    (hm : finrank 𝕜 F = m) :
    ∃ (v : OrthonormalBasis (Fin n) 𝕜 E) (u : OrthonormalBasis (Fin m) 𝕜 F),
      (∀ (i : Fin n) (j : Fin m), (i : ℕ) = j → T (v i) = (T.singularValues i : 𝕜) • u j) ∧
      ∀ i : Fin n, m ≤ i → T (v i) = 0 := by
  classical
  -- `v` is an orthonormal eigenbasis of `T* T`, with eigenvalues `σ₀² ≥ σ₁² ≥ ⋯`.
  have hT := T.isSymmetric_adjoint_comp_self
  set v := hT.eigenvectorBasis hn
  -- The images `T vᵢ` are orthogonal, with `‖T vᵢ‖² = σᵢ²`.
  have hinner : ∀ i j : Fin n,
      inner 𝕜 (T (v i)) (T (v j)) = if i = j then ((T.singularValues j ^ 2 : ℝ) : 𝕜) else 0 := by
    intro i j
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hT.apply_eigenvectorBasis hn,
      inner_smul_right, v.inner_eq_ite, T.sq_singularValues_fin hn, mul_ite, mul_one, mul_zero]
  have hzero : ∀ i : Fin n, T.singularValues i = 0 → T (v i) = 0 := by
    intro i hi
    rw [← inner_self_eq_zero (𝕜 := 𝕜), hinner]
    simp [hi]
  have hσn : ∀ j : ℕ, T.singularValues j ≠ 0 → j < n := fun j hj =>
    (T.lt_finrank_range_of_singularValues_ne_zero hj).trans_le (T.finrank_range_le.trans_eq hn)
  -- The left singular vectors `uⱼ = σⱼ⁻¹ T vⱼ` for `σⱼ ≠ 0` (the value elsewhere is irrelevant).
  let w : Fin m → F := fun j =>
    if h : (j : ℕ) < n then ((T.singularValues j)⁻¹ : 𝕜) • T (v ⟨j, h⟩) else 0
  have hw : Orthonormal 𝕜 ({j : Fin m | T.singularValues j ≠ 0}.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    have hj' := hσn j hj
    have hk' := hσn k hk
    simp only [Set.domRestrict_apply, w, hj', hk', ↓reduceDIte, inner_smul_left,
      inner_smul_right, hinner, Subtype.mk.injEq, ← Fin.val_inj]
    split_ifs with h
    · obtain rfl := Fin.ext h
      have hσ : (T.singularValues j : 𝕜) ≠ 0 := by exact_mod_cast hj
      simp only [map_inv₀, RCLike.conj_ofReal, RCLike.ofReal_pow]
      field_simp
    · simp
  -- Extend them to an orthonormal basis `u` of `F`.
  obtain ⟨u, hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq (by simp [hm])
  refine ⟨v, u, fun i j hij => ?_, fun i hi => ?_⟩
  · by_cases hσ : T.singularValues i = 0
    · rw [hzero i hσ, hσ, RCLike.ofReal_zero, zero_smul]
    · -- `σᵢ uᵢ = σᵢ σᵢ⁻¹ T vᵢ = T vᵢ`
      have hj : T.singularValues j ≠ 0 := by rwa [← hij]
      have hσ' : (T.singularValues i : 𝕜) ≠ 0 := by exact_mod_cast hσ
      rw [hu j hj]
      simp only [w, ← hij, i.isLt, ↓reduceDIte, Fin.eta, smul_smul, mul_inv_cancel₀ hσ',
        one_smul]
  · -- For `i ≥ m ≥ rank T` the singular value `σᵢ` vanishes, hence so does `T vᵢ`.
    apply hzero
    rw [T.singularValues_eq_zero_iff_le_finrank_range]
    calc finrank 𝕜 (range T) ≤ finrank 𝕜 F := Submodule.finrank_le _
      _ = m := hm
      _ ≤ i := hi

/-- **The range from a singular value decomposition.** If `v`, `u` are orthonormal bases of `E`
and `F` with `T vᵢ = σᵢ uᵢ` for `i < min(m, n)` and `T vᵢ = 0` for `i ≥ m`, then the range of
`T` is spanned by the left singular vectors `uᵢ` with `σᵢ ≠ 0`. (That their number, the rank of
`T`, is the number of nonzero singular values is Mathlib's
`LinearMap.card_support_singularValues`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.3. -/
@[blueprint "lem:linear-map-range-eq-span-singularValues-ne-zero"
  (title := "The range from a singular value decomposition")
  (latexEnv := "lemma")
  (statement := /-- Let $T : E \to F$ be a linear map between finite-dimensional inner product
    spaces with singular values $\sigma_0 \ge \sigma_1 \ge \dots$, and let
    $v_0, \dots, v_{n-1}$ and $u_0, \dots, u_{m-1}$ be orthonormal bases of $E$ and $F$ with
    $T v_i = \sigma_i u_i$ for $i < \min(m, n)$ and $T v_i = 0$ for $m \le i < n$, as in
    \cref{thm:linear-map-exists-orthonormalBasis-apply-eq-singularValues-smul}. Then
    \[
    \mathcal{R}(T) = \operatorname{span}\{u_i : \sigma_i \ne 0\}.
    \]
    Since the nonzero singular values are $\sigma_0, \dots, \sigma_{r-1}$ with
    $r = \operatorname{rank} T$, this is $\operatorname{span}\{u_0, \dots, u_{r-1}\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.3.
  -/)
  (proof := /-- The range of $T$ is spanned by the images $T v_i$ of the basis vectors. Each is
    $\sigma_i u_i$ or $0$, so it lies in $\operatorname{span}\{u_i : \sigma_i \ne 0\}$.
    Conversely, if $\sigma_i \ne 0$ then $i < \operatorname{rank} T \le \min(m, n)$ and
    $u_i = \sigma_i^{-1} T v_i \in \mathcal{R}(T)$. -/)]
theorem range_eq_span_singularValues_ne_zero
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n m : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 E)
    (u : OrthonormalBasis (Fin m) 𝕜 F)
    (hTv : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = j →
      T (v i) = (T.singularValues i : 𝕜) • u j)
    (hTv_zero : ∀ i : Fin n, m ≤ i → T (v i) = 0) :
    range T = span 𝕜 (u '' {j | T.singularValues j ≠ 0}) := by
  classical
  apply le_antisymm
  · -- `T x = ∑ₖ cₖ T vₖ`, and each `T vₖ` is `σₖ uₖ` or `0`.
    rintro _ ⟨x, rfl⟩
    rw [← v.sum_repr x, map_sum]
    refine sum_mem fun k _ => ?_
    rw [map_smul]
    refine smul_mem _ _ ?_
    by_cases hk : (k : ℕ) < m
    · rw [hTv k ⟨k, hk⟩ rfl]
      by_cases hσ : T.singularValues k = 0
      · rw [hσ, RCLike.ofReal_zero, zero_smul]
        exact zero_mem _
      · exact smul_mem _ _ (subset_span ⟨⟨k, hk⟩, hσ, rfl⟩)
    · rw [hTv_zero k (not_lt.mp hk)]
      exact zero_mem _
  · -- For `σⱼ ≠ 0`, `uⱼ = σⱼ⁻¹ T vⱼ` lies in the range.
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hE : finrank 𝕜 E = n := (finrank_eq_card_basis v.toBasis).trans (Fintype.card_fin n)
    have hjn : (j : ℕ) < n :=
      (T.lt_finrank_range_of_singularValues_ne_zero hj).trans_le (T.finrank_range_le.trans_eq hE)
    have hσ : (T.singularValues j : 𝕜) ≠ 0 := by exact_mod_cast hj
    have huj : u j = ((T.singularValues j : 𝕜)⁻¹) • T (v ⟨j, hjn⟩) := by
      rw [hTv ⟨j, hjn⟩ j rfl, smul_smul, inv_mul_cancel₀ hσ, one_smul]
    rw [SetLike.mem_coe, huj]
    exact smul_mem _ _ (mem_range_self T _)

/-- **The kernel from a singular value decomposition.** If `v`, `u` are orthonormal bases of `E`
and `F` with `T vᵢ = σᵢ uᵢ` for `i < min(m, n)` and `T vᵢ = 0` for `i ≥ m`, then the kernel of
`T` is spanned by the right singular vectors `vᵢ` with `σᵢ = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.3. -/
@[blueprint "lem:linear-map-ker-eq-span-singularValues-eq-zero"
  (title := "The kernel from a singular value decomposition")
  (latexEnv := "lemma")
  (statement := /-- Let $T : E \to F$ be a linear map between finite-dimensional inner product
    spaces with singular values $\sigma_0 \ge \sigma_1 \ge \dots$, and let
    $v_0, \dots, v_{n-1}$ and $u_0, \dots, u_{m-1}$ be orthonormal bases of $E$ and $F$ with
    $T v_i = \sigma_i u_i$ for $i < \min(m, n)$ and $T v_i = 0$ for $m \le i < n$, as in
    \cref{thm:linear-map-exists-orthonormalBasis-apply-eq-singularValues-smul}. Then
    \[
    \mathcal{N}(T) = \operatorname{span}\{v_i : \sigma_i = 0\}.
    \]
    Since the nonzero singular values are $\sigma_0, \dots, \sigma_{r-1}$ with
    $r = \operatorname{rank} T$, this is $\operatorname{span}\{v_r, \dots, v_{n-1}\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.3.
  -/)
  (proof := /-- Each $v_i$ with $\sigma_i = 0$ satisfies $T v_i = 0$: either
    $T v_i = \sigma_i u_i = 0$ or $i \ge m$. Conversely, write $x = \sum_i c_i v_i$. Then
    $T x = \sum_{i < \min(m,n)} c_i \sigma_i u_i$, and the $u_i$ are independent, so $T x = 0$
    forces $c_i \sigma_i = 0$ for all $i < \min(m, n)$. For $i \ge m$ we have $\sigma_i = 0$,
    because only the first $\operatorname{rank} T \le m$ singular values are nonzero. Hence
    $c_i = 0$ whenever $\sigma_i \ne 0$, and $x \in \operatorname{span}\{v_i : \sigma_i = 0\}$.
    -/)]
theorem ker_eq_span_singularValues_eq_zero
    {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n m : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 E)
    (u : OrthonormalBasis (Fin m) 𝕜 F)
    (hTv : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = j →
      T (v i) = (T.singularValues i : 𝕜) • u j)
    (hTv_zero : ∀ i : Fin n, m ≤ i → T (v i) = 0) :
    ker T = span 𝕜 (v '' {i | T.singularValues i = 0}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [mem_ker] at hx
    have hF : finrank 𝕜 F = m := (finrank_eq_card_basis u.toBasis).trans (Fintype.card_fin m)
    -- If `σᵢ ≠ 0`, the coefficient `cᵢ` of `vᵢ` in `x` satisfies `cᵢ σᵢ = ⟪uᵢ, T x⟫ = 0`.
    have hcoeff : ∀ i : Fin n, T.singularValues i ≠ 0 → v.repr x i = 0 := by
      intro i hσ
      have him : (i : ℕ) < m :=
        (T.lt_finrank_range_of_singularValues_ne_zero hσ).trans_le
          ((Submodule.finrank_le (range T)).trans_eq hF)
      have key : inner 𝕜 (u ⟨i, him⟩) (T x) = v.repr x i * T.singularValues i := by
        conv_lhs => rw [← v.sum_repr x]
        rw [map_sum, inner_sum, Finset.sum_eq_single i]
        · rw [map_smul, inner_smul_right, hTv i ⟨i, him⟩ rfl, inner_smul_right,
            u.inner_eq_ite]
          simp
        · -- the other terms vanish: `uᵢ ⟂ uₖ` for `k ≠ i`, and `T vₖ = 0` for `k ≥ m`
          intro k _ hki
          rw [map_smul, inner_smul_right]
          by_cases hk : (k : ℕ) < m
          · have hne : (⟨i, him⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h =>
              hki (Fin.ext (congrArg Fin.val h).symm)
            rw [hTv k ⟨k, hk⟩ rfl, inner_smul_right, u.inner_eq_ite]
            simp [hne]
          · rw [hTv_zero k (not_lt.mp hk), inner_zero_right, mul_zero]
        · simp
      rw [hx, inner_zero_right, eq_comm, mul_eq_zero] at key
      exact key.resolve_right (by exact_mod_cast hσ)
    -- So only the `vᵢ` with `σᵢ = 0` occur in `x`.
    have hmem : x ∈ span 𝕜 (v.toBasis '' {i | T.singularValues i = 0}) := by
      rw [Basis.mem_span_image]
      intro i hi
      rw [Finset.mem_coe, Finsupp.mem_support_iff, OrthonormalBasis.coe_toBasis_repr_apply] at hi
      by_contra hσ
      exact hi (hcoeff i hσ)
    simpa using hmem
  · -- Each `vᵢ` with `σᵢ = 0` is in the kernel: `T vᵢ = σᵢ uᵢ = 0` or `i ≥ m`.
    rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, mem_ker]
    by_cases hk : (i : ℕ) < m
    · rw [hTv i ⟨i, hk⟩ rfl, show T.singularValues i = 0 from hi, RCLike.ofReal_zero, zero_smul]
    · exact hTv_zero i (not_lt.mp hk)

end LinearMap

end svd

section svdmatrix

namespace Matrix

/-- The **singular value matrix** `Σ ∈ 𝕜^{m×n}` of `A ∈ 𝕜^{m×n}`: the rectangular diagonal
matrix whose entry `(i, j)` is the singular value `σᵢ` of `A` when `i = j` and `0` otherwise.
The singular values `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0` are Mathlib's `LinearMap.singularValues` of `x ↦ A x`:
the square roots of the eigenvalues of `A* A`, in decreasing order.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "def:matrix-singularValueMatrix"
  (title := "Singular value matrix")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and $A \in
    \mathbb{K}^{m\times n}$, and let $\sigma_0 \ge \sigma_1 \ge \dots \ge 0$ be the
    \emph{singular values} of $A$: $\sigma_0^2, \dots, \sigma_{n-1}^2$ are the eigenvalues of
    $A^{*} A$ in decreasing order, and $\sigma_i = 0$ for $i \ge n$. The \emph{singular value
    matrix} of $A$ is the rectangular diagonal matrix $\Sigma \in \mathbb{K}^{m\times n}$ with
    \[
    \Sigma_{ij} = \begin{cases} \sigma_i & i = j, \\ 0 & i \ne j, \end{cases}
    \qquad 0 \le i < m,\ 0 \le j < n .
    \]
    If $A$ has rank $r$, then $\sigma_0, \dots, \sigma_{r-1}$ are positive and the other
    singular values are $0$, so that
    $\Sigma = \left[\begin{smallmatrix}\Sigma_r & 0\\ 0 & 0\end{smallmatrix}\right]$ with
    $\Sigma_r = \operatorname{Diag}(\sigma_0, \dots, \sigma_{r-1})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.13.
  -/)]
noncomputable def singularValueMatrix {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  of fun i j ↦ if (i : ℕ) = j then ((toEuclideanLin A).singularValues i : 𝕜) else 0

open Module InnerProductSpace in
/-- The images `T bᵢ` of the eigenvectors of `T* T` are orthogonal, with `‖T bᵢ‖² = σᵢ²`. -/
private theorem inner_apply_eigenvectorBasis {𝕜 : Type*} [RCLike 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i j : Fin n) :
    ⟪T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i),
      T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn j)⟫_𝕜 =
      if i = j then ((T.singularValues i ^ 2 : ℝ) : 𝕜) else 0 := by
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    LinearMap.IsSymmetric.apply_eigenvectorBasis, inner_smul_right,
    orthonormal_iff_ite.mp (OrthonormalBasis.orthonormal _), T.sq_singularValues_fin hn]
  split_ifs with h <;> simp [h]

/-- **Singular value decomposition.** Every matrix `A ∈ 𝕜^{m×n}`, `𝕜 = ℝ` or `ℂ`, factors as
`A = U Σ Vᴴ` with `U`, `V` unitary and `Σ = A.singularValueMatrix` the rectangular diagonal
matrix of the singular values `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0` of `A` (the square roots of the eigenvalues of
`A* A`, in decreasing order). Exactly the first `rank A` of them are positive
(`LinearMap.singularValues_pos_iff_lt_finrank_range`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:singular-value-decomposition"
  (title := "Singular value decomposition")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $A \in
    \mathbb{K}^{m\times n}$ have singular values $\sigma_0 \ge \sigma_1 \ge \dots \ge 0$, and
    let $\Sigma \in \mathbb{K}^{m\times n}$ be its singular value matrix
    (\cref{def:matrix-singularValueMatrix}). Then there exist unitary matrices
    $U \in \mathbb{K}^{m\times m}$ and $V \in \mathbb{K}^{n\times n}$ ($U^{*} U = I$,
    $V^{*} V = I$) such that
    \[
    A = U\Sigma V^{*},
    \qquad
    \Sigma_{ij} = \begin{cases} \sigma_i & i = j, \\ 0 & i \ne j. \end{cases}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.13.
  -/)
  (proof := /-- The matrix $A^{*} A$ is Hermitian and positive semidefinite, since
    $x^{*} A^{*} A x = \lVert Ax\rVert^2 \ge 0$. By the spectral theorem it has an orthonormal
    eigenbasis $v_0, \dots, v_{n-1}$ with eigenvalues
    $\sigma_0^2 \ge \sigma_1^2 \ge \dots \ge \sigma_{n-1}^2 \ge 0$. Let $r'$ be the number of
    positive $\sigma_i$ and put $u_i = \sigma_i^{-1} A v_i$ for $i < r'$. These are orthonormal:
    $u_i^{*} u_j = v_i^{*} A^{*} A v_j / (\sigma_i \sigma_j) = \sigma_j^2\, v_i^{*} v_j /
    (\sigma_i \sigma_j) = \delta_{ij}$. For $i \ge r'$, $\lVert Av_i\rVert^2 = \sigma_i^2 = 0$,
    so $Av_i = 0$. Extend $u_0, \dots, u_{r'-1}$ to an orthonormal basis $u_0, \dots, u_{m-1}$ of
    $\mathbb{K}^m$, and let $U = [u_0\ \cdots\ u_{m-1}]$, $V = [v_0\ \cdots\ v_{n-1}]$. The
    $(i,j)$ entry of $U^{*} A V$ is $u_i^{*} A v_j$, which is $\sigma_j u_i^{*} u_j =
    \sigma_j \delta_{ij}$ for $j < r'$ and $0$ for $j \ge r'$. Thus $U^{*} A V = \Sigma$, and
    $A = U \Sigma V^{*}$ because $U^{-1} = U^{*}$ and $V^{-1} = V^{*}$. -/)]
theorem singular_value_decomposition {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ U ∈ unitaryGroup (Fin m) 𝕜, ∃ V ∈ unitaryGroup (Fin n) 𝕜,
      A = U * A.singularValueMatrix * Vᴴ := by
  classical
  -- `T x = A x` on Euclidean space, `σ₀ ≥ σ₁ ≥ ⋯` its singular values, and `b` an orthonormal
  -- eigenbasis of `T* T`, with `T* T bⱼ = σⱼ² bⱼ`.
  set T := toEuclideanLin A
  set σ := T.singularValues
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := finrank_euclideanSpace_fin
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) := by simp
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  have hb : ∀ i j, inner 𝕜 (T (b i)) (T (b j)) = if i = j then ((σ i ^ 2 : ℝ) : 𝕜) else 0 :=
    inner_apply_eigenvectorBasis T hn
  -- If `σⱼ = 0` then `‖T bⱼ‖² = σⱼ² = 0`, so `T bⱼ = 0`.
  have hzero : ∀ j : Fin n, σ j = 0 → T (b j) = 0 := by
    intro j hj
    rw [← inner_self_eq_zero (𝕜 := 𝕜), hb, ite_eq_left rfl, hj]
    simp
  -- A nonzero `σⱼ` has index `j < rank A ≤ m`, and `j < n`.
  have hlt_m : ∀ j : ℕ, σ j ≠ 0 → j < m := by
    intro j hj
    have hrank : j < Module.finrank 𝕜 (LinearMap.range T) :=
      T.singularValues_pos_iff_lt_finrank_range.1 ((T.singularValues_pos_iff_ne_zero j).2 hj)
    exact hrank.trans_le ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)
  have hlt_n : ∀ j : ℕ, σ j ≠ 0 → j < n := by
    intro j hj
    by_contra h
    exact hj (T.singularValues_of_finrank_le (by rw [hn]; omega))
  -- The vectors `wᵢ = σᵢ⁻¹ T bᵢ` for `σᵢ ≠ 0` are orthonormal.
  let w : Fin m → EuclideanSpace 𝕜 (Fin m) := fun i ↦
    if h : (i : ℕ) < n then ((σ i)⁻¹ : 𝕜) • T (b ⟨i, h⟩) else 0
  let s : Set (Fin m) := {i | σ i ≠ 0}
  have hw : Orthonormal 𝕜 (s.domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, w, dite_eq_left (hlt_n _ hi), dite_eq_left (hlt_n _ hj),
      inner_smul_left, inner_smul_right, hb]
    by_cases hij : i = j
    · subst hij
      have hσ : (σ i : 𝕜) ≠ 0 := by exact_mod_cast hi
      rw [ite_eq_left rfl, ite_eq_left rfl, map_inv₀, RCLike.conj_ofReal, RCLike.ofReal_pow]
      field_simp
    · have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Subtype.val h)
      simp [hne, Fin.ext_iff, Fin.val_inj, hij]
  -- Extend them to an orthonormal basis `u` of `𝕜ᵐ`; `U`, `V` have columns `uᵢ`, `bⱼ`.
  obtain ⟨u, hu⟩ := hw.exists_orthonormalBasis_extension_of_card_eq hm
  let U := (EuclideanSpace.basisFun (Fin m) 𝕜).toBasis.toMatrix u.toBasis
  let V := (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.toMatrix b.toBasis
  have hU : U ∈ unitaryGroup (Fin m) 𝕜 :=
    (EuclideanSpace.basisFun (Fin m) 𝕜).toMatrix_orthonormalBasis_mem_unitary u
  have hV : V ∈ unitaryGroup (Fin n) 𝕜 :=
    (EuclideanSpace.basisFun (Fin n) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨U, hU, V, hV, ?_⟩
  -- Column `j` of `A V` is `T bⱼ`; column `j` of `U Σ` is `σⱼ uⱼ`.
  have hAV : ∀ k j, (A * V) k j = T (b j) k := by
    intro k j
    rw [Matrix.mul_apply]
    simp [T, toLpLin_apply, mulVec, dotProduct, V, Module.Basis.toMatrix_apply]
  have hUS : ∀ k j, (U * A.singularValueMatrix) k j =
      ∑ i : Fin m, u i k * if (i : ℕ) = j then (σ i : 𝕜) else 0 := by
    intro k j
    rw [Matrix.mul_apply]
    simp [U, singularValueMatrix, σ, T, Module.Basis.toMatrix_apply]
  -- Hence `A V = U Σ`, column by column.
  have hAV_eq : A * V = U * A.singularValueMatrix := by
    ext k j
    rw [hAV, hUS]
    by_cases hj : σ j = 0
    · -- `σⱼ = 0`: both columns vanish.
      have hterm : ∀ i : Fin m, (u i k * if (i : ℕ) = j then (σ i : 𝕜) else 0) = 0 := by
        intro i
        split_ifs with h
        · rw [h, hj, RCLike.ofReal_zero, mul_zero]
        · exact mul_zero _
      rw [hzero j hj, PiLp.zero_apply, Finset.sum_eq_zero fun i _ ↦ hterm i]
    · -- `σⱼ ≠ 0`: `uⱼ = wⱼ = σⱼ⁻¹ T bⱼ`, so `σⱼ uⱼ = T bⱼ`.
      have hjm := hlt_m j hj
      have huj : u ⟨j, hjm⟩ = ((σ j)⁻¹ : 𝕜) • T (b j) := (hu _ hj).trans (dite_eq_left j.isLt)
      have hσ : (σ j : 𝕜) ≠ 0 := by exact_mod_cast hj
      rw [Finset.sum_eq_single_of_mem (⟨j, hjm⟩ : Fin m) (Finset.mem_univ _)
        fun i _ hi ↦ by rw [ite_eq_right (fun h ↦ hi (Fin.ext h)), mul_zero]]
      rw [ite_eq_left rfl, huj, PiLp.smul_apply, smul_eq_mul]
      field_simp
  -- Finally `A = A V Vᴴ = U Σ Vᴴ`.
  have hVV : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  rw [← hAV_eq, Matrix.mul_assoc, hVV, Matrix.mul_one]

/-- **Singular value decomposition, real form.** Every real matrix `A ∈ ℝ^{m×n}` factors as
`A = U Σ Vᵀ` with `U`, `V` orthogonal and `Σ` the rectangular diagonal matrix of the singular
values `σ₀ ≥ σ₁ ≥ ⋯ ≥ 0` of `A` (the square roots of the eigenvalues of `Aᵀ A`, in decreasing
order), `Σ = A.singularValueMatrix`. This is `Matrix.singular_value_decomposition` for
`𝕜 = ℝ`, where unitary matrices are orthogonal.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.13. -/
@[blueprint "thm:singular-value-decomposition-real"
  (title := "Singular value decomposition of a real matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{m\times n}$ have singular values
    $\sigma_0 \ge \sigma_1 \ge \dots \ge 0$ (\cref{def:matrix-singularValueMatrix}). Then there
    exist orthogonal matrices $U \in \mathbb{R}^{m\times m}$ and $V \in \mathbb{R}^{n\times n}$
    ($U^{\mathsf{T}} U = I$, $V^{\mathsf{T}} V = I$) such that
    \[
    A = U\Sigma V^{\mathsf{T}},
    \qquad
    \Sigma_{ij} = \begin{cases} \sigma_i & i = j, \\ 0 & i \ne j. \end{cases}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.13.
  -/)
  (proof := /-- This is \cref{thm:singular-value-decomposition} for $\mathbb{K} = \mathbb{R}$,
    where $V^{*} = V^{\mathsf{T}}$ and unitary matrices are orthogonal. -/)]
theorem singular_value_decomposition_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U ∈ orthogonalGroup (Fin m) ℝ, ∃ V ∈ orthogonalGroup (Fin n) ℝ,
      A = U * A.singularValueMatrix * Vᵀ := by
  simpa [conjTranspose_eq_transpose_of_trivial] using singular_value_decomposition A

end Matrix

end svdmatrix

section opnorm

/-!
## The induced 2-norm is the largest singular value

Definition 4.7 of the book (the induced 2-norm `‖A‖₂ = sup_{‖x‖₂ = 1} ‖A x‖₂`) is Mathlib's:
* `Matrix.l2_opNorm_def` — under `open scoped Matrix.Norms.L2Operator`, `‖A‖` is the operator
  norm of `A` acting on Euclidean space;
* `ContinuousLinearMap.sSup_sphere_eq_norm` — the operator norm is the supremum of `‖T x‖` over
  the unit sphere.

The Frobenius-norm half of Definition 4.7 and Proposition 4.4 is not treated here.

Proposition 4.4, the 2-norm part, is stated here:
* `ContinuousLinearMap.opNorm_eq_singularValues_zero` — `‖T‖ = σ₁(T)`;
* `ContinuousLinearMap.exists_norm_eq_one_norm_apply_eq_opNorm` — the supremum is attained;
* `Matrix.l2_opNorm_eq_singularValues_zero` — `‖A‖₂ = σ₁(A)` for a matrix.
-/

open Module

namespace ContinuousLinearMap

/-- **The operator norm is the largest singular value.** For a linear map `T` between
finite-dimensional inner product spaces, `‖T‖ = σ₁(T)`, the first singular value (index `0` in
Mathlib's zero-indexed `LinearMap.singularValues`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "lem:opNorm-eq-singularValues-zero"
  (title := "The operator norm is the largest singular value")
  (latexEnv := "lemma")
  (statement := /-- Let $T \colon E \to F$ be a linear map between finite-dimensional inner
    product spaces over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, with singular values
    $\sigma_1 \ge \sigma_2 \ge \dots \ge 0$. Then the operator norm of $T$ is its largest
    singular value:
    \[
    \|T\| = \sigma_1 .
    \]
    (For $E \ne 0$, $\|T\| = \sup_{\|x\| = 1} \|Tx\|$; if $E = 0$, both sides are $0$.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.4.
  -/)
  (proof := /-- Let $e_1, \dots, e_n$ be an orthonormal basis of eigenvectors of $T^{*}T$, with
    $T^{*}T e_i = \sigma_i^2 e_i$. For every $x$,
    \[
    \|Tx\|^2 = \langle T^{*}Tx, x\rangle = \sum_i \sigma_i^2 |\langle e_i, x\rangle|^2
    \le \sigma_1^2 \sum_i |\langle e_i, x\rangle|^2 = \sigma_1^2 \|x\|^2,
    \]
    so $\|T\| \le \sigma_1$; and $\|Te_1\|^2 = \sigma_1^2$ with $\|e_1\| = 1$, so
    $\|T\| \ge \sigma_1$. -/)]
theorem opNorm_eq_singularValues_zero {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (T : E →L[𝕜] F) :
    ‖T‖ = (T : E →ₗ[𝕜] F).singularValues 0 := by
  set S : E →ₗ[𝕜] F := ↑T
  set σ := S.singularValues
  -- `b` is an orthonormal eigenvector basis of `T* T`, with `T* T (b i) = σ i ^ 2 • b i`.
  set b := S.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have hσ0 : 0 ≤ σ 0 := S.singularValues_nonneg 0
  -- In the coordinates of `b`: `‖T x‖² = ∑ᵢ σᵢ² |xᵢ|²`.
  have hsq (x : E) : ‖T x‖ ^ 2 = ∑ i : Fin (finrank 𝕜 E), σ i ^ 2 * ‖b.repr x i‖ ^ 2 :=
    S.sq_norm_apply_eq_sum_singularValues x
  refine le_antisymm (T.opNorm_le_bound hσ0 fun x ↦ ?_) ?_
  · -- `‖T x‖ ≤ σ₀ ‖x‖`: compare squares, using `σᵢ ≤ σ₀` and `‖x‖² = ∑ᵢ |xᵢ|²`.
    have hparseval : ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    have hle : ‖T x‖ ^ 2 ≤ (σ 0 * ‖x‖) ^ 2 := by
      rw [hsq, mul_pow, hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : σ i ≤ σ 0 := S.singularValues_antitone (Nat.zero_le _)
      have hi0 : 0 ≤ σ i := S.singularValues_nonneg _
      gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle
  · -- `σ₀ ≤ ‖T‖`: the first basis vector `b j` is a unit vector with `‖T (b j)‖ = σ₀`.
    by_cases hE : finrank 𝕜 E = 0
    · -- If `E = 0`, every singular value is `0`.
      rw [S.singularValues_of_finrank_le (by omega)]
      exact norm_nonneg _
    set j : Fin (finrank 𝕜 E) := ⟨0, Nat.pos_of_ne_zero hE⟩
    have hTb : ‖T (b j)‖ = σ 0 := by
      refine (pow_left_inj₀ (norm_nonneg _) hσ0 two_ne_zero).mp ?_
      rw [hsq, b.repr_self]
      simp [apply_ite, j, σ]
    calc σ 0 = ‖T (b j)‖ := hTb.symm
      _ ≤ ‖T‖ * ‖b j‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [b.orthonormal.1 j, mul_one]

/-- **The operator norm is attained.** On a nonzero finite-dimensional normed space, every
linear map attains its operator norm at some unit vector: there is `x` with `‖x‖ = 1` and
`‖T x‖ = ‖T‖`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "lem:exists-norm-eq-one-norm-apply-eq-opNorm"
  (title := "The operator norm is attained")
  (latexEnv := "lemma")
  (statement := /-- Let $E \ne 0$ be a finite-dimensional normed space over
    $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$, $F$ a seminormed space over $\mathbb{K}$, and
    $T \colon E \to F$ a continuous linear map. Then the supremum
    $\|T\| = \sup_{\|x\| = 1} \|Tx\|$ is attained: there is $x \in E$ with $\|x\| = 1$ and
    $\|Tx\| = \|T\|$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.4.
  -/)
  (proof := /-- The unit sphere of $E$ is compact, since $E$ is finite-dimensional, and
    nonempty, since $E \ne 0$. The continuous function $x \mapsto \|Tx\|$ attains its maximum
    on it, and that maximum is the supremum $\|T\|$. (For inner product spaces one may take
    for $x$ a unit eigenvector of $T^{*}T$ for the eigenvalue $\sigma_1^2$, as in the proof of
    \cref{lem:opNorm-eq-singularValues-zero}.) -/)]
theorem exists_norm_eq_one_norm_apply_eq_opNorm {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Nontrivial E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hS : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    Set.nonempty_coe_sort.mp (NormedSpace.sphere_nonempty_rclike 𝕜 zero_le_one)
  -- `x ↦ ‖T x‖` attains its maximum on the compact unit sphere, and that maximum is `‖T‖`.
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne (continuous_norm.comp T.continuous).continuousOn
  refine ⟨x, mem_sphere_zero_iff_norm.mp hx, ?_⟩
  rw [← T.sSup_sphere_eq_norm]
  have hgr : IsGreatest ((fun y ↦ ‖T y‖) '' Metric.sphere 0 1) ‖T x‖ := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  exact hgr.csSup_eq.symm

end ContinuousLinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- **The induced 2-norm of a matrix is its largest singular value.** For `A ∈ 𝕜^{m × n}` with
the induced Euclidean norm `‖A‖₂ = sup_{‖x‖₂ = 1} ‖A x‖₂` (Mathlib's `L2Operator` norm),
`‖A‖₂ = σ₁(A)`, the first singular value of `A` acting on Euclidean space.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "lem:l2-opNorm-eq-singularValues-zero"
  (title := "The induced 2-norm is the largest singular value")
  (latexEnv := "lemma")
  (statement := /-- For every $A \in \mathbb{K}^{m\times n}$, $\mathbb{K} = \mathbb{R}$ or
    $\mathbb{C}$, with singular values $\sigma_1 \ge \sigma_2 \ge \dots \ge 0$,
    \[
    \|A\|_2 = \sigma_1(A),
    \]
    where $\|A\|_2$ is the norm induced by the Euclidean norms, equal to
    $\sup_{\|x\|_2 = 1} \|Ax\|_2$ for $n \ne 0$. (If $n = 0$, both sides are $0$.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.4.
  -/)
  (proof := /-- $\|A\|_2$ is the operator norm of $x \mapsto Ax$ on Euclidean space; apply
    \cref{lem:opNorm-eq-singularValues-zero}. -/)]
theorem l2_opNorm_eq_singularValues_zero {𝕜 : Type*} [RCLike 𝕜]
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ‖A‖ = (toEuclideanLin A).singularValues 0 := by
  rw [l2_opNorm_def, ContinuousLinearMap.opNorm_eq_singularValues_zero]
  rfl

end Matrix

end opnorm

section frobenius

open Module

namespace LinearMap

/-- **Sum of squares from singular values**: for a linear map `T` between finite-dimensional
inner product spaces and any orthonormal basis `v` of its domain,
`∑ᵢ ‖T vᵢ‖² = σ₁² + ⋯ + σᵣ²`, where `r` is the rank of `T` and `σ₁ ≥ ⋯ ≥ σᵣ > 0` are its
positive singular values (Mathlib indexes them from `0`). In particular the left side does not
depend on the orthonormal basis.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "lem:sum-sq-norm-apply-eq-sum-sq-singularValues"
  (title := "Sum of squares from singular values")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, let $T : E \to F$ be a
    linear map between finite-dimensional inner product spaces over $\mathbb{K}$, of rank $r$
    and with singular values $\sigma_1 \ge \sigma_2 \ge \cdots$, and let
    $v_1, \dots, v_k$ be an orthonormal basis of $E$. Then
    \[
    \sum_{j=1}^k \left\lVert T v_j\right\rVert^2 = \sum_{i=1}^r \sigma_i^2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.4.
  -/)
  (proof := /-- Since $\left\lVert T v_j\right\rVert^2 = \langle v_j, T^* T v_j\rangle$, the left
    side is $\operatorname{tr}(T^* T)$ computed in the orthonormal basis $v_1, \dots, v_k$. The
    trace of the self-adjoint map $T^* T$ is the sum of its eigenvalues, which are
    $\sigma_1^2, \dots, \sigma_k^2$, and $\sigma_i = 0$ for $i > r$. -/)]
theorem sum_sq_norm_apply_eq_sum_sq_singularValues {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [Fintype ι]
    (T : E →ₗ[𝕜] F)
    (v : OrthonormalBasis ι 𝕜 E) :
    ∑ j, ‖T (v j)‖ ^ 2 = ∑ i < finrank 𝕜 (range T), T.singularValues i ^ 2 := by
  -- Step 1: the left side is `tr (T* T)`, computed in the orthonormal basis `v`.
  have htrace : ∑ j, ‖T (v j)‖ ^ 2 = RCLike.re ((adjoint T ∘ₗ T).trace 𝕜 E) := by
    rw [trace_eq_sum_inner _ v, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq]
  -- Step 2: the trace of the self-adjoint map `T* T` is the sum of its eigenvalues `σᵢ²`.
  have heig : RCLike.re ((adjoint T ∘ₗ T).trace 𝕜 E) =
      ∑ i ∈ Finset.range (finrank 𝕜 E), T.singularValues i ^ 2 := by
    rw [T.isSymmetric_adjoint_comp_self.re_trace_eq_sum_eigenvalues rfl]
    simp_rw [← T.sq_singularValues_fin rfl]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ T.singularValues i ^ 2) _
  -- Step 3: the singular values with index at least the rank vanish.
  have htail : ∑ i < finrank 𝕜 (range T), T.singularValues i ^ 2 =
      ∑ i ∈ Finset.range (finrank 𝕜 E), T.singularValues i ^ 2 := by
    rw [Nat.Iio_eq_range]
    refine Finset.sum_subset (Finset.range_subset_range.mpr T.finrank_range_le) ?_
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr hi, zero_pow two_ne_zero]
  rw [htrace, heig, htail]

end LinearMap

namespace Matrix

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius norm from singular values**: for `A ∈ 𝕜^{m×n}` of rank `r`, with singular values
`σ₁ ≥ ⋯ ≥ σᵣ > 0` (those of `A` acting on Euclidean space; Mathlib indexes them from `0`),
`‖A‖_F² = σ₁² + ⋯ + σᵣ²`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.4. -/
@[blueprint "lem:frobenius-norm-sq-eq-sum-sq-singularValues"
  (title := "Frobenius norm from singular values")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$ and let
    $A \in \mathbb{K}^{m\times n}$ have rank $r$ and singular values
    $\sigma_1 \ge \sigma_2 \ge \cdots$. Then
    \[
    \left\lVert A\right\rVert_{F}^2 = \sum_{i=1}^r \sigma_i^2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.4.
  -/)
  (proof := /-- Summing the squared entries of $A$ column by column gives
    $\left\lVert A\right\rVert_{F}^2 = \sum_{j=1}^n \left\lVert A e_j\right\rVert_{2}^2$, where
    $e_1, \dots, e_n$ is the standard (orthonormal) basis of $\mathbb{K}^n$. Apply
    \cref{lem:sum-sq-norm-apply-eq-sum-sq-singularValues}. -/)]
theorem frobenius_norm_sq_eq_sum_sq_singularValues {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i < A.rank, A.toEuclideanLin.singularValues i ^ 2 := by
  -- The rank of `A` is the rank of the linear map `A` on Euclidean space.
  have hrank : A.rank = finrank 𝕜 (LinearMap.range A.toEuclideanLin) := by
    rw [Matrix.rank_eq_finrank_range_toLin A (EuclideanSpace.basisFun m 𝕜).toBasis
      (EuclideanSpace.basisFun n 𝕜).toBasis, ← toEuclideanLin_eq_toLin_orthonormal]
  -- Summing the squared entries column by column: `‖A‖_F² = ∑ⱼ ‖A eⱼ‖²`.
  have hcols : ‖A‖ ^ 2 = ∑ j, ‖A.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp
  -- The standard basis is orthonormal, so the general statement applies.
  rw [hcols, hrank, LinearMap.sum_sq_norm_apply_eq_sum_sq_singularValues]

end Matrix

end frobenius

end
