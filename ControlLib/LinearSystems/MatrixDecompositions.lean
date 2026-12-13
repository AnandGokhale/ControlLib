/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ControlLib.MatrixAlgebra.Jordan
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Ring.Invertible
public import Mathlib.Tactic.LinearCombination
public import Architect

/-!
# Matrix decompositions

Results of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Chapter 4, that are not already in Mathlib or ControlLib: diagonalizability, invariant subspaces
and block forms, Schur triangularization with a prescribed diagonal, Jordan chains, and the
symmetric part of a quadratic form. The singular value decomposition is in
`ControlLib.LinearSystems.SingularValueDecomposition`.

* `Module.End.IsDiagonalizable`, `Matrix.IsDiagonalizable` — an endomorphism, or a square matrix,
  is **diagonalizable** when its eigenvectors span the whole space.
-/

@[expose] public section

namespace Module.End

/-- An endomorphism `f` is **diagonalizable** when its eigenvectors span the whole space:
`⨆ μ, f.eigenspace μ = ⊤`. Over a field and in finite dimension this says that the space has a
basis of eigenvectors of `f`, in which `f` is represented by a diagonal matrix. -/
@[blueprint "def:module-end-isDiagonalizable"
  (title := "Diagonalizable map")
  (statement := /-- A linear map $f : V \to V$ is \emph{diagonalizable} if its eigenvectors span
    $V$, that is, if the eigenspaces $\ker(f - \mu I)$, $\mu$ ranging over the scalars, together
    span $V$. In finite dimension this means that $V$ has a basis of eigenvectors of $f$, in
    which $f$ is represented by a diagonal matrix. -/)]
def IsDiagonalizable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : Module.End R V) : Prop :=
  ⨆ μ, f.eigenspace μ = ⊤

end Module.End

namespace Matrix

/-- A square matrix `A` is **diagonalizable** when the map `x ↦ A x` is
(`Module.End.IsDiagonalizable`): its eigenvectors span the whole space. -/
@[blueprint "def:matrix-isDiagonalizable"
  (title := "Diagonalizable matrix")
  (statement := /-- A square matrix $A \in R^{n \times n}$ is \emph{diagonalizable} if the map
    $x \mapsto Ax$ is diagonalizable (\cref{def:module-end-isDiagonalizable}), that is, if the
    eigenvectors of $A$ span $R^n$. -/)]
def IsDiagonalizable {R n : Type*} [CommRing R] [Fintype n] (A : Matrix n n R) : Prop :=
  Module.End.IsDiagonalizable A.mulVecLin

end Matrix

section diag

namespace Matrix

/-- **Diagonalization by a matrix of eigenvectors**: for an invertible matrix `M`,
`M⁻¹ A M = diag(d)` exactly when every column `mⱼ` of `M` is an eigenvector of `A` with
eigenvalue `dⱼ`, `A mⱼ = dⱼ mⱼ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:inv-mul-mul-eq-diagonal-iff"
  (title := "Diagonalization by a matrix of eigenvectors")
  (statement := /-- Let $R$ be a commutative ring, let $A, M \in R^{n \times n}$ with $M$
    invertible, let $m_1, \dots, m_n$ be the columns of $M$, and let
    $\lambda_1, \dots, \lambda_n \in R$. Then
    \[
    M^{-1} A M = \Lambda = \operatorname{Diag}(\lambda_1, \dots, \lambda_n)
    \]
    if and only if $A m_j = \lambda_j m_j$ for every $j$, that is, if and only if the columns
    of $M$ are eigenvectors of $A$ with the diagonal entries of $\Lambda$ as eigenvalues.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.4.
  -/)
  (proof := /-- Since $M$ is invertible, $M^{-1} A M = \Lambda$ if and only if
    $A M = M \Lambda$. Read column by column, the $j$-th column of $AM$ is $A m_j$ and the
    $j$-th column of $M\Lambda$ is $\lambda_j m_j$. -/)]
theorem inv_mul_mul_eq_diagonal_iff {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A M : Matrix n n R} {d : n → R}
    (hM : IsUnit M) :
    M⁻¹ * A * M = diagonal d ↔ ∀ j, A *ᵥ M.col j = d j • M.col j := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  -- Since `M` is invertible, `M⁻¹ A M = Λ` if and only if `A M = M Λ`.
  have hconj : M⁻¹ * A * M = diagonal d ↔ A * M = M * diagonal d := by
    constructor
    · intro h
      rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    · intro h
      rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  -- The `j`-th column of `M Λ` is `dⱼ mⱼ`.
  have hcol_diag : ∀ j, (M * diagonal d).col j = d j • M.col j := by
    intro j
    ext i
    simp [mul_diagonal, mul_comm]
  -- Compare `A M = M Λ` column by column; the `j`-th column of `A M` is `A mⱼ`.
  rw [hconj, ← col_inj, funext_iff]
  simp_rw [hcol_diag, col_mul_eq_mulVec_col]

/-- **Diagonalizable matrices**: a square matrix `A` over a field is diagonalizable (its
eigenvectors span `Kⁿ`) exactly when `M⁻¹ A M` is diagonal for some invertible `M`, that is,
when `A = M Λ M⁻¹` with `Λ` diagonal.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:isDiagonalizable-iff-exists-inv-mul-mul-eq-diagonal"
  (title := "Diagonalizable matrices")
  (statement := /-- Let $K$ be a field and $A \in K^{n \times n}$. Then $A$ is diagonalizable
    (\cref{def:matrix-isDiagonalizable}), that is, its eigenvectors span $K^n$, if and only if
    there are an invertible $M \in K^{n \times n}$ and a diagonal
    $\Lambda = \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$ with
    \[
    M^{-1} A M = \Lambda, \qquad \text{equivalently} \qquad A = M \Lambda M^{-1}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.4.
  -/)
  (proof := /-- If the eigenvectors of $A$ span $K^n$, a spanning set of eigenvectors contains
    a basis $x_1, \dots, x_n$ of $K^n$, with $A x_j = \lambda_j x_j$. The matrix
    $M = [x_1\ \cdots\ x_n]$ is invertible because its columns are a basis, and
    $M^{-1} A M = \operatorname{Diag}(\lambda_1, \dots, \lambda_n)$ by
    \cref{thm:inv-mul-mul-eq-diagonal-iff}. Conversely, if $M^{-1} A M = \Lambda$ with $M$
    invertible, the columns of $M$ are eigenvectors of $A$ by
    \cref{thm:inv-mul-mul-eq-diagonal-iff}, and they form a basis of $K^n$ because $M$ is
    invertible; so the eigenvectors of $A$ span $K^n$. -/)]
theorem isDiagonalizable_iff_exists_inv_mul_mul_eq_diagonal
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {A : Matrix n n K} :
    A.IsDiagonalizable ↔
      ∃ (M : Matrix n n K) (d : n → K), IsUnit M ∧ M⁻¹ * A * M = diagonal d := by
  constructor
  · -- The eigenvectors of `A` span `Kⁿ`, so some of them form a basis `x₁, …, xₙ`;
    -- the matrix `M = [x₁ ⋯ xₙ]` diagonalizes `A`.
    intro h
    set S : Set (n → K) := ⋃ μ, (Module.End.eigenspace A.mulVecLin μ : Set (n → K)) with hS
    have hspan : Submodule.span K S = ⊤ := by
      rw [hS, ← Submodule.iSup_eq_span]
      exact h
    obtain ⟨b, hbS, hbspan, hli⟩ := exists_linearIndependent K S
    let B : Module.Basis b K (n → K) :=
      Module.Basis.mk hli (by rw [Subtype.range_coe, hbspan, hspan])
    -- Index the basis vectors by `n`, the index type of `Kⁿ`.
    let e : n ≃ b := (Pi.basisFun K n).indexEquiv B
    have hev : ∀ j, ∃ μ : K, A *ᵥ (e j : n → K) = μ • (e j : n → K) := by
      intro j
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp (hbS (e j).2)
      exact ⟨μ, by simpa using Module.End.mem_eigenspace_iff.mp hμ⟩
    choose d hd using hev
    let M : Matrix n n K := Matrix.of fun i j => (e j : n → K) i
    have hcol : M.col = fun j => (e j : n → K) := rfl
    -- `M` is invertible because its columns are linearly independent.
    have hM : IsUnit M := by
      rw [← linearIndependent_col_iff_isUnit, hcol]
      exact hli.comp e e.injective
    refine ⟨M, d, hM, (inv_mul_mul_eq_diagonal_iff hM).mpr fun j => ?_⟩
    rw [hcol]
    exact hd j
  · -- The columns of `M` are eigenvectors of `A`, and they span `Kⁿ` since `M` is invertible.
    rintro ⟨M, d, hM, h⟩
    have hev : ∀ j, A *ᵥ M.col j = d j • M.col j := (inv_mul_mul_eq_diagonal_iff hM).mp h
    have hli : LinearIndependent K M.col := linearIndependent_col_iff_isUnit.mpr hM
    have hspan : Submodule.span K (Set.range M.col) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' (by simp)
    change (⨆ μ, Module.End.eigenspace A.mulVecLin μ) = ⊤
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_iSup_of_mem (d j)
      (Module.End.mem_eigenspace_iff.mpr (by simpa using hev j))

end Matrix

end diag

section eigbasis

/-!
## Distinct eigenvalues give a basis of eigenvectors

Pappas, Theorem 4.3 (`l04:thm:distinct`) — eigenvectors for distinct eigenvalues are linearly
independent — is Mathlib's `Module.End.eigenvectors_linearIndependent'` (indexed form) and
`Module.End.eigenvectors_linearIndependent` (indexed by a set of eigenvalues); the "sum of
eigenvectors is zero" form is `Module.End.eigenspaces_iSupIndep`. It is not restated here.
-/

namespace Module.End

/-- A linear map `f` of an `n`-dimensional space that has `n` distinct eigenvalues is
diagonalizable: its eigenvectors span the space. Here the `n` distinct eigenvalues are a finite
set `Λ` of eigenvalues of `f` with `n` elements.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 4.1. -/
@[blueprint "lem:module-end-isDiagonalizable-of-distinct-eigenvalues"
  (title := "Distinct eigenvalues make a linear map diagonalizable")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a vector space of finite dimension $n$ over a field $K$, and let
    $f : V \to V$ be a linear map. If $f$ has $n$ distinct eigenvalues, that is, a set
    $\Lambda \subseteq K$ of eigenvalues of $f$ with $|\Lambda| = n$, then $f$ is diagonalizable
    (\cref{def:module-end-isDiagonalizable}): the eigenvectors of $f$ span $V$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary 4.1.
  -/)]
theorem isDiagonalizable_of_distinct_eigenvalues {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V}
    {Λ : Finset K}
    (hΛ : ∀ μ ∈ Λ, f.HasEigenvalue μ)
    (hcard : Λ.card = finrank K V) :
    f.IsDiagonalizable := by
  -- Pick an eigenvector `v μ` for each eigenvalue `μ ∈ Λ`.
  choose v hv using fun μ : (Λ : Set K) ↦ (hΛ μ μ.2).exists_hasEigenvector
  -- Eigenvectors for distinct eigenvalues are linearly independent ...
  have hli : LinearIndependent K v := f.eigenvectors_linearIndependent _ v hv
  -- ... and there are `dim V` of them, so they span `V`.
  have hcard' : Fintype.card (Λ : Set K) = finrank K V := by simpa using hcard
  have hspan : Submodule.span K (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' hcard'
  -- Each `v μ` lies in the eigenspace of `μ`, so the eigenspaces span `V` as well.
  have hle : Submodule.span K (Set.range v) ≤ ⨆ μ, f.eigenspace μ := by
    rw [Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    exact Submodule.mem_iSup_of_mem (μ : K) (hv μ).1
  exact eq_top_iff.2 (hspan ▸ hle)

end Module.End

namespace Matrix

/-- A square matrix `A ∈ Kⁿˣⁿ` with `n` distinct eigenvalues is diagonalizable: its eigenvectors
span `Kⁿ`. Here the `n` distinct eigenvalues are a finite set `Λ` of eigenvalues of `A` (points
of its spectrum) with `n` elements.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 4.1. -/
@[blueprint "lem:matrix-isDiagonalizable-of-distinct-eigenvalues"
  (title := "Distinct eigenvalues make a matrix diagonalizable")
  (latexEnv := "lemma")
  (statement := /-- Let $K$ be a field and $A \in K^{n \times n}$. If $A$ has $n$ distinct
    eigenvalues, that is, a set $\Lambda \subseteq \sigma(A)$ with $|\Lambda| = n$, then $A$ is
    diagonalizable (\cref{def:matrix-isDiagonalizable}): the eigenvectors of $A$ span $K^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary 4.1.
  -/)]
theorem isDiagonalizable_of_distinct_eigenvalues {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n]
    {A : Matrix n n K}
    {Λ : Finset K}
    (hΛ : ∀ μ ∈ Λ, μ ∈ spectrum K A)
    (hcard : Λ.card = Fintype.card n) :
    A.IsDiagonalizable := by
  -- Apply the linear-map version to `A` acting on `Kⁿ`, where `dim Kⁿ = n` ...
  have hdim : Λ.card = Module.finrank K (n → K) := by simpa using hcard
  refine Module.End.isDiagonalizable_of_distinct_eigenvalues (fun μ hμ ↦ ?_) hdim
  -- ... and the eigenvalues of that linear map are the points of the spectrum of `A`.
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, ← Matrix.toLin'_apply', spectrum_toLin']
  exact hΛ μ hμ

end Matrix

end eigbasis

section diagcrit

/-!
## Diagonalizability criterion (Pappas, Theorems 4.5 and 4.6)

Theorem 4.5 (multiplicity bounds, `1 ≤ rᵢ ≤ mᵢ`) is already in Mathlib:
`LinearMap.finrank_eigenspace_le` (geometric ≤ algebraic multiplicity); the lower bound is
`Module.End.HasEigenvalue` itself (the eigenspace is nonzero).
-/

open Module Polynomial

namespace Module.End

/-- The dimensions of finitely many independent subspaces add up to the dimension of their sum. -/
private theorem finrank_iSup_eq_sum_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι] {W : ι → Submodule K V}
    (hW : iSupIndep W) : finrank K ↥(⨆ i, W i) = ∑ i, finrank K (W i) := by
  classical
  rw [Submodule.iSup_eq_range_dfinsupp_lsum,
    LinearMap.finrank_range_of_inj hW.dfinsupp_lsum_injective]
  exact Module.finrank_directSum K fun i => W i

/-- The eigenspace of a scalar that is not a root of the characteristic polynomial is zero. -/
private theorem eigenspace_eq_bot_of_notMem_roots {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : Module.End K V) {μ : K}
    (hμ : μ ∉ f.charpoly.roots) : f.eigenspace μ = ⊥ := by
  by_contra h
  exact hμ ((mem_roots f.charpoly_monic.ne_zero).2
    ((hasEigenvalue_iff_isRoot_charpoly f μ).1 (hasEigenvalue_iff.2 h)))

/-- A linear map `f` of a finite-dimensional space `V` is diagonalizable if and only if its
geometric multiplicities add up to `dim V`: the sum of `dim ker (f - μ)` over the distinct roots
`μ` of the characteristic polynomial is `dim V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.6. -/
@[blueprint "thm:module-end-isDiagonalizable-iff-sum-finrank-eigenspace-eq"
  (title := "Diagonalizability via the sum of geometric multiplicities")
  (statement := /-- Let $V$ be a finite-dimensional vector space over a field $K$ and
    $f : V \to V$ a linear map with distinct eigenvalues $\lambda_1, \dots, \lambda_s$ (the
    distinct roots of its characteristic polynomial in $K$). Then $f$ is diagonalizable
    (\cref{def:module-end-isDiagonalizable}) if and only if its geometric multiplicities
    $r_i = \dim \ker(f - \lambda_i I)$ add up to the dimension of $V$:
    \[
    r_1 + \dots + r_s = \dim V .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.6.
  -/)
  (proof := /-- Choose a basis of each eigenspace $\ker(f - \lambda_i I)$ and concatenate them
    into a single list $\mathcal{B}$ of $r_1 + \dots + r_s$ vectors. This list is linearly
    independent: a vanishing linear combination can be regrouped as $x_1 + \dots + x_s = 0$ with
    $x_i$ in the $i$-th eigenspace, and eigenvectors for distinct eigenvalues are linearly
    independent, so each $x_i = 0$; independence within each eigenspace then forces all
    coefficients to vanish. Every eigenvector of $f$ lies in some eigenspace, hence in
    $\operatorname{span}\mathcal{B}$, and the eigenspaces of scalars that are not eigenvalues are
    zero. So the eigenvectors of $f$ span $V$ if and only if $\mathcal{B}$ is a basis of $V$,
    that is, if and only if $\sum_i r_i = \dim V$. -/)]
theorem isDiagonalizable_iff_sum_finrank_eigenspace_eq {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) :
    f.IsDiagonalizable ↔
      ∑ μ ∈ f.charpoly.roots.toFinset, finrank K (f.eigenspace μ) = finrank K V := by
  set s := f.charpoly.roots.toFinset
  -- Eigenspaces for distinct eigenvalues are independent.
  have hind : iSupIndep fun μ : s => f.eigenspace μ :=
    f.eigenspaces_iSupIndep.comp Subtype.val_injective
  -- Only the roots of the characteristic polynomial have nonzero eigenspaces, so the span of
  -- all eigenspaces is already spanned by the eigenspaces at those roots.
  have hsup : ⨆ μ, f.eigenspace μ = ⨆ μ : s, f.eigenspace μ := by
    refine le_antisymm (iSup_le fun μ => ?_) (iSup_le fun μ => le_iSup _ (μ : K))
    by_cases hμ : μ ∈ s
    · exact le_iSup_of_le (⟨μ, hμ⟩ : s) le_rfl
    · have hbot : f.eigenspace μ = ⊥ :=
        eigenspace_eq_bot_of_notMem_roots f fun h => hμ (Multiset.mem_toFinset.2 h)
      rw [hbot]
      exact bot_le
  -- By independence, the dimension of that span is the sum of the geometric multiplicities.
  have hdim : finrank K ↥(⨆ μ, f.eigenspace μ) =
      ∑ μ ∈ s, finrank K (f.eigenspace μ) := by
    rw [hsup, finrank_iSup_eq_sum_of_iSupIndep hind]
    exact Finset.sum_coe_sort s fun μ => finrank K (f.eigenspace μ)
  -- A subspace is all of `V` exactly when its dimension is `dim V`.
  rw [IsDiagonalizable, ← hdim]
  exact ⟨fun h => h ▸ finrank_top K V, Submodule.eq_top_of_finrank_eq⟩

/-- When the characteristic polynomial of `f` splits, `f` is diagonalizable if and only if, for
every scalar `μ`, the geometric multiplicity `dim ker (f - μ)` equals the algebraic multiplicity
of `μ` as a root of the characteristic polynomial.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.6. -/
@[blueprint "thm:module-end-isDiagonalizable-iff-forall-finrank-eigenspace-eq"
  (title := "Diagonalizability criterion")
  (statement := /-- Let $V$ be a finite-dimensional vector space over a field $K$ and
    $f : V \to V$ a linear map whose characteristic polynomial splits over $K$. Then $f$ is
    diagonalizable (\cref{def:module-end-isDiagonalizable}) if and only if, for every
    $\mu \in K$, the geometric multiplicity $r_\mu = \dim \ker(f - \mu I)$ equals the
    algebraic multiplicity $m_\mu$, the multiplicity of $\mu$ as a root of the characteristic
    polynomial of $f$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.6.
  -/)
  (proof := /-- The eigenspaces of $f$ for distinct eigenvalues are independent, so $f$ is
    diagonalizable exactly when the geometric multiplicities add up to $\dim V$
    (\cref{thm:module-end-isDiagonalizable-iff-sum-finrank-eigenspace-eq}). Since the
    characteristic polynomial splits, the algebraic multiplicities add up to $\dim V$, and each
    geometric multiplicity is at most the corresponding algebraic one. Hence the two sums agree
    precisely when the multiplicities agree eigenvalue by eigenvalue; for a scalar that is not an
    eigenvalue both multiplicities are $0$. -/)]
theorem isDiagonalizable_iff_forall_finrank_eigenspace_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V)
    (hsplit : f.charpoly.Splits) :
    f.IsDiagonalizable ↔
      ∀ μ, finrank K (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
  classical
  -- Since the characteristic polynomial splits, the algebraic multiplicities add up to `dim V`.
  have hsum : ∑ μ ∈ f.charpoly.roots.toFinset, f.charpoly.rootMultiplicity μ =
      finrank K V := by
    simp_rw [← count_roots]
    rw [Multiset.toFinset_sum_count_eq, ← hsplit.natDegree_eq_card_roots,
      LinearMap.charpoly_natDegree]
  -- Each geometric multiplicity is at most the algebraic one.
  have hle : ∀ μ ∈ f.charpoly.roots.toFinset,
      finrank K (f.eigenspace μ) ≤ f.charpoly.rootMultiplicity μ :=
    fun μ _ => LinearMap.finrank_eigenspace_le f μ
  -- At a scalar that is not an eigenvalue both multiplicities are `0`.
  have hzero : ∀ μ ∉ f.charpoly.roots.toFinset,
      finrank K (f.eigenspace μ) = f.charpoly.rootMultiplicity μ := by
    intro μ hμ
    rw [Multiset.mem_toFinset] at hμ
    rw [eigenspace_eq_bot_of_notMem_roots f hμ, finrank_bot, rootMultiplicity_eq_zero]
    exact fun hroot => hμ ((mem_roots f.charpoly_monic.ne_zero).2 hroot)
  -- So the geometric multiplicities add up to `dim V` exactly when they all equal the
  -- algebraic ones.
  rw [isDiagonalizable_iff_sum_finrank_eigenspace_eq, ← hsum, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h μ
    by_cases hμ : μ ∈ f.charpoly.roots.toFinset
    · exact h μ hμ
    · exact hzero μ hμ
  · exact fun h μ _ => h μ

end Module.End

namespace Matrix

/-- A square matrix whose characteristic polynomial splits is diagonalizable if and only if
every eigenvalue is semisimple: its geometric multiplicity equals its algebraic multiplicity.
(The condition holds trivially at scalars that are not eigenvalues, so it is stated for all `μ`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.6. -/
@[blueprint "thm:isDiagonalizable-iff-forall-isSemisimpleEigenvalue"
  (title := "Diagonalizability criterion for matrices")
  (statement := /-- Let $A \in K^{n \times n}$ be a square matrix over a field $K$ whose
    characteristic polynomial splits over $K$ (for instance $K = \mathbb{C}$). Then $A$ is
    diagonalizable (\cref{def:matrix-isDiagonalizable}) if and only if every eigenvalue
    $\lambda_i$ of $A$ is semisimple (\cref{def:isSemisimpleEigenvalue}), that is, its
    geometric multiplicity $r_i = \dim \ker(A - \lambda_i I)$ equals its algebraic multiplicity
    $m_i$. (For a scalar $\mu \in K$ that is not an eigenvalue the condition holds trivially,
    as $0 = 0$, so it may be required of every $\mu \in K$.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.6.
  -/)
  (proof := /-- Apply \cref{thm:module-end-isDiagonalizable-iff-forall-finrank-eigenspace-eq}
    to the map $x \mapsto Ax$, whose characteristic polynomial is that of $A$. -/)]
theorem isDiagonalizable_iff_forall_isSemisimpleEigenvalue {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n]
    (A : Matrix n n K)
    (hsplit : A.charpoly.Splits) :
    A.IsDiagonalizable ↔ ∀ μ, A.IsSemisimpleEigenvalue μ := by
  -- `A` acts as the linear map `x ↦ A x`, which has the same characteristic polynomial.
  have hsplit' : A.mulVecLin.charpoly.Splits := by
    rwa [charpoly_mulVecLin]
  rw [IsDiagonalizable,
    Module.End.isDiagonalizable_iff_forall_finrank_eigenspace_eq A.mulVecLin hsplit']
  simp only [IsSemisimpleEigenvalue, charpoly_mulVecLin]

end Matrix

end diagcrit

section blocktri

/-!
## Invariant subspaces and block forms

Pappas, Theorems 4.1 and 4.2, for an endomorphism `f` of a module with a finite basis `b`.
The span of the basis vectors `b j`, `j ∈ S`, is `f`-invariant exactly when the matrix of `f` in
the basis `b` has no entries in rows outside `S` and columns inside `S`: the book's block upper
triangular form, with the basis vectors of `S` listed first. Both spans `b '' S` and `b '' Sᶜ`
are invariant exactly when both off-diagonal blocks vanish: the block diagonal form.

That the two spans are complementary is Mathlib's `LinearIndependent.isCompl_span_image`.
-/

namespace Module.End

open Submodule LinearMap in
/-- **Invariant subspaces and block triangular form.** Let `b` be a finite basis and `S` a set of
indices. The span of the basis vectors `b j`, `j ∈ S`, is invariant under `f` if and only if the
matrix of `f` in the basis `b` vanishes in every row outside `S` and column inside `S`; listing
the indices in `S` first, this is the block upper triangular form `[A₁₁ A₁₂; 0 A₂₂]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.1. -/
@[blueprint "thm:span-image-mem-invtSubmodule-iff"
  (title := "Invariant subspaces and block triangular form")
  (statement := /-- Let $f : V \to V$ be linear, let $b_i$, $i \in \iota$, be a finite basis of
    $V$, and let $S \subseteq \iota$. The subspace $M = \operatorname{span}\{b_j : j \in S\}$ is
    $f$-invariant if and only if the matrix $\widetilde{A}$ of $f$ in the basis $b$ satisfies
    $\widetilde{A}_{ij} = 0$ whenever $j \in S$ and $i \notin S$. Listing the basis vectors of
    $S$ first, this says that
    \[
    \widetilde{A} = \begin{bmatrix}A_{11} & A_{12}\\ 0 & A_{22}\end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.1.
  -/)
  (proof := /-- Let $x \in M$. Its coordinates $\alpha$ in the basis $b$ vanish outside $S$,
    because $x$ is a combination of the $b_j$, $j \in S$, alone. The coordinates of $f(x)$ are
    therefore $f(x)_i = \sum_{j \in S} \widetilde{A}_{ij}\alpha_j$. If $M$ is invariant, then
    $f(b_j) \in M$ for every $j \in S$, so the coordinates $\widetilde{A}_{ij}$ of $f(b_j)$
    vanish for $i \notin S$. Conversely, if $\widetilde{A}_{ij} = 0$ whenever $j \in S$ and
    $i \notin S$, then $f(x)_i = 0$ for every $i \notin S$, so $f(x) \in M$. -/)]
theorem span_image_mem_invtSubmodule_iff {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι]
    (f : Module.End R V) (b : Basis ι R V) (S : Set ι) :
    span R (b '' S) ∈ f.invtSubmodule ↔ ∀ j ∈ S, ∀ i ∉ S, toMatrix b b f i j = 0 := by
  -- The coordinates of `f (b j)` in the basis `b` form column `j` of the matrix of `f`, and a
  -- vector lies in `span R (b '' S)` exactly when its coordinates vanish outside `S`.
  have column_mem_iff (j : ι) :
      f (b j) ∈ span R (b '' S) ↔ ∀ i ∉ S, toMatrix b b f i j = 0 := by
    rw [Basis.mem_span_image, Finsupp.support_subset_iff]
    simp only [toMatrix_apply]
  -- Invariance of the span only needs to be checked on the spanning vectors `b j`, `j ∈ S`.
  rw [mem_invtSubmodule, span_le]
  constructor
  · intro hinv j hj
    exact (column_mem_iff j).mp (hinv ⟨j, hj, rfl⟩)
  · rintro hzero _ ⟨j, hj, rfl⟩
    exact (column_mem_iff j).mpr (hzero j hj)

open Submodule LinearMap in
/-- **Complementary invariant subspaces and block diagonal form.** Let `b` be a finite basis and
`S` a set of indices. The spans of `b j`, `j ∈ S`, and of `b j`, `j ∉ S`, are both invariant
under `f` if and only if both off-diagonal blocks of the matrix of `f` in the basis `b` vanish,
that is, the entry `(i, j)` is zero whenever exactly one of `i`, `j` lies in `S`; listing the
indices in `S` first, this is the block diagonal form `[A₁₁ 0; 0 A₂₂]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:span-image-and-compl-mem-invtSubmodule-iff"
  (title := "Complementary invariant subspaces")
  (statement := /-- Let $f : V \to V$ be linear, let $b_i$, $i \in \iota$, be a finite basis of
    $V$, and let $S \subseteq \iota$. Put $M_1 = \operatorname{span}\{b_j : j \in S\}$ and
    $M_2 = \operatorname{span}\{b_j : j \notin S\}$. Both $M_1$ and $M_2$ are $f$-invariant
    if and only if the matrix $\widetilde{A}$ of $f$ in the basis $b$ satisfies
    $\widetilde{A}_{ij} = 0$ whenever exactly one of $i$, $j$ lies in $S$. Listing the
    basis vectors of $S$ first, this says that
    \[
    \widetilde{A} = \begin{bmatrix}A_{11} & 0\\ 0 & A_{22}\end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.2.
  -/)
  (proof := /-- Apply \cref{thm:span-image-mem-invtSubmodule-iff} to $S$ and to its complement:
    invariance of $M_1$ is the vanishing of the block in rows outside $S$ and columns inside
    $S$, and invariance of $M_2$ is the vanishing of the block in rows inside $S$ and columns
    outside $S$. -/)]
theorem span_image_and_compl_mem_invtSubmodule_iff {R V ι : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [Fintype ι] [DecidableEq ι]
    (f : Module.End R V) (b : Basis ι R V) (S : Set ι) :
    span R (b '' S) ∈ f.invtSubmodule ∧ span R (b '' Sᶜ) ∈ f.invtSubmodule ↔
      ∀ i j, (i ∈ S ↔ j ∉ S) → toMatrix b b f i j = 0 := by
  -- Apply the block triangular criterion to `S` and to `Sᶜ`.
  rw [span_image_mem_invtSubmodule_iff, span_image_mem_invtSubmodule_iff]
  simp only [Set.mem_compl_iff, not_not]
  constructor
  · -- An entry `(i, j)` with exactly one index in `S` lies in one of the two blocks.
    rintro ⟨h₁, h₂⟩ i j hij
    by_cases hj : j ∈ S
    · exact h₁ j hj i fun hi => hij.mp hi hj
    · exact h₂ j hj i (hij.mpr hj)
  · intro h
    exact ⟨fun j hj i hi => h i j (iff_of_false hi (not_not.mpr hj)),
      fun j hj i hi => h i j (iff_of_true hi hj)⟩

end Module.End

end blocktri

section chain

/-!
## Jordan chains

A Jordan chain `x₀, …, x_{k-1}` of a square matrix `A` for the scalar `μ`, and the three facts
of Pappas, Lemma 4.3: the chain is linearly independent, its span is `A`-invariant, and
`A [x₀ ⋯ x_{k-1}] = [x₀ ⋯ x_{k-1}] J_k(μ)`.

Generalized eigenvectors and the generalized eigenspace of Pappas, Definition 4.4, are Mathlib's
`Module.End.genEigenspace` and `Module.End.maxGenEigenspace` (applied to `A.mulVecLin`).
-/

namespace Matrix

/-- The vectors `x₀, …, x_{k-1}` (`k ≥ 1`) form a **Jordan chain** of length `k` of the matrix
`A` for the scalar `μ`: `x₀ ≠ 0`, `(A - μI) x₀ = 0`, and `(A - μI) x_j = x_{j-1}` for
`j = 1, …, k-1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 4.4. -/
@[blueprint "def:isJordanChain"
  (title := "Jordan chain")
  (statement := /-- Let $R$ be a commutative ring, $A \in R^{n\times n}$ and $\lambda \in R$.
    A \emph{Jordan chain} of
    length $k \ge 1$ of $A$ for $\lambda$ is a list of vectors $x_1, x_2, \dots, x_k \in R^n$ with
    $x_1 \ne 0$ and
    \[
    \begin{aligned}
    A x_1 &= \lambda x_1,\\
    A x_2 &= \lambda x_2 + x_1,\\
    &\ \ \vdots\\
    A x_k &= \lambda x_k + x_{k-1},
    \end{aligned}
    \]
    equivalently, $(A - \lambda I)x_1 = 0$ and $(A - \lambda I)x_j = x_{j-1}$ for
    $j = 2,\dots,k$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition 4.4.
  -/)]
structure IsJordanChain {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) (μ : K) {k : ℕ} [NeZero k] (x : Fin k → ι → K) : Prop where
  /-- The head of the chain is nonzero. -/
  head_ne_zero : x 0 ≠ 0
  /-- The head of the chain is an eigenvector: `(A - μI) x₀ = 0`. -/
  sub_smul_one_mulVec_head : (A - μ • 1) *ᵥ x 0 = 0
  /-- Each later vector is mapped to its predecessor: `(A - μI) x_j = x_{j-1}`. -/
  sub_smul_one_mulVec_of_ne_zero : ∀ j ≠ 0, (A - μ • 1) *ᵥ x j = x (j - 1)

/-- In `Fin k`, for `j ≠ 0`, `j = l + 1` (as natural numbers) exactly when `l = j - 1`. -/
private theorem val_eq_val_add_one_iff {k : ℕ} [NeZero k] {j l : Fin k} (hj : j ≠ 0) :
    (j : ℕ) = (l : ℕ) + 1 ↔ l = j - 1 := by
  rw [Fin.ext_iff, Fin.val_sub_one_of_ne_zero hj]
  have : (j : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr hj
  omega

/-- The chain relations in successor form: `(A - μI) x_j = x_i` whenever `j = i + 1`. -/
private theorem IsJordanChain.mulVec_succ {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {μ : K} {k : ℕ} [NeZero k] {x : Fin k → ι → K}
    (hx : A.IsJordanChain μ x) (i j : Fin k) (hij : (j : ℕ) = (i : ℕ) + 1) :
    (A - μ • 1) *ᵥ x j = x i := by
  have hj : j ≠ 0 := fun h => by simp [h] at hij
  rw [hx.sub_smul_one_mulVec_of_ne_zero j hj, ← (val_eq_val_add_one_iff hj).mp hij]

/-- Along a chain `N x₀ = 0`, `N x_{j+1} = x_j`, one has `N^m x_m = x₀`. -/
private theorem pow_apply_chain_eq_head {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (N : V →ₗ[K] V) {k : ℕ} (x : Fin k → V)
    (hx : ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i)
    (m : ℕ) (hm : m < k) : (N ^ m) (x ⟨m, hm⟩) = x ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, hx ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl, ih]

/-- A chain `x₀ ≠ 0`, `N x₀ = 0`, `N x_{j+1} = x_j` is linearly independent. -/
private theorem linearIndependent_of_chain {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (N : V →ₗ[K] V) : ∀ {k : ℕ} (x : Fin k → V),
    (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ N (x i) = 0) →
    (∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i) → LinearIndependent K x := by
  intro k
  induction k with
  | zero => intro x _ _; exact linearIndependent_empty_type
  | succ k ih =>
    intro x h0 hs
    -- Split off the last vector `x_k`: the first `k` vectors form a shorter chain, and it
    -- remains to show that `x_k ∉ span {x₀, …, x_{k-1}}`.
    rw [← Fin.snoc_init_self x, linearIndependent_finSnoc]
    refine ⟨ih _ (fun i hi => h0 _ hi) (fun i j hij => hs _ _ hij), fun hmem => ?_⟩
    have hhead : x ⟨0, by omega⟩ ≠ 0 ∧ N (x ⟨0, by omega⟩) = 0 :=
      h0 ⟨0, by omega⟩ rfl
    -- `N^k` kills every `x_i` with `i < k`, since
    -- `N^k x_i = N^(k-i-1) (N (N^i x_i)) = N^(k-i-1) (N x₀) = 0`.
    have hkill (i : ℕ) (hi : i < k) : (N ^ k) (x ⟨i, by omega⟩) = 0 := by
      have hpow : N ^ k = N ^ (k - (i + 1)) * N * N ^ i := by
        rw [mul_assoc, ← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow, mul_apply_eq_comp, mul_apply_eq_comp,
        pow_apply_chain_eq_head N x hs i (by omega), hhead.2, map_zero]
    -- Hence `N^k` kills the span of `x₀, …, x_{k-1}`, which contains `x_k` by assumption ...
    have hle : Submodule.span K (Set.range (Fin.init x)) ≤ LinearMap.ker (N ^ k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hkill i i.isLt
    have hlast : (N ^ k) (x ⟨k, by omega⟩) = 0 := hle hmem
    -- ... but `N^k x_k = x₀ ≠ 0`.
    rw [pow_apply_chain_eq_head N x hs k (by omega)] at hlast
    exact hhead.1 hlast

/-- `A v = μ v + (A - μI) v`. -/
private theorem mulVec_eq_smul_add_sub_smul_one_mulVec {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) (μ : K) (v : ι → K) :
    A *ᵥ v = μ • v + (A - μ • 1) *ᵥ v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

/-- The vectors of a Jordan chain are linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "lem:isJordanChain-linearIndependent"
  (title := "Jordan chains are linearly independent")
  (latexEnv := "lemma")
  (statement := /-- Let $K$ be a field and let $x_1, \dots, x_k$ be a Jordan chain
    (\cref{def:isJordanChain}) of $A \in K^{n \times n}$ for $\lambda \in K$. Then the vectors
    $x_1, \dots, x_k$ are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.), Lemma
    4.3.
  -/)
  (proof := /-- Write $N = A - \lambda I$, so that $N^{j} x_i = x_{i-j}$ for $j < i$ and
    $N^{j} x_i = 0$ for $j \ge i$. Suppose $\alpha_1 x_1 + \dots + \alpha_k x_k = 0$.
    Applying $N^{k-1}$ kills every term except the last and gives
    $\alpha_k x_1 = 0$, so $\alpha_k = 0$ because $x_1 \ne 0$. Applying $N^{k-2}$
    to the shortened relation gives $\alpha_{k-1} x_1 = 0$, so $\alpha_{k-1} = 0$;
    continuing downward, all coefficients vanish. -/)]
theorem IsJordanChain.linearIndependent {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {μ : K} {k : ℕ} [NeZero k] {x : Fin k → ι → K}
    (hx : A.IsJordanChain μ x) :
    LinearIndependent K x := by
  refine linearIndependent_of_chain (A - μ • 1).mulVecLin x (fun i hi => ?_)
    (fun i j hij => hx.mulVec_succ i j hij)
  obtain rfl : i = 0 := Fin.ext hi
  exact ⟨hx.head_ne_zero, hx.sub_smul_one_mulVec_head⟩

/-- The span of a Jordan chain of `A` is `A`-invariant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "lem:isJordanChain-span-mem-invtSubmodule"
  (title := "The span of a Jordan chain is invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $R$ be a commutative ring and let $x_1, \dots, x_k$ be a Jordan chain
    (\cref{def:isJordanChain}) of $A \in R^{n \times n}$ for $\lambda \in R$. Then the span of
    $x_1, \dots, x_k$ is $A$-invariant: $A v \in \operatorname{span}\{x_1, \dots, x_k\}$ for every
    $v \in \operatorname{span}\{x_1, \dots, x_k\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.), Lemma
    4.3.
  -/)
  (proof := /-- By the chain relations, $A x_1 = \lambda x_1$ and $A x_j = \lambda x_j + x_{j-1}$
    for $j \ge 2$, so $A$ maps every $x_j$ into the span; by linearity it maps the whole span
    into itself. -/)]
theorem IsJordanChain.span_mem_invtSubmodule {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {μ : K} {k : ℕ} [NeZero k] {x : Fin k → ι → K}
    (hx : A.IsJordanChain μ x) :
    Submodule.span K (Set.range x) ∈ Module.End.invtSubmodule A.mulVecLin := by
  rw [Module.End.mem_invtSubmodule, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  change A *ᵥ x j ∈ Submodule.span K (Set.range x)
  rw [mulVec_eq_smul_add_sub_smul_one_mulVec A μ]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) ?_
  by_cases hj : j = 0
  · rw [hj, hx.sub_smul_one_mulVec_head]
    exact zero_mem _
  · rw [hx.sub_smul_one_mulVec_of_ne_zero j hj]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- A Jordan chain `x₀, …, x_{k-1}` of `A` for `μ` satisfies `A X = X J_k(μ)`, where
`X = [x₀ ⋯ x_{k-1}]` is the matrix whose columns are the chain vectors (the transpose of the
matrix `of x` whose rows are the `x_j`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "lem:isJordanChain-mul-eq-mul-jordanBlock"
  (title := "A Jordan chain represents A by a Jordan block")
  (latexEnv := "lemma")
  (statement := /-- Let $R$ be a commutative ring, let $x_1, \dots, x_k$ be a Jordan chain
    (\cref{def:isJordanChain}) of $A \in R^{n \times n}$ for $\lambda \in R$, and let
    $X = [x_1\ \cdots\ x_k]$ be the matrix with columns $x_1, \dots, x_k$. Then
    $A X = X J_k(\lambda)$, where $J_k(\lambda)$ is the $k \times k$ Jordan block
    (\cref{def:jordanBlock})
    \[
    J_k(\lambda) =
    \begin{bmatrix}\lambda & 1 & & \\ & \lambda & \ddots & \\ & & \ddots & 1\\ & & &
    \lambda\end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.), Lemma
    4.3.
  -/)
  (proof := /-- Compare column by column. Column $j$ of $AX$ is $Ax_j$. Column $j$ of
    $X J_k(\lambda)$ is $\lambda x_1$ for $j = 1$ and $x_{j-1} + \lambda x_j$ for $j \ge 2$.
    These agree by the chain relations. -/)]
theorem IsJordanChain.mul_eq_mul_jordanBlock {K ι : Type*} [CommRing K] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι K} {μ : K} {k : ℕ} [NeZero k] {x : Fin k → ι → K}
    (hx : A.IsJordanChain μ x) :
    A * (of x)ᵀ = (of x)ᵀ * jordanBlock k μ := by
  ext r j
  -- Entry `(r, j)` of `A X` is `(A x_j) r = μ x_j r + ((A - μI) x_j) r`.
  have hlhs : (A * (of x)ᵀ) r j = μ * x j r + ((A - μ • 1) *ᵥ x j) r := by
    change (A *ᵥ x j) r = _
    rw [mulVec_eq_smul_add_sub_smul_one_mulVec A μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Row `l` of column `j` of `J_k(μ)` contributes `μ` if `l = j` and `1` if `j = l + 1`.
  have hsplit (l : Fin k) : x l r * jordanBlock k μ l j =
      (if l = j then x l r * μ else 0) + (if (j : ℕ) = (l : ℕ) + 1 then x l r else 0) := by
    rw [jordanBlock_apply]
    by_cases hlj : l = j
    · subst hlj
      simp
    · by_cases hsup : (j : ℕ) = l + 1 <;> simp [hlj, hsup]
  -- Entry `(r, j)` of `X J_k(μ)` is `μ x_j r + x_{j-1} r`, the second term absent for `j = 0`.
  have hrhs : ((of x)ᵀ * jordanBlock k μ) r j =
      x j r * μ + ∑ l : Fin k, if (j : ℕ) = (l : ℕ) + 1 then x l r else 0 := by
    rw [Matrix.mul_apply]
    simp only [transpose_apply, of_apply, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  -- The chain relations, entrywise: `((A - μI) x_j) r` is `0` for `j = 0` and `x_{j-1} r` else.
  have hchain : ((A - μ • 1) *ᵥ x j) r =
      ∑ l : Fin k, if (j : ℕ) = (l : ℕ) + 1 then x l r else 0 := by
    by_cases hj : j = 0
    · subst hj
      rw [hx.sub_smul_one_mulVec_head, Pi.zero_apply,
        Finset.sum_eq_zero (fun l _ => ite_eq_right (by simp))]
    · simp only [val_eq_val_add_one_iff hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hx.sub_smul_one_mulVec_of_ne_zero j hj]
  rw [hlhs, hrhs, hchain, mul_comm μ]

end Matrix

end chain

section schur

namespace Matrix

/-- For a root `μ` of `χ_A` there is a unitary `W` whose first column is an eigenvector of `A`
for `μ`: `(A W)ᵣ₀ = μ Wᵣ₀` for every row `r`. -/
private theorem exists_unitary_first_col_eigenvector {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (μ : 𝕜) (hμ : A.charpoly.IsRoot μ) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, Wᴴ * W = 1 ∧ ∀ r, (A * W) r 0 = μ * W r 0 := by
  -- `μ I - A` is singular, so it has a nonzero kernel vector `v`, an eigenvector of `A`.
  have hsing : (algebraMap 𝕜 _ μ - A).det = 0 := by
    have hspec : μ ∈ spectrum 𝕜 A := mem_spectrum_iff_isRoot_charpoly.mpr hμ
    rwa [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hsing
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  -- Normalize `v` and extend it to an orthonormal basis `b` of `𝕜ⁿ⁺¹` with `b 0 = v / ‖v‖`.
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace 𝕜 (Fin (n + 1)), WithLp.ofLp x = v :=
    ⟨WithLp.toLp 2 v, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [WithLp.ofLp_zero] at hx
    exact hv0 hx.symm
  have hunit : ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
  have hon : Orthonormal 𝕜 (({0} : Set (Fin (n + 1))).domRestrict
      fun _ => ((‖x‖ : 𝕜))⁻¹ • x) :=
    ⟨fun _ => hunit, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ((‖x‖ : 𝕜))⁻¹ • x := hb 0 rfl
  -- `W` is the matrix whose columns are the vectors of `b`; it is unitary.
  set W := (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toBasis.toMatrix b
  have hWu : Wᴴ * W = 1 := by
    have h := (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
    rwa [mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  -- Its first column is `v / ‖v‖`, again an eigenvector of `A` for `μ`.
  have hW0 : ∀ r, W r 0 = ((‖x‖ : 𝕜))⁻¹ * v r := fun r => by
    change WithLp.ofLp (b 0) r = _
    rw [hb0, WithLp.ofLp_smul, hx]
    rfl
  refine ⟨W, hWu, fun r => ?_⟩
  have hAvr : ∑ k, A r k * v k = μ * v r := by
    simpa [mulVec, dotProduct] using congrFun hAv r
  rw [Matrix.mul_apply]
  calc ∑ k, A r k * W k 0 = ((‖x‖ : 𝕜))⁻¹ * ∑ k, A r k * v k := by
        simp only [hW0, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = μ * W r 0 := by rw [hAvr, hW0]; ring

/-- A matrix whose first column is `(c, 0, …, 0)` has
`χ = (X - c) χ'`, `χ'` the characteristic polynomial of the lower-right block. -/
private theorem charpoly_eq_mul_of_first_col_zero {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hB : ∀ i, B (Fin.succ i) 0 = 0) :
    B.charpoly = (Polynomial.X - Polynomial.C (B 0 0)) *
      (B.submatrix Fin.succ Fin.succ).charpoly := by
  -- Laplace expansion of `det (X I - B)` along the first column: only the `(0, 0)` entry
  -- `X - c` is nonzero, and its minor is `X I - B'` for the lower-right block `B'`.
  rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have hminor : (charmatrix B).submatrix (Fin.succAbove 0) Fin.succ =
      charmatrix (B.submatrix Fin.succ Fin.succ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hcol : ∀ i : Fin n, (charmatrix B) i.succ 0 = 0 := fun i => by
    simp [hB, Fin.succ_ne_zero i]
  simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hminor, Fin.val_zero,
    pow_zero, one_mul, Matrix.charpoly]
  simp

/-- Schur triangularization on `Fin d` over `ℝ` or `ℂ`, with the diagonal in a prescribed
order. -/
private theorem schur_triangularization_rclike_fin {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) (lam : Fin n → 𝕜),
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
      ∃ U : Matrix (Fin n) (Fin n) 𝕜, Uᴴ * U = 1 ∧
        (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i := by
  intro n
  induction n with
  | zero =>
    intro A lam _
    exact ⟨1, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A lam hA
    -- Step 1: a unitary `W` whose first column is an eigenvector for `lam 0`, so that
    -- `B = Wᴴ A W` has first column `(lam 0, 0, …, 0)`.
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
    -- Step 2: the lower-right block `A'` of `B` has the remaining eigenvalues `lam 1, …`,
    -- so the induction hypothesis triangularizes it by a unitary `U'`.
    have hcB : B.charpoly = A.charpoly := by
      rw [hBdef, charpoly_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    set A' := B.submatrix Fin.succ Fin.succ with hA'
    have hcA' : A'.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i.succ)) := by
      have h := charpoly_eq_mul_of_first_col_zero B hBs
      rw [hcB, hA, Fin.prod_univ_succ, hB00] at h
      exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) h).symm
    obtain ⟨U', hU', htri, hdiag⟩ := ih A' (fun i => lam i.succ) hcA'
    -- Step 3: `U = W V` with the block-diagonal unitary `V = diag(1, U')`.
    set V : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      Matrix.of (vecCons (vecCons 1 0) fun i => vecCons 0 (U' i))
    have hV00 : V 0 0 = 1 := rfl
    have hV0s : ∀ j : Fin n, V 0 j.succ = 0 := fun _ => rfl
    have hVs0 : ∀ i : Fin n, V i.succ 0 = 0 := fun _ => rfl
    have hVss : ∀ i j : Fin n, V i.succ j.succ = U' i j := fun _ _ => rfl
    have hz : ∀ j : Fin n, ¬ (0 : Fin (n + 1)) = j.succ := fun j h => Fin.succ_ne_zero j h.symm
    have hVV : Vᴴ * V = 1 := by
      have hU'ij : ∀ i j, ∑ k, (starRingEnd 𝕜) (U' k i) * U' k j = if i = j then 1 else 0 :=
        fun i j => by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU' i) j
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hU'ij,
          Matrix.one_apply, Fin.succ_ne_zero, hz]
    refine ⟨W * V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hVV]
    -- `Uᴴ A U = Vᴴ B V = [[lam 0, *], [0, U'ᴴ A' U']]`.
    have hUAU : (W * V)ᴴ * A * (W * V) = Vᴴ * B * V := by
      rw [hBdef, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hT00 : (Vᴴ * B * V) 0 0 = lam 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hVs0, hB00]
    have hTs0 : ∀ i : Fin n, (Vᴴ * B * V) i.succ 0 = 0 := fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hBs]
    have hTss : ∀ i j : Fin n, (Vᴴ * B * V) i.succ j.succ = (U'ᴴ * A' * U') i j := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV0s, hVss, hA']
    rw [hUAU]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hTs0 i
        | succ j => rw [hTss]; exact htri i j (Fin.succ_lt_succ_iff.mp hij)
    · induction i using Fin.cases with
      | zero => exact hT00
      | succ i => rw [hTss]; exact hdiag i

open Polynomial in
/-- **Schur triangularization with a prescribed diagonal.** Let `A` be a square matrix over
`𝕜 = ℝ` or `ℂ`, indexed by a finite linearly ordered set, whose characteristic polynomial
splits as `χ_A = ∏ᵢ (X - lam i)`, so that `lam` lists the eigenvalues of `A` with repetition,
in any prescribed order. Then there is a unitary `U` such that `Uᴴ A U` is upper triangular
with diagonal `lam`.

Over `𝕜 = ℂ` the hypothesis always holds for some `lam`; over `𝕜 = ℝ` it says that all
eigenvalues of `A` are real, and `unitaryGroup n ℝ` is the orthogonal group, so `U` is a real
orthogonal matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.7. -/
@[blueprint "thm:schur-triangularization-of-charpoly-eq-prod"
  (title := "Schur triangularization with a prescribed diagonal")
  (statement := /-- Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$, and let
    $A \in \mathbb{K}^{n\times n}$, with rows and columns indexed by a finite linearly ordered
    set (for instance $\{1, \dots, n\}$), have characteristic polynomial
    \[
    \chi_A(s) = \prod_{i=1}^{n} (s - \lambda_i), \qquad \lambda_1, \dots, \lambda_n \in \mathbb{K},
    \]
    that is, eigenvalues $\lambda_1, \dots, \lambda_n$ in $\mathbb{K}$, listed with repetition,
    in any prescribed order. Then there is a unitary $U \in \mathbb{K}^{n\times n}$ such that
    \[
    U^* A U = T
    \]
    is upper triangular (with respect to the order of the index set) with diagonal entries
    $T_{ii} = \lambda_i$ for every $i$. For $\mathbb{K} = \mathbb{R}$, a unitary matrix is a
    real orthogonal matrix.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem 4.7.
  -/)
  (proof := /-- Induction on $n$; the case $n = 1$ is trivial. Let $x_1$ be a unit
    eigenvector for $\lambda_1$; it lies in $\mathbb{K}^n$, since $A - \lambda_1 I$ is a singular
    matrix over $\mathbb{K}$. Extend $x_1$ to an orthonormal basis $x_1, \dots, x_n$ of
    $\mathbb{K}^n$ and let $U_1 = [x_1\ \cdots\ x_n]$, so that $U_1^*U_1 = I$. The first column
    of $U_1^*AU_1$ is $U_1^*Ax_1 = \lambda_1 U_1^*x_1 = \lambda_1 e_1$, hence
    \[
    U_1^* A U_1 = \begin{bmatrix}\lambda_1 & b^*\\ 0 & A_{22}\end{bmatrix},
    \qquad A_{22} \in \mathbb{K}^{(n-1)\times(n-1)} .
    \]
    By Lemma~4.1 and the invariance of the characteristic
    polynomial under similarity,
    $\chi_A(\lambda) = (\lambda - \lambda_1)\,\chi_{A_{22}}(\lambda)$, so the
    eigenvalues of $A_{22}$ with repetition are $\lambda_2, \dots, \lambda_n$.
    By the induction hypothesis there is a unitary $U_2$ with $U_2^*A_{22}U_2$ upper triangular
    with diagonal $\lambda_2, \dots, \lambda_n$ in order. Put
    $U = U_1 \left[\begin{smallmatrix}1 & 0\\ 0 & U_2\end{smallmatrix}\right]$, a product of
    unitary matrices and hence unitary. Then
    \[
    U^*AU = \begin{bmatrix}1 & 0\\ 0 & U_2^*\end{bmatrix}\begin{bmatrix}\lambda_1 & b^*\\ 0 &
    A_{22}\end{bmatrix}\begin{bmatrix}1 & 0\\ 0 & U_2\end{bmatrix}
    = \begin{bmatrix}\lambda_1 & b^*U_2\\ 0 & U_2^*A_{22}U_2\end{bmatrix},
    \]
    which is upper triangular with the required diagonal. A general linearly ordered index set
    is reduced to $\{1, \dots, n\}$ by the order isomorphism. -/)]
theorem schur_triangularization_of_charpoly_eq_prod {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [LinearOrder n]
    (A : Matrix n n 𝕜) (lam : n → 𝕜)
    (hχ : A.charpoly = ∏ i, (X - C (lam i))) :
    ∃ U ∈ unitaryGroup n 𝕜, (Uᴴ * A * U).IsUpperTriangular ∧ (Uᴴ * A * U).diag = lam := by
  -- Transport along the order isomorphism `e : n ≃o Fin d` to the case `Fin d`.
  set o : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  set e : n ≃ Fin (Fintype.card n) := o.toEquiv
  have hχ' : (A.submatrix e.symm e.symm).charpoly = ∏ i, (X - C ((lam ∘ e.symm) i)) := by
    rw [← reindex_apply, charpoly_reindex, hχ]
    exact (Equiv.prod_comp e.symm fun i => X - C (lam i)).symm
  obtain ⟨U', hU', htri, hdiag⟩ :=
    schur_triangularization_rclike_fin _ (A.submatrix e.symm e.symm) (lam ∘ e.symm) hχ'
  -- Pulling `U'` back along `e` conjugates `A` to the pulled-back triangular matrix.
  have hT : (U'.submatrix e e)ᴴ * A * U'.submatrix e e =
      (U'ᴴ * A.submatrix e.symm e.symm * U').submatrix e e := by
    have hA : A = (A.submatrix e.symm e.symm).submatrix e e := by simp
    rw [conjTranspose_submatrix, hA, submatrix_mul_equiv, submatrix_mul_equiv]
    simp
  refine ⟨U'.submatrix e e, ?_, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, hU', submatrix_one_equiv]
  · intro i j hij
    rw [hT]
    exact htri (e i) (e j) (o.lt_iff_lt.2 hij)
  · ext i
    rw [diag_apply, hT, submatrix_apply, hdiag]
    simp

end Matrix

end schur

section sympart

/-!
Pappas, Proposition 4.2 (symmetric part of a quadratic form).

Already in Mathlib, not restated here:
* the symmetric part is symmetric: `(Matrix.isSymm_add_transpose_self Q).smul (⅟2 : R)`
  proves `((⅟2 : R) • (Q + Qᵀ)).IsSymm`;
* `x ⬝ᵥ Qᵀ *ᵥ x = x ⬝ᵥ Q *ᵥ x` is `Matrix.dotProduct_transpose_mulVec Q x x`.

Mathlib has no predicate for antisymmetric (skew-symmetric) matrices; "`A` is antisymmetric"
is written `Aᵀ = -A`, as in the book.
-/

namespace Matrix

/-- **The antisymmetric part is antisymmetric**: for a square matrix `Q` over a commutative
ring in which `2` is invertible, the matrix `Q_A = ½ (Q - Qᵀ)` satisfies `Q_Aᵀ = -Q_A`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "lem:transpose-invOf-two-smul-sub-transpose"
  (title := "The antisymmetric part is antisymmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $R$ be a commutative ring in which $2$ is invertible and let
    $Q \in R^{n\times n}$. The matrix $Q_A = \tfrac12(Q - Q^{\mathsf{T}})$ is antisymmetric:
    \[
    Q_A^{\mathsf{T}} = -Q_A.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.2.
  -/)
  (proof := /-- Transposition is linear and an involution, so
    $Q_A^{\mathsf{T}} = \tfrac12(Q^{\mathsf{T}} - Q) = -\tfrac12(Q - Q^{\mathsf{T}}) = -Q_A$. -/)]
theorem transpose_invOf_two_smul_sub_transpose {R n : Type*} [CommRing R] [Invertible (2 : R)]
    (Q : Matrix n n R) :
    ((⅟2 : R) • (Q - Qᵀ))ᵀ = -((⅟2 : R) • (Q - Qᵀ)) := by
  rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

/-- **Symmetric plus antisymmetric decomposition**: over a commutative ring in which `2` is
invertible, if `S` is symmetric and `A` is antisymmetric, then `Q = S + A` exactly when
`S = ½ (Q + Qᵀ)` and `A = ½ (Q - Qᵀ)`. Together with the symmetry of `½ (Q + Qᵀ)` (Mathlib)
and the antisymmetry of `½ (Q - Qᵀ)`, every square matrix decomposes uniquely as a symmetric
plus an antisymmetric matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "lem:eq-add-iff-of-isSymm-of-transpose-eq-neg"
  (title := "Symmetric plus antisymmetric decomposition")
  (latexEnv := "lemma")
  (statement := /-- Let $R$ be a commutative ring in which $2$ is invertible and let
    $Q, S, A \in R^{n\times n}$ with $S^{\mathsf{T}} = S$ symmetric and $A^{\mathsf{T}} = -A$
    antisymmetric. Then $Q = S + A$ if and only if
    \[
    S = Q_S = \tfrac12(Q + Q^{\mathsf{T}}) \qquad \text{and} \qquad
    A = Q_A = \tfrac12(Q - Q^{\mathsf{T}}).
    \]
    Since $Q_S$ is symmetric and $Q_A$ is antisymmetric
    (\cref{lem:transpose-invOf-two-smul-sub-transpose}), every $Q$ decomposes uniquely as
    $Q = Q_S + Q_A$ with $Q_S$ symmetric and $Q_A$ antisymmetric.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.2.
  -/)
  (proof := /-- If $Q = S + A$, then $Q^{\mathsf{T}} = S^{\mathsf{T}} + A^{\mathsf{T}} = S - A$,
    so $Q + Q^{\mathsf{T}} = 2S$ and $Q - Q^{\mathsf{T}} = 2A$. Conversely,
    $\tfrac12(Q + Q^{\mathsf{T}}) + \tfrac12(Q - Q^{\mathsf{T}}) = Q$. -/)]
theorem eq_add_iff_of_isSymm_of_transpose_eq_neg {R n : Type*} [CommRing R]
    [Invertible (2 : R)]
    {Q S A : Matrix n n R}
    (hS : S.IsSymm)
    (hA : Aᵀ = -A) :
    Q = S + A ↔ S = (⅟2 : R) • (Q + Qᵀ) ∧ A = (⅟2 : R) • (Q - Qᵀ) := by
  -- Halving a doubled matrix gives it back.
  have half_double (M : Matrix n n R) : (⅟2 : R) • (M + M) = M := by
    rw [← two_smul R M, smul_smul, invOf_mul_self, one_smul]
  constructor
  · rintro rfl
    -- Transposing `Q = S + A` gives `Qᵀ = S - A`.
    have hQT : (S + A)ᵀ = S - A := by rw [transpose_add, hS.eq, hA, sub_eq_add_neg]
    rw [hQT]
    constructor
    · rw [show S + A + (S - A) = S + S by abel, half_double]
    · rw [show S + A - (S - A) = A + A by abel, half_double]
  · -- Conversely, `½ (Q + Qᵀ) + ½ (Q - Qᵀ) = ½ (2 Q) = Q`.
    rintro ⟨rfl, rfl⟩
    rw [← smul_add, show Q + Qᵀ + (Q - Qᵀ) = Q + Q by abel, half_double]

/-- **Symmetric part of a quadratic form**: over a commutative ring in which `2` is
invertible, the quadratic form `xᵀ Q x` only sees the symmetric part `Q_S = ½ (Q + Qᵀ)` of `Q`,
that is, `xᵀ Q_S x = xᵀ Q x` for every vector `x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "lem:dotProduct-invOf-two-smul-add-transpose-mulVec"
  (title := "Symmetric part of a quadratic form")
  (latexEnv := "lemma")
  (statement := /-- Let $R$ be a commutative ring in which $2$ is invertible, let $n$ be a
    finite index type, and let $Q \in R^{n\times n}$ with symmetric part
    $Q_S = \tfrac12(Q + Q^{\mathsf{T}})$. Then for every $x \in R^n$,
    \[
    x^{\mathsf{T}} Q_S x = x^{\mathsf{T}} Q x.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition 4.2.
  -/)
  (proof := /-- The scalar $x^{\mathsf{T}} Q x$ equals its own transpose
    $x^{\mathsf{T}} Q^{\mathsf{T}} x$. Hence
    $x^{\mathsf{T}} Q_S x = \tfrac12(x^{\mathsf{T}} Q x + x^{\mathsf{T}} Q^{\mathsf{T}} x)
    = x^{\mathsf{T}} Q x$. -/)]
theorem dotProduct_invOf_two_smul_add_transpose_mulVec {R n : Type*} [CommRing R]
    [Invertible (2 : R)] [Fintype n]
    (Q : Matrix n n R)
    (x : n → R) :
    x ⬝ᵥ ((⅟2 : R) • (Q + Qᵀ)) *ᵥ x = x ⬝ᵥ Q *ᵥ x := by
  -- The scalar `xᵀ Q x` equals its own transpose `xᵀ Qᵀ x`.
  have hT : x ⬝ᵥ Qᵀ *ᵥ x = x ⬝ᵥ Q *ᵥ x := dotProduct_transpose_mulVec Q x x
  -- So `xᵀ Q_S x = ½ (xᵀ Q x + xᵀ Q x) = xᵀ Q x`.
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, hT, smul_eq_mul, ← two_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

end Matrix

end sympart

end
