/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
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
public import ControlLib.MatrixAlgebra.Triangularization
public import Mathlib.Analysis.Complex.Polynomial.Basic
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
Chapter 4: invariant subspaces and block forms, diagonalization and the diagonalizability
criterion, Schur triangularization, Jordan chains, and the symmetric part of a quadratic form.
The statements and proofs are George Pappas's, from his LinearSystems library; most results are
proved as one statement (`private`) and stated publicly one part at a time. Schur triangularization
and the Jordan chain results follow from `Matrix.schur_triangularization_of_charpoly_eq_prod`,
`Module.End.linearIndependent_of_chain` and `Matrix.mul_eq_mul_jordanBlock_of_chain`. The singular
value decomposition is in `ControlLib.LinearSystems.SingularValueDecomposition`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## From `Foundations/Spectrum.lean` -/

/-- Dictionary entry `IsInvariant` (book l04:def:invariant; module `Foundations/Spectrum`): the
subspace `M` is `L`-invariant, `x ∈ M → L x ∈ M`. For a matrix, `IsInvariant A.mulVecLin M`. -/
@[blueprint "def:isInvariant"
  (title := "Invariant subspace")
  (statement := /-- Let $X$ be a module over a semiring $K$ (for instance a vector space over a
    field) and let $\mathcal A : X \to X$ be linear. A subspace $M \subseteq X$ is \emph{$\mathcal
    A$-invariant} if
    \[
    x \in M \;\Longrightarrow\; \mathcal A x \in M .
    \]
    For a matrix $A$, $M$ is $A$-invariant if it is invariant under the map $x \mapsto Ax$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.1.
  -/)]
abbrev IsInvariant {K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X] (L : X →ₗ[K] X)
    (M : Submodule K X) : Prop :=
  M ∈ Module.End.invtSubmodule L

/-- Dictionary entry `algMult` (book l04:def:mult; module `Foundations/Spectrum`): the algebraic
multiplicity of `μ`, its multiplicity as a root of the characteristic polynomial `χ_A`. -/
@[blueprint "def:algMult"
  (title := "Algebraic multiplicity")
  (statement := /-- Let $K$ be a field, $A \in K^{n\times n}$ and $\mu \in K$. The \emph{algebraic
    multiplicity} $m$ of $\mu$ is its multiplicity as a root of the characteristic polynomial
    $\chi_A$ (it is $0$ when $\mu$ is not an eigenvalue).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.3.
  -/)]
noncomputable def algMult {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) : ℕ :=
  A.charpoly.rootMultiplicity μ

/-- Dictionary entry `geoMult` (book l04:def:mult; module `Foundations/Spectrum`): the geometric
multiplicity of `μ`, `dim 𝒩(A - μI)`. -/
@[blueprint "def:geoMult"
  (title := "Geometric multiplicity")
  (statement := /-- Let $K$ be a field, $A \in K^{n\times n}$ and $\mu \in K$. The \emph{geometric
    multiplicity} of $\mu$ is
    \[
    r = \dim \mathcal{N}(A - \mu I),
    \]
    the number of linearly independent eigenvectors of $A$ for $\mu$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.3.
  -/)]
noncomputable def geoMult {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) : ℕ :=
  Module.finrank K (LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin)

/-- Dictionary entry `IsDiagonalizable` (book §4.2 prose after l04:thm:diag; module
`Foundations/Spectrum`): `A = MΛM⁻¹` for some invertible `M` and diagonal `Λ`. -/
@[blueprint "def:isDiagonalizable"
  (title := "Diagonalizable matrix")
  (statement := /-- Let $K$ be a field. A matrix $A \in K^{n\times n}$ is \emph{diagonalizable} if
    $A = M \Lambda M^{-1}$ for some invertible $M \in K^{n\times n}$ and some diagonal $\Lambda =
    \operatorname{Diag}(d_0, \dots, d_{n-1})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~4.2, after Theorem~4.4.
  -/)]
def IsDiagonalizable {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsUnit M.det ∧ A = M * diagonal d * M⁻¹

/-- Helper (no book label, l04:thm:blocktri): if linearly independent `bᵢ` (`i` with `P i`) lie in
`W` and their number is `dim W`, they span `W`. -/
theorem span_image_eq_of_finrank_eq {K X ι : Type*} [Field K] [AddCommGroup X] [Module K X] [Fintype
    ι]
    (b : ι → X) (hb : LinearIndependent K b) (P : ι → Prop) [DecidablePred P]
    (W : Submodule K X) [FiniteDimensional K W] (hS : ∀ i, P i → b i ∈ W)
    (hW : Module.finrank K W = (Finset.univ.filter P).card) :
    Submodule.span K (b '' {i | P i}) = W := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact hS i hi
  · rw [hW, Set.image_eq_range]
    exact (finrank_span_eq_card (hb.comp (Subtype.val : {i | P i} → ι)
      Subtype.val_injective)).trans (by simp [Fintype.card_subtype])

/-- Helper (no book label, l04:thm:blocktri): for linearly independent `bᵢ`, if `∑ cᵢ bᵢ` lies in
the span of the `bᵢ` with `i ∈ S`, then `cᵢ = 0` for `i ∉ S`. -/
theorem coeff_eq_zero_of_sum_mem_span_image {K X ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [Fintype ι] (b : ι → X) (hb : LinearIndependent K b) (S : Set ι) (c : ι → K)
    (hc : ∑ i, c i • b i ∈ Submodule.span K (b '' S)) (i : ι) (hi : i ∉ S) : c i = 0 := by
  obtain ⟨l, hl, hlv⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => zero_smul K (b i))]
    at hlv
  have h0 : ∑ j, (c j - l j) • b j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hlv, sub_self]
  have := Fintype.linearIndependent_iff.mp hb (fun j => c j - l j) h0 i
  rw [(Finsupp.mem_supported' K l).mp hl i hi, sub_zero] at this
  exact this

/-- Helper (no book label, l04:thm:blocktri): column `j` of `TB` is `∑ᵢ Bᵢⱼ tᵢ`, `tᵢ` the columns
of `T`. -/
theorem mul_col_eq_sum_smul_col {K : Type*} [Field K] (T B : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    (fun r => (T * B) r j) = ∑ i, B i j • fun r => T r i := by
  ext r
  simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

/-- Helper (no book label, l04:thm:blocktri): `A tⱼ` is column `j` of `AT`. -/
theorem mulVec_col_eq_mul_col {K : Type*} [Field K] (A T : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    A *ᵥ (fun r => T r j) = fun r => (A * T) r j := by
  ext r
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `l04:thm:blocktri` If `M` is `A`-invariant of dimension `k` and `x₁, …, xₙ` is a basis whose
first `k` vectors lie in `M` (so they are a basis of `M`), then `T = [x₁ ⋯ xₙ]` is invertible and
`T⁻¹AT` is block upper triangular (its lower-left `(n-k) × k` block is `0`). Conversely, if
`T⁻¹AT` has this form for an invertible `T`, the span of the first `k` columns of `T` is
`A`-invariant.
DECISION: `ℝⁿ` "or `ℂⁿ`" is any field `K`; the blocks are stated by index ranges
(`k ≤ i`, `j < k`), not as `Fin k ⊕ Fin (n-k)` matrices. -/
private theorem block_triangular {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    (∀ (k : ℕ) (M : Submodule K (Fin n → K)), IsInvariant A.mulVecLin M →
      Module.finrank K M = k →
      ∀ x : Fin n → Fin n → K, LinearIndependent K x → Submodule.span K (Set.range x) = ⊤ →
        (∀ i : Fin n, (i : ℕ) < k → x i ∈ M) →
        IsUnit (Matrix.of fun r j => x j r).det ∧
        ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k →
          ((Matrix.of fun r j => x j r)⁻¹ * A * Matrix.of fun r j => x j r) i j = 0) ∧
    ∀ (k : ℕ) (T : Matrix (Fin n) (Fin n) K), IsUnit T.det →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (T⁻¹ * A * T) i j = 0) →
      IsInvariant A.mulVecLin
        (Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})) := by
  refine ⟨fun k M hM hk x hli _ hxM => ?_, fun k T hT hB => ?_⟩
  · set T : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => x j r with hTdef
    have hdet : IsUnit T.det :=
      (isUnit_iff_isUnit_det T).mp (linearIndependent_col_iff_isUnit.mp hli)
    refine ⟨hdet, fun i j hi hj => ?_⟩
    have hkn : k ≤ n := by
      rw [← hk]
      simpa using Submodule.finrank_le M
    have hspan : Submodule.span K (x '' {i | (i : ℕ) < k}) = M :=
      span_image_eq_of_finrank_eq x hli _ M hxM (by rw [hk, Fin.card_filter_val_lt]; omega)
    have hTB : T * (T⁻¹ * A * T) = A * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hcol := mul_col_eq_sum_smul_col T (T⁻¹ * A * T) j
    rw [hTB, ← mulVec_col_eq_mul_col] at hcol
    have hxj : A *ᵥ x j ∈ M := hM (hxM j hj)
    change A *ᵥ (fun r => T r j) = ∑ i, (T⁻¹ * A * T) i j • x i at hcol
    have hmem : ∑ i, (T⁻¹ * A * T) i j • x i ∈ Submodule.span K (x '' {i | (i : ℕ) < k}) := by
      rw [← hcol, hspan]
      exact hxj
    exact coeff_eq_zero_of_sum_mem_span_image x hli _ _ hmem i (by simpa using hi)
  · set W := Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})
    have hTB : T * (T⁻¹ * A * T) = A * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT, Matrix.one_mul]
    have hle : W ≤ W.comap A.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change A *ᵥ (fun r => T r j) ∈ W
      rw [mulVec_col_eq_mul_col, ← hTB, mul_col_eq_sum_smul_col]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : (i : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hB i j (not_lt.mp hi) hj, zero_smul]
        exact W.zero_mem
    exact hle

/-- Helper (no book label, l04:thm:blocktri): `#{i : Fin n | k ≤ i} = n - k`. -/
theorem card_filter_le_val_fin (k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).card = n - k := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => (i : ℕ) < k)
  simp only [not_lt] at this
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Helper (no book label, l04:thm:blockdiag): `L xⱼ = ∑ᵢ Ãᵢⱼ xᵢ` with `Ãᵢⱼ = 0` off `P` is the
sum over `P`. -/
theorem sum_smul_eq_sum_filter_of_eq_zero {K X : Type*} [Field K] [AddCommGroup X] [Module K X] (x :
    Fin n → X)
    (c : Fin n → K) (P : Fin n → Prop) [DecidablePred P] (hc : ∀ i, ¬ P i → c i = 0) :
    ∑ i, c i • x i = ∑ i ∈ Finset.univ.filter P, c i • x i := by
  refine (Finset.sum_filter_of_ne fun i _ h => ?_).symm
  by_contra hP
  exact h (by rw [hc i hP, zero_smul])

/-- `l04:thm:blockdiag` Let `X = M₁ ⊕ M₂`, `dim X = n`, `dim M₁ = k`, and let `x₁, …, xₙ` be a basis
of `X` whose first `k` vectors lie in `M₁` and the rest in `M₂`; `Ã` represents `𝒜` in it.
(i) If `M₁` is invariant, `Ã` is block upper triangular. (ii) If `M₁` and `M₂` are invariant, `Ã`
is block diagonal, and its diagonal blocks represent the restrictions `𝒜|_{M₁}`, `𝒜|_{M₂}` in
the bases `x₁, …, x_k` and `x_{k+1}, …, xₙ`.
DECISION: any field `K`; "`Ã` represents `𝒜`" is the approved Ch. 2 `conv-matrix-rep`
(`𝒜 xⱼ = ∑ᵢ Ãᵢⱼ xᵢ`); "`A₁₁` is the matrix of `𝒜|_{M₁}`" is `𝒜 xⱼ = ∑_{i<k} Ãᵢⱼ xᵢ` for
`j < k`. -/
private theorem block_diagonal {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X) (hc : IsCompl M₁ M₂) (k : ℕ) (hk : Module.finrank K M₁ = k)
    (x : Fin n → X) (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁) (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i) :
    (IsInvariant L M₁ → ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
    (IsInvariant L M₁ → IsInvariant L M₂ →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
      (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) ∧
      (∀ j : Fin n, (j : ℕ) < k →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), Ã i j • x i) ∧
      ∀ j : Fin n, k ≤ (j : ℕ) →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), Ã i j • x i) := by
  have hkn : k ≤ n := by
    rw [← hk, ← hn]
    exact Submodule.finrank_le M₁
  have h₁ : Submodule.span K (x '' {i | (i : ℕ) < k}) = M₁ :=
    span_image_eq_of_finrank_eq x hx.1 _ M₁ hx₁ (by rw [hk, Fin.card_filter_val_lt]; omega)
  have h₂ : Submodule.span K (x '' {i | k ≤ (i : ℕ)}) = M₂ := by
    refine span_image_eq_of_finrank_eq x hx.1 _ M₂ hx₂ ?_
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [card_filter_le_val_fin]
    omega
  have hlow : IsInvariant L M₁ → ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0 := by
    intro hM i j hi hj
    have hmem : L (x j) ∈ M₁ := hM (hx₁ j hj)
    rw [hÃ j, ← h₁] at hmem
    exact coeff_eq_zero_of_sum_mem_span_image (fun i => x i) hx.1 _ (fun i => Ã i j) hmem i
      (by simpa using hi)
  have hup : IsInvariant L M₂ → ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0 := by
    intro hM i j hi hj
    have hmem : L (x j) ∈ M₂ := hM (hx₂ j hj)
    rw [hÃ j, ← h₂] at hmem
    exact coeff_eq_zero_of_sum_mem_span_image (fun i => x i) hx.1 _ (fun i => Ã i j) hmem i
      (by simpa using hi)
  refine ⟨hlow, fun hM₁ hM₂ => ⟨hlow hM₁, hup hM₂, fun j hj => ?_, fun j hj => ?_⟩⟩
  · rw [hÃ j]
    exact sum_smul_eq_sum_filter_of_eq_zero x _ _ fun i hi => hlow hM₁ i j (not_lt.mp hi) hj
  · rw [hÃ j]
    exact sum_smul_eq_sum_filter_of_eq_zero x _ _ fun i hi => hup hM₂ i j (not_le.mp hi) hj

/-- `l04:thm:blockdiag` (part: converse) If `𝒜` has a block diagonal representation `Ã` in a
basis `x₁, …, xₙ`, then the spans of `x₁, …, x_k` and of `x_{k+1}, …, xₙ` are complementary
`𝒜`-invariant subspaces.
DECISION: as in `block_diagonal`. -/
private theorem block_diagonal_converse {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsCompl (Submodule.span K (x '' {i | (i : ℕ) < k}))
      (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) ∧
    IsInvariant L (Submodule.span K (x '' {i | (i : ℕ) < k})) ∧
    IsInvariant L (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) := by
  have hinv : ∀ P : Fin n → Prop, (∀ i j, ¬ P i → P j → Ã i j = 0) →
      IsInvariant L (Submodule.span K (x '' {i | P i})) := by
    intro P hP
    have hle : Submodule.span K (x '' {i | P i}) ≤
        (Submodule.span K (x '' {i | P i})).comap L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change L (x j) ∈ Submodule.span K (x '' {i | P i})
      rw [hÃ j]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : P i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hP i j hi hj, zero_smul]
        exact Submodule.zero_mem _
    exact hle
  refine ⟨hx.1.isCompl_span_image hx.2 ?_, hinv _ fun i j hi hj => h₂₁ i j (not_lt.mp hi) hj,
    hinv _ fun i j hi hj => h₁₂ i j (not_le.mp hi) hj⟩
  have : {i : Fin n | k ≤ (i : ℕ)} = {i : Fin n | (i : ℕ) < k}ᶜ := by
    ext i
    simp
  rw [this]
  exact isCompl_compl

/-- `l04:thm:distinct` For distinct eigenvalues `λ₁, …, λ_k` and `xᵢ ∈ E_{λᵢ}`,
`x₁ + ⋯ + x_k = 0` forces every `xᵢ = 0`; eigenvectors for distinct eigenvalues are linearly
independent. -/
theorem distinct_eigenvalues (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (lam : Fin k → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) :
    (∀ x : Fin k → Fin n → ℂ,
      (∀ i, x i ∈ LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) →
      ∑ i, x i = 0 → ∀ i, x i = 0) ∧
    ∀ x : Fin k → Fin n → ℂ, (∀ i, x i ≠ 0 ∧ A *ᵥ x i = lam i • x i) →
      LinearIndependent ℂ x := by
  -- `hσ` is implied by `hx` in the second part and unused in the first
  have _ := hσ
  refine ⟨fun x hx hsum i => ?_, fun x hx => ?_⟩
  · have h := (Module.End.eigenspaces_iSupIndep A.mulVecLin).comp hlam
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp h Finset.univ x
      (fun j _ => ?_) hsum i (Finset.mem_univ i)
    have := hx j
    simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero] at this
    simpa [Module.End.mem_eigenspace_iff] using this
  · exact Module.End.eigenvectors_linearIndependent' A.mulVecLin lam hlam x
      fun i => ⟨by simpa [Module.End.mem_eigenspace_iff] using (hx i).2, (hx i).1⟩

/-- `l04:cor:eigbasis` If `A` has `n` distinct eigenvalues, any choice of one eigenvector per
eigenvalue is a basis of `ℂⁿ`. -/
@[blueprint "thm:eigenbasis-of-distinct"
  (title := "An eigenbasis from distinct eigenvalues")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have $n$ distinct eigenvalues $\lambda_0,
    \dots, \lambda_{n-1}$, and let $x_0, \dots, x_{n-1}$ be nonzero vectors with $A x_i =
    \lambda_i x_i$. Then $x_0, \dots, x_{n-1}$ are linearly independent and span $\mathbb{C}^n$:
    they form a basis of $\mathbb{C}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~4.1.
  -/)
  (proof := /-- Eigenvectors for distinct eigenvalues are linearly independent (Theorem~4.3), and
    $n$ linearly independent vectors in the $n$-dimensional space $\mathbb{C}^n$ span it. -/)]
theorem eigenbasis_of_distinct (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) (x : Fin n → Fin n → ℂ)
    (hx0 : ∀ i, x i ≠ 0)
    (hAx : ∀ i, A *ᵥ x i = lam i • x i) :
    LinearIndependent ℂ x ∧ Submodule.span ℂ (Set.range x) = ⊤ := by
  -- `hσ` is implied by `hAx`
  have _ := hσ
  have hli : LinearIndependent ℂ x :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin lam hlam x
      fun i => ⟨by simpa [Module.End.mem_eigenspace_iff] using hAx i, hx0 i⟩
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩

/-- Helper (no book label, l04:thm:diag): `A [x₁ ⋯ xₙ] = [x₁ ⋯ xₙ] diag(λ)` when
`A xⱼ = λⱼ xⱼ`. -/
theorem mul_cols_eq_cols_mul_diagonal {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (x : Fin n → Fin n → K) (lam : Fin n → K) (hx : ∀ i, A *ᵥ x i = lam i • x i) :
    A * (Matrix.of fun r j => x j r) = (Matrix.of fun r j => x j r) * diagonal lam := by
  ext r j
  rw [mul_diagonal, Matrix.mul_apply]
  have := congrFun (hx j) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [of_apply, this, mul_comm]

/-- `l04:thm:diag` If `x₁, …, xₙ` are linearly independent eigenvectors with eigenvalues
`λ₁, …, λₙ` and `M = [x₁ ⋯ xₙ]`, then `M` is invertible, `A = MΛM⁻¹` and `M⁻¹AM = Λ =
diag(λ₁, …, λₙ)`. Conversely, if `A = MΛM⁻¹` with `M` invertible and `Λ` diagonal, the columns of
`M` are `n` linearly independent eigenvectors with the diagonal entries of `Λ` as eigenvalues. -/
private theorem diagonalization (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ (x : Fin n → Fin n → ℂ) (lam : Fin n → ℂ), LinearIndependent ℂ x →
      (∀ i, A *ᵥ x i = lam i • x i) →
      IsUnit (Matrix.of fun r j => x j r).det ∧
      A = (Matrix.of fun r j => x j r) * diagonal lam * (Matrix.of fun r j => x j r)⁻¹ ∧
      (Matrix.of fun r j => x j r)⁻¹ * A * (Matrix.of fun r j => x j r) = diagonal lam) ∧
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit M.det →
      A = M * diagonal d * M⁻¹ →
      LinearIndependent ℂ (fun j r => M r j) ∧
      ∀ j, (fun r => M r j) ≠ 0 ∧ A *ᵥ (fun r => M r j) = d j • (fun r => M r j) := by
  refine ⟨fun x lam hli hx => ?_, fun M d hM hA => ?_⟩
  · set M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r j => x j r with hMdef
    have hU : IsUnit M := linearIndependent_col_iff_isUnit.mp hli
    have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hU
    have hAM := mul_cols_eq_cols_mul_diagonal A x lam hx
    rw [← hMdef] at hAM
    refine ⟨hdet, ?_, ?_⟩
    · rw [← hAM, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    · rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  · have hU : IsUnit M := (isUnit_iff_isUnit_det M).mpr hM
    have hli : LinearIndependent ℂ (fun j r => M r j) := linearIndependent_col_iff_isUnit.mpr hU
    have hAM : A * M = M * diagonal d := by
      rw [hA, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
    refine ⟨hli, fun j => ⟨hli.ne_zero j, ?_⟩⟩
    ext r
    have := congrFun (congrFun hAM r) j
    rw [mul_diagonal, Matrix.mul_apply] at this
    simpa [mulVec, dotProduct, mul_comm] using this

/-- Helper (no book label, l04:thm:multbound): the eigenspace `𝒩(A - μI)` is Mathlib's eigenspace
of `x ↦ Ax`. -/
theorem ker_sub_smul_one_eq_eigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin =
      Module.End.eigenspace A.mulVecLin μ := by
  rw [Module.End.eigenspace_def]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp

/-- `l04:thm:multbound` For every eigenvalue, `1 ≤ rᵢ ≤ mᵢ`. -/
theorem mult_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ μ ∈ spectrum ℂ A, 1 ≤ geoMult A μ ∧ geoMult A μ ≤ algMult A μ := by
  intro μ hμ
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hmem : v ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [Algebra.algebraMap_eq_smul_one, sub_mulVec] at hv
      rw [sub_mulVec, ← neg_sub, hv, neg_zero]
    unfold geoMult
    rw [Nat.one_le_iff_ne_zero]
    intro h
    rw [Submodule.finrank_eq_zero] at h
    rw [h] at hmem
    exact hv0 ((Submodule.mem_bot ℂ).mp hmem)
  · unfold geoMult algMult
    rw [ker_sub_smul_one_eq_eigenspace, ← Matrix.charpoly_mulVecLin]
    exact LinearMap.finrank_eigenspace_le _ μ

/-- Helper (no book label, l04:thm:spectral): an eigenvalue with a nonzero eigenvector lies in the
spectrum. -/
theorem mem_spectrum_of_mulVec_eq_smul {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    {x : Fin n → K} {μ : K} (hx : x ≠ 0) (h : A *ᵥ x = μ • x) : μ ∈ spectrum K A := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hx
  have h0 : (algebraMap K (Matrix (Fin n) (Fin n) K) μ - A) *ᵥ x = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  calc x = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) K) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hu, h0, mulVec_zero]

/-- Helper (no book label, l04:thm:diagcrit): the algebraic multiplicities of the distinct
eigenvalues add up to `n`. -/
theorem sum_algMult_eq (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∑ i, algMult A (lam i) = n := by
  classical
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hroots : A.charpoly.roots.toFinset = Finset.univ.image lam := by
    ext μ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← hσ, Finset.mem_image]
    simp
  have hcard : A.charpoly.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc ∑ i, algMult A (lam i) = A.charpoly.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq, hroots, Finset.sum_image hlam.injOn]
        simp [algMult, Polynomial.count_roots]
    _ = n := hcard

/-- `l04:thm:diagcrit` `A` is diagonalizable iff `rᵢ = mᵢ` for every eigenvalue, iff the
geometric multiplicities add up to `n`.
DECISION: diagonalizable = `IsDiagonalizable` (`A = MΛM⁻¹`, book prose after
`l04:thm:diag`); the distinct eigenvalues are an injective `lam : Fin s → ℂ` with range
`σ(A)`. -/
@[blueprint "thm:diagonalizable-iff"
  (title := "Diagonalizability criterion")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ and let $\lambda_0, \dots, \lambda_{s-1}$
    be its distinct eigenvalues, each listed once, with geometric multiplicities $r_i$
    (\cref{def:geoMult}) and algebraic multiplicities $m_i$ (\cref{def:algMult}). Then $A$ is
    diagonalizable (\cref{def:isDiagonalizable}) if and only if $r_i = m_i$ for every $i$, and $A$
    is diagonalizable if and only if
    \[
    r_0 + r_1 + \dots + r_{s-1} = n .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.6.
  -/)
  (proof := /-- Since $\chi_A$ splits over $\mathbb{C}$, $\sum_i m_i = n$, and $r_i \le m_i$
    (Theorem~4.5), so $r_i = m_i$ for all $i$ exactly when $\sum_i r_i = n$. If $A = M\Lambda
    M^{-1}$, the columns of $M$ are $n$ independent eigenvectors and at most $r_i$ of them lie in
    $\mathcal{N}(A - \lambda_i I)$, so $n \le \sum_i r_i$. Conversely, bases of the eigenspaces
    together give $\sum_i r_i = n$ eigenvectors, independent by Theorem~4.3, and Theorem~4.4
    diagonalizes $A$ with them. -/)]
theorem diagonalizable_iff (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (IsDiagonalizable A ↔ ∀ i, geoMult A (lam i) = algMult A (lam i)) ∧
    (IsDiagonalizable A ↔ ∑ i, geoMult A (lam i) = n) := by
  classical
  have halg := sum_algMult_eq A lam hlam hσ
  have hmem : ∀ i, lam i ∈ spectrum ℂ A := fun i => hσ ▸ ⟨i, rfl⟩
  have hle : ∀ i, geoMult A (lam i) ≤ algMult A (lam i) := fun i =>
    (mult_bound A (lam i) (hmem i)).2
  have hsumle : ∑ i, geoMult A (lam i) ≤ n := (Finset.sum_le_sum fun i _ => hle i).trans halg.le
  have h12 : (∀ i, geoMult A (lam i) = algMult A (lam i)) ↔ ∑ i, geoMult A (lam i) = n := by
    constructor
    · intro h
      rw [Finset.sum_congr rfl fun i _ => h i]
      exact halg
    · intro h i
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp (h.trans halg.symm) i
        (Finset.mem_univ i)
  have key : IsDiagonalizable A ↔ ∑ i, geoMult A (lam i) = n := by
    constructor
    · rintro ⟨M, d, hM, hAeq⟩
      obtain ⟨hli, heig⟩ := (diagonalization A).2 M d hM hAeq
      have hd : ∀ j, ∃ i, lam i = d j := fun j => by
        have := mem_spectrum_of_mulVec_eq_smul A (heig j).1 (heig j).2
        rw [← hσ] at this
        exact this
      choose σ hσj using hd
      have hfib : ∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ geoMult A (lam i) := by
        intro i
        set E := LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
        let f : {j // σ j = i} → E := fun j => ⟨fun r => M r j, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
            (heig j).2, ← hσj j, j.2, sub_self]⟩
        have hf : LinearIndependent ℂ f := by
          apply LinearIndependent.of_comp E.subtype
          exact hli.comp _ Subtype.val_injective
        have := hf.fintype_card_le_finrank
        rw [Fintype.card_subtype] at this
        exact this
      refine le_antisymm hsumle ?_
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = ∑ i, (Finset.univ.filter fun j => σ j = i).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
        _ ≤ _ := Finset.sum_le_sum fun i _ => hfib i
    · intro h
      let E : Fin s → Submodule ℂ (Fin n → ℂ) := fun i =>
        LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
      let g : Fin s → ℕ := fun i => geoMult A (lam i)
      let bas : ∀ i, Module.Basis (Fin (g i)) ℂ (E i) := fun i =>
        Module.finBasisOfFinrankEq ℂ (E i) rfl
      let v : (Σ i, Fin (g i)) → Fin n → ℂ := fun p => (bas p.1 p.2 : Fin n → ℂ)
      have hvE : ∀ p, v p ∈ E p.1 := fun p => (bas p.1 p.2).2
      have hveig : ∀ p, A *ᵥ v p = lam p.1 • v p := fun p => by
        have := hvE p
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
          sub_eq_zero] at this
        exact this
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc p
        rw [Fintype.sum_sigma] at hc
        have hx := (distinct_eigenvalues A lam hlam hmem).1
          (fun i => ∑ k, c ⟨i, k⟩ • v ⟨i, k⟩)
          (fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hvE ⟨i, k⟩)) hc
        have hb := (bas p.1).linearIndependent
        rw [Fintype.linearIndependent_iff] at hb
        refine hb (fun k => c ⟨p.1, k⟩) ?_ p.2
        apply Subtype.ext
        simpa [Submodule.coe_sum, v] using hx p.1
      have hcard : Fintype.card (Σ i, Fin (g i)) = n := by
        rw [Fintype.card_sigma]
        simpa using h
      let e : Fin n ≃ Σ i, Fin (g i) := (Fintype.equivFinOfCardEq hcard).symm
      obtain ⟨hdet, hA, -⟩ := (diagonalization A).1 (v ∘ e)
        (fun j => lam (e j).1) (hli.comp e e.injective) (fun j => hveig (e j))
      exact ⟨_, _, hdet, hA⟩
  exact ⟨key.trans h12.symm, key⟩

/-- Helper (no book label, l04:pro:sympart): `xᵀQᵀx = xᵀQx`. -/
theorem dotProduct_transpose_mulVec_eq {K : Type*} [CommRing K] (Q : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- `l04:pro:sympart` `Q = Q_S + Q_A` uniquely with `Q_S` symmetric and `Q_A` antisymmetric, namely
`Q_S = ½(Q + Qᵀ)`, `Q_A = ½(Q - Qᵀ)`, and `xᵀQx = xᵀQ_Sx`. -/
private theorem symmetric_part (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      P.1ᵀ = P.1 ∧ P.2ᵀ = -P.2 ∧ Q = P.1 + P.2) ∧
    ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) ∧
    ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) ∧
    Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) ∧
    ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  have hS : ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) := by
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hA : ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) := by
    rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  have hsum : Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  refine ⟨⟨((1 / 2 : ℝ) • (Q + Qᵀ), (1 / 2 : ℝ) • (Q - Qᵀ)), ⟨hS, hA, hsum⟩, ?_⟩, hS, hA, hsum,
    fun x => ?_⟩
  · rintro ⟨S, N⟩ ⟨h1, h2, h3⟩
    have hT : Qᵀ = S - N := by
      rw [h3, transpose_add]
      simp only at h1 h2
      rw [h1, h2, sub_eq_add_neg]
    simp only at h3
    rw [hT, h3]
    ext i j
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
  · rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_transpose_mulVec_eq,
      smul_eq_mul]
    ring

/-! ## From `Foundations/JordanForm.lean` -/

/-- Dictionary entry `IsJordanChain` (book l04:def:geneig; module `Foundations/JordanForm`): the
list `x₁, …, x_k` (indexed `0, …, k-1`) is a Jordan chain of length `k ≥ 1` for `μ`: `x₁ ≠ 0`, `(A -
μI)x₁ = 0` and `(A - μI)x_j = x_{j-1}` for `j = 2, …, k`. -/
@[blueprint "def:isJordanChain"
  (title := "Jordan chain")
  (statement := /-- Let $K$ be a commutative ring, $A \in K^{n\times n}$ and $\mu \in K$. A list
    of vectors $x_0, x_1, \dots, x_{k-1} \in K^n$ is a \emph{Jordan chain} of length $k$ for $\mu$
    if $k \ge 1$, $x_0 \ne 0$, and
    \[
    (A - \mu I) x_0 = 0, \qquad (A - \mu I) x_j = x_{j-1} \quad (j = 1, \dots, k-1),
    \]
    equivalently $A x_0 = \mu x_0$ and $A x_j = \mu x_j + x_{j-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~4.4.
  -/)]
def IsJordanChain {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ}
    (x : Fin k → Fin n → K) : Prop :=
  0 < k ∧
  (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x i = 0) ∧
  ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x j = x i

/-! ## The chapter 4 results, one theorem per part

Each theorem below is one part of one of George's results, stated as he states it; most are proved
from the statements above. -/

-- Invariant subspace: a basis extending one of it is invertible
/-- If `M` is `A`-invariant of dimension `k` and `x₀, …, xₙ₋₁` is a basis whose first `k`
vectors lie in `M`, the matrix `T = [x₀ ⋯ xₙ₋₁]` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.1. -/
@[blueprint "thm:block-triangular-isUnit"
  (title := "The basis matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $K$ be a field, $A \in K^{n\times n}$, and let $M \subseteq K^n$ be an
    $A$-invariant subspace (\cref{def:isInvariant}) of dimension $k$. Let $x_0, \dots, x_{n-1}$ be
    a basis of $K^n$ whose first $k$ vectors $x_0, \dots, x_{k-1}$ lie in $M$, and let $T = [x_0
    \;\cdots\; x_{n-1}]$. Then $T$ is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.1.
  -/)
  (proof := /-- The columns $x_0, \dots, x_{n-1}$ of $T$ are linearly independent, so $T$ is
    invertible. -/)]
theorem block_triangular_isUnit {n : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (M : Submodule K (Fin n → K))
    (hM : IsInvariant A.mulVecLin M)
    (hk : Module.finrank K M = k)
    (x : Fin n → Fin n → K)
    (hx : LinearIndependent K x)
    (hspan : Submodule.span K (Set.range x) = ⊤)
    (hxM : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M) :
    IsUnit (Matrix.of fun r j => x j r).det :=
  ((block_triangular A).1 k M hM hk x hx hspan hxM).1

-- Invariant subspaces give block triangular form
/-- If `M` is `A`-invariant of dimension `k` and `x₀, …, xₙ₋₁` is a basis whose first `k`
vectors lie in `M`, then `T⁻¹AT` is block upper triangular, `T = [x₀ ⋯ xₙ₋₁]`: its lower-left
`(n - k) × k` block is zero.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.1. -/
@[blueprint "thm:block-triangular-of-isInvariant"
  (title := "Invariant subspaces give block triangular form")
  (statement := /-- Let $K$ be a field, $A \in K^{n\times n}$, and let $M \subseteq K^n$ be an
    $A$-invariant subspace (\cref{def:isInvariant}) of dimension $k$. Let $x_0, \dots, x_{n-1}$ be
    a basis of $K^n$ whose first $k$ vectors $x_0, \dots, x_{k-1}$ lie in $M$, and let $T = [x_0
    \;\cdots\; x_{n-1}]$. Then $T^{-1}AT$ is block upper triangular,
    \[
    T^{-1} A T = \begin{bmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{bmatrix},
    \qquad A_{11} \in K^{k\times k},
    \]
    that is, $(T^{-1}AT)_{ij} = 0$ whenever $i \ge k$ and $j < k$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.1.
  -/)
  (proof := /-- The vectors $x_0, \dots, x_{k-1}$ are independent, lie in $M$ and number $\dim M$,
    so they span $M$. Column $j$ of $T(T^{-1}AT) = AT$ reads $A x_j = \sum_i (T^{-1}AT)_{ij} x_i$.
    For $j < k$, $A x_j \in M$ is a combination of $x_0, \dots, x_{k-1}$ alone, so by independence
    the coefficients with $i \ge k$ vanish. -/)]
theorem block_triangular_of_isInvariant {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (M : Submodule K (Fin n → K))
    (hM : IsInvariant A.mulVecLin M)
    (hk : Module.finrank K M = k)
    (x : Fin n → Fin n → K)
    (hx : LinearIndependent K x)
    (hspan : Submodule.span K (Set.range x) = ⊤)
    (hxM : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M) :
    ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k →
      ((Matrix.of fun r j => x j r)⁻¹ * A * Matrix.of fun r j => x j r) i j = 0 :=
  ((block_triangular A).1 k M hM hk x hx hspan hxM).2

-- Block triangular form gives an invariant subspace
/-- If `T` is invertible and `T⁻¹AT` has a zero lower-left `(n - k) × k` block, the span of the
first `k` columns of `T` is `A`-invariant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.1. -/
@[blueprint "thm:isInvariant-of-block-triangular"
  (title := "Block triangular form gives an invariant subspace")
  (statement := /-- Let $K$ be a field, $A \in K^{n\times n}$, and let $T \in K^{n\times n}$ be
    invertible with columns $t_0, \dots, t_{n-1}$. If $(T^{-1}AT)_{ij} = 0$ whenever $i \ge k$ and
    $j < k$, then $\operatorname{span}\{t_0, \dots, t_{k-1}\}$ is $A$-invariant.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.1.
  -/)
  (proof := /-- Column $j$ of $AT = T(T^{-1}AT)$ reads $A t_j = \sum_i (T^{-1}AT)_{ij} t_i$. For
    $j < k$ only the terms with $i < k$ survive, so $A t_j$ lies in the span; it suffices to check
    invariance on the spanning vectors. -/)]
theorem isInvariant_of_block_triangular {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (T : Matrix (Fin n) (Fin n) K)
    (hT : IsUnit T.det)
    (hzero : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (T⁻¹ * A * T) i j = 0) :
    IsInvariant A.mulVecLin
      (Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})) :=
  (block_triangular A).2 k T hT hzero

-- One invariant subspace: the lower-left block vanishes
/-- Let `X = M₁ ⊕ M₂` and let `x₀, …, xₙ₋₁` be a basis whose first `k` vectors lie in `M₁` and
the rest in `M₂`, with `Ã` the matrix of `L` in it. If `M₁` is `L`-invariant, the lower-left
block of `Ã` is zero.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:block-diagonal-lower-left"
  (title := "One invariant subspace: the lower-left block vanishes")
  (statement := /-- Let $X$ be an $n$-dimensional vector space over a field $K$, let $\mathcal A :
    X \to X$ be linear, and let $X = M_1 \oplus M_2$ with $\dim M_1 = k$. Let $x_0, \dots,
    x_{n-1}$ be a basis of $X$ with $x_i \in M_1$ for $i < k$ and $x_i \in M_2$ for $i \ge k$, and
    let $\tilde A$ be the matrix of $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij}
    x_i$. If $M_1$ is $\mathcal A$-invariant, then $\tilde A_{ij} = 0$ whenever $i \ge k$ and $j <
    k$: $\tilde A$ is block upper triangular.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- The independent vectors $x_0, \dots, x_{k-1}$ lie in $M_1$ and number $\dim M_1$,
    so they span $M_1$. For $j < k$, $\mathcal A x_j \in M_1$ is a combination of $x_0, \dots,
    x_{k-1}$ alone; comparing with $\sum_i \tilde A_{ij} x_i$, independence forces $\tilde A_{ij}
    = 0$ for $i \ge k$. -/)]
theorem block_diagonal_lower_left {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X)
    (hc : IsCompl M₁ M₂)
    (k : ℕ)
    (hk : Module.finrank K M₁ = k)
    (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁)
    (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (hM₁ : IsInvariant L M₁) :
    ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0 :=
  (block_diagonal hn L M₁ M₂ hc k hk x hx hx₁ hx₂ Ã hÃ).1 hM₁

-- Two complementary invariant subspaces: the upper-right block vanishes
/-- In the setting of `block_diagonal_lower_left`, if `M₁` and `M₂` are both `L`-invariant, the
upper-right block of `Ã` is zero as well, so `Ã` is block diagonal.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:block-diagonal-upper-right"
  (title := "Two invariant subspaces: the upper-right block vanishes")
  (statement := /-- Let $X$ be an $n$-dimensional vector space over a field $K$, let $\mathcal A :
    X \to X$ be linear, and let $X = M_1 \oplus M_2$ with $\dim M_1 = k$. Let $x_0, \dots,
    x_{n-1}$ be a basis of $X$ with $x_i \in M_1$ for $i < k$ and $x_i \in M_2$ for $i \ge k$, and
    let $\tilde A$ be the matrix of $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij}
    x_i$. If $M_1$ and $M_2$ are both $\mathcal A$-invariant, then also $\tilde A_{ij} = 0$
    whenever $i < k$ and $j \ge k$, so
    \[
    \tilde A = \begin{bmatrix} A_{11} & 0 \\ 0 & A_{22} \end{bmatrix}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- Since $\dim M_2 = n - k$, the independent vectors $x_k, \dots, x_{n-1}$ span
    $M_2$. For $j \ge k$, $\mathcal A x_j \in M_2$ is a combination of $x_k, \dots, x_{n-1}$
    alone, and independence forces $\tilde A_{ij} = 0$ for $i < k$. -/)]
theorem block_diagonal_upper_right {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X)
    (hc : IsCompl M₁ M₂)
    (k : ℕ)
    (hk : Module.finrank K M₁ = k)
    (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁)
    (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (hM₁ : IsInvariant L M₁)
    (hM₂ : IsInvariant L M₂) :
    ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0 :=
  ((block_diagonal hn L M₁ M₂ hc k hk x hx hx₁ hx₂ Ã hÃ).2 hM₁ hM₂).2.1

-- The first diagonal block is the matrix of the restriction to M₁
/-- In the setting of `block_diagonal_upper_right`, the first diagonal block of `Ã` is the
matrix of `L` restricted to `M₁` in the basis `x₀, …, x_{k-1}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:block-diagonal-restrict-first"
  (title := "The first diagonal block represents the restriction")
  (statement := /-- Let $X$ be an $n$-dimensional vector space over a field $K$, let $\mathcal A :
    X \to X$ be linear, and let $X = M_1 \oplus M_2$ with $\dim M_1 = k$. Let $x_0, \dots,
    x_{n-1}$ be a basis of $X$ with $x_i \in M_1$ for $i < k$ and $x_i \in M_2$ for $i \ge k$, and
    let $\tilde A$ be the matrix of $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij}
    x_i$. If $M_1$ and $M_2$ are both $\mathcal A$-invariant, then for $j < k$
    \[
    \mathcal A x_j = \sum_{i < k} \tilde A_{ij} x_i ,
    \]
    so the upper-left $k \times k$ block $A_{11}$ of $\tilde A$ is the matrix of the restriction
    $\mathcal A|_{M_1}$ in the basis $x_0, \dots, x_{k-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- By the lower-left part of the theorem, $\tilde A_{ij} = 0$ for $i \ge k$ and $j <
    k$, so these terms drop out of $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$. -/)]
theorem block_diagonal_restrict_first {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X)
    (hc : IsCompl M₁ M₂)
    (k : ℕ)
    (hk : Module.finrank K M₁ = k)
    (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁)
    (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (hM₁ : IsInvariant L M₁)
    (hM₂ : IsInvariant L M₂) :
    ∀ j : Fin n, (j : ℕ) < k →
      L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), Ã i j • x i :=
  ((block_diagonal hn L M₁ M₂ hc k hk x hx hx₁ hx₂ Ã hÃ).2 hM₁ hM₂).2.2.1

-- The second diagonal block is the matrix of the restriction to M₂
/-- In the setting of `block_diagonal_upper_right`, the second diagonal block of `Ã` is the
matrix of `L` restricted to `M₂` in the basis `x_k, …, xₙ₋₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:block-diagonal-restrict-second"
  (title := "The second diagonal block represents the restriction")
  (statement := /-- Let $X$ be an $n$-dimensional vector space over a field $K$, let $\mathcal A :
    X \to X$ be linear, and let $X = M_1 \oplus M_2$ with $\dim M_1 = k$. Let $x_0, \dots,
    x_{n-1}$ be a basis of $X$ with $x_i \in M_1$ for $i < k$ and $x_i \in M_2$ for $i \ge k$, and
    let $\tilde A$ be the matrix of $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij}
    x_i$. If $M_1$ and $M_2$ are both $\mathcal A$-invariant, then for $j \ge k$
    \[
    \mathcal A x_j = \sum_{i \ge k} \tilde A_{ij} x_i ,
    \]
    so the lower-right $(n-k) \times (n-k)$ block $A_{22}$ of $\tilde A$ is the matrix of the
    restriction $\mathcal A|_{M_2}$ in the basis $x_k, \dots, x_{n-1}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- By the upper-right part of the theorem, $\tilde A_{ij} = 0$ for $i < k$ and $j \ge
    k$, so these terms drop out of $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$. -/)]
theorem block_diagonal_restrict_second {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X)
    (hc : IsCompl M₁ M₂)
    (k : ℕ)
    (hk : Module.finrank K M₁ = k)
    (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁)
    (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (hM₁ : IsInvariant L M₁)
    (hM₂ : IsInvariant L M₂) :
    ∀ j : Fin n, k ≤ (j : ℕ) →
      L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), Ã i j • x i :=
  ((block_diagonal hn L M₁ M₂ hc k hk x hx hx₁ hx₂ Ã hÃ).2 hM₁ hM₂).2.2.2

-- A block diagonal matrix splits the space into complementary subspaces
/-- If `L` has a block diagonal matrix `Ã` in the basis `x₀, …, xₙ₋₁`, the spans of the first
`k` and of the last `n - k` basis vectors are complementary.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:isCompl-of-block-diagonal"
  (title := "A block diagonal matrix splits the space")
  (statement := /-- Let $X$ be a vector space over a field $K$, let $\mathcal A : X \to X$ be
    linear, let $x_0, \dots, x_{n-1}$ be a basis of $X$, and let $\tilde A$ be the matrix of
    $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$. Suppose $\tilde A$ is block
    diagonal: $\tilde A_{ij} = 0$ whenever $i \ge k > j$ or $i < k \le j$. Then
    \[
    X = \operatorname{span}\{x_0, \dots, x_{k-1}\}
      \oplus \operatorname{span}\{x_k, \dots, x_{n-1}\}.
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- The index sets $\{i < k\}$ and $\{i \ge k\}$ are complementary, and the spans of
    two complementary parts of a basis are complementary subspaces. -/)]
theorem isCompl_of_block_diagonal {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsCompl (Submodule.span K (x '' {i | (i : ℕ) < k}))
      (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) :=
  (block_diagonal_converse L k x hx Ã hÃ h₂₁ h₁₂).1

-- A block diagonal matrix: the first block's subspace is invariant
/-- If `L` has a block diagonal matrix `Ã` in the basis `x₀, …, xₙ₋₁`, the span of the first `k`
basis vectors is `L`-invariant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:isInvariant-first-of-block-diagonal"
  (title := "A block diagonal matrix: the first subspace is invariant")
  (statement := /-- Let $X$ be a vector space over a field $K$, let $\mathcal A : X \to X$ be
    linear, let $x_0, \dots, x_{n-1}$ be a basis of $X$, and let $\tilde A$ be the matrix of
    $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$. Suppose $\tilde A$ is block
    diagonal: $\tilde A_{ij} = 0$ whenever $i \ge k > j$ or $i < k \le j$. Then
    $\operatorname{span}\{x_0, \dots, x_{k-1}\}$ is $\mathcal A$-invariant.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- For $j < k$, $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$ and $\tilde A_{ij} = 0$
    for $i \ge k$, so $\mathcal A x_j$ lies in the span; it suffices to check invariance on the
    spanning vectors. -/)]
theorem isInvariant_first_of_block_diagonal {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsInvariant L (Submodule.span K (x '' {i | (i : ℕ) < k})) :=
  (block_diagonal_converse L k x hx Ã hÃ h₂₁ h₁₂).2.1

-- A block diagonal matrix: the second block's subspace is invariant
/-- If `L` has a block diagonal matrix `Ã` in the basis `x₀, …, xₙ₋₁`, the span of the last
`n - k` basis vectors is `L`-invariant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.2. -/
@[blueprint "thm:isInvariant-second-of-block-diagonal"
  (title := "A block diagonal matrix: the second subspace is invariant")
  (statement := /-- Let $X$ be a vector space over a field $K$, let $\mathcal A : X \to X$ be
    linear, let $x_0, \dots, x_{n-1}$ be a basis of $X$, and let $\tilde A$ be the matrix of
    $\mathcal A$ in it, $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$. Suppose $\tilde A$ is block
    diagonal: $\tilde A_{ij} = 0$ whenever $i \ge k > j$ or $i < k \le j$. Then
    $\operatorname{span}\{x_k, \dots, x_{n-1}\}$ is $\mathcal A$-invariant.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.2.
  -/)
  (proof := /-- For $j \ge k$, $\mathcal A x_j = \sum_i \tilde A_{ij} x_i$ and $\tilde A_{ij} = 0$
    for $i < k$, so $\mathcal A x_j$ lies in the span; it suffices to check invariance on the
    spanning vectors. -/)]
theorem isInvariant_second_of_block_diagonal {n : ℕ} {K X : Type*} [Field K] [AddCommGroup X]
    [Module K X] (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K)
    (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsInvariant L (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) :=
  (block_diagonal_converse L k x hx Ã hÃ h₂₁ h₁₂).2.2

-- Eigenvectors make the matrix of eigenvector columns invertible
/-- If `x₀, …, xₙ₋₁` are linearly independent eigenvectors of `A`, the matrix
`M = [x₀ ⋯ xₙ₋₁]` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:diagonalization-isUnit"
  (title := "The eigenvector matrix is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have linearly independent vectors $x_0,
    \dots, x_{n-1}$ with $A x_i = \lambda_i x_i$, and let $M = [x_0 \;\cdots\; x_{n-1}]$. Then $M$
    is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.4.
  -/)
  (proof := /-- The columns of $M$ are linearly independent, so $M$ is invertible. -/)]
theorem diagonalization_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (lam : Fin n → ℂ)
    (hx : LinearIndependent ℂ x)
    (hAx : ∀ i, A *ᵥ x i = lam i • x i) :
    IsUnit (Matrix.of fun r j => x j r).det :=
  ((diagonalization A).1 x lam hx hAx).1

-- Diagonalization: A = MΛM⁻¹
/-- If `x₀, …, xₙ₋₁` are linearly independent eigenvectors of `A` with eigenvalues
`λ₀, …, λₙ₋₁` and `M = [x₀ ⋯ xₙ₋₁]`, then `A = MΛM⁻¹` with `Λ = diag(λ₀, …, λₙ₋₁)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:eq-mul-diagonal-mul-inv"
  (title := "Diagonalization by eigenvectors")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have linearly independent vectors $x_0,
    \dots, x_{n-1}$ with $A x_i = \lambda_i x_i$, and let $M = [x_0 \;\cdots\; x_{n-1}]$. Then
    \[
    A = M \Lambda M^{-1}, \qquad \Lambda = \operatorname{Diag}(\lambda_0, \dots, \lambda_{n-1}).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.4.
  -/)
  (proof := /-- Read column by column, the equations $A x_j = \lambda_j x_j$ say $AM = M\Lambda$.
    Since $M$ is invertible, multiplying on the right by $M^{-1}$ gives $A = M \Lambda M^{-1}$.
    -/)]
theorem eq_mul_diagonal_mul_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (lam : Fin n → ℂ)
    (hx : LinearIndependent ℂ x)
    (hAx : ∀ i, A *ᵥ x i = lam i • x i) :
    A = (Matrix.of fun r j => x j r) * diagonal lam * (Matrix.of fun r j => x j r)⁻¹ :=
  ((diagonalization A).1 x lam hx hAx).2.1

-- Diagonalization: M⁻¹AM = Λ
/-- If `x₀, …, xₙ₋₁` are linearly independent eigenvectors of `A` with eigenvalues
`λ₀, …, λₙ₋₁` and `M = [x₀ ⋯ xₙ₋₁]`, then `M⁻¹AM = diag(λ₀, …, λₙ₋₁)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:inv-mul-mul-eq-diagonal"
  (title := "Diagonalization: the similar matrix is diagonal")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ have linearly independent vectors $x_0,
    \dots, x_{n-1}$ with $A x_i = \lambda_i x_i$, and let $M = [x_0 \;\cdots\; x_{n-1}]$. Then
    \[
    M^{-1} A M = \Lambda = \operatorname{Diag}(\lambda_0, \dots, \lambda_{n-1}).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.4.
  -/)
  (proof := /-- Read column by column, the equations $A x_j = \lambda_j x_j$ say $AM = M\Lambda$.
    Since $M$ is invertible, multiplying on the left by $M^{-1}$ gives $M^{-1}AM = \Lambda$. -/)]
theorem inv_mul_mul_eq_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (lam : Fin n → ℂ)
    (hx : LinearIndependent ℂ x)
    (hAx : ∀ i, A *ᵥ x i = lam i • x i) :
    (Matrix.of fun r j => x j r)⁻¹ * A * (Matrix.of fun r j => x j r) = diagonal lam :=
  ((diagonalization A).1 x lam hx hAx).2.2

-- Diagonalization converse: the columns of M are independent
/-- If `A = MΛM⁻¹` with `M` invertible and `Λ` diagonal, the columns of `M` are linearly
independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:linearIndependent-cols-of-eq-mul-diagonal-mul-inv"
  (title := "Diagonalization converse: the columns are independent")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and $A = M \Lambda
    M^{-1}$, where $\Lambda = \operatorname{Diag}(d_0, \dots, d_{n-1})$, and let $m_0, \dots,
    m_{n-1}$ be the columns of $M$. Then $m_0, \dots, m_{n-1}$ are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.4.
  -/)
  (proof := /-- The columns of an invertible matrix are linearly independent. -/)]
theorem linearIndependent_cols_of_eq_mul_diagonal_mul_inv {n : ℕ}
    (A M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hM : IsUnit M.det)
    (hA : A = M * diagonal d * M⁻¹) :
    LinearIndependent ℂ (fun j r => M r j) :=
  ((diagonalization A).2 M d hM hA).1

-- Diagonalization converse: the columns of M are eigenvectors
/-- If `A = MΛM⁻¹` with `M` invertible and `Λ = diag(d)`, each column of `M` is an eigenvector
of `A` with eigenvalue the corresponding diagonal entry of `Λ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.4. -/
@[blueprint "thm:col-eigenvector-of-eq-mul-diagonal-mul-inv"
  (title := "Diagonalization converse: the columns are eigenvectors")
  (statement := /-- Let $A, M \in \mathbb{C}^{n\times n}$ with $M$ invertible and $A = M \Lambda
    M^{-1}$, where $\Lambda = \operatorname{Diag}(d_0, \dots, d_{n-1})$, and let $m_0, \dots,
    m_{n-1}$ be the columns of $M$. Then each column is an eigenvector: $m_j \ne 0$ and $A m_j =
    d_j m_j$ for every $j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.4.
  -/)
  (proof := /-- Multiplying $A = M \Lambda M^{-1}$ on the right by $M$ gives $AM = M\Lambda$,
    whose $j$-th column reads $A m_j = d_j m_j$. The columns of an invertible matrix are nonzero.
    -/)]
theorem col_eigenvector_of_eq_mul_diagonal_mul_inv {n : ℕ}
    (A M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hM : IsUnit M.det)
    (hA : A = M * diagonal d * M⁻¹) :
    ∀ j, (fun r => M r j) ≠ 0 ∧ A *ᵥ (fun r => M r j) = d j • (fun r => M r j) :=
  ((diagonalization A).2 M d hM hA).2

-- Schur triangularization
/-- If `λ₀, …, λₙ₋₁` are the eigenvalues of `A` listed with repetition, in any order, there is
a unitary `U` with `UᴴAU` upper triangular with diagonal `λ₀, …, λₙ₋₁` in that order.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.7. -/
@[blueprint "thm:schur-triangularization-of-charpoly"
  (title := "Schur triangularization")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ and let $\lambda_0, \dots, \lambda_{n-1}$
    be its eigenvalues listed with repetition, in any order: $\chi_A(s) = \prod_i (s -
    \lambda_i)$. Then there is a unitary $U \in \mathbb{C}^{n\times n}$ ($U^H U = U U^H = I$) such
    that $U^H A U$ is upper triangular with diagonal $\lambda_0, \dots, \lambda_{n-1}$ in that
    order: $(U^H A U)_{ij} = 0$ for $j < i$ and $(U^H A U)_{ii} = \lambda_i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.7.
  -/)
  (proof := /-- Induction on $n$. Since $\lambda_0$ is a root of $\chi_A$, it has a unit
    eigenvector, which extends to an orthonormal basis; for the unitary $W$ with these columns,
    $W^H A W$ has first column $(\lambda_0, 0, \dots, 0)^T$, and its lower-right block $A'$ has
    $\chi_{A'}(s) = \prod_{i \ge 1} (s - \lambda_i)$. The induction hypothesis gives a unitary
    $U'$ for $A'$, and $U = W \operatorname{Diag}(1, U')$ works. -/)]
theorem schur_triangularization_of_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (lam : Fin n → ℂ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U ∈ unitaryGroup (Fin n) ℂ,
      (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i := by
  obtain ⟨U, hU, htri, hdiag⟩ := schur_triangularization_of_charpoly_eq_prod A lam hlam
  exact ⟨U, hU, fun i j hij => htri hij, hdiag⟩

-- Real Schur triangularization
/-- If a real matrix `A` has only real eigenvalues `λ₀, …, λₙ₋₁` (listed with repetition, in
any order), there is an orthogonal `U` with `UᵀAU` upper triangular with diagonal
`λ₀, …, λₙ₋₁` in that order.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 4.7. -/
@[blueprint "thm:schur-triangularization-of-charpoly-real"
  (title := "Real Schur triangularization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ have only real eigenvalues $\lambda_0,
    \dots, \lambda_{n-1}$, listed with repetition in any order: $\chi_A(s) = \prod_i (s -
    \lambda_i)$ with $\lambda_i \in \mathbb{R}$. Then there is an orthogonal $U \in
    \mathbb{R}^{n\times n}$ ($U^T U = U U^T = I$) such that $U^T A U$ is upper triangular with
    diagonal $\lambda_0, \dots, \lambda_{n-1}$ in that order.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.7.
  -/)
  (proof := /-- The inductive construction of the complex case works verbatim over $\mathbb{R}$: a
    real root of $\chi_A$ has a real unit eigenvector, which extends to a real orthonormal basis.
    Over $\mathbb{R}$ the conjugate transpose is the transpose, so the unitary matrix produced is
    orthogonal. -/)]
theorem schur_triangularization_of_charpoly_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U ∈ orthogonalGroup (Fin n) ℝ,
      (∀ i j, j < i → (Uᵀ * A * U) i j = 0) ∧ ∀ i, (Uᵀ * A * U) i i = lam i := by
  obtain ⟨U, hU, htri, hdiag⟩ := schur_triangularization_of_charpoly_eq_prod A lam hlam
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at htri hdiag
  exact ⟨U, hU, fun i j hij => htri hij, hdiag⟩

-- Symmetric plus antisymmetric: the split is unique
/-- If `Q = Q_S + Q_A` with `Q_S` symmetric and `Q_A` antisymmetric, then
`Q_S = ½(Q + Qᵀ)` and `Q_A = ½(Q - Qᵀ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "thm:eq-symmetric-part-of-eq-add"
  (title := "The symmetric-antisymmetric split is unique")
  (statement := /-- Let $Q \in \mathbb{R}^{n\times n}$ and suppose $Q = Q_S + Q_A$ with $Q_S^T =
    Q_S$ and $Q_A^T = -Q_A$. Then
    \[
    Q_S = \tfrac12 (Q + Q^T), \qquad Q_A = \tfrac12 (Q - Q^T).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.2.
  -/)
  (proof := /-- Transposing $Q = Q_S + Q_A$ gives $Q^T = Q_S - Q_A$; adding and subtracting the
    two equations gives the formulas. -/)]
theorem eq_symmetric_part_of_eq_add {n : ℕ} (Q QS QA : Matrix (Fin n) (Fin n) ℝ)
    (hQS : QSᵀ = QS)
    (hQA : QAᵀ = -QA)
    (hQ : Q = QS + QA) :
    QS = (1 / 2 : ℝ) • (Q + Qᵀ) ∧ QA = (1 / 2 : ℝ) • (Q - Qᵀ) := by
  have h := symmetric_part Q
  obtain ⟨P, -, huniq⟩ := h.1
  have h₁ := huniq (QS, QA) ⟨hQS, hQA, hQ⟩
  have h₂ := huniq ((1 / 2 : ℝ) • (Q + Qᵀ), (1 / 2 : ℝ) • (Q - Qᵀ)) ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  exact Prod.ext_iff.mp (h₁.trans h₂.symm)

-- The symmetric part is symmetric
/-- `Q_S = ½(Q + Qᵀ)` is symmetric.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "thm:transpose-symmetric-part"
  (title := "The symmetric part is symmetric")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{n\times n}$, the matrix $Q_S = \tfrac12 (Q + Q^T)$ is
    symmetric: $Q_S^T = Q_S$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.2.
  -/)
  (proof := /-- $(Q + Q^T)^T = Q^T + Q$. -/)]
theorem transpose_symmetric_part {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) :=
  (symmetric_part Q).2.1

-- The antisymmetric part is antisymmetric
/-- `Q_A = ½(Q - Qᵀ)` is antisymmetric.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "thm:transpose-antisymmetric-part"
  (title := "The antisymmetric part is antisymmetric")
  (latexEnv := "lemma")
  (statement := /-- For $Q \in \mathbb{R}^{n\times n}$, the matrix $Q_A = \tfrac12 (Q - Q^T)$ is
    antisymmetric: $Q_A^T = -Q_A$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.2.
  -/)
  (proof := /-- $(Q - Q^T)^T = Q^T - Q = -(Q - Q^T)$. -/)]
theorem transpose_antisymmetric_part {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) :=
  (symmetric_part Q).2.2.1

-- A matrix is its symmetric part plus its antisymmetric part
/-- `Q = ½(Q + Qᵀ) + ½(Q - Qᵀ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "thm:eq-symmetric-part-add-antisymmetric-part"
  (title := "Symmetric plus antisymmetric part")
  (latexEnv := "lemma")
  (statement := /-- Every $Q \in \mathbb{R}^{n\times n}$ is the sum of its symmetric and
    antisymmetric parts:
    \[
    Q = \tfrac12 (Q + Q^T) + \tfrac12 (Q - Q^T).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.2.
  -/)
  (proof := /-- Entrywise, $\tfrac12 (q_{ij} + q_{ji}) + \tfrac12 (q_{ij} - q_{ji}) = q_{ij}$. -/)]
theorem eq_symmetric_part_add_antisymmetric_part {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) :=
  (symmetric_part Q).2.2.2.1

-- A quadratic form only sees the symmetric part
/-- `xᵀQx = xᵀQ_Sx` with `Q_S = ½(Q + Qᵀ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 4.2. -/
@[blueprint "thm:quadratic-form-eq-symmetric-part"
  (title := "A quadratic form only sees the symmetric part")
  (statement := /-- For $Q \in \mathbb{R}^{n\times n}$ and every $x \in \mathbb{R}^n$,
    \[
    x^T Q x = x^T Q_S x, \qquad Q_S = \tfrac12 (Q + Q^T).
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~4.2.
  -/)
  (proof := /-- $x^T Q_S x = \tfrac12 (x^T Q x + x^T Q^T x)$, and $x^T Q^T x = x^T Q x$ because a
    scalar equals its own transpose. -/)]
theorem quadratic_form_eq_symmetric_part {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) :=
  (symmetric_part Q).2.2.2.2 x

-- A Jordan chain is linearly independent
/-- A Jordan chain `x₀, …, x_{k-1}` of `A` for `μ` is linearly independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "thm:isJordanChain-linearIndependent"
  (title := "A Jordan chain is linearly independent")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$, $\mu \in \mathbb{C}$, and let $x_0, \dots,
    x_{k-1}$ be a Jordan chain of $A$ for $\mu$ (\cref{def:isJordanChain}). Then $x_0, \dots,
    x_{k-1}$ are linearly independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~4.3.
  -/)
  (proof := /-- Let $N = A - \mu I$, so $N x_0 = 0$, $N x_j = x_{j-1}$ and hence $N^j x_j = x_0$.
    By induction on $k$, the vectors $x_0, \dots, x_{k-2}$ are independent and lie in
    $\mathcal{N}(N^{k-1})$; if $x_{k-1}$ were in their span, then $x_0 = N^{k-1} x_{k-1} = 0$, a
    contradiction. -/)]
theorem IsJordanChain.linearIndependent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {k : ℕ}
    {x : Fin k → Fin n → ℂ}
    (hx : IsJordanChain A μ x) :
    LinearIndependent ℂ x :=
  Module.End.linearIndependent_of_chain (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin x
    hx.2.1 hx.2.2

-- The span of a Jordan chain is invariant
/-- The span of a Jordan chain of `A` is `A`-invariant.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "thm:isJordanChain-isInvariant-span"
  (title := "The span of a Jordan chain is invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$, $\mu \in \mathbb{C}$, and let $x_0, \dots,
    x_{k-1}$ be a Jordan chain of $A$ for $\mu$ (\cref{def:isJordanChain}). Then
    $\operatorname{span}\{x_0, \dots, x_{k-1}\}$ is $A$-invariant.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~4.3.
  -/)
  (proof := /-- Each $A x_j = \mu x_j + (A - \mu I) x_j$, and $(A - \mu I) x_j$ is $0$ (for $j =
    0$) or $x_{j-1}$, so $A x_j$ lies in the span; it suffices to check invariance on the spanning
    vectors. -/)]
theorem IsJordanChain.isInvariant_span {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {k : ℕ}
    {x : Fin k → Fin n → ℂ}
    (hx : IsJordanChain A μ x) :
    IsInvariant A.mulVecLin (Submodule.span ℂ (Set.range x)) := by
  refine (Submodule.span_le (p := (Submodule.span ℂ (Set.range x)).comap A.mulVecLin)).2 ?_
  rintro _ ⟨j, rfl⟩
  -- column `j` of `A[x₀ ⋯ x_{k-1}] = [x₀ ⋯ x_{k-1}] J_k(μ)`
  have hcol : A *ᵥ x j = ∑ l, jordanBlock k μ l j • x l := by
    ext r
    have := congrFun₂ (mul_eq_mul_jordanBlock_of_chain A μ x (fun i hi => (hx.2.1 i hi).2)
      hx.2.2) r j
    simpa [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
  change A *ᵥ x j ∈ Submodule.span ℂ (Set.range x)
  rw [hcol]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

-- On a Jordan chain, A acts as a Jordan block
/-- For a Jordan chain `x₀, …, x_{k-1}` of `A` for `μ`, `A[x₀ ⋯ x_{k-1}] = [x₀ ⋯ x_{k-1}] J_k(μ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 4.3. -/
@[blueprint "thm:isJordanChain-mul-eq-mul-jordanBlock"
  (title := "On a Jordan chain, A acts as a Jordan block")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$, $\mu \in \mathbb{C}$, and let $x_0, \dots,
    x_{k-1}$ be a Jordan chain of $A$ for $\mu$ (\cref{def:isJordanChain}). Then
    \[
    A \,[x_0 \;\cdots\; x_{k-1}] = [x_0 \;\cdots\; x_{k-1}]\, J_k(\mu),
    \]
    where $J_k(\mu)$ is the $k \times k$ Jordan block (\cref{def:jordanBlock}), with $\mu$ on the
    diagonal and ones on the superdiagonal.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~4.3.
  -/)
  (proof := /-- Column $j$ of the right side is $\mu x_j + x_{j-1}$ (just $\mu x_0$ for $j = 0$),
    and by the chain relations this is $A x_j = \mu x_j + (A - \mu I) x_j$. -/)]
theorem IsJordanChain.mul_eq_mul_jordanBlock {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    {k : ℕ} {x : Fin k → Fin n → ℂ}
    (hx : IsJordanChain A μ x) :
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ :=
  mul_eq_mul_jordanBlock_of_chain A μ x (fun i hi => (hx.2.1 i hi).2) hx.2.2

-- A Hermitian matrix is diagonalizable
/-- A Hermitian matrix over `ℝ` or `ℂ` (a symmetric one over `ℝ`) is diagonalizable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Theorem 4.11. -/
@[blueprint "thm:isHermitian-isDiagonalizable"
  (title := "Hermitian matrices are diagonalizable")
  (statement := /-- Every Hermitian $A \in \mathbb{K}^{n \times n}$, $\mathbb{K} = \mathbb{R}$
    or $\mathbb{C}$, is diagonalizable (\cref{def:isDiagonalizable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.11.
  -/)
  (proof := /-- The spectral theorem gives $A = U \Lambda U^*$ with $U$ unitary, so
    $U^{-1} = U^*$. -/)]
theorem isDiagonalizable_of_isHermitian {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜}
    (hA : A.IsHermitian) : IsDiagonalizable A := by
  set U : Matrix (Fin n) (Fin n) 𝕜 := ↑hA.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  refine ⟨U, RCLike.ofReal ∘ hA.eigenvalues, Matrix.isUnit_det_of_left_inverse hU, ?_⟩
  rw [Matrix.inv_eq_left_inv hU]
  exact hA.spectral_theorem

/-! ## The Jordan form: chains and multiplicities

`Matrix.jordan_form` gives a Jordan form `T A T⁻¹ = J`; the results below hold for every Jordan
form of `A`. Part (iii) of the book's theorem is `Matrix.card_jordanBlocks_ge_add_rank_pow`. -/

-- The columns of a Jordan form's change of basis are Jordan chains
/-- In a Jordan form `T A T⁻¹ = J` with blocks of positive size, the columns of `M = T⁻¹`
belonging to block `b` form a Jordan chain of `A` for the block's eigenvalue `μ b`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Theorem 4.8. -/
@[blueprint "thm:jordan-form-isJordanChain"
  (title := "The columns of a Jordan basis are Jordan chains")
  (statement := /-- If $T A T^{-1}$ is a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    $J_{k_b}(\mu_b)$ of positive size, then the columns of $M = T^{-1}$ belonging to block $b$
    form a Jordan chain of $A$ for $\mu_b$ (\cref{def:isJordanChain}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.8.
  -/)
  (proof := /-- From $AM = MJ$, column $j$ of block $b$ satisfies
    $A x_j = \mu_b x_j + x_{j-1}$ (and $A x_0 = \mu_b x_0$); $x_0 \ne 0$ because $M$ is
    invertible. -/)]
theorem isJordanChain_of_jordanForm {A : Matrix (Fin n) (Fin n) ℂ} {T : GL (Fin n) ℂ} {q : ℕ}
    {μ : Fin q → ℂ} {k : Fin q → ℕ} {e : (Σ b, Fin (k b)) ≃ Fin n} (hk : ∀ b, 0 < k b)
    (hJ : (T : Matrix (Fin n) (Fin n) ℂ) * A * (↑T⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      jordanMatrix μ k e) (b : Fin q) :
    IsJordanChain A (μ b) (fun j r => (↑T⁻¹ : Matrix (Fin n) (Fin n) ℂ) r (e ⟨b, j⟩)) := by
  classical
  set M : Matrix (Fin n) (Fin n) ℂ := ↑T⁻¹
  have hAM : A * M = M * jordanMatrix μ k e := by
    rw [← hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  -- column `(b, j)` of `AM = MJ`: `A x_j = Σ_i x_i (J_{k_b}(μ_b))_{ij}`
  have hcol : ∀ (j : Fin (k b)) (r : Fin n), (A *ᵥ fun r => M r (e ⟨b, j⟩)) r =
      ∑ i : Fin (k b), M r (e ⟨b, i⟩) * jordanBlock (k b) (μ b) i j := by
    intro j r
    change (A * M) r (e ⟨b, j⟩) = _
    rw [hAM, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single b]
    · simp [blockDiagonal'_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [blockDiagonal'_apply, hb']
    · simp
  -- so `(A - μ_b I) x_j = x_{j-1}` (and `0` for `j = 0`)
  have hsub : ∀ (j : Fin (k b)) (r : Fin n),
      ((A - μ b • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ fun r => M r (e ⟨b, j⟩)) r =
        ∑ i : Fin (k b), if (j : ℕ) = (i : ℕ) + 1 then M r (e ⟨b, i⟩) else 0 := by
    intro j r
    have hsplit : ∀ i : Fin (k b), M r (e ⟨b, i⟩) * jordanBlock (k b) (μ b) i j =
        (if i = j then M r (e ⟨b, i⟩) * μ b else 0) +
          (if (j : ℕ) = (i : ℕ) + 1 then M r (e ⟨b, i⟩) else 0) := by
      intro i
      rw [jordanBlock_apply]
      by_cases h1 : i = j
      · subst h1
        simp
      · by_cases h2 : (j : ℕ) = i + 1 <;> simp [h1, h2]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, hcol,
      Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [mul_comm]
  refine ⟨hk b, fun i hi => ⟨fun h0 => ?_, ?_⟩, fun i j hij => ?_⟩
  · -- a column of the invertible `M` is not zero
    have h1 : M *ᵥ Pi.single (e ⟨b, i⟩) 1 = 0 := by
      rw [Matrix.mulVec_single_one]
      exact h0
    have h2 := congrArg ((T : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) h1
    simp only [M, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    simpa using congrFun h2 (e ⟨b, i⟩)
  · ext r
    rw [hsub]
    exact Finset.sum_eq_zero fun l _ => ite_eq_right (by omega)
  · ext r
    rw [hsub, Finset.sum_eq_single i (fun l _ hl => ite_eq_right fun h => hl (Fin.ext (by omega)))
      (by simp), ite_eq_left hij]

-- Number of Jordan blocks = geometric multiplicity
/-- In a Jordan form of `A` with blocks of positive size, the number of blocks with eigenvalue
`c` is the geometric multiplicity of `c`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Theorem 4.8 (i). -/
@[blueprint "thm:jordan-form-card-blocks"
  (title := "Number of Jordan blocks")
  (statement := /-- If $T A T^{-1}$ is a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    $J_{k_b}(\mu_b)$ of positive size, then for every $c \in \mathbb{C}$ the number of blocks
    with $\mu_b = c$ is the geometric multiplicity of $c$ (\cref{def:geoMult}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.8 (i).
  -/)
  (proof := /-- Take $j = 1$ in \cref{thm:jordan-form-card-blocks-ge}: the number of blocks
    is $n - \operatorname{rank}(A - cI) = \dim \mathcal{N}(A - cI)$. -/)]
theorem geoMult_eq_card_jordanBlocks {A : Matrix (Fin n) (Fin n) ℂ} {T : GL (Fin n) ℂ} {q : ℕ}
    {μ : Fin q → ℂ} {k : Fin q → ℕ} {e : (Σ b, Fin (k b)) ≃ Fin n} (hk : ∀ b, 0 < k b)
    (hJ : (T : Matrix (Fin n) (Fin n) ℂ) * A * (↑T⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      jordanMatrix μ k e) (c : ℂ) :
    geoMult A c = (Finset.univ.filter fun b => μ b = c).card := by
  have h := Matrix.card_jordanBlocks_ge_add_rank_pow hJ c le_rfl
  rw [Finset.filter_congr fun b _ => and_iff_left (show 1 ≤ k b from hk b)] at h
  simp only [pow_one, Nat.sub_self, pow_zero, Matrix.rank_one, Fintype.card_fin] at h
  -- rank–nullity for `A - cI`
  rw [geoMult]
  set N := A - c • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrank : N.rank = Module.finrank ℂ (LinearMap.range N.mulVecLin) := rfl
  omega

-- Total size of the Jordan blocks = algebraic multiplicity
/-- In a Jordan form of `A`, the sizes of the blocks with eigenvalue `c` add up to the algebraic
multiplicity of `c`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Theorem 4.8 (ii). -/
@[blueprint "thm:jordan-form-sum-blocks"
  (title := "Total size of the Jordan blocks")
  (statement := /-- If $T A T^{-1}$ is a Jordan matrix (\cref{def:jordanMatrix}) with blocks
    $J_{k_b}(\mu_b)$, then for every $c \in \mathbb{C}$ the sizes $k_b$ of the blocks with
    $\mu_b = c$ add up to the algebraic multiplicity of $c$ (\cref{def:algMult}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~4.8 (ii).
  -/)
  (proof := /-- Similar matrices have the same characteristic polynomial, and that of $J$ is
    $\prod_b (s - \mu_b)^{k_b}$ (\cref{lem:charpoly-jordanMatrix}). -/)]
theorem algMult_eq_sum_jordanBlocks {A : Matrix (Fin n) (Fin n) ℂ} {T : GL (Fin n) ℂ} {q : ℕ}
    {μ : Fin q → ℂ} {k : Fin q → ℕ} {e : (Σ b, Fin (k b)) ≃ Fin n}
    (hJ : (T : Matrix (Fin n) (Fin n) ℂ) * A * (↑T⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
      jordanMatrix μ k e) (c : ℂ) :
    algMult A c = ∑ b ∈ Finset.univ.filter (fun b => μ b = c), k b := by
  classical
  have hchar : A.charpoly = (jordanMatrix μ k e).charpoly := by
    rw [← hJ, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  have hne : ∏ b, (Polynomial.X - Polynomial.C (μ b)) ^ k b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  -- count the root `c` of `χ_J = ∏_b (s - μ_b)^{k_b}`
  rw [algMult, ← Polynomial.count_roots, hchar, Matrix.charpoly_jordanMatrix,
    Polynomial.roots_prod _ _ hne, Multiset.count_bind, Finset.sum_filter]
  simp [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.count_singleton, eq_comm,
    List.sum_ofFn]

end LinearSystems
