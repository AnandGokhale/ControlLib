/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Architect

/-!
# Kronecker products acting on vectors

The entries of `(A ⊗ B) x` for a vector `x : ι × κ → ℝ` indexed by pairs, and the two cases
`A = I` and `B = I`.  Mathlib's `Matrix.kronecker_mulVec_vec` states the action on a matrix
stacked column by column, not on a vector indexed by pairs.

* `Matrix.kronecker_mulVec_apply` — `((A ⊗ B) x)_{(i, a)} = Σⱼ A_{ij} Σ_b B_{ab} x_{(j, b)}`.
* `Matrix.kronecker_one_left_mulVec_apply` — `(I ⊗ B) x` acts by `B` on each block.
* `Matrix.kronecker_one_right_mulVec_apply` — `(A ⊗ I) x` mixes the blocks by `A`.

On the `ℓ²` product `PiLp 2 (fun _ : ι => V)` of copies of an inner product space `V`:

* `Matrix.kroneckerOneCLM` — `M ⊗ I_V`, the operator `x ↦ (Σⱼ Mᵢⱼ xⱼ)ᵢ`;
* `Matrix.adjoint_kroneckerOneCLM` — its adjoint is `Mᵀ ⊗ I_V`;
* `Matrix.mul_norm_sq_le_norm_kroneckerOneCLM_sq` — `c I ⪯ Mᵀ M` gives
  `c ‖x‖² ≤ ‖(M ⊗ I_V) x‖²`.
-/

@[expose] public section

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A Kronecker product acting on a vector indexed by pairs, block by block. -/
@[blueprint "lem:kronecker-mulVec-apply"
  (title := "Kronecker product acting on a vector")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$, $B \in \mathbb{R}^{d \times d}$ and
    $x \in \mathbb{R}^{n d}$, the entry $(i, a)$ of $(A \otimes B) x$ is
    $\sum_j A_{ij} \sum_b B_{ab}\, x_{(j, b)}$. -/)
  (proof := /-- Expand the matrix-vector product over the index pairs $(j, b)$. -/)]
theorem kronecker_mulVec_apply (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) A B *ᵥ x) (i, a) = ∑ j, A i j * ∑ b, B a b * x (j, b) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- `(Iₙ ⊗ B) x` acts on each block by `B`. -/
@[blueprint "lem:kronecker-one-left-mulVec-apply"
  (title := "Kronecker product with the identity on the left")
  (latexEnv := "lemma")
  (statement := /-- For $B \in \mathbb{R}^{d \times d}$ and $x \in \mathbb{R}^{n d}$, the entry
    $(i, a)$ of $(I_n \otimes B) x$ is $\sum_b B_{ab}\, x_{(i, b)}$: block $i$ of
    $(I_n \otimes B) x$ is $B x_i$. -/)
  (proof := /-- Take $A = I_n$ in \cref{lem:kronecker-mulVec-apply}. -/)]
theorem kronecker_one_left_mulVec_apply [DecidableEq ι] (B : Matrix κ κ ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) (1 : Matrix ι ι ℝ) B *ᵥ x) (i, a) = ∑ b, B a b * x (i, b) := by
  simp [kronecker_mulVec_apply, Matrix.one_apply]

/-- `(A ⊗ I_d) x` mixes the blocks by `A`, coordinate by coordinate. -/
@[blueprint "lem:kronecker-one-right-mulVec-apply"
  (title := "Kronecker product with the identity on the right")
  (latexEnv := "lemma")
  (statement := /-- For $A \in \mathbb{R}^{n \times n}$ and $x \in \mathbb{R}^{n d}$, the entry
    $(i, a)$ of $(A \otimes I_d) x$ is $\sum_j A_{ij}\, x_{(j, a)}$: block $i$ of
    $(A \otimes I_d) x$ is $\sum_j A_{ij} x_j$. -/)
  (proof := /-- Take $B = I_d$ in \cref{lem:kronecker-mulVec-apply}. -/)]
theorem kronecker_one_right_mulVec_apply [DecidableEq κ] (A : Matrix ι ι ℝ) (x : ι × κ → ℝ)
    (i : ι) (a : κ) :
    (kroneckerMap (· * ·) A (1 : Matrix κ κ ℝ) *ᵥ x) (i, a) = ∑ j, A i j * x (j, a) := by
  simp [kronecker_mulVec_apply, Matrix.one_apply]

/-! ### Kronecker products with the identity on a Hilbert space -/

section KroneckerOne

open scoped RealInnerProductSpace MatrixOrder

/-- **`M ⊗ I_V`**: for `M ∈ ℝ^{κ × ι}` and a real inner product space `V`, the operator on the
`ℓ²` products `x ↦ (Σⱼ Mᵢⱼ xⱼ)ᵢ`, from `V^ι` to `V^κ`. -/
@[blueprint "def:matrix-kroneckerOneCLM"
  (title := "Kronecker product with the identity of a Hilbert space")
  (statement := /-- For $M \in \mathbb{R}^{\kappa \times \iota}$ and a finite-dimensional real
    inner product space $V$, $M \otimes I_V : V^{\iota} \to V^{\kappa}$ is the bounded linear
    map $(x_j)_{j \in \iota} \mapsto \bigl(\sum_j M_{ij} x_j\bigr)_{i \in \kappa}$, where
    $V^{\iota}$ and $V^{\kappa}$ carry the $\ell^2$ inner products.  For $V = \mathbb{R}^d$ it is
    the matrix $M \otimes I_d$. -/)]
noncomputable def kroneckerOneCLM (M : Matrix κ ι ℝ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    PiLp 2 (fun _ : ι => V) →L[ℝ] PiLp 2 (fun _ : κ => V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => ∑ j, M i j • x j
      map_add' := fun x y => by ext i; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [Finset.smul_sum, smul_comm c] }

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

@[simp]
lemma kroneckerOneCLM_apply (M : Matrix κ ι ℝ) (x : PiLp 2 (fun _ : ι => V)) (i : κ) :
    kroneckerOneCLM M V x i = ∑ j, M i j • x j := rfl

/-- **The adjoint of `M ⊗ I_V`** is `Mᵀ ⊗ I_V`. -/
@[blueprint "lem:matrix-adjoint-kroneckerOneCLM"
  (title := "The adjoint of a Kronecker product with the identity")
  (latexEnv := "lemma")
  (statement := /-- For $M \in \mathbb{R}^{\kappa \times \iota}$,
    $(M \otimes I_V)^{\dagger} = M^\top \otimes I_V$
    (\cref{def:matrix-kroneckerOneCLM}). -/)
  (proof := /-- Both $\langle (M \otimes I_V) x, y \rangle$ and
    $\langle x, (M^\top \otimes I_V) y \rangle$ equal
    $\sum_{i, j} M_{ij} \langle x_j, y_i \rangle$. -/)]
theorem adjoint_kroneckerOneCLM (M : Matrix κ ι ℝ) :
    ContinuousLinearMap.adjoint (kroneckerOneCLM M V) = kroneckerOneCLM Mᵀ V := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun y x => ?_).symm
  simp only [PiLp.inner_apply, kroneckerOneCLM_apply, transpose_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_comm

/-- **A Loewner lower bound on `Mᵀ M` bounds `M ⊗ I_V` below**: if `c I ⪯ Mᵀ M`, then
`c ‖x‖² ≤ ‖(M ⊗ I_V) x‖²`. -/
@[blueprint "lem:matrix-mul-norm-sq-le-norm-kroneckerOneCLM-sq"
  (title := "A lower bound for a Kronecker product with the identity")
  (latexEnv := "lemma")
  (statement := /-- Let $M \in \mathbb{R}^{\kappa \times \iota}$ and $c \in \mathbb{R}$ with
    $c I \preceq M^\top M$.  Then $c \|x\|^2 \le \|(M \otimes I_V) x\|^2$ for every
    $x \in V^{\iota}$ (\cref{def:matrix-kroneckerOneCLM}). -/)
  (proof := /-- In an orthonormal basis $(v_b)_b$ of $V$, let $w_b = (\langle v_b, x_j \rangle)_j
    \in \mathbb{R}^{\iota}$.  Parseval gives $\|x\|^2 = \sum_b w_b^\top w_b$ and
    $\|(M \otimes I_V) x\|^2 = \sum_b (M w_b)^\top (M w_b)$, and
    $c\, w_b^\top w_b \le w_b^\top M^\top M w_b$ for each $b$. -/)]
theorem mul_norm_sq_le_norm_kroneckerOneCLM_sq [DecidableEq ι] (M : Matrix κ ι ℝ) {c : ℝ}
    (hc : c • (1 : Matrix ι ι ℝ) ≤ Mᵀ * M)
    (x : PiLp 2 (fun _ : ι => V)) :
    c * ‖x‖ ^ 2 ≤ ‖kroneckerOneCLM M V x‖ ^ 2 := by
  -- coordinates `w b = (⟪v b, xⱼ⟫)ⱼ` in an orthonormal basis `v` of `V`
  let v := stdOrthonormalBasis ℝ V
  let w : Fin (Module.finrank ℝ V) → ι → ℝ := fun b j => ⟪v b, x j⟫
  have hq : ∀ b, c * (w b ⬝ᵥ w b) ≤ (M *ᵥ w b) ⬝ᵥ (M *ᵥ w b) := fun b => by
    have h := (Matrix.le_iff.1 hc).dotProduct_mulVec_nonneg (w b)
    rw [star_trivial, sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at h
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    exact h.trans_eq (dotProduct_comm _ _)
  -- Parseval, for `x` and for `(M ⊗ I_V) x`
  have hx : ‖x‖ ^ 2 = ∑ b, w b ⬝ᵥ w b := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← real_inner_self_eq_norm_sq, ← v.sum_inner_mul_inner (x j) (x j)]
    exact Finset.sum_congr rfl fun b _ => by rw [real_inner_comm]
  have hMx : ‖kroneckerOneCLM M V x‖ ^ 2 = ∑ b, (M *ᵥ w b) ⬝ᵥ (M *ᵥ w b) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [dotProduct, mulVec, w]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, ← v.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [kroneckerOneCLM_apply, inner_sum, real_inner_smul_right, real_inner_comm (v b)]
  rw [hx, hMx, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => hq b

end KroneckerOne

end Matrix
