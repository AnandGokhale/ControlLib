/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale, George J. Pappas
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Architect

/-!
# Extension to a basis

Linearly independent vectors `u₁, …, u_k` in a space of dimension `n` extend, by exactly
`n − k` further vectors, to a basis (`exists_basis_extension`). Mathlib extends an independent
family to a basis (`Module.Basis.sumExtend`) but does not count the added vectors.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Lemma 2.1.
-/

@[expose] public section

open Module

/-- Extension to a basis: linearly independent vectors `u₁, …, u_k` in a space of dimension `n`
extend, by `n − k` further vectors `v₁, …, v_{n−k}`, to a basis `u₁, …, u_k, v₁, …, v_{n−k}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter* (1st ed.),
Lemma 2.1. -/
@[blueprint "lem:basis-extension"
  (title := "Extension to a basis")
  (statement := /-- Let $X$ be a vector space with $\dim X = n < \infty$ and let
    $u_{1}, \dots, u_{k} \in X$ be linearly independent. Then there are
    $v_{1}, \dots, v_{n-k} \in X$ such that $u_{1}, \dots, u_{k}, v_{1}, \dots, v_{n-k}$ is a
    basis of $X$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~2.1.
  -/)
  (proof := /-- Extend $u_{1}, \dots, u_{k}$ to a basis. Every basis has $n$ elements, so
    exactly $n - k$ vectors were added. -/)]
theorem exists_basis_extension {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {k : ℕ} (u : Fin k → V) (hu : LinearIndependent K u) :
    ∃ (v : Fin (finrank K V - k) → V) (b : Basis (Fin (k + (finrank K V - k))) K V),
      ⇑b = Fin.append u v := by
  classical
  -- Mathlib's extension: a basis indexed by `Fin k ⊕ S`, `S` the added vectors.
  let b₀ := Basis.sumExtend hu
  have := Module.Finite.finite_basis b₀
  have : Finite (Basis.sumExtendIndex hu) :=
    Finite.of_injective (β := Fin k ⊕ Basis.sumExtendIndex hu) Sum.inr Sum.inr_injective
  have := Fintype.ofFinite (Basis.sumExtendIndex hu)
  -- Every basis has `finrank K V` elements, so `n − k` vectors were added.
  have hcard : Fintype.card (Basis.sumExtendIndex hu) = finrank K V - k := by
    have := finrank_eq_card_basis b₀
    rw [Fintype.card_sum, Fintype.card_fin] at this
    omega
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun j => b₀ (Sum.inr (e.symm j)),
    b₀.reindex ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv), ?_⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [b₀, Basis.sumExtend]
    rfl
  · simp

end
