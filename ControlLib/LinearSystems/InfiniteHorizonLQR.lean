/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.FiniteHorizonLQR
public import Architect

/-!
# Infinite-horizon linear quadratic regulation

Chapter 21 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the discrete-time infinite-horizon LQR cost and value function; finiteness under
controllability and stabilizability, the cost of a stabilizing state feedback through the
Stein equation; the Bellman equation; the discrete algebraic Riccati equation, completion of
squares and convergence of the Riccati iterates; the stabilizing solution of the DARE and the
stability of the optimal closed loop; the Lyapunov property; optimality of the LQR gain among
stabilizing gains; receding-horizon control.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Stability/Lyapunov.lean` -/

section S14

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsExponentiallyStableDT` (book §9.7 opening ("`λ^t`-type decay in place of
`e^{-μt}`-type decay (the two are the same thing with `λ = e^{-μ}`)"), l09:ex:dtscalar; module
`Stability/Lyapunov`): there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` such that for `‖x₀‖₂ < δ₀` every
iterate lies in `D` and `‖f^t(x₀)‖₂ ≤ M e^{-μt} ‖x₀‖₂` for all `t ∈ ℕ`. -/
def IsExponentiallyStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    ∀ t : ℕ, f^[t] x₀ ∈ D ∧
      Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

end S14

/-! ## From `Structure/Controllability.lean` -/

section S17

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
private theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  (not_controllableOn_iff_exists_left_eigenvector A B hT).trans
    ⟨fun ⟨η, h0, μ, hA, hB⟩ => ⟨η, μ, h0, hA, hB⟩, fun ⟨η, μ, h0, hA, hB⟩ => ⟨η, h0, μ, hA, hB⟩⟩

/-- `l13:thm:gramian` (part: invertible, reachable set, orthogonal complement) The approved
`controllableOn_iff_gramian_posDef` states "controllable iff `W_c(0, T) > 0`". The theorem
also says: controllable iff `W_c(0, T)` is invertible; "the set of states reachable from the
origin at time $T$ is $\RR(\mathcal L_r) = \RR(W_c(0, T))$, and its orthogonal complement is
$\nullspace(W_c(0, T)) = \{z : z^\T e^{At}B = 0 \text{ for all } t \in [0, T]\}$".
DECISION: invertible = `IsUnit det`; `𝓡(𝓛_r)` is the image of the admissible inputs under
`reachOp`; `⊥` is with respect to the dot product. -/
private theorem gramian_test_parts (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ControllableOn A B T ↔ IsUnit (gramian A B T).det) ∧
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    {z : Fin n → ℝ | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x},
      x ⬝ᵥ z = 0} = (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) =
      {z | ∀ t ∈ Set.Icc 0 T, z ᵥ* (NormedSpace.exp ((t : ℝ) • A) * B) = 0} :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨controllableOn_iff_isUnit_det A B hT, reachOp_image_eq A B hT,
    orthogonal_reachOp_image_eq_ker_gramian A B T hT,
    Set.ext fun z => gramian_mulVec_eq_zero_iff A B hT z⟩

end S17

/-! ## From `Structure/Observability.lean` -/

section S18

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:pbhrank` Observable iff `rank [sI - A; C] = n` for every `s ∈ ℂ`; it suffices to
check the eigenvalues `s ∈ σ(A)`.
DECISION: on a fixed `[0, T]`, `T > 0` (as the approved `controllableOn_iff_pbh_rank`);
`[sI - A; C]` is `fromRows`. -/
private theorem pbh_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
          n) ∧
    (ObservableOn A C T ↔ ∀ μ ∈ spectrum ℂ (complexify A),
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨observableOn_iff_pbh_rank_all A C T hT, observableOn_iff_pbh_rank A C T hT⟩

end S18

/-! ## From `Structure/Kalman.lean` -/

section S21

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l15:pro:extremal` (part: i) `ℛ(𝒞)` is the smallest `A`-invariant subspace containing
`ℛ(B)`: it is `A`-invariant, it contains the columns of `B`, and every `A`-invariant subspace
containing `ℛ(B)` contains it. -/
private theorem reachSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ x ∈ reachableSubspace A B, A *ᵥ x ∈ reachableSubspace A B) ∧
    (∀ j : Fin m, (fun i => B i j) ∈ reachableSubspace A B) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      LinearMap.range B.mulVecLin ≤ V → reachableSubspace A B ≤ V := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨v, rfl⟩
    change A *ᵥ (controllabilityMatrix A B *ᵥ v) ∈ LinearMap.range (controllabilityMatrix A
        B).mulVecLin
    rw [ctrbMatrix_mulVec_eq_sum, mulVec_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    exact pow_mul_mulVec_mem_range A B _ _
  · intro j
    have h := pow_mul_mulVec_mem_range A B 0 (Pi.single j 1)
    rw [pow_zero, Matrix.one_mul, mulVec_single_one] at h
    exact h
  · intro V hV hB
    rintro x ⟨v, rfl⟩
    change controllabilityMatrix A B *ᵥ v ∈ V
    rw [ctrbMatrix_mulVec_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have key : ∀ (l : ℕ) (w : Fin m → ℝ), (A ^ l * B) *ᵥ w ∈ V := by
      intro l
      induction l with
      | zero => intro w; rw [pow_zero, Matrix.one_mul]; exact hB ⟨w, rfl⟩
      | succ l ih =>
        intro w; rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hV _ (ih w)
    exact key _ _

/-- `l15:thm:ctrb` Controllability decomposition. Let `dim ℛ(𝒞) = k`, `0 < k < n`, and let `P`
be the matrix of a basis of `ℝⁿ` whose first `k` vectors form a basis of `ℛ(𝒞)`. Then
`z = P⁻¹x` turns `ẋ = Ax + Bu` into `ż = Âz + B̂u`, `Â = P⁻¹AP`, `B̂ = P⁻¹B`; the blocks
`z₁ ∈ ℝᵏ`, `z₂ ∈ ℝ^{n-k}` have sizes `k`, `n - k`; `A₂₁ = 0` and `B₂ = 0`; and `(A₁₁, B₁)` is
controllable: `rank [B₁  A₁₁B₁  ⋯  A₁₁^{k-1}B₁] = k`.
DECISION: "the system becomes" is stated on the variation-of-constants solution: for every
`t ≥ 0`, initial state and admissible input, `P⁻¹x(t)` is the state of the new system from
`P⁻¹x(0)`. DECISION: the zero blocks are stated entrywise (`i ≥ k`, `j < k`). -/
private theorem ctrb_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let B₁ := rowsOf (idxSet 0 k) Bhat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0) ∧
    (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0) ∧
    (controllabilityMatrix A₁₁ B₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
  have _ := hk0 -- `0 < k` is not needed: the argument works for every `k ≤ n`
  exact ctrb_decomposition_of_le A B k hk hkn.le P hP

/-- `l15:cor:ctrbmodes` Uncontrollable modes. In the setting of `l15:thm:ctrb`, for every
`s ∈ ℂ`: `rank [sI - A, B] = k + rank (sI - A₂₂)`; hence `rank [sI - A, B] < n` iff
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity `dim 𝓝(sI - A₂₂)`; `σ(A₂₂)` does
not depend on the choice of `P`; and `det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`.
DECISION: ranks over `ℂ` (pbh-matrix); the determinant identity is the factorization of
characteristic polynomials. -/
private theorem ctrb_modes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
      k + (s • 1 - complexify A₂₂).rank) ∧
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank <
        n ↔
      s ∈ spectrum ℂ (complexify A₂₂)) ∧
    (∀ s : ℂ, n - (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
        B)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' →
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (complexify A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨_, hc2, -, hA21, -, -, -⟩ := ctrb_decomposition A B k hk hk0 hkn P hP
  have key : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' → ∀ s : ℂ,
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
        k + (s • 1 - complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))).rank := by
    intro P' hP' s
    obtain ⟨_, hc2', -, hA21', hB2', -, hctrl'⟩ :=
      ctrb_decomposition A B k hk hk0 hkn P' hP'
    rw [← rank_pbh_similarity A B P' hP'.1 s]
    have hpbh : ∀ x, x ᵥ* blk (idxSet 0 k) (idxSet 0 k) (complexify (P'⁻¹ * A * P')) = s • x →
        x ᵥ* rowsOf (idxSet 0 k) (complexify (P'⁻¹ * B)) = 0 → x = 0 := by
      intro x h1 h2
      by_contra hx
      exact (not_controllableOn_iff_exists_left_eigvec _ _ one_pos).mpr ⟨x, s, hx, h1, h2⟩
        (hctrl' 1 one_pos)
    have hL := finrank_ker_pbh_transpose_eq_blk k hkn.le (complexify (P'⁻¹ * A * P')) (complexify
        (P'⁻¹ * B)) s
      (fun i j hi hj => by simp [complexify, hA21' i j hi hj])
      (fun i l hi => by simp [complexify, hB2' i l hi]) hpbh
    have h1 := rank_add_finrank_ker_transpose_mulVecLin
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify (P'⁻¹ * A * P')) (complexify (P'⁻¹
          * B)))
    have h2 := (rank_add_finrank_ker_transpose_mulVecLin
      (s • (1 : Matrix _ _ ℂ) - blk (idxSet k n) (idxSet k n) (complexify (P'⁻¹ * A * P')))).trans
          hc2'
    change _ = k + (s • 1 - blk (idxSet k n) (idxSet k n) (complexify (P'⁻¹ * A * P'))).rank
    omega
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  have hle : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank ≤ n - k := fun s => by
    have := hnull s; omega
  refine ⟨key P hP, fun s => ?_, fun s => ?_, fun P' hP' => ?_, ?_⟩
  · rw [key P hP s, mem_spectrum_iff_rank_lt]
    have := hle s
    omega
  · rw [key P hP s]
    have := hnull s
    omega
  · ext s
    rw [mem_spectrum_iff_rank_lt, mem_spectrum_iff_rank_lt]
    have := (key P' hP' s).symm.trans (key P hP s)
    omega
  · have hu := (Matrix.isUnit_iff_isUnit_det P).mpr hP.1
    have hconj := charpoly_units_conj' hu.unit A
    simp only [IsUnit.unit_spec] at hconj
    rw [← hconj]
    exact charpoly_eq_mul_blk_of_blockTriangular k _ hA21

/-- `l15:cor:obsvmodes` Unobservable modes. In the setting of `l15:thm:obsv`, for every
`s ∈ ℂ`: `rank [sI - A; C] = k + rank (sI - A₂₂)`; the PBH test fails exactly at
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity; `σ(A₂₂)` does not depend on `P`;
`det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`. -/
private theorem obsv_modes (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
      k + (s • 1 - complexify A₂₂).rank) ∧
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank <
        n ↔
      s ∈ spectrum ℂ (complexify A₂₂)) ∧
    (∀ s : ℂ, n - (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify
        C)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P' →
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (complexify A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, -⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨h1, h2, -, h4, h5⟩ := ctrb_modes Aᵀ Cᵀ k (hfin.trans hk) hk0 hkn (P⁻¹)ᵀ hQ
  have hT : ∀ (lo hi : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      blk (idxSet lo hi) (idxSet lo hi) Mᵀ = (blk (idxSet lo hi) (idxSet lo hi) M)ᵀ :=
    fun _ _ _ => rfl
  have hrkT : ∀ {r : ℕ} (N : Matrix (Fin r) (Fin r) ℝ) (s : ℂ),
      (s • (1 : Matrix (Fin r) (Fin r) ℂ) - complexify Nᵀ).rank =
        (s • (1 : Matrix (Fin r) (Fin r) ℂ) - complexify N).rank := by
    intro r N s
    rw [complexify_transpose, ← rank_transpose, transpose_sub, transpose_smul, transpose_one,
      transpose_transpose]
  rw [hQA, hT] at h1 h2
  rw [hQA, hT, hT] at h5
  rw [charpoly_transpose, charpoly_transpose, charpoly_transpose] at h5
  have hc2 : (idxSet k n : Finset (Fin n)).card = n - k := idxSet_card k n le_rfl
  have hR : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
        k + (s • 1 - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank := by
    intro s
    rw [rank_fromRows_eq, h1 s, hrkT]
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  refine ⟨hR, fun s => ?_, fun s => ?_, fun P' hP' => ?_, h5⟩
  · rw [rank_fromRows_eq, h2 s, spectrum_complexify_transpose]
  · rw [hR s]
    have := hnull s
    omega
  · obtain ⟨-, hQ'⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P' hP'
    obtain ⟨hQA', -⟩ := similarity_transpose_inv A C P' hP'.1
    have := h4 _ hQ'
    rw [hQA', hQA, hT, hT, spectrum_complexify_transpose, spectrum_complexify_transpose] at this
    exact this

end S21

/-! ## From `Structure/Stabilizability.lean` -/

section S23

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l15:thm:pbhstab` (part: i) `(A, B)` is stabilizable iff `rank [sI - A, B] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no left eigenvector `ηᵀA = ληᵀ` with `Re λ ≥ 0` has `ηᵀB = 0`. -/
private theorem pbh_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n) ∧
    (IsStabilizable A B ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ 0 ≤ μ.re ∧ η ᵥ* complexify B = 0) := by
  have hmodes : ∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have e1 : IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n :=
    (uncontrollable_modes_iff_pbh_rank A B (fun μ => μ.re < 0) hmodes).trans
      (forall_congr' fun s => by simp only [not_lt])
  refine ⟨e1, e1.trans ?_⟩
  simp only [rank_pbh_iff]
  constructor
  · rintro H ⟨η, μ, hη, hA, hre, hB⟩
    exact hη (H μ hre η hA hB)
  · intro H s hs η hA hB
    by_contra hη
    exact H ⟨η, s, hη, hA, hs, hB⟩

/-- `l15:thm:dt` (part: iii) Discrete-time stabilizability (every uncontrollable mode has
`|λ| < 1`) holds iff `rank [λI - A, B] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`; detectability
iff `rank [λI - A; C] = n` for every such `λ` (`IsStabilizableDT`, `IsDetectableDT`). -/
private theorem dt_pbh (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizableDT A B ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n) ∧
    (IsDetectableDT A C ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) := by
  have hm1 : ∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have hm2 : ∀ k : ℕ, (observabilityMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  exact ⟨(uncontrollable_modes_iff_pbh_rank A B (fun μ => ‖μ‖ < 1) hm1).trans
      (forall_congr' fun s => by simp only [not_lt]),
    (unobservable_modes_iff_pbh_rank A C (fun μ => ‖μ‖ < 1) hm2).trans
      (forall_congr' fun s => by simp only [not_lt])⟩

end S23

/-! ## From `Feedback/StateFeedback.lean` -/

section S26

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:pro:ccfplacement` For `(A_c, b_c)` in controllable canonical form with coefficients
`α₀, …, α_{n-1}` and `u = kᵀx`, `A_c + b_ckᵀ` is again in controllable canonical form, with last
row `(k₁ - α₀, …, kₙ - α_{n-1})`, and
`det(λI - A_c - b_ckᵀ) = λⁿ + (α_{n-1} - kₙ)λ^{n-1} + ⋯ + (α₀ - k₁)`. Consequently for every monic
real `χ_d(λ) = λⁿ + β_{n-1}λ^{n-1} + ⋯ + β₀` exactly one gain achieves
`det(λI - A_c - b_ckᵀ) = χ_d(λ)`, namely `kᵢ = α_{i-1} - β_{i-1}`.
DECISION: indices from `0` (the book's `kᵢ`, `α_{i-1}` are `k i`, `α i`); "exactly one gain,
namely" is: a gain achieves `χ_d` iff it equals the formula. -/
private theorem ccf_placement (α : Fin n → ℝ) :
    (∀ k : Fin n → ℝ, Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k =
        Matrix.companion (fun i => α i - k i) ∧
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly =
        X ^ n + ∑ i : Fin n, Polynomial.C (α i - k i) * X ^ (i : ℕ)) ∧
    ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n → ∀ k : Fin n → ℝ,
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly = χd ↔
        k = fun i => α i - χd.coeff i := by
  have hfeed : ∀ k : Fin n → ℝ,
      Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) k = Matrix.companion (fun i => α i
          - k i) := by
    intro k
    ext i j
    simp only [Matrix.companion, ccfB, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> ring
  refine ⟨fun k => ⟨hfeed k, by rw [hfeed, charpoly_ccfA]⟩, fun χd hm hd k => ?_⟩
  rw [hfeed, charpoly_ccfA]
  constructor
  · intro h
    funext i
    have := coeff_X_pow_add_sum_fin (fun i => α i - k i) i
    rw [h] at this
    linarith
  · intro hk
    rw [eq_X_pow_add_sum_fin_of_monic hm hd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk]
    ring_nf

/-- `l17:thm:convert` Let `(A, b)` be controllable, `p` the last row of `𝒞⁻¹`, and `P` the matrix
with rows `p, pA, …, pA^{n-1}`. Then `P` is invertible, and in the coordinates `z = Px` the system
`ẋ = Ax + bu` is in controllable canonical form: `PAP⁻¹ = A_c` with last row `(-α₀, …, -α_{n-1})`,
`α₀, …, α_{n-1}` the coefficients of `χ_A(λ) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₀`, and `Pb = e_n`.
DECISION: "in the coordinates `z = Px` the system is in controllable canonical form" is stated both
as the two matrix identities and on solutions (`x` solves `ẋ = Ax + bu` iff `Px` solves
`ż = A_cz + b_cu`, approved `IsCTSolution`). -/
private theorem ccf_conversion (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    IsUnit P.det ∧ P * A * P⁻¹ = Matrix.companion (fun i => A.charpoly.coeff i) ∧ P * b = ccfB 1 ∧
    ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => b) u x ↔
        IsCTSolution (fun _ => Matrix.companion (fun i => A.charpoly.coeff i)) (fun _ => ccfB 1) u
          (fun t => P *ᵥ x t) := by
  intro 𝒞 p P
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  have hlr : ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 :=
    ctrb_lastRow_spec A b hc
  have hdet𝒞 : IsUnit 𝒞.det :=
    isUnit_iff_ne_zero.2 ((controllableOn_iff_det_ctrb A b one_pos).1 (hc 1 one_pos))
  -- `P b = e_n`
  have hPb : P * b = ccfB 1 := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have := hlr i i.2
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply]
    rw [this]
    simp [ccfB]
  -- Cayley–Hamilton: `Aⁿ = -∑ αₗ Aˡ`
  have hCH : A ^ n = -∑ l : Fin n, α l • A ^ (l : ℕ) := by
    have h := Matrix.aeval_self_charpoly A
    rw [eq_X_pow_add_sum_fin_of_monic (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])] at h
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the rows of `P A` are `p A^{i+1}`
  have hrow : ∀ (i : Fin n) (j : Fin n), (P * A) i j = (p * A ^ ((i : ℕ) + 1)) 0 j := by
    intro i j
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hPA : P * A = Matrix.companion α * P := by
    ext i j
    rw [hrow]
    by_cases hi : (i : ℕ) + 1 = n
    · rw [hi, hCH, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_sum, Matrix.sum_apply,
        Matrix.mul_apply]
      simp only [Matrix.companion, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    · conv_rhs => rw [Matrix.mul_apply]
      simp only [Matrix.companion, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by have := i.2; omega⟩]
      · simp
      · intro l _ hl
        rw [ite_eq_right_iff.2 (fun h => absurd (Fin.ext h) hl), zero_mul]
      · simp
  -- `P` is invertible: `P 𝒞` with reversed columns is unit lower triangular
  have hPdet : IsUnit P.det := by
    set N := P * 𝒞.submatrix id Fin.rev
    have hN : ∀ i j : Fin n, N i j = (p * A ^ ((i : ℕ) + (n - ((j : ℕ) + 1))) * b) 0 0 := by
      intro i j
      have : N i j = (p * A ^ (i : ℕ) * (A ^ (n - ((j : ℕ) + 1)) * b)) 0 0 := by
        simp only [N, P, 𝒞, Matrix.mul_apply, Matrix.submatrix_apply, id, controllabilityMatrix,
          Matrix.of_apply, Fin.val_rev]
      rw [this, ← Matrix.mul_assoc, Matrix.mul_assoc p, ← pow_add]
    have hlow : N.IsLowerTriangular := by
      intro i j hij
      have h1 : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
      have h2 := j.2
      rw [hN, hlr _ (by omega), ite_eq_right_iff.2 (fun h => by omega)]
    have hdiag : ∀ i : Fin n, N i i = 1 := fun i => by
      have h2 := i.2
      rw [hN, hlr _ (by omega), ite_eq_left_iff.2 (fun h => by omega)]
    have hNdet : N.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular N hlow]
      simp [hdiag]
    have h𝒞r : IsUnit (𝒞.submatrix id Fin.rev).det := by
      rw [show (𝒞.submatrix id Fin.rev) = 𝒞.submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) from
        rfl, Matrix.det_permute']
      exact (isUnit_iff_ne_zero.2 (by simp)).mul hdet𝒞
    have : IsUnit (P.det * (𝒞.submatrix id Fin.rev).det) := by
      rw [← Matrix.det_mul]
      exact hNdet ▸ isUnit_one
    exact isUnit_of_mul_isUnit_left this
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPAP : P * A * P⁻¹ = Matrix.companion α := by
    rw [hPA, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  refine ⟨hPdet, hPAP, hPb, fun u x => ⟨fun hx => ?_, fun hz => ?_⟩⟩
  · have := (change_of_state A b (0 : Matrix (Fin 0) (Fin n) ℝ) 0 P hPdet u x hx).1
    rwa [hPAP, hPb] at this
  · intro t
    have h := hasDerivAt_const_mulVec P⁻¹ (hz t)
    have hx : (fun s => P⁻¹ *ᵥ (P *ᵥ x s)) = x := funext fun s => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]
    rw [hx] at h
    convert h using 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [← hPA, ← hPb, Matrix.nonsing_inv_mul_cancel_left P A hPdet,
      Matrix.nonsing_inv_mul_cancel_left P b hPdet]

/-- `l17:cor:ackermann` Let `(A, b)` be controllable, `χ_d` a monic real polynomial of degree `n`,
and `p = e_nᵀ𝒞⁻¹`. Then the unique gain with `det(λI - A - bkᵀ) = χ_d(λ)` is
`kᵀ = -pχ_d(A) = -e_nᵀ𝒞⁻¹χ_d(A)`, where `χ_d(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I`.
DECISION: "the unique gain" is: this gain achieves `χ_d`, and every gain achieving `χ_d` equals
it. -/
private theorem ackermann (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (controllabilityMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) ∧
    (A + b * k).charpoly = χd ∧
    ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly = χd → k' = k := by
  intro 𝒞 p k
  obtain ⟨hPdet, hPAP, hPb, -⟩ := ccf_conversion A b hc
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j with hPdef
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  set β : Fin n → ℝ := fun i => χd.coeff i
  have hχA : Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) :=
    aeval_eq_pow_add_sum_of_monic A hm hd
  have hCH : A ^ n = -∑ i : Fin n, α i • A ^ (i : ℕ) := by
    have h := aeval_eq_pow_add_sum_of_monic A (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    rw [Matrix.aeval_self_charpoly] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hrowP : ∀ c : Fin n → ℝ,
      Matrix.replicateRow (Fin 1) c * P = ∑ i : Fin n, c i • (p * A ^ (i : ℕ)) := by
    intro c
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, P, Matrix.sum_apply]
  have hk : k = Matrix.replicateRow (Fin 1) (fun i => α i - β i) * P := by
    rw [hrowP]
    simp only [k, hχA, hCH, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul,
      sub_smul, Finset.sum_sub_distrib, β]
    abel
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hrow : ∀ r : Matrix (Fin 1) (Fin n) ℝ, r = Matrix.replicateRow (Fin 1) (r 0) := by
    intro r
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  have hconj : ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly =
      (Matrix.companion α + ccfB 1 * Matrix.replicateRow (Fin 1) ((k' * P⁻¹) 0)).charpoly := by
    intro k'
    rw [← hrow, charpoly_feedback_conj hPdet hPAP hPb]
  have hplace := (ccf_placement α).2 χd hm hd
  refine ⟨hχA, ?_, fun k' hk' => ?_⟩
  · rw [hconj, hplace, hk, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    rfl
  · rw [hconj, hplace] at hk'
    rw [hrow k', hk]
    have : k' = k' * P⁻¹ * P := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
    rw [this, hrow (k' * P⁻¹), hk']
    rfl

/-- `l17:thm:mimo` Let `(A, B)` be controllable with `B ≠ 0`. For every monic real `χ_d` of degree
`n` there is a real gain `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. One such gain is
`K = K₀ + vkᵀ`, where `Bv ≠ 0`, `K₀` is a gain of l17:lem:heymann for `b = Bv` (`(A + BK₀, b)`
controllable) and `kᵀ = -pχ_d(A + BK₀)` is Ackermann's gain for `(A + BK₀, b)`
(`p = e_nᵀ𝒞(A + BK₀, b)⁻¹`).
DECISION: "`K₀` is the gain of Lemma l17:lem:heymann" is any `K₀` with `(A + BK₀, b)`
controllable (the lemma's conclusion; the book's construction is one of them); "one such gain" is
stated for every such `v` and `K₀`. -/
private theorem mimo_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (hB : B ≠ 0) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (controllabilityMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
  have h2 : ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (controllabilityMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
    intro v _ K₀ hc₀ A₀ 𝒞 p k
    have hBv : B * Matrix.replicateCol (Fin 1) v = Matrix.replicateCol (Fin 1) (B *ᵥ v) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have : A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k) =
        A₀ + Matrix.replicateCol (Fin 1) (B *ᵥ v) * k := by
      rw [Matrix.mul_add, ← add_assoc, ← Matrix.mul_assoc, hBv]
    rw [this]
    exact (ackermann A₀ _ hc₀ χd hm hd).2.1
  refine ⟨?_, h2⟩
  obtain ⟨v, hv⟩ : ∃ v, B *ᵥ v ≠ 0 := by
    by_contra! h
    refine hB (Matrix.ext fun i j => ?_)
    have := congrFun (h (Pi.single j 1)) i
    rwa [mulVec_single_one] at this
  obtain ⟨K₀, hK₀⟩ := heymann A B hc v hv
  exact ⟨_, h2 v hv K₀ hK₀⟩

/-- `l17:thm:placement` For real `A`, `B` the following are equivalent: (i) `(A, B)` is
controllable; (ii) for every conjugate-closed multiset `{μ₁, …, μₙ}` of complex numbers there is a
real gain `K ∈ ℝ^{m×n}` such that the eigenvalues of `A + BK`, counted with multiplicity, are
`μ₁, …, μₙ`; (iii) for every monic real polynomial `χ_d` of degree `n` there is a real gain `K` with
`det(λI - A - BK) = χ_d(λ)`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii); the multiset is a list `μ : Fin n → ℂ` with the
`IsConjClosed`, "eigenvalues counted with multiplicity" is the factorization of the
complexified characteristic polynomial.
The book proves (i) ⇒ (iii) in §17.3–17.5 and completes it with l17:thm:mimo; the converses use
an uncontrollable mode (PBH left eigenvector), which no feedback moves. -/
private theorem eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (complexify (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) := by
  have fwd : (∀ T, 0 < T → ControllableOn A B T) →
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd := by
    intro hc χd hm hd
    by_cases hB : B = 0
    · subst hB
      have hn : Module.finrank ℝ (reachableSubspace A (0 : Matrix (Fin n) (Fin m) ℝ)) = n :=
        (controllableOn_iff_rank_ctrb A 0 one_pos).1 (hc 1 one_pos)
      have h0 : controllabilityMatrix A (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
        ext i q
        simp [controllabilityMatrix]
      have h0' : Module.finrank ℝ (reachableSubspace A (0 : Matrix (Fin n) (Fin m) ℝ)) = 0 := by
        rw [reachableSubspace, h0]
        simp
      obtain rfl : n = 0 := hn.symm.trans h0'
      refine ⟨0, ?_⟩
      rw [hm.natDegree_eq_zero.1 hd]
      exact Matrix.charpoly_isEmpty
    · exact (mimo_placement A B hc hB χd hm hd).1
  -- a real `c` that differs from the fixed mode `μ`
  have bwd : ∀ (μ : ℂ), (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly =
      (X - Polynomial.C (μ.re + 1)) ^ n) →
      (∀ K : Matrix (Fin m) (Fin n) ℝ, ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0) →
      False := by
    rintro μ ⟨K, hK⟩ hμ
    have h := hμ K
    rw [hK] at h
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C, eval_pow,
      eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h
    have := congrArg Complex.re h.1
    simp at this
  have hpow : ∀ c : ℝ, ((X - Polynomial.C c) ^ n : ℝ[X]).Monic ∧
      ((X - Polynomial.C c) ^ n : ℝ[X]).natDegree = n :=
    fun c => ⟨(monic_X_sub_C c).pow n, by rw [natDegree_pow, natDegree_X_sub_C, mul_one]⟩
  refine ⟨⟨fun hc μ hμ => ?_, fun h => ?_⟩, ⟨fwd, fun h => ?_⟩⟩
  · obtain ⟨χ, hχm, hχd, hmap⟩ := exists_real_of_isConjClosed μ hμ
    obtain ⟨K, hK⟩ := fwd hc χ hχm hχd
    exact ⟨K, by rw [charpoly_complexify_eq_map, hK, hmap]⟩
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    refine bwd μ ?_ hμ
    obtain ⟨K, hK⟩ := h (fun _ => ((μ.re + 1 : ℝ) : ℂ)) (by
      simp [IsConjClosed, Complex.conj_ofReal])
    refine ⟨K, (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective) ?_⟩
    rw [← charpoly_complexify_eq_map, hK, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
    rfl
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    exact bwd μ (h _ (hpow _).1 (hpow _).2) hμ

/-- `l17:thm:stab` `(A, B)` is stabilizable iff some gain `K ∈ ℝ^{m×n}` makes `A + BK` Hurwitz.
More precisely, with `P`, `r = dim ℛ(𝒞)`, `A₁₁`, `A₂₂`, `B₁` as in the controllability
decomposition (l15:thm:ctrb; `x = Pz`), for every `K₁ ∈ ℝ^{m×r}` the gain `K = [K₁ 0]P⁻¹` gives
`σ(A + BK) = σ(A₁₁ + B₁K₁) ∪ σ(A₂₂)`; the first set can be made any conjugate-closed multiset of
size `r` by choosing `K₁`; and `A + BK` is Hurwitz whenever `A₂₂` is Hurwitz and `K₁` places
`σ(A₁₁ + B₁K₁)` in the open left half-plane.
DECISION: stabilizable is the `IsStabilizable`; `P` is any basis matrix of the
decomposition (`IsCtrbBasis`; it includes the book's `P = I` when `r = n` and when
`B = 0`, `r = 0`, where `A₂₂ = P⁻¹AP`); `[K₁ 0]` is a gain `K̂ ∈ ℝ^{m×n}` whose columns `j ≥ r`
vanish, with `K₁ = colsOf (idxSet 0 r) K̂`; "any conjugate-closed multiset of size `r`" is a list
`μ` of length `r` with the `IsConjClosed`, placed with multiplicity. -/
private theorem isStabilizable_iff_exists_hurwitz_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K)) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify
              A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
  have hblock : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify
              A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
    intro P hP r A₁₁ A₂₂ B₁
    have hrn : r ≤ n := (Submodule.finrank_le _).trans (by simp)
    obtain ⟨-, -, -, -, -, -, hctrl⟩ := ctrb_decomposition_of_le A B r rfl hrn P hP
    have hspec : ∀ Kh : Matrix (Fin m) (Fin n) ℝ,
        spectrum ℂ (complexify (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (complexify (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (complexify A₂₂)
              :=
      spectrum_feedback_ctrbBasis A B P hP rfl
    refine ⟨fun Kh _ => hspec Kh, fun μ hμ => ?_, fun Kh _ h2 h1 =>
        (isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
    · obtain ⟨K₁, hK₁⟩ := ((eigenvalue_placement A₁₁ B₁).1.1 hctrl) μ hμ
      have her : ∀ a, (((idxSet (n := n) 0 r).orderEmbOfFin rfl a : Fin n) : ℕ) < r := fun a =>
        (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ a)).2
      set E : Matrix (Fin (idxSet (n := n) 0 r).card) (Fin n) ℝ :=
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix ((idxSet (n := n) 0 r).orderEmbOfFin rfl) id
      refine ⟨K₁ * E, fun i j hj => ?_, ?_⟩
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : (idxSet (n := n) 0 r).orderEmbOfFin rfl a ≠ j := fun h => by
          have := her a
          rw [h] at this
          omega
        simp [E, this]
      · have hE : colsOf (idxSet 0 r) (K₁ * E) = K₁ := by
          ext i b
          simp [colsOf, E, Matrix.mul_apply, Matrix.one_apply]
        rw [hE, hK₁]
    · rw [hspec Kh] at hμ
      rcases hμ with hμ | hμ
      · exact (isHurwitz_iff_forall_mem_spectrum _).1 h1 μ hμ
      · exact (isHurwitz_iff_forall_mem_spectrum _).1 h2 μ hμ
  refine ⟨⟨fun hst => ?_, fun ⟨K, hK⟩ => ?_⟩, hblock⟩
  · obtain ⟨P, hP⟩ := exists_isCtrbBasis A B
    obtain ⟨-, hplace, hhur⟩ := hblock P hP
    obtain ⟨Kh, hKh, hcp⟩ := hplace (fun _ => (-1 : ℂ)) (by simp [IsConjClosed])
    refine ⟨Kh * P⁻¹, hhur Kh hKh ((isHurwitz_iff_forall_mem_spectrum _).2 (hst P hP))
        ((isHurwitz_iff_forall_mem_spectrum _).2 fun μ hμ => ?_)⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Finset.prod_const, IsRoot,
      eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hμ
    rw [hμ.1]
    norm_num
  · rw [(pbh_stabilizable A B).2]
    rintro ⟨η, μ, hη, hηA, hre, hηB⟩
    have hsplit : complexify (A + B * K) = complexify A + complexify B * complexify K := by
      ext i j
      simp [complexify, Matrix.mul_apply]
    have hmem : μ ∈ spectrum ℂ (complexify (A + B * K)) := by
      refine mem_spectrum_of_left_eigvec hη ?_
      rw [hsplit, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηA, hηB, Matrix.zero_vecMul,
        add_zero]
    exact absurd ((isHurwitz_iff_forall_mem_spectrum _).1 hK μ hmem) (not_lt.2 hre)

/-- `l17:thm:dt` (part: general) `(A, B)` is reachable, `rank 𝒞(A, B) = n`, iff for every monic
real `χ_d` of degree `n` there is `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. If `(A, B)` is
not reachable, the eigenvalues of the unreachable block are eigenvalues of `A + BK` for every `K`,
and `A + BK` can be made Schur iff those eigenvalues lie in the open unit disk.
DECISION: "the unreachable block" is `A₂₂` of the controllability decomposition for any admissible
basis `P` (approved `IsCtrbBasis`, discrete-time decomposition l15:thm:dt). -/
private theorem dt_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((controllabilityMatrix A B).rank = n ↔ ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
      ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ((controllabilityMatrix A B).rank ≠ n → ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachableSubspace A B)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      (∀ K : Matrix (Fin m) (Fin n) ℝ, spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A + B
          * K))) ∧
      ((∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K)) ↔
        ∀ μ ∈ spectrum ℂ (complexify A₂₂), ‖μ‖ < 1)) := by
  refine ⟨(rank_ctrb_eq_iff_controllable A B).trans (eigenvalue_placement A B).2,
    fun _ P hP => ?_⟩
  intro r A₂₂
  have hPu := hP.1
  have hsub : ∀ K : Matrix (Fin m) (Fin n) ℝ,
      spectrum ℂ (complexify A₂₂) ⊆ spectrum ℂ (complexify (A + B * K)) := by
    intro K μ hμ
    have h := spectrum_feedback_ctrbBasis A B P hP rfl (K * P)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one] at h
    rw [h]
    exact Or.inr hμ
  refine ⟨hsub, ⟨fun ⟨K, hK⟩ μ hμ => (isSchur_iff_forall_mem_spectrum _).1 hK μ (hsub K hμ), fun h
      => ?_⟩⟩
  obtain ⟨-, hplace, -⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).2 P hP
  obtain ⟨Kh, -, hcp⟩ := hplace (fun _ => 0) (by simp [IsConjClosed])
  refine ⟨Kh * P⁻¹, (isSchur_iff_forall_mem_spectrum _).2 fun μ hμ => ?_⟩
  rw [spectrum_feedback_ctrbBasis A B P hP rfl Kh] at hμ
  rcases hμ with hμ | hμ
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hμ
    simp only [map_zero, sub_zero, Finset.prod_const, IsRoot, eval_pow, eval_X,
      pow_eq_zero_iff'] at hμ
    rw [hμ.1, norm_zero]
    exact one_pos
  · exact h μ hμ

/-- `l17:pro:deadbeat` If `u = Kx` is deadbeat then `(A + BK)ⁿ = 0`, so the closed-loop state
satisfies `x(k) = 0` for every `k ≥ n` and every `x(0)`. If `(A, B)` is reachable, a deadbeat gain
exists.
DECISION: the closed-loop state is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`; reachable is
`rank 𝒞(A, B) = n` (l17:thm:dt). -/
private theorem deadbeat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) →
      (A + B * K) ^ n = 0 ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) →
        ∀ k, n ≤ k → x k = 0) ∧
    ((controllabilityMatrix A B).rank = n → ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B *
        K)) := by
  refine ⟨fun K hK => ?_, fun hr => ?_⟩
  · have hn : (A + B * K) ^ n = 0 := by
      have := Matrix.aeval_self_charpoly (A + B * K)
      rwa [(isNilpotent_iff_charpoly_eq_X_pow _).1 hK, map_pow, aeval_X] at this
    refine ⟨hn, fun x hx k hk => ?_⟩
    have hpow : ∀ j, x j = (A + B * K) ^ j *ᵥ x 0 := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mulVec]
      | succ j ih =>
        rw [hx, ih, pow_succ', ← mulVec_mulVec, Matrix.add_mulVec, ← mulVec_mulVec]
    rw [hpow, ← Nat.add_sub_cancel' hk, pow_add, hn, Matrix.zero_mul, zero_mulVec]
  · obtain ⟨K, hK⟩ := (dt_placement A B).1.1 hr (X ^ n) (monic_X_pow n) (natDegree_X_pow n)
    exact ⟨K, (isNilpotent_iff_charpoly_eq_X_pow _).2 hK⟩

end S26

/-! ## From `OptimalControl/ScalarMatrix.lean` -/

section S31

open Matrix

/-- Helper (no book label, l21:ex:scalar, Ch. 23): `!![s] > 0` iff `s > 0`. -/
lemma posDef_one_one (s : ℝ) : (!![s] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ↔ 0 < s := by
  constructor
  · intro h
    have := h.dotProduct_mulVec_pos (x := ![1]) (by intro h0; simpa using congrFun h0 0)
    simpa [dotProduct, mulVec] using this
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; rfl)
      fun z hz => ?_
    have hz0 : z 0 ≠ 0 := fun h0 => hz (funext fun i => by fin_cases i; exact h0)
    simp [dotProduct, mulVec]
    have := mul_self_pos.2 hz0
    nlinarith

end S31

/-! ## From `OptimalControl/Riccati.lean` -/

section S32

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsDARESolution A B Q R P`: `P` solves the discrete-time algebraic Riccati equation (DARE)
`P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA` for the data `(A, B, Q, R)`: `P = Pᵀ`, `R + BᵀPB > 0`, and
`P` is a fixed point of the Riccati step, `P = riccatiStep A B Q R P`. Its gain is
`K = -(R + BᵀPB)⁻¹BᵀPA` (`lqrGain A B R P`) and its closed-loop matrix is `A + BK`. The
condition `R + BᵀPB > 0` makes the inverse in the equation a genuine inverse.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.3. -/
@[blueprint "def:isDARESolution"
  (title := "Discrete-time algebraic Riccati equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$. The
    \emph{discrete-time algebraic Riccati equation} (DARE) for the data $(A, B, Q, R)$ is the
    matrix equation
    \[
    P = Q + A^{\mathsf{T}} PA - A^{\mathsf{T}} PB\bigl(R + B^{\mathsf{T}}
    PB\bigr)^{-1}B^{\mathsf{T}} PA
    \]
    in the unknown $P \in \mathbb{R}^{n\times n}$; that is, $P$ is a fixed point of the Riccati
    step (\cref{def:riccatiStep}). A \emph{solution} of the DARE is a matrix $P$ with
    $P = P^{\mathsf{T}}$ and $R + B^{\mathsf{T}} PB > 0$ that satisfies this equation. To a
    solution $P$ are associated the \emph{gain}
    $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}) and the
    \emph{closed-loop matrix} $A + BK$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.3.
  -/)]
def IsDARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧ P = riccatiStep A B Q R P

end S32

/-! ## From `OptimalControl/LQRInfinite.lean` -/

section S34

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ihlqrCost Q R x u`: the infinite-horizon LQR cost
`J(x, u) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` of a state sequence `x` and an input sequence `u`,
in `EReal`, defined as the supremum over `N` of the partial sums `∑_{t<N}`; each partial sum is
the finite-horizon cost `lqrCost` with constant weights, horizon `N` and `Q_f = 0`. For `Q ≥ 0`,
`R > 0` the terms are nonnegative, so `J` is the sum of the series when it converges and `⊤`
when it diverges (`ihlqrCost_eq_tsum`, `ihlqrCost_eq_top_of_not_summable`); no junk value of
`tsum` enters. With `x` the states generated from `x(0) = x₀` by `U = (u(0), u(1), …)` this is
the cost `J(U)` of the infinite-horizon LQR problem, whose optimal cost `J⋆` is
`ihlqrValue A B Q R x₀`. The book's standing hypotheses (`Q ≥ 0`, `R > 0`) are not part of the
definition; the theorems assume them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.1. -/
@[blueprint "def:ihlqrCost"
  (title := "Infinite-horizon LQR cost")
  (statement := /-- Let $Q \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$, and let
    $x : \mathbb{N} \to \mathbb{R}^n$ and $u : \mathbb{N} \to \mathbb{R}^m$ be sequences. The
    \emph{infinite-horizon LQR cost} is the extended real number
    \[
    J(x, u) = \sup_{N \in \mathbb{N}}\ \sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) +
    u(t)^{\mathsf{T}} Ru(t)\bigr) \in [-\infty, \infty] ,
    \]
    the supremum of the partial sums, each of which is the finite-horizon LQR cost
    (\cref{def:lqrCost}) with constant weights $Q, R$, horizon $N$ and $Q_f = 0$. For
    $Q = Q^{\mathsf{T}} \ge 0$ and $R = R^{\mathsf{T}} > 0$ the terms are nonnegative, so
    \[
    J(x, u) = \sum_{t=0}^{\infty}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    \]
    when the series converges, and $J(x, u) = \infty$ when it diverges. When
    $x(0) = x_0, x(1), \dots$ are the states resulting from the input sequence
    $U = (u(0), u(1), \dots)$, this is the cost $J(U)$ of the \emph{infinite-horizon LQR
    problem}: find an input sequence that minimizes $J(U)$. Its least value
    $J^\star = \inf_U J(U)$ is the value $V(x_0)$ (\cref{def:ihlqrValue}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.1.
  -/)]
noncomputable def ihlqrCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : EReal :=
  ⨆ N : ℕ, ((lqrCost (fun _ => Q) (fun _ => R) 0 0 N x u : ℝ) : EReal)

/-- `ihlqrValue A B Q R z`: the value function `V(z)` of the infinite-horizon LQR problem, the
infimum in `EReal` of the infinite-horizon cost `J(x, u)` (`ihlqrCost`) over all state and input
sequences with `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)` for all `t`. It is `⊤` when no input has
finite cost. The optimal cost `J⋆` from `x₀` is `ihlqrValue A B Q R x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.2. -/
@[blueprint "def:ihlqrValue"
  (title := "Value function of the infinite-horizon LQR problem")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and $z \in \mathbb{R}^n$. The
    \emph{value function} of the infinite-horizon LQR problem is
    \[
    V(z) = \inf\bigl\{\, J(x, u) \;:\; x(0) = z,\ x(t+1) = Ax(t) + Bu(t) \text{ for all }
    t \in \mathbb{N} \,\bigr\} \in [-\infty, \infty] ,
    \]
    the infimum over all sequences $x : \mathbb{N} \to \mathbb{R}^n$,
    $u : \mathbb{N} \to \mathbb{R}^m$ of the infinite-horizon LQR cost (\cref{def:ihlqrCost});
    that is,
    \[
    V(z) = \inf_U\sum_{t=0}^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    \]
    subject to $x(0) = z$ and $x(t+1) = Ax(t) + Bu(t)$, the infimum over all input sequences
    $U = (u(0), u(1), \dots)$. $V(z) = \infty$ when no input has finite cost, and the optimal
    cost of the infinite-horizon LQR problem from $x_0$ is $J^\star = V(x_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.2.
  -/)]
noncomputable def ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) : EReal :=
  sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
    (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u}

/-- `IsStabilizingDARESolution A B Q R P`: `P` is a stabilizing solution of the discrete-time
algebraic Riccati equation (DARE): it solves the DARE (`IsDARESolution`), and its closed-loop
matrix `A + BK`, with `K = -(R + BᵀPB)⁻¹BᵀPA` the gain of `P` (`lqrGain A B R P`), is Schur
(`IsSchur`): every eigenvalue has `|λ| < 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.4. -/
@[blueprint "def:isStabilizingDARESolution"
  (title := "Stabilizing solution of the DARE")
  (latexEnv := "definition")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$. A matrix
    $P \in \mathbb{R}^{n\times n}$ is a \emph{stabilizing solution} of the DARE if it is a
    solution of the DARE (\cref{def:isDARESolution}) and its closed-loop matrix $A + BK$, where
    \[
    K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA
    \]
    (\cref{def:lqrGain}), is Schur (\cref{def:stability-isSchur}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.4.
  -/)]
def IsStabilizingDARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsDARESolution A B Q R P ∧ IsSchur (A + B * lqrGain A B R P)

/-- `IsRecedingHorizonLaw A B Q Qf R N κ`: the law `u(t) = κ_t(x(t))` is the receding-horizon
control (RHC) law with horizon `N` and terminal weight `Q_f`. At every time `t` and state `z`,
the `N`-step problem from `x(t) = z` is posed: minimize the cost-to-go
`J_t(x, u) = ∑_{j=t}^{t+N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(t + N)ᵀQ_f x(t + N)` (`lqrCost` over
the horizon `t + N` with constant weights) subject to `x(j + 1) = Ax(j) + Bu(j)` for
`t ≤ j < t + N`. The definition asks that a minimizing plan exists (its cost equals the value
`V_t(z)`, `lqrValue` with constant data) and that every minimizing plan has first input
`u(t) = κ_t(z)`. The book presumes the minimizing plan unique; here it is only required to start
with `κ_t(z)`. The RHC law applies `u(t) = κ_t(x(t))`, discards the rest of the plan and repeats
at `t + 1` from `x(t + 1)`, so its closed loop is `x(t + 1) = Ax(t) + Bκ_t(x(t))`. The law may
depend on `t`; that it is the constant feedback `u(t) = K^{rh}_N x(t)` is
`isRecedingHorizonLaw_iff`. The book's standing hypotheses (`N ≥ 1`, `Q, Q_f ≥ 0`, `R > 0`) are
not part of the definition; the theorems assume them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.5. -/
@[blueprint "def:isRecedingHorizonLaw"
  (title := "Receding-horizon control")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q, Q_f \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$, $N \in \mathbb{N}$ and
    $\kappa : \mathbb{N} \times \mathbb{R}^n \to \mathbb{R}^m$, written $\kappa_t(z)$. For a time
    $t$, let $J_t$ be the LQR cost-to-go (\cref{def:lqrCost}) from time $t$ over the horizon
    $t + N$ with constant weights $Q$, $R$ and terminal weight $Q_f$,
    \[
    J_t(x, u) = \sum_{j=t}^{t+N-1}\bigl(x(j)^{\mathsf{T}} Qx(j) + u(j)^{\mathsf{T}} Ru(j)\bigr)
    + x(t + N)^{\mathsf{T}} Q_fx(t + N) ,
    \]
    and $V_t$ the corresponding value function of the constant data $A, B, Q, R$
    (\cref{def:lqrValue}). A \emph{plan} from $(t, z)$ is a pair of sequences
    $x : \mathbb{N} \to \mathbb{R}^n$, $u : \mathbb{N} \to \mathbb{R}^m$ with $x(t) = z$ and
    $x(j + 1) = Ax(j) + Bu(j)$ for $t \le j < t + N$; it is \emph{minimizing} if
    $J_t(x, u) = V_t(z)$. Then $\kappa$ is the \emph{receding-horizon control} (RHC) law with
    horizon $N$ and terminal weight $Q_f$ if for every $t \in \mathbb{N}$ and
    $z \in \mathbb{R}^n$
    \begin{enumerate}
    \item there is a minimizing plan from $(t, z)$, and
    \item every minimizing plan $(x, u)$ from $(t, z)$ has first input $u(t) = \kappa_t(z)$.
    \end{enumerate}
    That is, at each time $t$, from the current state $x(t)$, the plan
    $\hat u(t), \dots, \hat u(t + N - 1)$ minimizes the $N$-step cost subject to the dynamics;
    the RHC law applies $u(t) = \hat u(t) = \kappa_t(x(t))$, discards the rest of the plan, and
    repeats at time $t + 1$ from $x(t + 1)$, so the closed loop is
    $x(t + 1) = Ax(t) + B\kappa_t(x(t))$. The book's standing hypotheses are $N \ge 1$,
    $Q = Q^{\mathsf{T}} \ge 0$, $Q_f = Q_f^{\mathsf{T}} \ge 0$ and $R = R^{\mathsf{T}} > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.5.
  -/)]
def IsRecedingHorizonLaw (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) : Prop :=
  ∀ (t : ℕ) (z : Fin n → ℝ),
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
    ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
      u t = κ t z

/-- Helper (no book label, l21:def:ihlqr): the partial sums of the infinite-horizon cost are the
approved `lqrCost` with `Q_f = 0`. -/
lemma ihlqr_lqrCost_zero (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) 0 0 N x u =
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
  rw [lqrCost, Finset.range_eq_Ico, zero_mulVec, dotProduct_zero, add_zero]

/-- Helper (no book label, l21:def:ihlqr): the cost as the supremum of its partial sums. -/
lemma ihlqrCost_eq_iSup (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
      (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) := by
  simp only [ihlqrCost, ihlqr_lqrCost_zero]

/-- For `Q ≥ 0` and `R > 0`, the LQR stage cost is nonnegative: `0 ≤ xᵀQx + uᵀRu` for every
`x` and `u`. Along the optimal closed loop `u(t) = Kx(t)` this is the inequality
`V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) + u(t)ᵀRu(t)) ≤ 0` of the book (the equality is
`dotProduct_mulVec_succ_sub_eq_of_tendsto_riccati`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.5. -/
@[blueprint "thm:ihlqr-stage-nonneg"
  (title := "The LQR stage cost is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Then for every $x \in \mathbb{R}^n$
    and $u \in \mathbb{R}^m$,
    \[
    0 \le x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.5.
  -/)
  (proof := /-- $x^{\mathsf{T}} Qx \ge 0$ as $Q \ge 0$, and $u^{\mathsf{T}} Ru \ge 0$ as
    $R > 0$. -/)]
lemma ihlqr_stage_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  add_nonneg (by simpa using hQ.dotProduct_mulVec_nonneg x) (lqr_res_nonneg hR u)

/-- Helper (no book label, l21:def:ihlqr): the partial sums are monotone. -/
lemma ihlqr_partial_mono {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Monotone (fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) :=
  monotone_nat_of_le_succ fun N => by
    simp only [Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg hQ hR (x N) (u N)]

/-- Helper (no book label, l21:def:ihlqr): the supremum in `EReal` of a monotone real sequence
with a finite limit is that limit. -/
lemma ereal_iSup_eq_of_tendsto {s : ℕ → ℝ} (hs : Monotone s) {L : ℝ}
    (h : Tendsto s atTop (𝓝 L)) : ⨆ N, (s N : EReal) = L :=
  tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab => EReal.coe_le_coe_iff.2 (hs hab))
    ((continuous_coe_real_ereal.tendsto L).comp h)

/-- Helper (no book label, l21:def:ihlqr): the supremum of a real sequence tending to `∞` is
`⊤`. -/
lemma ereal_iSup_eq_top {s : ℕ → ℝ} (h : Tendsto s atTop atTop) : ⨆ N, (s N : EReal) = ⊤ := by
  rw [iSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, EReal.bot_lt_coe _⟩
  | coe r =>
    obtain ⟨N, hN⟩ := (h.eventually_gt_atTop r).exists
    exact ⟨N, EReal.coe_lt_coe_iff.2 hN⟩
  | top => exact absurd hb (lt_irrefl _)

/-- Helper (no book label, l21:def:ihlqr): a cost whose partial sums tend to `L` equals `L`. -/
lemma ihlqrCost_eq_of_tendsto {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {L : ℝ}
    (h : Tendsto (fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)))
      atTop (𝓝 L)) : ihlqrCost Q R x u = L := by
  rw [ihlqrCost_eq_iSup]; exact ereal_iSup_eq_of_tendsto (ihlqr_partial_mono hQ hR x u) h

/-- Helper (no book label, l21:def:ihlqr): each partial sum is below the cost. -/
lemma partial_le_ihlqrCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    (((∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) ≤
      ihlqrCost Q R x u := by
  rw [ihlqrCost_eq_iSup]
  exact le_iSup (fun N : ℕ => (((∑ t ∈ Finset.range N,
    (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) N

/-- Helper (no book label, l21:def:value): the value is below the cost of every trajectory. -/
lemma ihlqrValue_le_cost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    ihlqrValue A B Q R (x 0) ≤ ihlqrCost Q R x u :=
  sInf_le ⟨x, u, rfl, hx, rfl⟩

/-- Helper (no book label, l21:def:value): a lower bound of every trajectory's cost bounds the
value. -/
lemma le_ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) (c : EReal)
    (h : ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) → c ≤ ihlqrCost Q R x u) :
    c ≤ ihlqrValue A B Q R z := by
  refine le_sInf ?_
  rintro _ ⟨x, u, hx0, hx, rfl⟩
  exact h x u hx0 hx

/-- Helper (no book label): `aₖᵀDbₖ → 0` when `aₖ, bₖ → 0`. -/
lemma tendsto_bilin_zero {α : Type*} {l : Filter α} {a b : α → Fin n → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (D : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k => a k ⬝ᵥ (D *ᵥ b k)) l (𝓝 0) := by
  have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ (D *ᵥ q.2)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have h := (hc.tendsto (0, 0)).comp (ha.prodMk_nhds hb)
  simp only [Function.comp_def, zero_dotProduct] at h
  exact h

/-- Helper (no book label, l21:pro:feedbackcost): a nilpotent matrix is Schur. -/
lemma isSchur_of_isNilpotent {M : Matrix (Fin n) (Fin n) ℝ} (h : IsNilpotent M) : IsSchur M := by
  rw [← tendsto_of_rec_iff_isSchur]
  intro e he
  obtain ⟨k, hk⟩ := h
  refine tendsto_atTop_of_eventually_const (i₀ := k) fun j hj => ?_
  rw [eq_pow_mulVec_of_rec he j, ← Nat.add_sub_cancel' hj, pow_add, hk, Matrix.zero_mul,
    zero_mulVec]

/-- Helper (no book label, l21:pro:feedbackcost): a stabilizable pair has a Schur closed loop. -/
lemma exists_isSchur_of_isStabilizableDT {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hAB : IsStabilizableDT A B) :
    ∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K) := by
  by_cases hr : (controllabilityMatrix A B).rank = n
  · obtain ⟨K, hK⟩ := (deadbeat A B).2 hr
    exact ⟨K, isSchur_of_isNilpotent hK⟩
  · obtain ⟨P, hP⟩ := exists_isCtrbBasis A B
    exact ((dt_placement A B).2 hr P hP).2.2 (hAB P hP)

/-- Helper (no book label, l21:pro:feedbackcost): for `M` Schur, `D = MᵀDM` forces `D = 0`. -/
lemma eq_zero_of_stein_homog {M D : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M)
    (hD : D = Mᵀ * D * M) : D = 0 := by
  have hk : ∀ k : ℕ, D = (Mᵀ) ^ k * D * M ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc D = (Mᵀ) ^ k * D * M ^ k := ih
        _ = (Mᵀ) ^ k * (Mᵀ * D * M) * M ^ k := by rw [← hD]
        _ = (Mᵀ) ^ (k + 1) * D * M ^ (k + 1) := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
  have hv := (isSchur_iff_tendsto_pow_mulVec M).1 hM
  ext i j
  have he : ∀ k : ℕ, D i j = (M ^ k *ᵥ Pi.single i 1) ⬝ᵥ (D *ᵥ (M ^ k *ᵥ Pi.single j 1)) := by
    intro k
    rw [lqr_bil, transpose_pow, ← hk k]
    simp [mulVec, dotProduct, Pi.single_apply]
  have hlim := tendsto_bilin_zero (hv (Pi.single i 1)) (hv (Pi.single j 1)) D
  simp only [← he] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Helper (no book label, l21:pro:feedbackcost): for `M` Schur and `W ≥ 0` the Stein equation
`P = MᵀPM + W` has a symmetric solution. -/
lemma exists_stein_solution {M W : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M)
    (hW : W.PosSemidef) : ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ P = Mᵀ * P * M + W := by
  obtain ⟨K₀, ρ₀, -, hρ₀0, hρ₀1, hK₀⟩ :=
    matNorm2_pow_le_of_spectrum_lt_one M ((isSchur_iff_forall_mem_spectrum _).1 hM)
  have hst := stein_solution_of_pow_bound M K₀ ρ₀ hρ₀0 hρ₀1 hK₀
  obtain ⟨P1, ⟨hs1, he1⟩, -⟩ := hst (1 + W) (PosDef.one.add_posSemidef hW)
  obtain ⟨P2, ⟨hs2, he2⟩, -⟩ := hst 1 PosDef.one
  refine ⟨P1 - P2, by rw [transpose_sub, hs1, hs2], ?_⟩
  have h : Mᵀ * (P1 - P2) * M - (P1 - P2) = -W := by
    have : Mᵀ * (P1 - P2) * M - (P1 - P2) = (Mᵀ * P1 * M - P1) - (Mᵀ * P2 * M - P2) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [this, he1, he2]; abel
  rw [eq_comm, ← sub_eq_zero,
    show Mᵀ * (P1 - P2) * M + W - (P1 - P2) = (Mᵀ * (P1 - P2) * M - (P1 - P2)) + W by abel, h,
    neg_add_cancel]

/-- Helper (no book label, l21:pro:feedbackcost): along `x(t + 1) = Mx(t)`, a solution of
`P = MᵀPM + W` telescopes: `∑_{t<N} x(t)ᵀWx(t) = x(0)ᵀPx(0) - x(N)ᵀPx(N)`. -/
lemma stein_telescope {M P W : Matrix (Fin n) (Fin n) ℝ} (hP : P = Mᵀ * P * M + W)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = M *ᵥ x t) (N : ℕ) :
    ∑ t ∈ Finset.range N, x t ⬝ᵥ (W *ᵥ x t) = x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hx N]
    have h1 : x N ⬝ᵥ (P *ᵥ x N) = (M *ᵥ x N) ⬝ᵥ (P *ᵥ (M *ᵥ x N)) + x N ⬝ᵥ (W *ᵥ x N) := by
      conv_lhs => rw [hP]
      rw [add_mulVec, dotProduct_add, lqr_bil]
    linarith

/-- Helper (no book label, l21:pro:feedbackcost): the closed-loop stage cost is the quadratic form
of `Q + KᵀRK`. -/
lemma feedback_stage (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, lqr_bil]

/-- Helper (no book label, l21:pro:feedbackcost): with `A + BK` Schur and `P_K` solving the Stein
equation, the partial costs of `u = Kx` tend to `x(0)ᵀP_K x(0)`. -/
lemma feedback_partial_tendsto {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : IsSchur (A + B * K)) {PK : Matrix (Fin n) (Fin n) ℝ}
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) (x : ℕ → Fin n → ℝ)
    (hx : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t) :
    Tendsto (fun N => ∑ t ∈ Finset.range N,
      (x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)))) atTop
      (𝓝 (x 0 ⬝ᵥ (PK *ᵥ x 0))) := by
  rw [add_assoc] at hPK
  have hx0 : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hK x hx
  have h := (tendsto_bilin_zero hx0 hx0 PK).const_sub (x 0 ⬝ᵥ (PK *ᵥ x 0))
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [← stein_telescope hPK x hx N]
  exact Finset.sum_congr rfl fun t _ => (feedback_stage Q R K (x t)).symm

/-- Helper (no book label, l21:pro:feedbackcost): the content of l21:pro:feedbackcost, ahead of
l21:pro:controllable, which uses it. -/
lemma feedbackcost_aux (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) := by
  set M := A + B * K with hM
  have hQs : Qᵀ = Q := lqr_transpose_of_psd _hQ
  have hRs : Rᵀ = R := lqr_transpose_of_psd _hR.posSemidef
  have huniq : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      P = Mᵀ * P * M + Q + Kᵀ * R * K → P = PK := by
    intro P hP
    have hD : P - PK = Mᵀ * (P - PK) * M := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      nth_rewrite 1 [hP]; nth_rewrite 1 [hPK]; abel
    exact sub_eq_zero.mp (eq_zero_of_stein_homog hK hD)
  have hsymm : PKᵀ = PK := by
    refine huniq _ ?_
    conv_lhs => rw [hPK]
    simp only [transpose_add, transpose_mul, transpose_transpose, hQs, hRs, Matrix.mul_assoc]
  refine ⟨⟨PK, hPK, huniq⟩, ?_, fun x₀ x hx0 hx => ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsymm]) fun z => ?_
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => M *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = M *ᵥ x t := fun t => hx t (Nat.zero_le t)
    have h := feedback_partial_tendsto hK hPK x hx'
    rw [hx0] at h
    simp only [star_trivial]
    exact ge_of_tendsto' h fun N => Finset.sum_nonneg fun t _ =>
      ihlqr_stage_nonneg _hQ _hR _ _
  · rw [← hx0]
    exact ihlqrCost_eq_of_tendsto _hQ _hR x _ (feedback_partial_tendsto hK hPK x hx)

/-- Completing the square on the infinite horizon: let `P` solve the DARE (`IsDARESolution`),
`S = R + BᵀPB` and `K = -S⁻¹BᵀPA` its gain (`lqrGain`). Along every trajectory
`x(t + 1) = Ax(t) + Bu(t)` and for every `N`,
`∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))
  = x(0)ᵀPx(0) - x(N)ᵀPx(N) + ∑_{t<N} (u(t) - Kx(t))ᵀS(u(t) - Kx(t))`.
The book states it for `N ≥ 1` under the standing hypotheses; it holds for every `N` and needs
only `R > 0`, no sign on `Q`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 21.1. -/
@[blueprint "thm:dare-telescope"
  (title := "Completing the square on the infinite horizon")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, and
    let $P$ be a solution of the DARE (\cref{def:isDARESolution}), with
    $S = R + B^{\mathsf{T}} PB > 0$ and gain $K = -S^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}).
    Let $x : \mathbb{N} \to \mathbb{R}^n$ and $u : \mathbb{N} \to \mathbb{R}^m$ satisfy
    $x(t+1) = Ax(t) + Bu(t)$ for all $t$. Then for every $N \in \mathbb{N}$,
    \[
    \begin{aligned}
    &\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)\\
    &\qquad = x(0)^{\mathsf{T}} Px(0) - x(N)^{\mathsf{T}} Px(N)
    + \sum_{t=0}^{N-1}\bigl(u(t) - Kx(t)\bigr)^{\mathsf{T}} S\bigl(u(t) - Kx(t)\bigr) .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~21.1.
  -/)
  (proof := /-- Induction on $N$; the case $N = 0$ is $0 = 0$. For the step it suffices that for
    every $x$ and $u$, with $x^+ = Ax + Bu$,
    \[
    x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru + (x^+)^{\mathsf{T}} Px^+ - x^{\mathsf{T}} Px = (u -
    Kx)^{\mathsf{T}} S(u - Kx) .
    \]
    Expanding, $(Ax + Bu)^{\mathsf{T}} P(Ax + Bu) = x^{\mathsf{T}} A^{\mathsf{T}} PAx +
    2u^{\mathsf{T}} B^{\mathsf{T}} PAx + u^{\mathsf{T}} B^{\mathsf{T}} PBu$ ($P$ symmetric), so the
    left side equals $x^{\mathsf{T}}(Q + A^{\mathsf{T}} PA - P)x + u^{\mathsf{T}} Su +
    2u^{\mathsf{T}} B^{\mathsf{T}} PAx$. By the DARE, $Q + A^{\mathsf{T}} PA - P =
    A^{\mathsf{T}} PBS^{-1}B^{\mathsf{T}} PA = K^{\mathsf{T}} SK$, and $B^{\mathsf{T}} PA = -SK$.
    Hence the left side is $x^{\mathsf{T}} K^{\mathsf{T}} SKx + u^{\mathsf{T}} Su -
    2u^{\mathsf{T}} SKx = (u - Kx)^{\mathsf{T}} S(u - Kx)$. -/)]
lemma dare_telescope {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (N : ℕ) :
    ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) +
        ∑ t ∈ Finset.range N, (u t - lqrGain A B R P *ᵥ x t) ⬝ᵥ
          ((R + Bᵀ * P * B) *ᵥ (u t - lqrGain A B R P *ᵥ x t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e := lqr_step_identity A B Q R P (lqr_transpose_of_psd hR.posSemidef) hP.1
      (isUnit_iff_ne_zero.mpr hP.2.1.det_pos.ne') (x N) (u N)
    rw [← hP.2.2, ← hx N] at e
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    linarith

/-- Helper (no book label, l21:thm:dare): at constant data the backward Riccati sequence is the
iterated Riccati step, `P_t = riccatiStep^{N-t}(Q_f)`. -/
lemma riccatiSeq_const_eq_iterate (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) :
    ∀ k t, t + k = N →
      riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t =
        (riccatiStep A B Q R)^[k] Qf := by
  intro k
  induction k with
  | zero => intro t ht; obtain rfl : t = N := by omega
            rw [riccatiSeq_self]; rfl
  | succ k ih =>
    intro t ht
    rw [riccatiSeq_of_lt _ _ _ _ _ _ (by omega : t < N), ih (t + 1) (by omega),
      Function.iterate_succ_apply']

/-- Helper (no book label, l21:thm:dare): the Riccati iterates from `Q_f ≥ 0` are positive
semidefinite. -/
lemma iterate_riccatiStep_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) :
    ((riccatiStep A B Q R)^[N] Qf).PosSemidef := by
  rw [← riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega)]
  exact riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ) (fun _ => hR) hQf
    0 (Nat.zero_le N)

/-- Helper (no book label, l21:thm:dare): `x(0)ᵀP^{(N)}_{Q_f}x(0) ≤ ∑_{t<N} (xᵀQx + uᵀRu) +
x(N)ᵀQ_f x(N)` along every trajectory (the minimum `N`-step cost), with equality for some
trajectory from every `z`. -/
lemma iterate_quad_le {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    x 0 ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ x 0) ≤
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        x N ⬝ᵥ (Qf *ᵥ x N) := by
  have h := lqrCost_eq_riccati (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
    (R := fun _ => R) (fun _ => hQ) (fun _ => hR) hQf (Nat.zero_le N) x u (fun j _ _ => hx j)
  rw [riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega)] at h
  have hs := Finset.sum_nonneg (s := Finset.Ico 0 N) (fun j hj =>
    lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
      (fun _ => hQ) (fun _ => hR) hQf (Finset.mem_Ico.mp hj).2)
      (u j - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
        (j + 1)) *ᵥ x j))
  have hc : lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N) := by
    rw [lqrCost, Finset.range_eq_Ico]
  rw [← hc, h]
  linarith

/-- Helper (no book label, l21:thm:dare): the minimum `N`-step cost is attained. -/
lemma iterate_quad_attained {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) (z : Fin n → ℝ) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        x N ⬝ᵥ (Qf *ᵥ x N) = z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z) := by
  set Ps := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
  obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B)
    (fun j => lqrGain A B R (Ps (j + 1))) 0 z
  refine ⟨x, fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t, hx0, fun t => hx t (Nat.zero_le t), ?_⟩
  have h := lqrCost_eq_riccati (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
    (R := fun _ => R) (fun _ => hQ) (fun _ => hR) hQf (Nat.zero_le N) x
    (fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t) (fun j _ _ => hx j (Nat.zero_le j))
  rw [riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega), hx0] at h
  have hc : lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x
      (fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t) =
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + (lqrGain A B R (Ps (t + 1)) *ᵥ x t) ⬝ᵥ
        (R *ᵥ (lqrGain A B R (Ps (t + 1)) *ᵥ x t)))) + x N ⬝ᵥ (Qf *ᵥ x N) := by
    rw [lqrCost, Finset.range_eq_Ico]
  rw [← hc, h]
  simp [Ps]

/-- Helper (no book label, l21:thm:dare): the standard basis vector `e_i`. -/
lemma single_quad (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Pi.single a (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single b 1) = X a b := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l21:thm:dare): polarization, the entries of a symmetric matrix from its
quadratic form. -/
lemma polar_entry (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) (i j : Fin n) :
    X i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (X *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      Pi.single i 1 ⬝ᵥ (X *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (X *ᵥ Pi.single j 1)) / 2 := by
  have hji : X j i = X i j := by simpa using congrFun (congrFun hX i) j
  rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, single_quad, single_quad,
    single_quad, single_quad, hji]
  ring

/-- Helper (no book label, l21:thm:dare): symmetric matrices with the same quadratic form are
equal. -/
lemma eq_of_quad_eq {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (h : ∀ z, z ⬝ᵥ (X *ᵥ z) = z ⬝ᵥ (Y *ᵥ z)) : X = Y := by
  ext i j; rw [polar_entry X hX, polar_entry Y hY, h, h, h]

/-- Helper (no book label, l21:thm:dare): symmetric matrices whose quadratic forms converge
converge. -/
lemma exists_tendsto_of_quad {X : ℕ → Matrix (Fin n) (Fin n) ℝ} (hs : ∀ N, (X N)ᵀ = X N)
    (h : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 c)) :
    ∃ P, Tendsto X atTop (𝓝 P) := by
  choose c hc using h
  refine ⟨fun i j => (c (Pi.single i 1 + Pi.single j 1) - c (Pi.single i 1) -
    c (Pi.single j 1)) / 2, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
  refine (((hc _).sub (hc _)).sub (hc _)).div_const 2 |>.congr fun N => ?_
  exact (polar_entry (X N) (hs N) i j).symm

/-- Helper (no book label, l21:thm:dare): the quadratic form is continuous in the matrix. -/
lemma tendsto_quad {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : Tendsto X atTop (𝓝 P)) (z : Fin n → ℝ) :
    Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := by
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (M *ᵥ z)) := by fun_prop
  exact (hc.tendsto P).comp h

/-- Helper (no book label, l21:thm:dare): symmetric matrices whose quadratic forms converge to
those of a symmetric `P` converge to `P`. -/
lemma tendsto_of_quad_tendsto {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ N, (X N)ᵀ = X N) (hP : Pᵀ = P)
    (h : ∀ z, Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    Tendsto X atTop (𝓝 P) := by
  obtain ⟨P', hP'⟩ := exists_tendsto_of_quad hs fun z => ⟨_, h z⟩
  have hsym : P'ᵀ = P' := by
    have h1 : Tendsto (fun N => (X N)ᵀ) atTop (𝓝 P'ᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P').comp hP'
    simp only [hs] at h1
    exact tendsto_nhds_unique h1 hP'
  have : P' = P := eq_of_quad_eq hsym hP fun z => tendsto_nhds_unique (tendsto_quad hP' z) (h z)
  rwa [this] at hP'

/-- Helper (no book label, l21:thm:dare): the Riccati step is continuous where `R + BᵀPB` is
invertible. -/
lemma riccatiStep_continuousAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hS : (R + Bᵀ * P * B).det ≠ 0) : ContinuousAt (riccatiStep A B Q R) P := by
  have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => R + Bᵀ * X * B) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (R + Bᵀ * X * B)⁻¹) P :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hS)).comp
      h2.continuousAt
  have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
      Q + Aᵀ * q.1 * A - Aᵀ * q.1 * B * q.2 * Bᵀ * q.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub ((((((continuous_const.matrix_mul continuous_fst).matrix_mul
        continuous_const).matrix_mul continuous_snd).matrix_mul continuous_const).matrix_mul
          continuous_fst).matrix_mul continuous_const)
  have h := hF.continuousAt.comp (x := P) (continuousAt_id.prodMk hinv)
  exact h

/-- Helper (no book label, l21:thm:dare): a symmetric matrix with nonnegative quadratic form is
positive semidefinite. -/
lemma psd_of_quad {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X)
    (h : ∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z)) : X.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX]) fun z => by simpa using h z

/-- Helper (no book label): `zᵀXz ≥ 0` for `X ≥ 0`. -/
lemma quad_nonneg {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (z : Fin n → ℝ) :
    0 ≤ z ⬝ᵥ (X *ᵥ z) := by
  simpa using hX.dotProduct_mulVec_nonneg z

/-- Helper (no book label, l21:thm:stability): a matrix with `n` columns and a nonzero kernel
vector has rank `< n`. -/
lemma rank_lt_of_mulVec_eq_zero {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin n) K) {v : Fin n → K} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) : M.rank < n := by
  have := Fintype.ofFinite ι
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hb
    exact hv ((LinearMap.ker_eq_bot'.1 hb) v (by simpa using hMv))
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 => hk (Submodule.finrank_eq_zero.1 h0)
  rw [Module.finrank_fin_fun] at h
  rw [Matrix.rank]
  omega

/-- Helper (no book label, l21:thm:stability): `Q + KᵀRK + (A + BK)ᵀP(A + BK) = P` for a DARE
solution `P` (the Joseph form), `K = lqrGain A B R P`. -/
lemma dare_joseph {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDARESolution A B Q R P) :
    P = (A + B * lqrGain A B R P)ᵀ * P * (A + B * lqrGain A B R P) + Q +
      (lqrGain A B R P)ᵀ * R * lqrGain A B R P := by
  have h := (riccatiStep_eq_gain A B Q R P (isUnit_iff_ne_zero.mpr hP.2.1.det_pos.ne')).2.2
  rw [← hP.2.2] at h
  exact h.trans (by abel)

/-- Helper (no book label, l21:thm:stability): for a DARE solution `P ≥ 0` with `Q = CᵀC` and
`(A, C)` detectable, the closed loop `A + BK` is Schur. -/
lemma isSchur_of_dare_detectable {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAC : IsDetectableDT A C) (hP : IsDARESolution A B Q R P)
    (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) : IsSchur (A + B * lqrGain A B R P) := by
  rw [isSchur_iff_forall_mem_spectrum]
  intro μ hμ
  by_contra hlt
  push Not at hlt
  set K := lqrGain A B R P with hK
  set F := A + B * K with hF
  obtain ⟨η, hη0, hη⟩ :=
    (exists_mulVec_eq_smul_iff_det (complexify F) μ).2 ((mem_spectrum_iff_det (complexify F) μ).1
        hμ)
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hFa : F *ᵥ a = μ.re • a - μ.im • b := by
    ext i
    have h := congrArg (fun v => (v i).re) hη
    simp only [obsg_re_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    exact h
  have hFb : F *ᵥ b = μ.im • a + μ.re • b := by
    ext i
    have h := congrArg (fun v => (v i).im) hη
    simp only [obsg_im_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_im] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    rw [h]
    ring
  have hJ : P = Fᵀ * P * F + Q + Kᵀ * R * K := dare_joseph hP
  have hq : ∀ v, v ⬝ᵥ (P *ᵥ v) = (F *ᵥ v) ⬝ᵥ (P *ᵥ (F *ᵥ v)) + (C *ᵥ v) ⬝ᵥ (C *ᵥ v) +
      (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) := by
    intro v
    conv_lhs => rw [hJ]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hQC, obsg_quad_gram, ← lqr_bil,
      ← lqr_bil]
  have hPs : Pᵀ = P := hP.1
  have hsym := obsg_dot_symm P hPs a b
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqa hqb
  have hn : 1 ≤ μ.re * μ.re + μ.im * μ.im := by
    have h1 : 1 ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h1
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hpa := hPn a
  have hpb := hPn b
  have hprod : 0 ≤ (μ.re * μ.re + μ.im * μ.im - 1) * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsum : (C *ᵥ a) ⬝ᵥ (C *ᵥ a) + (K *ᵥ a) ⬝ᵥ (R *ᵥ (K *ᵥ a)) +
      ((C *ᵥ b) ⬝ᵥ (C *ᵥ b) + (K *ᵥ b) ⬝ᵥ (R *ᵥ (K *ᵥ b))) ≤ 0 := by nlinarith
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by linarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by linarith)
  have hAa : A *ᵥ a = F *ᵥ a := by rw [hF, add_mulVec, ← mulVec_mulVec, hKa, mulVec_zero, add_zero]
  have hAb : A *ᵥ b = F *ᵥ b := by rw [hF, add_mulVec, ← mulVec_mulVec, hKb, mulVec_zero, add_zero]
  have hAη : complexify A *ᵥ η = μ • η := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec, hAa, ← obsg_re_mulVec, hη]
    · rw [obsg_im_mulVec, hAb, ← obsg_im_mulVec, hη]
  have hCη : complexify C *ᵥ η = 0 := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec]
      exact congrFun hCa i
    · rw [obsg_im_mulVec]
      exact congrFun hCb i
  have hker : (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)) *ᵥ η =
      0 := by
    rw [fromRows_mulVec, sub_mulVec, hAη, hCη, smul_mulVec, one_mulVec, sub_self]
    ext i; cases i <;> rfl
  have hrank := (dt_pbh A B C).2.1 hAC μ hlt
  exact absurd hrank (rank_lt_of_mulVec_eq_zero _ hη0 hker).ne

/-- Helper (no book label, l21:thm:stability): a Schur matrix gives an exponentially stable
`x(t + 1) = Mx(t)`. -/
lemma isExponentiallyStableDT_of_isSchur {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M) :
    IsExponentiallyStableDT (fun y => M *ᵥ y) Set.univ := by
  obtain ⟨K, ρ, hK, hρ0, hρ1, hb⟩ :=
    matNorm2_pow_le_of_spectrum_lt_one M ((isSchur_iff_forall_mem_spectrum _).1 hM)
  refine ⟨K, -Real.log ρ, 1, hK, by linarith [Real.log_neg hρ0 hρ1], one_pos, fun x₀ _ t =>
    ⟨Set.mem_univ _, ?_⟩⟩
  rw [iterate_mulVec_eq_pow_mulVec]
  have he : Real.exp (-(-Real.log ρ) * t) = ρ ^ t := by
    rw [neg_neg, mul_comm, ← Real.log_pow, Real.exp_log (pow_pos hρ0 t)]
  rw [he]
  exact (sqrt_mulVec_le_matNorm2 _ _).trans
    (mul_le_mul_of_nonneg_right (hb t) (Real.sqrt_nonneg _))

/-- Helper (no book label, l21:thm:stability): along any trajectory, a DARE solution `P'`
satisfies `x(0)ᵀP'x(0) - x(N)ᵀP'x(N) ≤ ∑_{t<N} (xᵀQx + uᵀRu)`. -/
lemma dare_quad_sub_le {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (N : ℕ) :
    x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) ≤
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
  rw [dare_telescope hR hP x u hx N]
  linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.range N) => lqr_res_nonneg hP.2.1
    (u t - lqrGain A B R P *ᵥ x t)]

/-- Helper (no book label, l21:thm:stability): along its own closed loop, a DARE solution
telescopes exactly: `∑_{t<N} (xᵀQx + (Kx)ᵀR(Kx)) = x(0)ᵀPx(0) - x(N)ᵀPx(N)`. -/
lemma dare_loop_partial {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ)
    (hx : ∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) (N : ℕ) :
    ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
      (lqrGain A B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (lqrGain A B R P *ᵥ x t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) := by
  rw [dare_telescope hR hP x _ (fun t => by rw [hx, add_mulVec, mulVec_mulVec]) N]
  simp

/-- Helper (no book label, l21:pro:necessary): a matrix with `n` columns of rank `< n` has a
nonzero kernel vector. -/
lemma exists_mulVec_eq_zero_of_rank_lt {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin n) K) (h : M.rank < n) : ∃ v : Fin n → K, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have := Fintype.ofFinite ι
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  rw [Matrix.rank] at h
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at h2; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv0, by simpa using hv⟩

/-- Helper (no book label, l21:pro:necessary): a pair with a Schur closed loop is stabilizable. -/
lemma isStabilizableDT_of_isSchur {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsSchur (A + B * K)) : IsStabilizableDT A B := by
  rw [(dt_pbh A B (0 : Matrix (Fin 1) (Fin n) ℝ)).1]
  intro μ hμ
  by_contra hne
  set M := fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B) with hM
  have hlt : Mᵀ.rank < n := by
    rw [rank_transpose]
    exact lt_of_le_of_ne (by simpa using rank_le_card_height M) hne
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_of_rank_lt _ hlt
  rw [mulVec_transpose, hM, vecMul_fromCols] at hw
  have h1 : w ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) = 0 := funext fun i => by
    simpa using congrFun hw (Sum.inl i)
  have h2 : w ᵥ* complexify B = 0 := funext fun i => by simpa using congrFun hw (Sum.inr i)
  have hA : w ᵥ* complexify A = μ • w := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h1
    exact h1.symm
  have hcl : complexify (A + B * K) = complexify A + complexify B * complexify K := by
    rw [← complexify_mul]; ext i j; simp [complexify]
  have hev : w ᵥ* complexify (A + B * K) = μ • w := by
    rw [hcl, vecMul_add, ← vecMul_vecMul, h2, zero_vecMul, add_zero, hA]
  exact absurd ((isSchur_iff_forall_mem_spectrum _).1 hK μ (mem_spectrum_of_left_eigvec hw0 hev))
      (not_lt.2 hμ)

/-- Helper (no book label, l21:thm:dare, l21:pro:necessary): if the quadratic forms of the
Riccati iterates `P^{(N)}` are bounded, the iterates converge to a positive semidefinite solution
of the DARE. -/
lemma riccati_iterates_limit {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hb : ∀ z, ∃ c, ∀ N, z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ c) :
    ∃ P, Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P := by
  set Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0 with hPit
  have hPit_psd : ∀ N, (Pit N).PosSemidef := fun N =>
    iterate_riccatiStep_posSemidef hQ hR PosSemidef.zero N
  have hPit_symm : ∀ N, (Pit N)ᵀ = Pit N := fun N => lqr_transpose_of_psd (hPit_psd N)
  have hmono : ∀ z N, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (Pit (N + 1) *ᵥ z) := by
    intro z N
    obtain ⟨x, u, hx0, hx, he⟩ :=
      iterate_quad_attained (A := A) (B := B) hQ hR PosSemidef.zero (N + 1) z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at he
    have h1 := iterate_quad_le (Qf := 0) hQ hR PosSemidef.zero N x u hx
    simp only [zero_mulVec, dotProduct_zero, add_zero, hx0] at h1
    simp only [hPit]
    rw [← he, Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg hQ hR (x N) (u N)]
  have hconv : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (Pit N *ᵥ z)) atTop (𝓝 c) := fun z => by
    obtain ⟨c, hc⟩ := hb z
    exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (hmono z))
      ⟨c, by rintro _ ⟨N, rfl⟩; exact hc N⟩⟩
  obtain ⟨P, hP⟩ := exists_tendsto_of_quad hPit_symm hconv
  have hPs : Pᵀ = P := by
    have h1 : Tendsto (fun N => (Pit N)ᵀ) atTop (𝓝 Pᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P).comp hP
    simp only [hPit_symm] at h1
    exact tendsto_nhds_unique h1 hP
  have hPpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    ge_of_tendsto' (tendsto_quad hP z) fun N => quad_nonneg (hPit_psd N) z
  have hS : (R + Bᵀ * P * B).PosDef := hR.add_posSemidef (lqr_psd_conj hPpsd B)
  refine ⟨P, hP, hPpsd, hPs, hS, ?_⟩
  have h1 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 (riccatiStep A B Q R P)) :=
    (riccatiStep_continuousAt A B Q R P hS.det_pos.ne').tendsto.comp hP
  have h2 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 P) := by
    refine (hP.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp only [Function.comp_apply, hPit, Function.iterate_succ_apply']
  exact tendsto_nhds_unique h2 h1

/-- Helper (no book label, l21:pro:bellman): adding a real constant is an order automorphism of
`EReal`. -/
lemma exists_ereal_addIso (a : ℝ) : ∃ e : EReal ≃o EReal, ∀ x, e x = (a : EReal) + x := by
  have hl : ∀ (b : ℝ) (x : EReal), ((-b : ℝ) : EReal) + ((b : EReal) + x) = x := fun b x => by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  let f : EReal ≃ EReal :=
    { toFun := fun x => (a : EReal) + x
      invFun := fun x => ((-a : ℝ) : EReal) + x
      left_inv := fun x => hl a x
      right_inv := fun x => by simpa using hl (-a) x }
  exact ⟨f.toOrderIso (fun x y h =>
    show (a : EReal) + x ≤ (a : EReal) + y from add_le_add (le_refl _) h) (fun x y h =>
    show ((-a : ℝ) : EReal) + x ≤ ((-a : ℝ) : EReal) + y from add_le_add (le_refl _) h),
    fun x => rfl⟩

/-- Helper (no book label, l21:pro:bellman): `a + inf f = inf (a + f)` in `EReal`, `a` real. -/
lemma ereal_coe_add_iInf (a : ℝ) {ι : Sort*} (f : ι → EReal) :
    (a : EReal) + ⨅ i, f i = ⨅ i, ((a : EReal) + f i) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  simpa [he] using e.map_iInf f

/-- Helper (no book label, l21:pro:bellman): `a + sup f = sup (a + f)` in `EReal`, `a` real. -/
lemma ereal_coe_add_iSup (a : ℝ) {ι : Sort*} (f : ι → EReal) :
    (a : EReal) + ⨆ i, f i = ⨆ i, ((a : EReal) + f i) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  simpa [he] using e.map_iSup f

/-- Helper (no book label, l21:pro:bellman): `a + inf S = inf (a + S)` in `EReal`, `a` real. -/
lemma ereal_coe_add_sInf (a : ℝ) (S : Set EReal) :
    (a : EReal) + sInf S = sInf ((fun x => (a : EReal) + x) '' S) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  have := e.map_sInf S
  simp only [he] at this
  rw [this, sInf_image]

/-- Helper (no book label, l21:pro:bellman): adding a real constant is injective on `EReal`. -/
lemma ereal_coe_add_inj (a : ℝ) {x y : EReal} (h : (a : EReal) + x = (a : EReal) + y) : x = y := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  exact e.injective (by rw [he, he, h])

/-- Helper (no book label, l21:pro:bellman): the cost splits into the first stage and the cost of
the shifted trajectory. -/
lemma ihlqrCost_succ {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ihlqrCost Q R x u = (((x 0 ⬝ᵥ (Q *ᵥ x 0) + u 0 ⬝ᵥ (R *ᵥ u 0)) : ℝ) : EReal) +
      ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) := by
  rw [ihlqrCost_eq_iSup, ihlqrCost_eq_iSup, ereal_coe_add_iSup]
  set s : ℕ → ℝ := fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
  have hs : ∀ N, s (N + 1) = (x 0 ⬝ᵥ (Q *ᵥ x 0) + u 0 ⬝ᵥ (R *ᵥ u 0)) +
      ∑ t ∈ Finset.range N, (x (t + 1) ⬝ᵥ (Q *ᵥ x (t + 1)) + u (t + 1) ⬝ᵥ (R *ᵥ u (t + 1))) :=
    fun N => by simp only [s, Finset.sum_range_succ']; ring
  simp only [← EReal.coe_add, ← hs]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => le_iSup (fun N => (s N : EReal)) _)
  rcases N with _ | N
  · refine le_trans ?_ (le_iSup _ 0)
    exact EReal.coe_le_coe_iff.2 (ihlqr_partial_mono hQ hR x u (Nat.zero_le 1))
  · exact le_iSup (fun N => (s (N + 1) : EReal)) N

/-- Helper (no book label, l21:pro:bellman): prepending one step `(z, w)` to a trajectory from
`Az + Bw`. -/
lemma traj_cons (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (z : Fin n → ℝ)
    (w : Fin m → ℝ) (y : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) (hy0 : y 0 = A *ᵥ z + B *ᵥ w)
    (hy : ∀ t, y (t + 1) = A *ᵥ y t + B *ᵥ v t) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧ u 0 = w ∧
      (fun t => x (t + 1)) = y ∧ (fun t => u (t + 1)) = v ∧
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t := by
  refine ⟨fun t => Nat.casesOn t z y, fun t => Nat.casesOn t w v, rfl, rfl, rfl, rfl,
    fun t => ?_⟩
  rcases t with _ | t
  · exact hy0
  · exact hy t

/-- `l21:def:ihlqr` The infinite-horizon LQR problem: for `U = (u(0), u(1), …)` with states
`x(0) = x₀, x(1), …`, the cost is `J(U) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))`, and
`J⋆ = inf_U J(U)`.
DECISION: `J(U)` is the `ihlqrCost` (an `EReal`); stated as: it is the supremum of the
partial sums, equals the sum of the series when that converges and `⊤` when it diverges;
`J⋆` is the `ihlqrValue … x₀`, the infimum over trajectories from `x₀`. "Find an input
that minimizes" names the problem; existence is l21:thm:dare. -/
private theorem ihlqr_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
        (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) →
      ihlqrCost Q R x u = (((∑' t, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ¬ Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) → ihlqrCost Q R x u = ⊤) ∧
    ihlqrValue A B Q R x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u} := by
  refine ⟨fun x u => ihlqrCost_eq_iSup Q R x u, fun x u hs => ?_, fun x u hs => ?_, rfl⟩
  · exact ihlqrCost_eq_of_tendsto _hQ _hR x u hs.hasSum.tendsto_sum_nat
  · rw [ihlqrCost_eq_iSup]
    exact ereal_iSup_eq_top ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun t => ihlqr_stage_nonneg _hQ _hR _ _)).1 hs)

/-- `l21:pro:controllable` If `(A, B)` is controllable, then for every `x₀` some input has
`J(U) < ∞`; in fact there is a symmetric `P̄ ≥ 0`, independent of `x₀`, with `J⋆ ≤ x₀ᵀP̄x₀`.
DECISION: "controllable" is `rank 𝒞(A, B) = n`; "independent of `x₀`" is the order `∃ P̄, ∀ x₀`. -/
private theorem ihlqrValue_lt_top_of_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (hAB : (controllabilityMatrix A B).rank = n) :
    (∀ x₀ : Fin n → ℝ, ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ihlqrCost Q R x u < ⊤) ∧
    ∃ Pbar : Matrix (Fin n) (Fin n) ℝ, Pbar.PosSemidef ∧
      ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ ≤ ((x₀ ⬝ᵥ (Pbar *ᵥ x₀) : ℝ) : EReal) := by
  obtain ⟨K, hKn⟩ := (deadbeat A B).2 hAB
  have hK := isSchur_of_isNilpotent hKn
  obtain ⟨PK, -, hPK⟩ := exists_stein_solution hK (_hQ.add (lqr_psd_conj _hR.posSemidef K))
  rw [← add_assoc] at hPK
  have hfc := feedbackcost_aux A B Q R _hQ _hR K hK PK hPK
  have htraj : ∀ x₀ : Fin n → ℝ, ∃ x : ℕ → Fin n → ℝ, x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t)) ∧
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) := by
    intro x₀
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 x₀
    have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    refine ⟨x, hx0, fun t => by rw [hx', add_mulVec, mulVec_mulVec], hfc.2.2 x₀ x hx0 hx'⟩
  refine ⟨fun x₀ => ?_, PK, hfc.2.1, fun x₀ => ?_⟩
  · obtain ⟨x, hx0, hx, hc⟩ := htraj x₀
    exact ⟨x, _, hx0, hx, by rw [hc]; exact EReal.coe_lt_top _⟩
  · obtain ⟨x, hx0, hx, hc⟩ := htraj x₀
    rw [← hc, ← hx0]
    exact ihlqrValue_le_cost A B Q R x _ hx

/-- `l21:pro:feedbackcost` Let `A + BK` be Schur and `P_K` the unique solution of the Stein
equation `P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K = P_Kᵀ ≥ 0`, and `u(t) = Kx(t)` has
cost `J = x₀ᵀP_Kx₀` for every `x₀`. Consequently, if `(A, B)` is stabilizable, `J⋆ < ∞` for every
`x₀`.
DECISION: "the unique solution" is stated (a solution exists and is unique), and `P_K` is any
matrix solving the equation; the trajectory of `u = Kx` from `x₀` is `x(t + 1) = (A + BK)x(t)`;
the consequence ("if `(A, B)` is stabilizable") is the separate `feedbackcost_stabilizable`. -/
private theorem ihlqrCost_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) :=
  feedbackcost_aux A B Q R _hQ _hR K hK PK hPK

/-- If `(A, B)` is stabilizable (`IsStabilizableDT`), the optimal infinite-horizon cost is finite
from every initial state: `J⋆ = V(x₀) < ∞` (`ihlqrValue`) for every `x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.2. -/
@[blueprint "thm:ihlqrValue-lt-top-of-stabilizable"
  (title := "Stabilizability gives finite optimal cost")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), and let $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Then for
    every $x_0 \in \mathbb{R}^n$ the optimal cost (\cref{def:ihlqrValue}) is finite:
    \[
    J^\star = V(x_0) < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.2.
  -/)
  (proof := /-- Stabilizability gives a gain $K$ with $A + BK$ Schur
    (\cref{def:stability-isSchur}): if $\operatorname{rank}\mathcal{C}(A, B) = n$, a deadbeat
    gain (\cref{thm:exists-isNilpotent-add-mul-of-rank-eq}), whose nilpotent closed loop is
    Schur; otherwise by \cref{thm:exists-isSchur-add-mul-iff-of-isCtrbBasis}. Since
    $Q + K^{\mathsf{T}} RK \ge 0$, the Stein equation
    $P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK$ has a solution $P_K$. The
    closed-loop trajectory $x(t+1) = (A + BK)x(t)$, $x(0) = x_0$, with $u(t) = Kx(t)$ obeys
    $x(t+1) = Ax(t) + Bu(t)$ and has cost $x_0^{\mathsf{T}} P_Kx_0$
    (\cref{thm:ihlqrCost-stateFeedback-eq}), so
    $V(x_0) \le x_0^{\mathsf{T}} P_Kx_0 < \infty$. -/)]
theorem ihlqrValue_lt_top_of_stabilizable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤ := by
  intro x₀
  obtain ⟨K, hK⟩ := exists_isSchur_of_isStabilizableDT _hAB
  obtain ⟨PK, -, hPK⟩ := exists_stein_solution hK (_hQ.add (lqr_psd_conj _hR.posSemidef K))
  rw [← add_assoc] at hPK
  obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 x₀
  have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
  have hc := (feedbackcost_aux A B Q R _hQ _hR K hK PK hPK).2.2 x₀ x hx0 hx'
  have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
    rw [hx', add_mulVec, mulVec_mulVec]
  calc ihlqrValue A B Q R x₀ ≤ ihlqrCost Q R x (fun t => K *ᵥ x t) := by
        rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ hdyn
    _ < ⊤ := by rw [hc]; exact EReal.coe_lt_top _

/-- Write `Q = CᵀC` with `(A, C)` detectable (`IsDetectableDT`). If the optimal
infinite-horizon cost is finite from every initial state, `J⋆ = V(x₀) < ∞` (`ihlqrValue`), then
`(A, B)` is stabilizable (`IsStabilizableDT`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.3. -/
@[blueprint "thm:stabilizable-of-ihlqrValue-lt-top"
  (title := "Finite cost forces stabilizability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ with $(A, C)$ detectable (\cref{def:isDetectableDT}),
    $Q = C^{\mathsf{T}} C$, and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. If
    \[
    J^\star = V(x_0) < \infty \qquad\text{for every } x_0 \in \mathbb{R}^n ,
    \]
    $V$ the value function (\cref{def:ihlqrValue}), then $(A, B)$ is stabilizable
    (\cref{def:isStabilizableDT}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.3.
  -/)
  (proof := /-- $Q = C^{\mathsf{T}} C \ge 0$. Let $P^{(N)}$ be the Riccati iterates from
    $P^{(0)} = 0$, $P^{(N+1)}$ the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$; each is
    positive semidefinite and $z^{\mathsf{T}} P^{(N)}z$ is the least $N$-step cost
    $\sum_{t<N}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)$ over trajectories
    from $z$. Fix $z$; since $V(z) < \infty$ some trajectory from $z$ has a finite cost $c$, and
    every partial sum of its cost is at most $c$, so $z^{\mathsf{T}} P^{(N)}z \le c$ for all $N$.
    The quadratic forms $z^{\mathsf{T}} P^{(N)}z$ are nondecreasing in $N$ (one more stage of
    nonnegative cost) and bounded, so they converge for every $z$; by polarization the
    symmetric matrices $P^{(N)}$ converge to some $P = P^{\mathsf{T}} \ge 0$, and by continuity of
    the Riccati step (with $R + B^{\mathsf{T}} PB > 0$) $P$ solves the DARE
    (\cref{def:isDARESolution}). With $K$ the gain of $P$ (\cref{def:lqrGain}), the DARE reads
    $P = (A + BK)^{\mathsf{T}} P(A + BK) + C^{\mathsf{T}} C + K^{\mathsf{T}} RK$. If $A + BK$ had an
    eigenvalue $\mu$ with $|\mu| \ge 1$ and eigenvector $v$, evaluating this at $v$ forces
    $Cv = 0$ and $Kv = 0$, so $Av = \mu v$ with $Cv = 0$, contradicting detectability. Hence
    $A + BK$ is Schur (\cref{def:stability-isSchur}), and a pair with a Schur closed loop is
    stabilizable: an eigenvalue $|\mu| \ge 1$ failing the PBH rank test would have a left
    eigenvector $w$ with $w^{*}B = 0$, an eigenvector of $(A + BK)^{\mathsf{T}}$ for $\mu$. -/)]
theorem stabilizable_of_ihlqrValue_lt_top {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hdet : IsDetectableDT A C)
    (hfin : ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤) :
    IsStabilizableDT A B := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hb : ∀ z, ∃ c, ∀ N, z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ c := by
    intro z
    obtain ⟨_, ⟨x, u, hx0, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 (hfin z)
    have hge : ∀ N, (((∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) :
        EReal) ≤ ihlqrCost Q R x u := partial_le_ihlqrCost Q R x u
    have hbot : ihlqrCost Q R x u ≠ ⊥ := fun h => by
      have := hge 0; rw [h] at this; simp at this
    refine ⟨(ihlqrCost Q R x u).toReal, fun N => ?_⟩
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N x u hx
    simp only [zero_mulVec, dotProduct_zero, add_zero, hx0] at h1
    have h2 := hge N
    rw [← EReal.coe_toReal hlt.ne hbot] at h2
    exact h1.trans (EReal.coe_le_coe_iff.1 h2)
  obtain ⟨P, -, hPpsd, hdare⟩ := riccati_iterates_limit hQ _hR hb
  exact isStabilizableDT_of_isSchur
    (isSchur_of_dare_detectable _hR _hQC _hdet hdare (quad_nonneg hPpsd))

/-- `l21:def:value` The value function `V(z) = inf_U ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` subject
to `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)`, over all input sequences.
DECISION: `V` is the `ihlqrValue`; stated as its unfolding with the cost written out as
the supremum of its partial sums. -/
private theorem ihlqrValue_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) :
    ihlqrValue A B Q R z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)} := by
  simp only [ihlqrValue, ihlqrCost_eq_iSup]

/-- `l21:pro:bellman` Stationary Bellman equation: for every `z`,
`V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))`. If `V(z) < ∞`, an input sequence from `z` is optimal
iff `u(0)` attains the infimum and the tail `(u(1), u(2), …)` is optimal from `Az + Bu(0)`.
DECISION: in `EReal`; "optimal" means the cost of the trajectory equals `V(z)`; the tail is the
shifted trajectory `(x(t + 1), u(t + 1))`. -/
private theorem ihlqrValue_bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let V := ihlqrValue A B Q R
    (∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
    ∀ z, V z < ⊤ → ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (ihlqrCost Q R x u = V z ↔
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0) =
            ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) = V (A *ᵥ z + B *ᵥ u 0)) := by
  intro V
  have hstep : ∀ z w, V z ≤ ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) := by
    intro z w
    rw [← add_assoc, ← EReal.coe_add]
    change _ ≤ _ + ihlqrValue A B Q R (A *ᵥ z + B *ᵥ w)
    rw [ihlqrValue, ereal_coe_add_sInf]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨y, v, hy0, hy, rfl⟩, rfl⟩
    obtain ⟨x, u, hx0, hu0, hxs, hus, hx⟩ := traj_cons A B z w y v hy0 hy
    calc V z ≤ ihlqrCost Q R x u := by rw [← hx0]; exact ihlqrValue_le_cost A B Q R x u hx
      _ = _ := by rw [ihlqrCost_succ _hQ _hR x u, hx0, hu0, hxs, hus]
  have hbell : ∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) := by
    intro z
    refine le_antisymm ?_ ?_
    · rw [ereal_coe_add_iInf]; exact le_iInf fun w => hstep z w
    · refine le_ihlqrValue A B Q R z _ fun x u hx0 hx => ?_
      have hV1 := ihlqrValue_le_cost A B Q R (fun t => x (t + 1)) (fun t => u (t + 1))
        (fun t => hx (t + 1))
      rw [ihlqrCost_succ _hQ _hR x u, hx0, EReal.coe_add, add_assoc]
      refine add_le_add le_rfl (le_trans (iInf_le _ (u 0)) (add_le_add le_rfl ?_))
      simpa only [hx 0, hx0] using hV1
  refine ⟨hbell, fun z _ x u hx0 hx => ?_⟩
  have hdec : ihlqrCost Q R x u = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) +
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1))) := by
    rw [ihlqrCost_succ _hQ _hR x u, hx0, EReal.coe_add, add_assoc]
  have hVs : V (A *ᵥ z + B *ᵥ u 0) ≤ ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) := by
    have := ihlqrValue_le_cost A B Q R (fun t => x (t + 1)) (fun t => u (t + 1))
      (fun t => hx (t + 1))
    simpa only [hx 0, hx0] using this
  constructor
  · intro hc
    have h1 : ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
        ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) ≤
        ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
          (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0)) :=
      add_le_add le_rfl (iInf_le _ (u 0))
    have h2 : ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0)) ≤ ihlqrCost Q R x u := by
      rw [hdec]; exact add_le_add le_rfl (add_le_add le_rfl hVs)
    rw [hc, hbell z] at h2
    have hgu := ereal_coe_add_inj _ (le_antisymm h2 h1)
    refine ⟨hgu, ?_⟩
    have e2 := hdec
    rw [hc, hbell z, ← hgu] at e2
    exact (ereal_coe_add_inj _ (ereal_coe_add_inj _ e2)).symm
  · rintro ⟨hgu, hcs⟩
    rw [hdec, hcs, hbell z, ← hgu]

/-- `l21:def:dare` The DARE `P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA` in the unknown `P = Pᵀ` with
`R + BᵀPB > 0`; to a solution are associated the gain `K = -(R + BᵀPB)⁻¹BᵀPA` and the closed-loop
matrix `A + BK`.
DECISION: the `IsDARESolution`, stated as its unfolding; the gain is the
`lqrGain A B R P`, stated as its formula; "closed-loop matrix" is a name. -/
private theorem isDARESolution_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (IsDARESolution A B Q R P ↔ Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧
      P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
    lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) := by
  exact ⟨Iff.rfl, rfl⟩

/-- `l21:lem:square` Let `P = Pᵀ` solve the DARE, `S = R + BᵀPB > 0`, `K = -S⁻¹BᵀPA`. For every
input sequence, every `x(0) = z` and every `N ≥ 1`,
`∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) = zᵀPz - x(N)ᵀPx(N) + ∑_{t<N} (u(t) - Kx(t))ᵀS(u(t) - Kx(t))`.
DECISION: the standing weights hypotheses are assumed; the states follow the dynamics up to
`N - 1` (all `t`, as the standing convention). -/
private theorem dare_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) :
    let S := R + Bᵀ * P * B
    let K := lqrGain A B R P
    ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ), 1 ≤ N → x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x N ⬝ᵥ (P *ᵥ x N) +
          ∑ t ∈ Finset.range N, (u t - K *ᵥ x t) ⬝ᵥ (S *ᵥ (u t - K *ᵥ x t)) := by
  intro S K z x u N _ hx0 hx
  rw [← hx0]
  exact dare_telescope _hR hP x u hx N

/-- `l21:thm:dare` Let `(A, B)` be stabilizable, `P^{(0)} = 0`, `P^{(N+1)}` the Riccati step of
`P^{(N)}`, so that `zᵀP^{(N)}z` is the minimum `N`-step cost from `z` with no terminal cost.
(i) `0 = P^{(0)} ≤ P^{(1)} ≤ ⋯ ≤ P_K̃` for every `K̃` with `A + BK̃` Schur, and `P^{(N)}` converges
to `P = Pᵀ ≥ 0`; (ii) `P` solves the DARE; (iii) `V(z) = zᵀPz` for every `z`; `u(t) = Kx(t)`,
`K = -(R + BᵀPB)⁻¹BᵀPA`, is an optimal input from every initial state, and the unique one.
DECISION: `P^{(N)} = (riccatiStep A B Q R)^[N] 0`; "the minimum `N`-step cost with no terminal
cost" is the approved `lqrValue` with `Q_f = 0` (a stated conjunct); `P_K̃` is any solution of the
Stein equation of l21:pro:feedbackcost; the limit is in the matrix topology; "unique optimal
input" is the standing reading. -/
private theorem riccatiSeq_tendsto_dare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z)) ∧
    Pit 0 = 0 ∧ (∀ N, (Pit (N + 1) - Pit N).PosSemidef) ∧
    (∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ), IsSchur (A + B * Kt) →
      PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N, (PKt - Pit N).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto Pit atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P ∧
      (∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℕ → Fin n → ℝ, x 0 = z → (∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) →
          ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z) ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
          (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
          ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = lqrGain A B R P *ᵥ x t := by
  intro Pit
  have hPit_psd : ∀ N, (Pit N).PosSemidef := fun N =>
    iterate_riccatiStep_posSemidef _hQ _hR PosSemidef.zero N
  have hPit_symm : ∀ N, (Pit N)ᵀ = Pit N := fun N => lqr_transpose_of_psd (hPit_psd N)
  have hval : ∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z) := by
    intro N z
    rw [lqrValue_eq_riccati (fun _ => _hQ) (fun _ => _hR) PosSemidef.zero (Nat.zero_le N),
      riccatiSeq_const_eq_iterate A B Q 0 R N N 0 (by omega)]
  have hle : ∀ N (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      x 0 ⬝ᵥ (Pit N *ᵥ x 0) ≤ ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
    intro N x u hx
    simpa using iterate_quad_le _hQ _hR PosSemidef.zero N x u hx
  have hmono : ∀ z N, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (Pit (N + 1) *ᵥ z) := by
    intro z N
    obtain ⟨x, u, hx0, hx, he⟩ :=
      iterate_quad_attained (A := A) (B := B) _hQ _hR PosSemidef.zero (N + 1) z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at he
    have h1 := hle N x u hx
    rw [hx0] at h1
    change z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ ((riccatiStep A B Q R)^[N + 1] 0 *ᵥ z)
    rw [← he, Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg _hQ _hR (x N) (u N)]
  have hdiff_psd : ∀ N, (Pit (N + 1) - Pit N).PosSemidef := fun N =>
    psd_of_quad (by rw [transpose_sub, hPit_symm, hPit_symm]) fun z => by
      rw [sub_mulVec, dotProduct_sub]; linarith [hmono z N]
  have hub : ∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ),
      IsSchur (A + B * Kt) → PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N z, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (PKt *ᵥ z) := by
    intro Kt PKt hKt hPKt N z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * Kt) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (Kt *ᵥ x t) := fun t => by
      rw [hx', add_mulVec, mulVec_mulVec]
    have h1 := hle N x _ hdyn
    have h2 := (ihlqr_partial_mono _hQ _hR x (fun t => Kt *ᵥ x t)).ge_of_tendsto
      (feedback_partial_tendsto hKt hPKt x hx') N
    rw [hx0] at h1 h2
    exact h1.trans h2
  obtain ⟨K0, hK0⟩ := exists_isSchur_of_isStabilizableDT _hAB
  obtain ⟨P0, -, hP0⟩ := exists_stein_solution hK0 (_hQ.add (lqr_psd_conj _hR.posSemidef K0))
  rw [← add_assoc] at hP0
  have hconv : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (Pit N *ᵥ z)) atTop (𝓝 c) := fun z =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (hmono z))
      ⟨z ⬝ᵥ (P0 *ᵥ z), by rintro _ ⟨N, rfl⟩; exact hub K0 P0 hK0 hP0 N z⟩⟩
  obtain ⟨P, hP⟩ := exists_tendsto_of_quad hPit_symm hconv
  have hPs : Pᵀ = P := by
    have h1 : Tendsto (fun N => (Pit N)ᵀ) atTop (𝓝 Pᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P).comp hP
    simp only [hPit_symm] at h1
    exact tendsto_nhds_unique h1 hP
  have hPpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    ge_of_tendsto' (tendsto_quad hP z) fun N => quad_nonneg (hPit_psd N) z
  have hS : (R + Bᵀ * P * B).PosDef := _hR.add_posSemidef (lqr_psd_conj hPpsd B)
  have hdare : IsDARESolution A B Q R P := by
    refine ⟨hPs, hS, ?_⟩
    have h1 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 (riccatiStep A B Q R P)) :=
      (riccatiStep_continuousAt A B Q R P hS.det_pos.ne').tendsto.comp hP
    have h2 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 P) := by
      refine (hP.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      simp only [Function.comp_apply, Pit, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h1
  set K := lqrGain A B R P with hK
  have hlow : ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) ≤ ihlqrCost Q R x u := by
    intro x u hx
    have hlim : Tendsto (fun N => ((x 0 ⬝ᵥ (Pit N *ᵥ x 0) : ℝ) : EReal)) atTop
        (𝓝 ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (tendsto_quad hP (x 0))
    exact le_of_tendsto' hlim fun N =>
      (EReal.coe_le_coe_iff.2 (hle N x u hx)).trans (partial_le_ihlqrCost Q R x u N)
  have hopt : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) ≤ ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) := by
    intro x hx
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
      rw [hx, add_mulVec, mulVec_mulVec]
    rw [ihlqrCost_eq_iSup]
    refine iSup_le fun N => EReal.coe_le_coe_iff.2 ?_
    rw [dare_telescope _hR hdare x _ hdyn N]
    simp only [← hK, sub_self, zero_dotProduct, Finset.sum_const_zero, add_zero]
    linarith [quad_nonneg hPpsd (x N)]
  have hdyn_of : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun x hx t => by
    rw [hx, add_mulVec, mulVec_mulVec]
  have hV : ∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
    intro z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    refine le_antisymm ?_ ?_
    · calc ihlqrValue A B Q R z ≤ ihlqrCost Q R x (fun t => K *ᵥ x t) := by
            rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx')
        _ ≤ _ := by rw [← hx0]; exact hopt x hx'
    · exact le_ihlqrValue A B Q R z _ fun x u hx0 hx => by rw [← hx0]; exact hlow x u hx
  have huniq : ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = K *ᵥ x t := by
    intro z x u hx0 hx hc t
    rw [hV, ← hx0] at hc
    have hb : ∀ M, (∑ s ∈ Finset.range (t + 1), (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) +
        x (t + 1) ⬝ᵥ (Pit M *ᵥ x (t + 1)) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
      intro M
      have h1 := hle M (fun k => x (t + 1 + k)) (fun k => u (t + 1 + k)) (fun k => by
        show x (t + 1 + (k + 1)) = _
        rw [← add_assoc]; exact hx _)
      have h2 := partial_le_ihlqrCost Q R x u (t + 1 + M)
      rw [hc, Finset.sum_range_add] at h2
      simp only [add_zero] at h1
      have h2' := EReal.coe_le_coe_iff.1 h2
      linarith
    have hb' := le_of_tendsto' ((tendsto_quad hP (x (t + 1))).const_add _) hb
    have htel := dare_telescope _hR hdare x u hx (t + 1)
    have hnn : ∀ s ∈ Finset.range (t + 1), 0 ≤ (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) := fun s _ => lqr_res_nonneg hS _
    have hres : ∑ s ∈ Finset.range (t + 1), (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) ≤ 0 := by linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hres (Finset.sum_nonneg hnn)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
    exact sub_eq_zero.1 ((lqr_res_eq_zero hS _).1 h0)
  refine ⟨hval, rfl, hdiff_psd, fun Kt PKt hKt hPKt N => ?_, P, hP, hPpsd, hdare, hV, rfl,
    fun z => ⟨fun x hx0 hx => ?_, fun x u hx0 hx hc => huniq z x u hx0 hx hc⟩⟩
  · have hPKt := (feedbackcost_aux A B Q R _hQ _hR Kt hKt PKt hPKt).2.1
    refine psd_of_quad (by rw [transpose_sub, lqr_transpose_of_psd hPKt, hPit_symm]) fun z => ?_
    rw [sub_mulVec, dotProduct_sub]
    linarith [hub Kt PKt hKt (by assumption) N z]
  · refine le_antisymm ?_ ?_
    · rw [hV, ← hx0]; exact hopt x hx
    · rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx)

/-- `l21:def:stabilizing` A solution `P = Pᵀ` of the DARE is stabilizing if its closed-loop matrix
`A + BK`, `K = -(R + BᵀPB)⁻¹BᵀPA`, is Schur.
DECISION: the `IsStabilizingDARESolution`, stated as its unfolding. -/
private theorem isStabilizingDARESolution_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingDARESolution A B Q R P ↔
      IsDARESolution A B Q R P ∧ IsSchur (A + B * (-((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A))) := by
  exact Iff.rfl

/-- `l21:thm:stability` Let `(A, B)` be stabilizable and `(A, C)` detectable, `Q = CᵀC`, and `P`
the limit of l21:thm:dare. (i) `P` is stabilizing: the closed loop `x(t + 1) = (A + BK)x(t)` is
exponentially stable; (ii) `P` is the only positive semidefinite solution of the DARE, and the only
stabilizing solution; (iii) `P > 0` iff `(A, C)` is observable.
DECISION: "the limit of l21:thm:dare" is the hypothesis `P^{(N)} → P`; "exponentially stable" is
the approved `IsExponentiallyStableDT` of `y ↦ (A + BK)y` on `ℝⁿ`; "observable" is
`rank 𝒪(A, C) = n`. -/
private theorem ihlqr_stabilizing_solution {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    (IsStabilizingDARESolution A B Q R P ∧
      IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsStabilizingDARESolution A B Q R P' → P' = P) ∧
    (P.PosDef ↔ (observabilityMatrix A C).rank = n) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, hV, -,
      hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  set K := lqrGain A B R P with hK
  have hS : IsSchur (A + B * K) :=
    isSchur_of_dare_detectable _hR _hQC _hAC hdare (quad_nonneg hP0psd)
  have hloop : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ), ∃ x : ℕ → Fin n → ℝ,
      x 0 = z ∧ ∀ t, x (t + 1) = (A + B * G) *ᵥ x t := fun G z => by
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * G) *ᵥ v) 0 z
    exact ⟨x, hx0, fun t => hx t (Nat.zero_le t)⟩
  have hdyn : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ t, x (t + 1) = (A + B * G) *ᵥ x t) → ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (G *ᵥ x t) :=
    fun G x hx t => by rw [hx, add_mulVec, mulVec_mulVec]
  -- every DARE solution is below `P`
  have hle_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      ∀ z, z ⬝ᵥ (P' *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro P' hP' z
    obtain ⟨x, hx0, hx⟩ := hloop K z
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hS x hx
    have hlim1 := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim1
    have hlim2 := feedback_partial_tendsto hS (dare_joseph hdare) x hx
    rw [← hx0]
    exact le_of_tendsto_of_tendsto' hlim1 hlim2
      (dare_quad_sub_le _hR hP' x _ (hdyn K x hx))
  -- `P` is below every DARE solution with bounded closed-loop partial costs
  have hge_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * lqrGain A B R P') *ᵥ x t) →
        ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (lqrGain A B R P' *ᵥ x t) ⬝ᵥ (R *ᵥ (lqrGain A B R P' *ᵥ x t))) ≤
            x 0 ⬝ᵥ (P' *ᵥ x 0)) →
      ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (P' *ᵥ z) := by
    intro P' hP' hb z
    obtain ⟨x, hx0, hx⟩ := hloop (lqrGain A B R P') z
    refine le_of_tendsto' (tendsto_quad _hP z) fun N => ?_
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N x _
      (hdyn (lqrGain A B R P') x hx)
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h1
    rw [← hx0]
    exact h1.trans (hb x hx N)
  have hPs : Pᵀ = P := hdare.1
  refine ⟨⟨⟨hdare, hS⟩, isExponentiallyStableDT_of_isSchur hS⟩, fun P' hP' hP'psd => ?_,
    fun P' hP' => ?_, ?_⟩
  · refine eq_of_quad_eq hP'.1 hPs fun z => le_antisymm (hle_P P' hP' z) (hge_P P' hP' ?_ z)
    intro x hx N
    rw [dare_loop_partial _hR hP' x hx N]
    linarith [quad_nonneg hP'psd (x N)]
  · refine eq_of_quad_eq hP'.1.1 hPs fun z => le_antisymm (hle_P P' hP'.1 z)
      (hge_P P' hP'.1 ?_ z)
    intro x hx N
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hP'.2 x hx
    have hlim := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim
    refine (ihlqr_partial_mono hQ _hR x (fun t => lqrGain A B R P' *ᵥ x t)).ge_of_tendsto
      (hlim.congr fun M => (dare_loop_partial _hR hP'.1 x hx M).symm) N
  · constructor
    · intro hPd
      rw [rank_eq_iff_mulVec]
      intro z hz
      by_contra hz0
      have hCz : ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ z) = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).1 hz
      set x : ℕ → Fin n → ℝ := fun t => A ^ t *ᵥ z with hxdef
      have hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (0 : ℕ → Fin m → ℝ) t := fun t => by
        simp only [hxdef, Pi.zero_apply, mulVec_zero, add_zero, mulVec_mulVec, pow_succ']
      have hc : ihlqrCost Q R x 0 = ((0 : ℝ) : EReal) := by
        refine ihlqrCost_eq_of_tendsto hQ _hR x 0 (tendsto_const_nhds.congr fun N => ?_)
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        simp only [Pi.zero_apply, mulVec_zero, dotProduct_zero, add_zero, _hQC]
        rw [obsg_quad_gram, hxdef]
        simp only [hCz t, dotProduct_zero]
      have h1 := ihlqrValue_le_cost A B Q R x 0 hx
      rw [hc, show x 0 = z by simp [hxdef], hV] at h1
      have h2 := hPd.dotProduct_mulVec_pos hz0
      simp only [star_trivial] at h2
      have := EReal.coe_le_coe_iff.1 h1
      linarith
    · intro hobs
      refine PosDef.of_dotProduct_mulVec_pos
        (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPs]) fun z hz0 => ?_
      simp only [star_trivial]
      by_contra hle
      have hz : z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (not_lt.1 hle) (quad_nonneg hP0psd z)
      obtain ⟨x, hx0, hx⟩ := hloop K z
      have hpart : ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) = 0 := fun N => by
        have h1 := dare_loop_partial _hR hdare x hx N
        rw [← hK, hx0, hz] at h1
        have h2 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range N) =>
          ihlqr_stage_nonneg hQ _hR (x t) (K *ᵥ x t)
        linarith [quad_nonneg hP0psd (x N)]
      have hstage : ∀ t, x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)) = 0 := fun t =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => ihlqr_stage_nonneg hQ _hR (x s) _)).1
          (hpart (t + 1)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
      have hCx : ∀ t, C *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact dotProduct_self_eq_zero.1 (by linarith)
      have hKx : ∀ t, K *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact (lqr_res_eq_zero _hR _).1 (by linarith)
      have hxA : ∀ t, x (t + 1) = A *ᵥ x t := fun t => by
        rw [hdyn K x hx t, hKx, mulVec_zero, add_zero]
      have hpow := eq_pow_mulVec_of_rec hxA
      have hz0' : observabilityMatrix A C *ᵥ z = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).2 fun k
          => by
        rw [← hx0, ← hpow k]; exact hCx k
      exact hz0 ((rank_eq_iff_mulVec _).1 hobs z hz0')

/-- `l21:cor:anyterminal` Under the hypotheses of l21:thm:stability, let `Q_f = Q_fᵀ ≥ 0` and
`P_{Q_f}^{(N)}` the Riccati iterates started from `Q_f`. Then `P_{Q_f}^{(N)} → P`, the
stabilizing solution.
DECISION: `P_{Q_f}^{(N)} = (riccatiStep A B Q R)^[N] Q_f`; "the stabilizing solution" is stated
as `IsStabilizingDARESolution A B Q R P`. -/
private theorem riccatiSeq_tendsto_of_terminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef) :
    Tendsto (fun N => (riccatiStep A B Q R)^[N] Qf) atTop (𝓝 P) ∧
      IsStabilizingDARESolution A B Q R P := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hstab := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP).1.1
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, -, -,
      -⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  refine ⟨tendsto_of_quad_tendsto
    (fun N => lqr_transpose_of_psd (iterate_riccatiStep_posSemidef hQ _hR _hQf N)) hdare.1
    fun z => ?_, hstab⟩
  set K := lqrGain A B R P
  obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 z
  have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
  have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
    rw [hx', add_mulVec, mulVec_mulVec]
  have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hstab.2 x hx'
  have hup := (tendsto_bilin_zero hx0' hx0' Qf).const_add (z ⬝ᵥ (P *ᵥ z))
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_quad _hP z) hup (fun N => ?_)
    (fun N => ?_)
  · obtain ⟨y, v, hy0, hy, he⟩ :=
      iterate_quad_attained (A := A) (B := B) hQ _hR _hQf N z
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N y v hy
    simp only [zero_mulVec, dotProduct_zero, add_zero, hy0] at h1
    change z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z)
    rw [← he]
    linarith [quad_nonneg _hQf (y N)]
  · have h1 := iterate_quad_le hQ _hR _hQf N x _ hdyn
    have h2 := dare_loop_partial _hR hdare x hx' N
    rw [hx0] at h1 h2
    change z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) + x N ⬝ᵥ (Qf *ᵥ x N)
    linarith [quad_nonneg hP0psd (x N)]

/-- `l21:pro:lyapunov` Under the hypotheses of l21:thm:stability, `V(x) = xᵀPx` satisfies, along
every trajectory of `x(t + 1) = (A + BK)x(t)`, `V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) +
u(t)ᵀRu(t)) ≤ 0` with `u(t) = Kx(t)`. If in addition `Q > 0`, `V` is a strict quadratic Lyapunov
function for the closed loop, and l10:thm:dtmain(v) gives its stability directly.
DECISION: "strict quadratic Lyapunov function" is `P > 0` and `(A + BK)ᵀP(A + BK) - P < 0`
(approved `conv-negdef`); "gives its stability" is `IsSchur (A + BK)`. -/
private theorem dare_lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    let K := lqrGain A B R P
    (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) → ∀ t,
      x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) - x t ⬝ᵥ (P *ᵥ x t) =
        -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ∧
      -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ≤ 0) ∧
    (Q.PosDef → P.PosDef ∧ (-((A + B * K)ᵀ * P * (A + B * K) - P)).PosDef ∧
      IsSchur (A + B * K)) := by
  intro K
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hstab := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP).1.1
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, -, -,
      -⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  refine ⟨fun x hx t => ?_, fun hQd => ?_⟩
  · have h1 := dare_loop_partial _hR hdare x hx (t + 1)
    have h2 := dare_loop_partial _hR hdare x hx t
    rw [Finset.sum_range_succ] at h1
    exact ⟨by linarith, by linarith [ihlqr_stage_nonneg hQ _hR (x t) (K *ᵥ x t)]⟩
  · have hJ : P = (A + B * K)ᵀ * P * (A + B * K) + (Q + Kᵀ * R * K) := by
      rw [← add_assoc]; exact dare_joseph hdare
    have hW : (Q + Kᵀ * R * K).PosDef := hQd.add_posSemidef (lqr_psd_conj _hR.posSemidef K)
    have he : -((A + B * K)ᵀ * P * (A + B * K) - P) = Q + Kᵀ * R * K := by
      rw [neg_sub, sub_eq_iff_eq_add']; exact hJ
    refine ⟨?_, he ▸ hW, hstab.2⟩
    have h := hW.add_posSemidef (lqr_psd_conj hP0psd (A + B * K))
    rwa [add_comm, ← hJ] at h

/-- `l21:pro:bestgain` Under the hypotheses of l21:thm:stability, for every `K̃` with `A + BK̃`
Schur, `P ≤ P_K̃`, with equality iff `K̃ = K`.
DECISION: `P_K̃` is any solution of the Stein equation of l21:pro:feedbackcost (unique there). -/
private theorem lqrGain_dare_optimal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (_hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (_hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    (PKt - P).PosSemidef ∧ (PKt = P ↔ Kt = lqrGain A B R P) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, hV, -,
      hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  obtain ⟨huniqS, hPKt, hcost⟩ := feedbackcost_aux A B Q R hQ _hR Kt _hKt PKt _hPKt
  have hloop : ∀ z, ∃ x : ℕ → Fin n → ℝ, x 0 = z ∧ ∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t :=
    fun z => by
      obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * Kt) *ᵥ v) 0 z
      exact ⟨x, hx0, fun t => hx t (Nat.zero_le t)⟩
  have hdyn : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t) →
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (Kt *ᵥ x t) := fun x hx t => by
    rw [hx, add_mulVec, mulVec_mulVec]
  refine ⟨psd_of_quad (by rw [transpose_sub, lqr_transpose_of_psd hPKt, hdare.1]) fun z => ?_,
    ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨x, hx0, hx⟩ := hloop z
    have h1 := ihlqrValue_le_cost A B Q R x _ (hdyn x hx)
    rw [hcost z x hx0 hx, hx0, hV] at h1
    rw [sub_mulVec, dotProduct_sub]
    linarith [EReal.coe_le_coe_iff.1 h1]
  · ext i j
    obtain ⟨x, hx0, hx⟩ := hloop (Pi.single j 1)
    have hc := hcost _ x hx0 hx
    rw [he, ← hV] at hc
    have h0 := (hopt (Pi.single j 1)).2 x _ hx0 (hdyn x hx) hc 0
    rw [hx0] at h0
    have := congrFun h0 i
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  · subst he
    rw [huniqS.unique _hPKt (dare_joseph hdare)]

/-- `l21:def:rhc` Receding-horizon control: fix `N ≥ 1` and `Q_f = Q_fᵀ ≥ 0`; at each `t`, from
`x(t)`, let `û(t), …, û(t + N - 1)` minimize the `N`-step cost
`∑_{τ=t}^{t+N-1} (x(τ)ᵀQx(τ) + u(τ)ᵀRu(τ)) + x(t + N)ᵀQ_f x(t + N)`; the RHC law applies
`u(t) = û(t)`, discards the rest of the plan, and repeats at `t + 1` from `x(t + 1)`.
DECISION: the `IsRecedingHorizonLaw`, stated as its unfolding under the definition's
`N ≥ 1`, `Q_f ≥ 0` and the standing weights; the closed loop it
generates is `x(t + 1) = Ax(t) + Bκ_t(x(t))` (the "repeat" step). -/
private theorem isRecedingHorizonLaw_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) :
    IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ (t : ℕ) (z : Fin n → ℝ),
      (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
      ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
        u t = κ t z := by
  exact Iff.rfl

/-- `l21:pro:rhc` With `P_N = Q_f` and `P_{N-1}, …, P_1` the Riccati recursion of
l20:thm:riccati, the RHC law with horizon `N` and terminal weight `Q_f` is the constant linear
state feedback `u(t) = K^{rh}_N x(t)`, `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. For `Q_f = Q`,
`K^{rh}_N = K^{(N)}`, the gain of `P^{(N)}`; for `Q_f = 0` it is `K^{(N-1)}`.
DECISION: the hypotheses of the definition (`N ≥ 1`, `Q_f ≥ 0`) and the standing weights are
assumed; "the RHC law is the feedback" is: `κ` is an RHC law iff `κ_t(z) = K^{rh}_N z` for all
`t`, `z` (so it exists, is unique, and is constant); `P_1` is the approved `riccatiSeq` at `t = 1`;
`K^{(N)}` is `lqrGain` of `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. -/
private theorem recedingHorizon_lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    (∀ κ : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ t z, κ t z = Krh *ᵥ z) ∧
    (Qf = Q → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N] 0)) ∧
    (Qf = 0 → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N - 1] 0)) := by
  intro P1 Krh
  have hP1 : P1 = (riccatiStep A B Q R)^[N - 1] Qf :=
    riccatiSeq_const_eq_iterate A B Q Qf R N (N - 1) 1 (by omega)
  have hseq : ∀ t, riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N)
      (t + 1) = P1 := fun t => by
    rw [hP1]; exact riccatiSeq_const_eq_iterate A B Q Qf R (t + N) (N - 1) (t + 1) (by omega)
  have hKrh : Krh = lqrGain A B R P1 := rfl
  -- every minimizing plan starts with `Krh z`, and one exists
  have hmin : ∀ (t : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t (x t) →
      u t = Krh *ᵥ x t := fun t x u hx hc => by
    have h := (lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ)
      (fun _ => _hR) _hQf (by omega : t ≤ t + N) x u hx).1 hc t le_rfl (by omega)
    rw [h, hseq t, hKrh]
  have hex : ∀ (t : ℕ) (z : Fin n → ℝ), ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z := by
    intro t z
    set G : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j => lqrGain A B R
      (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) (j + 1))
    obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B) G t z
    refine ⟨x, fun j => G j *ᵥ x j, hx0, fun j h1 _ => hx j h1, ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ)
      (fun _ => _hR) _hQf (by omega : t ≤ t + N) x _ (fun j h1 _ => hx j h1)).2
      fun j _ _ => rfl
  have hstep0 : riccatiStep A B Q R 0 = Q := by simp [riccatiStep]
  refine ⟨fun κ => ⟨fun h t z => ?_, fun h t z => ⟨hex t z, fun x u hx0 hx hc => ?_⟩⟩,
    fun hQf => ?_, fun hQf => ?_⟩
  · obtain ⟨x, u, hx0, hx, hc⟩ := hex t z
    have h1 := (h t z).2 x u hx0 hx hc
    rw [← hx0] at hc
    have h2 := hmin t x u hx hc
    rw [← h1, h2, hx0]
  · rw [← hx0] at hc
    rw [hmin t x u hx hc, h t, hx0]
  · rw [hKrh, hP1, hQf]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply, hstep0]
    simp
  · rw [hKrh, hP1, hQf]

end S34

/-! ## From `LinearSystemsBook/Ch21.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics
open scoped Matrix
variable {n m p : ℕ}
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l21:def:ihlqr` The infinite-horizon LQR problem: for `U = (u(0), u(1), …)` with states
`x(0) = x₀, x(1), …`, the cost is `J(U) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))`, and
`J⋆ = inf_U J(U)`.
DECISION: `J(U)` is the `ihlqrCost` (an `EReal`); stated as: it is the supremum of the
partial sums, equals the sum of the series when that converges and `⊤` when it diverges;
`J⋆` is the `ihlqrValue … x₀`, the infimum over trajectories from `x₀`. "Find an input
that minimizes" names the problem; existence is l21:thm:dare. -/
private theorem ihlqr_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
        (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) →
      ihlqrCost Q R x u = (((∑' t, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ¬ Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) → ihlqrCost Q R x u = ⊤) ∧
    ihlqrValue A B Q R x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u} :=
  LinearSystems.ihlqr_problem_spec A B Q R _hQ _hR x₀

/-- `l21:pro:controllable` If `(A, B)` is controllable, then for every `x₀` some input has
`J(U) < ∞`; in fact there is a symmetric `P̄ ≥ 0`, independent of `x₀`, with `J⋆ ≤ x₀ᵀP̄x₀`.
DECISION: "controllable" is `rank 𝒞(A, B) = n`; "independent of `x₀`" is the order `∃ P̄, ∀ x₀`. -/
private theorem controllable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (hAB : (controllabilityMatrix A B).rank = n) :
    (∀ x₀ : Fin n → ℝ, ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ihlqrCost Q R x u < ⊤) ∧
    ∃ Pbar : Matrix (Fin n) (Fin n) ℝ, Pbar.PosSemidef ∧
      ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ ≤ ((x₀ ⬝ᵥ (Pbar *ᵥ x₀) : ℝ) : EReal) :=
  LinearSystems.ihlqrValue_lt_top_of_controllable A B Q R _hQ _hR hAB

/-- `l21:pro:feedbackcost` Let `A + BK` be Schur and `P_K` the unique solution of the Stein
equation `P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K = P_Kᵀ ≥ 0`, and `u(t) = Kx(t)` has
cost `J = x₀ᵀP_Kx₀` for every `x₀`. Consequently, if `(A, B)` is stabilizable, `J⋆ < ∞` for every
`x₀`.
DECISION: "the unique solution" is stated (a solution exists and is unique), and `P_K` is any
matrix solving the equation; the trajectory of `u = Kx` from `x₀` is `x(t + 1) = (A + BK)x(t)`;
the consequence ("if `(A, B)` is stabilizable") is the separate `feedbackcost_stabilizable`. -/
private theorem feedbackcost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) :=
  LinearSystems.ihlqrCost_stateFeedback A B Q R _hQ _hR K hK PK hPK

/-- `l21:pro:feedbackcost` (part: consequence) If `(A, B)` is stabilizable then `J⋆ < ∞` for every
`x₀`. -/
private theorem feedbackcost_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤ :=
  LinearSystems.ihlqrValue_lt_top_of_stabilizable A B Q R _hQ _hR _hAB

/-- `l21:pro:necessary` Write `Q = CᵀC` with `(A, C)` detectable. If `J⋆ < ∞` for every `x₀`, then
`(A, B)` is stabilizable.
DECISION: `C : Matrix (Fin p) (Fin n) ℝ` for some `p`; `Q ≥ 0` follows from `Q = CᵀC`, so only
`R > 0` is assumed besides. -/
private theorem necessary {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hdet : IsDetectableDT A C)
    (hfin : ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤) :
    IsStabilizableDT A B :=
  LinearSystems.stabilizable_of_ihlqrValue_lt_top A B Q R C _hR _hQC _hdet hfin

/-- `l21:def:value` The value function `V(z) = inf_U ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` subject
to `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)`, over all input sequences.
DECISION: `V` is the `ihlqrValue`; stated as its unfolding with the cost written out as
the supremum of its partial sums. -/
private theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) :
    ihlqrValue A B Q R z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)} :=
  LinearSystems.ihlqrValue_spec A B Q R z

/-- `l21:pro:bellman` Stationary Bellman equation: for every `z`,
`V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))`. If `V(z) < ∞`, an input sequence from `z` is optimal
iff `u(0)` attains the infimum and the tail `(u(1), u(2), …)` is optimal from `Az + Bu(0)`.
DECISION: in `EReal`; "optimal" means the cost of the trajectory equals `V(z)`; the tail is the
shifted trajectory `(x(t + 1), u(t + 1))`. -/
private theorem bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let V := ihlqrValue A B Q R
    (∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
    ∀ z, V z < ⊤ → ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (ihlqrCost Q R x u = V z ↔
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0) =
            ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) = V (A *ᵥ z + B *ᵥ u 0)) :=
  LinearSystems.ihlqrValue_bellman A B Q R _hQ _hR

/-- `l21:def:dare` The DARE `P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA` in the unknown `P = Pᵀ` with
`R + BᵀPB > 0`; to a solution are associated the gain `K = -(R + BᵀPB)⁻¹BᵀPA` and the closed-loop
matrix `A + BK`.
DECISION: the `IsDARESolution`, stated as its unfolding; the gain is the
`lqrGain A B R P`, stated as its formula; "closed-loop matrix" is a name. -/
private theorem dare_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (IsDARESolution A B Q R P ↔ Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧
      P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
    lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) :=
  LinearSystems.isDARESolution_spec A B Q R P

/-- `l21:lem:square` Let `P = Pᵀ` solve the DARE, `S = R + BᵀPB > 0`, `K = -S⁻¹BᵀPA`. For every
input sequence, every `x(0) = z` and every `N ≥ 1`,
`∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) = zᵀPz - x(N)ᵀPx(N) + ∑_{t<N} (u(t) - Kx(t))ᵀS(u(t) - Kx(t))`.
DECISION: the standing weights hypotheses are assumed; the states follow the dynamics up to
`N - 1` (all `t`, as the standing convention). -/
private theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) :
    let S := R + Bᵀ * P * B
    let K := lqrGain A B R P
    ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ), 1 ≤ N → x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x N ⬝ᵥ (P *ᵥ x N) +
          ∑ t ∈ Finset.range N, (u t - K *ᵥ x t) ⬝ᵥ (S *ᵥ (u t - K *ᵥ x t)) :=
  LinearSystems.dare_completion_of_squares A B Q R _hQ _hR P hP

/-- `l21:thm:dare` Let `(A, B)` be stabilizable, `P^{(0)} = 0`, `P^{(N+1)}` the Riccati step of
`P^{(N)}`, so that `zᵀP^{(N)}z` is the minimum `N`-step cost from `z` with no terminal cost.
(i) `0 = P^{(0)} ≤ P^{(1)} ≤ ⋯ ≤ P_K̃` for every `K̃` with `A + BK̃` Schur, and `P^{(N)}` converges
to `P = Pᵀ ≥ 0`; (ii) `P` solves the DARE; (iii) `V(z) = zᵀPz` for every `z`; `u(t) = Kx(t)`,
`K = -(R + BᵀPB)⁻¹BᵀPA`, is an optimal input from every initial state, and the unique one.
DECISION: `P^{(N)} = (riccatiStep A B Q R)^[N] 0`; "the minimum `N`-step cost with no terminal
cost" is the approved `lqrValue` with `Q_f = 0` (a stated conjunct); `P_K̃` is any solution of the
Stein equation of l21:pro:feedbackcost; the limit is in the matrix topology; "unique optimal
input" is the standing reading. -/
private theorem dare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z)) ∧
    Pit 0 = 0 ∧ (∀ N, (Pit (N + 1) - Pit N).PosSemidef) ∧
    (∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ), IsSchur (A + B * Kt) →
      PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N, (PKt - Pit N).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto Pit atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P ∧
      (∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℕ → Fin n → ℝ, x 0 = z → (∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) →
          ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z) ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
          (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
          ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = lqrGain A B R P *ᵥ x t :=
  LinearSystems.riccatiSeq_tendsto_dare A B Q R _hQ _hR _hAB

/-- `l21:def:stabilizing` A solution `P = Pᵀ` of the DARE is stabilizing if its closed-loop matrix
`A + BK`, `K = -(R + BᵀPB)⁻¹BᵀPA`, is Schur.
DECISION: the `IsStabilizingDARESolution`, stated as its unfolding. -/
private theorem stabilizing_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingDARESolution A B Q R P ↔
      IsDARESolution A B Q R P ∧ IsSchur (A + B * (-((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A))) :=
  LinearSystems.isStabilizingDARESolution_spec A B Q R P

/-- `l21:thm:stability` Let `(A, B)` be stabilizable and `(A, C)` detectable, `Q = CᵀC`, and `P`
the limit of l21:thm:dare. (i) `P` is stabilizing: the closed loop `x(t + 1) = (A + BK)x(t)` is
exponentially stable; (ii) `P` is the only positive semidefinite solution of the DARE, and the only
stabilizing solution; (iii) `P > 0` iff `(A, C)` is observable.
DECISION: "the limit of l21:thm:dare" is the hypothesis `P^{(N)} → P`; "exponentially stable" is
the approved `IsExponentiallyStableDT` of `y ↦ (A + BK)y` on `ℝⁿ`; "observable" is
`rank 𝒪(A, C) = n`. -/
private theorem stability {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    (IsStabilizingDARESolution A B Q R P ∧
      IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsStabilizingDARESolution A B Q R P' → P' = P) ∧
    (P.PosDef ↔ (observabilityMatrix A C).rank = n) :=
  LinearSystems.ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP

/-- `l21:cor:anyterminal` Under the hypotheses of l21:thm:stability, let `Q_f = Q_fᵀ ≥ 0` and
`P_{Q_f}^{(N)}` the Riccati iterates started from `Q_f`. Then `P_{Q_f}^{(N)} → P`, the
stabilizing solution.
DECISION: `P_{Q_f}^{(N)} = (riccatiStep A B Q R)^[N] Q_f`; "the stabilizing solution" is stated
as `IsStabilizingDARESolution A B Q R P`. -/
private theorem anyterminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef) :
    Tendsto (fun N => (riccatiStep A B Q R)^[N] Qf) atTop (𝓝 P) ∧
      IsStabilizingDARESolution A B Q R P :=
  LinearSystems.riccatiSeq_tendsto_of_terminal A B Q R C _hR _hQC _hAB _hAC P _hP Qf _hQf

/-- `l21:pro:lyapunov` Under the hypotheses of l21:thm:stability, `V(x) = xᵀPx` satisfies, along
every trajectory of `x(t + 1) = (A + BK)x(t)`, `V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) +
u(t)ᵀRu(t)) ≤ 0` with `u(t) = Kx(t)`. If in addition `Q > 0`, `V` is a strict quadratic Lyapunov
function for the closed loop, and l10:thm:dtmain(v) gives its stability directly.
DECISION: "strict quadratic Lyapunov function" is `P > 0` and `(A + BK)ᵀP(A + BK) - P < 0`
(approved `conv-negdef`); "gives its stability" is `IsSchur (A + BK)`. -/
private theorem lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    let K := lqrGain A B R P
    (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) → ∀ t,
      x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) - x t ⬝ᵥ (P *ᵥ x t) =
        -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ∧
      -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ≤ 0) ∧
    (Q.PosDef → P.PosDef ∧ (-((A + B * K)ᵀ * P * (A + B * K) - P)).PosDef ∧
      IsSchur (A + B * K)) :=
  LinearSystems.dare_lyapunov A B Q R C _hR _hQC _hAB _hAC P _hP

/-- `l21:pro:bestgain` Under the hypotheses of l21:thm:stability, for every `K̃` with `A + BK̃`
Schur, `P ≤ P_K̃`, with equality iff `K̃ = K`.
DECISION: `P_K̃` is any solution of the Stein equation of l21:pro:feedbackcost (unique there). -/
private theorem bestgain {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (_hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (_hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    (PKt - P).PosSemidef ∧ (PKt = P ↔ Kt = lqrGain A B R P) :=
  LinearSystems.lqrGain_dare_optimal A B Q R C _hR _hQC _hAB _hAC P _hP Kt _hKt PKt _hPKt

/-- `l21:def:rhc` Receding-horizon control: fix `N ≥ 1` and `Q_f = Q_fᵀ ≥ 0`; at each `t`, from
`x(t)`, let `û(t), …, û(t + N - 1)` minimize the `N`-step cost
`∑_{τ=t}^{t+N-1} (x(τ)ᵀQx(τ) + u(τ)ᵀRu(τ)) + x(t + N)ᵀQ_f x(t + N)`; the RHC law applies
`u(t) = û(t)`, discards the rest of the plan, and repeats at `t + 1` from `x(t + 1)`.
DECISION: the `IsRecedingHorizonLaw`, stated as its unfolding under the definition's
`N ≥ 1`, `Q_f ≥ 0` and the standing weights; the closed loop it
generates is `x(t + 1) = Ax(t) + Bκ_t(x(t))` (the "repeat" step). -/
private theorem rhc_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) :
    IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ (t : ℕ) (z : Fin n → ℝ),
      (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
      ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
        u t = κ t z :=
  LinearSystems.isRecedingHorizonLaw_spec A B Q Qf R N _hN _hQ _hQf _hR κ

/-- `l21:pro:rhc` With `P_N = Q_f` and `P_{N-1}, …, P_1` the Riccati recursion of
l20:thm:riccati, the RHC law with horizon `N` and terminal weight `Q_f` is the constant linear
state feedback `u(t) = K^{rh}_N x(t)`, `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. For `Q_f = Q`,
`K^{rh}_N = K^{(N)}`, the gain of `P^{(N)}`; for `Q_f = 0` it is `K^{(N-1)}`.
DECISION: the hypotheses of the definition (`N ≥ 1`, `Q_f ≥ 0`) and the standing weights are
assumed; "the RHC law is the feedback" is: `κ` is an RHC law iff `κ_t(z) = K^{rh}_N z` for all
`t`, `z` (so it exists, is unique, and is constant); `P_1` is the approved `riccatiSeq` at `t = 1`;
`K^{(N)}` is `lqrGain` of `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. -/
private theorem rhc (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    (∀ κ : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ t z, κ t z = Krh *ᵥ z) ∧
    (Qf = Q → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N] 0)) ∧
    (Qf = 0 → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N - 1] 0)) :=
  LinearSystems.recedingHorizon_lqrGain A B Q Qf R N _hN _hQ _hQf _hR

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

/-! ## The chapter 21 results, one theorem per part (the infinite-horizon LQR problem, finite
cost, stabilizing feedbacks)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 21.1 (`ihlqr_problem_spec`, wrapped by `ihlqr_spec`),
Proposition 21.1 (`ihlqrValue_lt_top_of_controllable`, wrapped by `controllable`) and
Proposition 21.2 (`ihlqrCost_stateFeedback`, wrapped by `feedbackcost`). Of Definition 21.1, the
cost as the supremum of its partial sums is George's `ihlqrCost_eq_iSup` and the optimal cost
`J⋆ = V(x₀)` is the definition of `ihlqrValue`: neither gets a theorem here. The consequence of
Proposition 21.2 (`ihlqrValue_lt_top_of_stabilizable`) and Proposition 21.3
(`stabilizable_of_ihlqrValue_lt_top`) have a single conclusion and carry their own blueprint
nodes.

Conventions: the standing hypotheses are `Q ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which
include symmetry); the cost `J` and the value `V` take values in `EReal` (`⊤` = infinite cost);
"controllable" is `rank 𝒞(A, B) = n`; a trajectory from `x₀` is a pair of sequences `(x, u)`
with `x(0) = x₀` and `x(t + 1) = Ax(t) + Bu(t)` for all `t`. -/

/-! ### The infinite-horizon LQR cost (Definition 21.1) -/

-- A convergent cost series is the cost
/-- For `Q ≥ 0` and `R > 0`, if the series `∑ₜ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` is summable, the
infinite-horizon cost `J(x, u)` (`ihlqrCost`) is its sum.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.1. -/
@[blueprint "thm:ihlqrCost-eq-tsum"
  (title := "A convergent cost series is the cost")
  (latexEnv := "lemma")
  (statement := /-- Let $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, and let $x : \mathbb{N} \to \mathbb{R}^n$
    and $u : \mathbb{N} \to \mathbb{R}^m$ be sequences. If the series
    $\sum_{t=0}^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)$ is summable,
    then the infinite-horizon LQR cost (\cref{def:ihlqrCost}) is its sum:
    \[
    J(x, u) = \sum_{t=0}^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.1.
  -/)
  (proof := /-- Since $Q \ge 0$ and $R > 0$, every term
    $x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)$ is nonnegative, so the partial sums
    $s_N = \sum_{t<N}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)$ are
    nondecreasing in $N$. By summability they converge to the sum $L$ of the series, and the
    supremum in the extended reals of a nondecreasing real sequence converging to $L$ is $L$.
    Hence $J(x, u) = \sup_N s_N = L$. -/)]
theorem ihlqrCost_eq_tsum (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hs : Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) :
    ihlqrCost Q R x u = (((∑' t, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) :=
  (ihlqr_problem_spec (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) Q R hQ hR
    0).2.1 x u hs

-- A divergent cost series has infinite cost
/-- For `Q ≥ 0` and `R > 0`, if the series `∑ₜ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` is not summable, the
infinite-horizon cost `J(x, u)` (`ihlqrCost`) is `∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 21.1. -/
@[blueprint "thm:ihlqrCost-eq-top-of-not-summable"
  (title := "A divergent cost series has infinite cost")
  (latexEnv := "lemma")
  (statement := /-- Let $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, and let $x : \mathbb{N} \to \mathbb{R}^n$
    and $u : \mathbb{N} \to \mathbb{R}^m$ be sequences. If the series
    $\sum_{t=0}^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)$ is not
    summable, then the infinite-horizon LQR cost (\cref{def:ihlqrCost}) is infinite:
    \[
    J(x, u) = \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~21.1.
  -/)
  (proof := /-- Since $Q \ge 0$ and $R > 0$, every term of the series is nonnegative. A series of
    nonnegative reals that is not summable has partial sums tending to $+\infty$, so their
    supremum in the extended reals, which is $J(x, u)$, is $\infty$. -/)]
theorem ihlqrCost_eq_top_of_not_summable (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ)
    (hs : ¬ Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) :
    ihlqrCost Q R x u = ⊤ :=
  (ihlqr_problem_spec (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin m) ℝ) Q R hQ hR
    0).2.2.1 x u hs

/-! ### Finite cost under controllability (Proposition 21.1) -/

-- Controllability gives an input of finite cost
/-- If `(A, B)` is controllable (`rank 𝒞(A, B) = n`), then from every initial state `x₀` some
trajectory `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`, has finite cost `J(x, u) < ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.1. -/
@[blueprint "thm:exists-ihlqrCost-lt-top-of-controllable"
  (title := "Controllability gives an input of finite cost")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $\operatorname{rank}\mathcal{C}(A, B) = n$ (\cref{def:controllabilityMatrix}), and let
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Then for every $x_0 \in \mathbb{R}^n$ there are sequences
    $x : \mathbb{N} \to \mathbb{R}^n$ and $u : \mathbb{N} \to \mathbb{R}^m$ with $x(0) = x_0$,
    \[
    x(t+1) = Ax(t) + Bu(t) \quad\text{for all } t \in \mathbb{N}, \qquad J(x, u) < \infty ,
    \]
    where $J$ is the infinite-horizon LQR cost (\cref{def:ihlqrCost}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.1.
  -/)
  (proof := /-- By \cref{thm:exists-isNilpotent-add-mul-of-rank-eq} there is a gain $K$ with
    $A + BK$ nilpotent; then $(A + BK)^t = 0$ for large $t$, so $A + BK$ is Schur
    (\cref{def:stability-isSchur}). Since $Q + K^{\mathsf{T}} RK \ge 0$ and $A + BK$ is Schur, the
    Stein equation $P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK$ has a
    symmetric solution: the difference of the solutions with the positive definite right-hand
    sides $I + Q + K^{\mathsf{T}} RK$ and $I$
    (\cref{thm:isSchur-exists-posDef-unique-discrete-lyapunov}). Let $x(0) = x_0$ and $x(t+1) = (A
    + BK)x(t)$, and $u(t) = Kx(t)$; then
    $x(t+1) = Ax(t) + Bu(t)$, and by \cref{thm:ihlqrCost-stateFeedback-eq} its cost is
    $J(x, u) = x_0^{\mathsf{T}} P_Kx_0 < \infty$. -/)]
theorem exists_ihlqrCost_lt_top_of_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : (controllabilityMatrix A B).rank = n)
    (x₀ : Fin n → ℝ) :
    ∃ x ∈ {y : ℕ → Fin n → ℝ | y 0 = x₀}, ∃ u : ℕ → Fin m → ℝ,
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ihlqrCost Q R x u < ⊤ := by
  obtain ⟨x, u, hx0, hx, hc⟩ := (ihlqrValue_lt_top_of_controllable A B Q R hQ hR hAB).1 x₀
  exact ⟨x, hx0, u, hx, hc⟩

-- Controllability bounds the optimal cost by a quadratic form
/-- If `(A, B)` is controllable (`rank 𝒞(A, B) = n`), there is a symmetric `P̄ ≥ 0`, independent
of `x₀`, with `J⋆ = V(x₀) ≤ x₀ᵀP̄x₀` for every `x₀` (`ihlqrValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.1. -/
@[blueprint "thm:exists-ihlqrValue-le-quad-of-controllable"
  (title := "Controllability bounds the optimal cost by a quadratic form")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $\operatorname{rank}\mathcal{C}(A, B) = n$ (\cref{def:controllabilityMatrix}), and let
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Then there is $\bar P = \bar P^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ such that for every $x_0 \in \mathbb{R}^n$ the optimal cost
    (\cref{def:ihlqrValue}) satisfies
    \[
    J^\star = V(x_0) \le x_0^{\mathsf{T}}\bar Px_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.1.
  -/)
  (proof := /-- As in \cref{thm:exists-ihlqrCost-lt-top-of-controllable}, take $K$ with $A + BK$
    nilpotent, hence Schur, and a solution $P_K$ of the Stein equation
    $P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK$; put $\bar P = P_K$, which
    does not depend on $x_0$ and is symmetric positive semidefinite by
    \cref{thm:posSemidef-stein-stateFeedback}. For each $x_0$ the closed-loop trajectory
    $x(t+1) = (A + BK)x(t)$, $x(0) = x_0$, with $u(t) = Kx(t)$ obeys
    $x(t+1) = Ax(t) + Bu(t)$ and costs $x_0^{\mathsf{T}}\bar Px_0$
    (\cref{thm:ihlqrCost-stateFeedback-eq}); the infimum $V(x_0)$ is at most this cost. -/)]
theorem exists_ihlqrValue_le_quad_of_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : (controllabilityMatrix A B).rank = n) :
    ∃ Pbar : Matrix (Fin n) (Fin n) ℝ, Pbar.PosSemidef ∧
      ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ ≤ ((x₀ ⬝ᵥ (Pbar *ᵥ x₀) : ℝ) : EReal) :=
  (ihlqrValue_lt_top_of_controllable A B Q R hQ hR hAB).2

/-! ### The cost of a stabilizing feedback (Proposition 21.2) -/

-- The closed-loop Stein equation has a unique solution
/-- Let `A + BK` be Schur and let `P_K` solve the Stein equation
`P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K` is its only solution.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.2. -/
@[blueprint "thm:existsUnique-stein-stateFeedback"
  (title := "The closed-loop Stein equation has a unique solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Schur
    (\cref{def:stability-isSchur}). Let $P_K \in \mathbb{R}^{n\times n}$ satisfy
    \[
    P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK .
    \]
    Then this Stein equation has exactly one solution $P \in \mathbb{R}^{n\times n}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.2.
  -/)
  (proof := /-- $P_K$ is a solution. Write $A_K = A + BK$. If $P$ is another, $D = P - P_K$
    satisfies $D = A_K^{\mathsf{T}} DA_K$, hence $D = (A_K^{\mathsf{T}})^kDA_K^k$ for every $k$,
    and so $D_{ij} = (A_K^ke_i)^{\mathsf{T}} D(A_K^ke_j)$. Since $A_K$ is Schur,
    $A_K^kv \to 0$ for every $v$, so the right side tends to $0$ and $D = 0$. -/)]
theorem existsUnique_stein_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K :=
  (ihlqrCost_stateFeedback A B Q R hQ hR K hK PK hPK).1

-- The solution of the closed-loop Stein equation is positive semidefinite
/-- Let `A + BK` be Schur and let `P_K` solve the Stein equation
`P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K = P_Kᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.2. -/
@[blueprint "thm:posSemidef-stein-stateFeedback"
  (title := "The closed-loop Stein solution is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Schur
    (\cref{def:stability-isSchur}). If $P_K \in \mathbb{R}^{n\times n}$ satisfies
    \[
    P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK ,
    \]
    then $P_K = P_K^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.2.
  -/)
  (proof := /-- Since $Q$ and $R$ are symmetric, $P_K^{\mathsf{T}}$ solves the same Stein
    equation, so $P_K^{\mathsf{T}} = P_K$ by \cref{thm:existsUnique-stein-stateFeedback}. Fix $z$,
    and let $x(0) = z$, $x(t+1) = (A + BK)x(t)$. The Stein equation telescopes along $x$:
    \[
    \sum_{t=0}^{N-1}x(t)^{\mathsf{T}}(Q + K^{\mathsf{T}} RK)x(t) =
    z^{\mathsf{T}} P_Kz - x(N)^{\mathsf{T}} P_Kx(N) .
    \]
    As $A + BK$ is Schur, $x(N) \to 0$, so the left side tends to $z^{\mathsf{T}} P_Kz$. Every
    term $x^{\mathsf{T}} Qx + (Kx)^{\mathsf{T}} R(Kx)$ is nonnegative, hence
    $z^{\mathsf{T}} P_Kz \ge 0$. -/)]
theorem posSemidef_stein_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    PK.PosSemidef :=
  (ihlqrCost_stateFeedback A B Q R hQ hR K hK PK hPK).2.1

-- The cost of a stabilizing state feedback
/-- Let `A + BK` be Schur and let `P_K` solve the Stein equation
`P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Along the closed loop `x(t + 1) = (A + BK)x(t)`,
`x(0) = x₀`, the input `u(t) = Kx(t)` has cost `J = x₀ᵀP_Kx₀` (`ihlqrCost`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.2. -/
@[blueprint "thm:ihlqrCost-stateFeedback-eq"
  (title := "Cost of a stabilizing feedback")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Schur
    (\cref{def:stability-isSchur}). Let $P_K \in \mathbb{R}^{n\times n}$ satisfy
    \[
    P_K = (A + BK)^{\mathsf{T}} P_K(A + BK) + Q + K^{\mathsf{T}} RK .
    \]
    Let $x_0 \in \mathbb{R}^n$ and let $x : \mathbb{N} \to \mathbb{R}^n$ satisfy $x(0) = x_0$ and
    $x(t+1) = (A + BK)x(t)$ for all $t$. Then the input $u(t) = Kx(t)$ has infinite-horizon cost
    (\cref{def:ihlqrCost})
    \[
    J(x, Kx) = x_0^{\mathsf{T}} P_Kx_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.2.
  -/)
  (proof := /-- Write $A_K = A + BK$ and $Q_K = Q + K^{\mathsf{T}} RK$. The stage cost of
    $u = Kx$ is $x^{\mathsf{T}} Qx + (Kx)^{\mathsf{T}} R(Kx) = x^{\mathsf{T}} Q_Kx$, and the Stein
    equation gives $x(t)^{\mathsf{T}} P_Kx(t) - x(t+1)^{\mathsf{T}} P_Kx(t+1) =
    x(t)^{\mathsf{T}} Q_Kx(t)$. Summing from $t = 0$ to $N - 1$,
    \[
    \sum_{t=0}^{N-1}x(t)^{\mathsf{T}} Q_Kx(t) = x_0^{\mathsf{T}} P_Kx_0 - x(N)^{\mathsf{T}} P_Kx(N)
    .
    \]
    Since $A_K$ is Schur, $x(N) \to 0$, so the partial sums tend to $x_0^{\mathsf{T}} P_Kx_0$.
    They are nondecreasing ($Q \ge 0$, $R > 0$), so their supremum, the cost, is this limit. -/)]
theorem ihlqrCost_stateFeedback_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) (x₀ : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx0 : x 0 = x₀) (hx : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t) :
    ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) :=
  (ihlqrCost_stateFeedback A B Q R hQ hR K hK PK hPK).2.2 x₀ x hx0 hx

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

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 21 results, one theorem per part (the stationary Bellman equation, the DARE,
the infinite-horizon LQR solution)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: the stationary Bellman equation (Proposition 21.4, `ihlqrValue_bellman`, wrapped
by `bellman`) and the infinite-horizon LQR solution (Theorem 21.1, `riccatiSeq_tendsto_dare`,
wrapped by `dare`). Parts with no theorem here: the value function (Definition 21.2, George's
`ihlqrValue_spec`, wrapped by `value_spec`) is the unfolding of `ihlqrValue` and
`ihlqrCost_eq_iSup`; the DARE (Definition 21.3, George's `isDARESolution_spec`, wrapped by
`dare_spec`) is the definition `IsDARESolution` and the gain formula is the definition `lqrGain`;
in Theorem 21.1, `P^{(0)} = 0` is `Function.iterate_zero` and the gain formula is again the
definition `lqrGain`. The completion of squares (Lemma 21.1, `dare_completion_of_squares`,
wrapped by `square`) has a single conclusion, which George's helper `dare_telescope` states for
every `N` (also `N = 0`) and with no sign hypothesis on `Q`: that helper carries the blueprint
node.

Conventions: the standing hypotheses are `Q ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which
include symmetry); the cost `J` (`ihlqrCost`) and the value `V` (`ihlqrValue`) take values in
`EReal` (`⊤` = infinite cost); a trajectory from `z` is a pair of sequences `(x, u)` with
`x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)` for all `t`; "optimal" means that the cost of the
trajectory equals `V(z)`; the Riccati iterates are `P^{(N)} = (riccatiStep A B Q R)^[N] 0`, and
the limit `P` of Theorem 21.1 enters as the hypothesis `P^{(N)} → P` (limits are unique). -/

/-! ### The stationary Bellman equation (Proposition 21.4) -/

-- The stationary Bellman equation V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))
/-- The stationary Bellman equation: for every state `z`, the infinite-horizon value function
(`ihlqrValue`) satisfies `V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))`, the infimum over all
`w ∈ ℝᵐ`, in `EReal`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.4. -/
@[blueprint "thm:ihlqrValue-eq-add-iInf"
  (title := "Stationary Bellman equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $V$ be the value function of the infinite-horizon LQR
    problem (\cref{def:ihlqrValue}), with values in $[-\infty, \infty]$. Then for every
    $z \in \mathbb{R}^n$,
    \[
    V(z) = z^{\mathsf{T}} Qz + \inf_{w \in \mathbb{R}^m}\bigl(w^{\mathsf{T}} Rw + V(Az + Bw)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.4.
  -/)
  (proof := /-- Write $J$ for the infinite-horizon cost (\cref{def:ihlqrCost}). For every
    trajectory $(x, u)$ from $z$,
    \[
    J(x, u) = z^{\mathsf{T}} Qz + u(0)^{\mathsf{T}} Ru(0) + J\bigl(x(\cdot + 1), u(\cdot + 1)\bigr),
    \]
    since the partial sums split off their first term, and the shifted pair is a trajectory from
    $x(1) = Az + Bu(0)$.

    ($\le$) Fix $w$. Every trajectory $(y, v)$ from $Az + Bw$, preceded by the state $z$ and the
    input $w$, is a trajectory from $z$ of cost $z^{\mathsf{T}} Qz + w^{\mathsf{T}} Rw + J(y, v)$.
    So $V(z) \le z^{\mathsf{T}} Qz + w^{\mathsf{T}} Rw + J(y, v)$; take the infimum over
    $(y, v)$ (adding a real constant commutes with infima in $[-\infty, \infty]$), then over $w$.

    ($\ge$) For a trajectory $(x, u)$ from $z$, the tail is a trajectory from $Az + Bu(0)$, so
    $J(x, u) \ge z^{\mathsf{T}} Qz + u(0)^{\mathsf{T}} Ru(0) + V(Az + Bu(0))$, which is at least
    the right side. Take the infimum over $(x, u)$. -/)]
theorem ihlqrValue_eq_add_iInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (z : Fin n → ℝ) :
    let V := ihlqrValue A B Q R
    V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) :=
  (ihlqrValue_bellman A B Q R hQ hR).1 z

-- Principle of optimality: optimal iff the first input attains the infimum and the tail is optimal
/-- The principle of optimality on the infinite horizon: let `V(z) < ∞` and let `(x, u)` be a
trajectory from `z`. Its cost `J(x, u)` (`ihlqrCost`) equals `V(z)` (`ihlqrValue`) iff `u(0)`
attains the infimum `inf_w (wᵀRw + V(Az + Bw))` of the Bellman equation and the tail
`(x(t + 1), u(t + 1))` is optimal from `Az + Bu(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.4. -/
@[blueprint "thm:ihlqrCost-eq-ihlqrValue-iff"
  (title := "Principle of optimality on the infinite horizon")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$; let $J$ be the infinite-horizon LQR cost (\cref{def:ihlqrCost})
    and $V$ the value function (\cref{def:ihlqrValue}). Let $z \in \mathbb{R}^n$ with
    $V(z) < \infty$, and let $x : \mathbb{N} \to \mathbb{R}^n$, $u : \mathbb{N} \to \mathbb{R}^m$
    satisfy $x(0) = z$ and $x(t+1) = Ax(t) + Bu(t)$ for all $t$. Then $J(x, u) = V(z)$ if and
    only if
    \[
    u(0)^{\mathsf{T}} Ru(0) + V\bigl(Az + Bu(0)\bigr) =
    \inf_{w \in \mathbb{R}^m}\bigl(w^{\mathsf{T}} Rw + V(Az + Bw)\bigr)
    \quad\text{and}\quad
    J\bigl(x(\cdot + 1), u(\cdot + 1)\bigr) = V\bigl(Az + Bu(0)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.4.
  -/)
  (proof := /-- As in the proof of \cref{thm:ihlqrValue-eq-add-iInf},
    \[
    J(x, u) = z^{\mathsf{T}} Qz + u(0)^{\mathsf{T}} Ru(0) + J\bigl(x(\cdot + 1), u(\cdot + 1)\bigr)
    \ge z^{\mathsf{T}} Qz + u(0)^{\mathsf{T}} Ru(0) + V\bigl(Az + Bu(0)\bigr)
    \ge z^{\mathsf{T}} Qz + \inf_w\bigl(w^{\mathsf{T}} Rw + V(Az + Bw)\bigr) = V(z) ,
    \]
    the last step by \cref{thm:ihlqrValue-eq-add-iInf}. If $J(x, u) = V(z)$, both inequalities
    are equalities; since $z^{\mathsf{T}} Qz$ and $u(0)^{\mathsf{T}} Ru(0)$ are real, they may be
    cancelled, which gives the two conditions. Conversely, the two conditions turn the chain
    into $J(x, u) = z^{\mathsf{T}} Qz + \inf_w\bigl(w^{\mathsf{T}} Rw + V(Az + Bw)\bigr) =
    V(z)$. -/)]
theorem ihlqrCost_eq_ihlqrValue_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (z : Fin n → ℝ) (hz : ihlqrValue A B Q R z < ⊤)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (hx0 : x 0 = z)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    let V := ihlqrValue A B Q R
    ihlqrCost Q R x u = V z ↔
      (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0) =
          ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) = V (A *ᵥ z + B *ᵥ u 0) :=
  (ihlqrValue_bellman A B Q R hQ hR).2 z hz x u hx0 hx

/-! ### The infinite-horizon LQR solution (Theorem 21.1) -/

-- The N-step value with no terminal cost is zᵀP^{(N)}z
/-- With `P^{(0)} = 0` and `P^{(N + 1)}` the Riccati step (`riccatiStep`) of `P^{(N)}`, the
minimum `N`-step cost from `z` with no terminal cost (`lqrValue` of the constant data with
`Q_f = 0`, at time `0`) is `zᵀP^{(N)}z`. George's bundle assumes `(A, B)` stabilizable; this part
does not use it, and it is dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:lqrValue-eq-iterate-riccatiStep"
  (title := "The Riccati iterates give the finite-horizon values")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Let $P^{(0)} = 0$ and let $P^{(N+1)}$ be the Riccati step
    (\cref{def:riccatiStep}) of $P^{(N)}$,
    \[
    P^{(N+1)} = Q + A^{\mathsf{T}} P^{(N)}A - A^{\mathsf{T}} P^{(N)}B\bigl(R + B^{\mathsf{T}}
    P^{(N)}B\bigr)^{-1}B^{\mathsf{T}} P^{(N)}A .
    \]
    Let $N \in \mathbb{N}$ and let $V_0$ be the value function at time $0$ (\cref{def:lqrValue})
    of the constant data $A, B, Q, R$ with $Q_f = 0$ over the horizon $N$. Then for every
    $z \in \mathbb{R}^n$,
    \[
    V_0(z) = z^{\mathsf{T}} P^{(N)}z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- By \cref{thm:lqrValue-eq-riccati}, $V_0(z) = z^{\mathsf{T}} P_0z$, where $P_t$ is
    the backward Riccati recursion (\cref{def:riccatiSeq}) with $P_N = Q_f = 0$. For constant
    data the recursion applies the same Riccati step at every time, so by induction on $N - t$,
    $P_t = P^{(N-t)}$ for $t \le N$; in particular $P_0 = P^{(N)}$. -/)]
theorem lqrValue_eq_iterate_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (N : ℕ) (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) := by
  rw [lqrValue_eq_riccati (fun _ => hQ) (fun _ => hR) PosSemidef.zero (Nat.zero_le N),
    riccatiSeq_const_eq_iterate A B Q 0 R N N 0 (by omega)]

-- The Riccati iterates increase: P^{(N)} ≤ P^{(N+1)}
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), the Riccati iterates `P^{(0)} = 0`,
`P^{(N + 1)} = riccatiStep A B Q R P^{(N)}` increase: `P^{(N + 1)} - P^{(N)}` is positive
semidefinite for every `N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:iterate-riccatiStep-succ-sub-posSemidef"
  (title := "The Riccati iterates increase")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$ and let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$.
    Then for every $N \in \mathbb{N}$,
    \[
    P^{(N+1)} - P^{(N)} = \bigl(P^{(N+1)} - P^{(N)}\bigr)^{\mathsf{T}} \ge 0 ,
    \]
    that is, $0 = P^{(0)} \le P^{(1)} \le P^{(2)} \le \cdots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- The iterates are symmetric positive semidefinite
    (\cref{thm:riccatiSeq-posSemidef}), so it suffices to compare quadratic forms. By
    \cref{thm:lqrValue-eq-iterate-riccatiStep}, $z^{\mathsf{T}} P^{(N)}z$ is the least
    $N$-step cost from $z$ with no terminal cost, and the least $(N+1)$-step cost is attained,
    by the feedback of \cref{def:lqrGain}. Dropping the last stage cost of an optimal
    $(N+1)$-step trajectory, which is nonnegative, leaves an $N$-step cost, at least
    $z^{\mathsf{T}} P^{(N)}z$. So $z^{\mathsf{T}} P^{(N+1)}z \ge z^{\mathsf{T}} P^{(N)}z$ for every
    $z$. -/)]
theorem iterate_riccatiStep_succ_sub_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B) (N : ℕ) :
    ((riccatiStep A B Q R)^[N + 1] 0 - (riccatiStep A B Q R)^[N] 0).PosSemidef :=
  (riccatiSeq_tendsto_dare A B Q R hQ hR hAB).2.2.1 N

-- The Riccati iterates are bounded by the cost matrix of every stabilizing gain
/-- Let `A + BK̃` be Schur and let `P_K̃` solve the Stein equation
`P_K̃ = (A + BK̃)ᵀP_K̃(A + BK̃) + Q + K̃ᵀRK̃`. Then every Riccati iterate
`P^{(N)} = (riccatiStep A B Q R)^[N] 0` satisfies `P^{(N)} ≤ P_K̃`: `P_K̃ - P^{(N)}` is positive
semidefinite. George's bundle assumes `(A, B)` stabilizable; here that follows from the Schur
gain `K̃` (`isStabilizableDT_of_isSchur`), so it is dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:sub-iterate-riccatiStep-posSemidef-of-isSchur"
  (title := "The Riccati iterates are bounded by every stabilizing cost")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Let $P^{(0)} = 0$ and let $P^{(N+1)}$ be the Riccati step
    (\cref{def:riccatiStep}) of $P^{(N)}$. Let $\tilde K \in \mathbb{R}^{m\times n}$ with
    $A + B\tilde K$ Schur (\cref{def:stability-isSchur}), and let
    $P_{\tilde K} \in \mathbb{R}^{n\times n}$ satisfy
    \[
    P_{\tilde K} = (A + B\tilde K)^{\mathsf{T}} P_{\tilde K}(A + B\tilde K) + Q +
    \tilde K^{\mathsf{T}} R\tilde K .
    \]
    Then for every $N \in \mathbb{N}$,
    \[
    P_{\tilde K} - P^{(N)} = \bigl(P_{\tilde K} - P^{(N)}\bigr)^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- $P_{\tilde K}$ is symmetric (\cref{thm:posSemidef-stein-stateFeedback}) and so is
    $P^{(N)}$ (\cref{thm:riccatiSeq-posSemidef}), so it suffices to compare quadratic forms. Fix
    $z$ and let $x(0) = z$, $x(t+1) = (A + B\tilde K)x(t)$. The $N$-step cost of the input
    $u = \tilde Kx$ is at least the least $N$-step cost $z^{\mathsf{T}} P^{(N)}z$
    (\cref{thm:lqrValue-eq-iterate-riccatiStep}). The stage costs are nonnegative, so it is at
    most the limit of the partial sums, which is $z^{\mathsf{T}} P_{\tilde K}z$ by the proof of
    \cref{thm:ihlqrCost-stateFeedback-eq}. -/)]
theorem sub_iterate_riccatiStep_posSemidef_of_isSchur (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (Kt : Matrix (Fin m) (Fin n) ℝ)
    (PKt : Matrix (Fin n) (Fin n) ℝ) (hKt : IsSchur (A + B * Kt))
    (hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) (N : ℕ) :
    (PKt - (riccatiStep A B Q R)^[N] 0).PosSemidef :=
  (riccatiSeq_tendsto_dare A B Q R hQ hR (isStabilizableDT_of_isSchur hKt)).2.2.2.1
    Kt PKt hKt hPKt N

-- The Riccati iterates converge
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), the Riccati iterates `P^{(0)} = 0`,
`P^{(N + 1)} = riccatiStep A B Q R P^{(N)}` converge to some matrix `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:exists-tendsto-iterate-riccatiStep"
  (title := "The Riccati iterates converge")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$ and let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$.
    Then there is $P \in \mathbb{R}^{n\times n}$ with
    \[
    P^{(N)} \to P \qquad (N \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- Since $(A, B)$ is stabilizable there is $\tilde K$ with $A + B\tilde K$ Schur,
    and the Stein equation of \cref{thm:sub-iterate-riccatiStep-posSemidef-of-isSchur} has a
    solution $P_{\tilde K}$. For each $z$ the sequence $z^{\mathsf{T}} P^{(N)}z$ is
    nondecreasing (\cref{thm:iterate-riccatiStep-succ-sub-posSemidef}) and bounded above by
    $z^{\mathsf{T}} P_{\tilde K}z$ (\cref{thm:sub-iterate-riccatiStep-posSemidef-of-isSchur}),
    hence convergent. Since the iterates are symmetric, polarization,
    \[
    P^{(N)}_{ij} = \tfrac12\bigl((e_i + e_j)^{\mathsf{T}} P^{(N)}(e_i + e_j) - e_i^{\mathsf{T}}
    P^{(N)}e_i - e_j^{\mathsf{T}} P^{(N)}e_j\bigr) ,
    \]
    shows that every entry converges. -/)]
theorem exists_tendsto_iterate_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P) := by
  obtain ⟨-, -, -, -, P, hP, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  exact ⟨P, hP⟩

-- The limit of the Riccati iterates is positive semidefinite
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), the limit `P` of the Riccati iterates
`P^{(N)} = (riccatiStep A B Q R)^[N] 0` satisfies `P = Pᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:posSemidef-of-tendsto-iterate-riccatiStep"
  (title := "The limit of the Riccati iterates is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$, let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, and
    let $P^{(N)} \to P$ (\cref{thm:exists-tendsto-iterate-riccatiStep}). Then
    \[
    P = P^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- Every $P^{(N)}$ is symmetric positive semidefinite
    (\cref{thm:riccatiSeq-posSemidef}). Transposition is continuous, so $P^{\mathsf{T}}$ is the
    limit of $P^{(N)\mathsf{T}} = P^{(N)}$, and $P^{\mathsf{T}} = P$. For each $z$,
    $z^{\mathsf{T}} Pz$ is the limit of $z^{\mathsf{T}} P^{(N)}z \ge 0$, hence nonnegative. -/)]
theorem posSemidef_of_tendsto_iterate_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    P.PosSemidef := by
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  obtain rfl : P = P0 := tendsto_nhds_unique hP hP0
  exact hP0psd

-- The limit of the Riccati iterates solves the DARE
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), the limit `P` of the Riccati iterates
`P^{(N)} = (riccatiStep A B Q R)^[N] 0` solves the DARE (`IsDARESolution`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:isDARESolution-of-tendsto-iterate-riccatiStep"
  (title := "The limit of the Riccati iterates solves the DARE")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$, let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, and
    let $P^{(N)} \to P$ (\cref{thm:exists-tendsto-iterate-riccatiStep}). Then $P$ solves the DARE
    (\cref{def:isDARESolution}): $P = P^{\mathsf{T}}$, $R + B^{\mathsf{T}} PB > 0$ and
    \[
    P = Q + A^{\mathsf{T}} PA - A^{\mathsf{T}} PB\bigl(R + B^{\mathsf{T}}
    PB\bigr)^{-1}B^{\mathsf{T}} PA .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- $P = P^{\mathsf{T}} \ge 0$ (\cref{thm:posSemidef-of-tendsto-iterate-riccatiStep}),
    so $R + B^{\mathsf{T}} PB \ge R > 0$. The Riccati step is continuous at every matrix $X$ with
    $R + B^{\mathsf{T}} XB$ invertible, since the inverse is continuous there; in particular at
    $P$. Letting $N \to \infty$ on both sides of $P^{(N+1)} = $ (Riccati step of $P^{(N)}$), the
    left side tends to $P$ and the right side to the Riccati step of $P$; limits are unique, so
    $P$ satisfies the DARE. -/)]
theorem isDARESolution_of_tendsto_iterate_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    IsDARESolution A B Q R P := by
  obtain ⟨-, -, -, -, P0, hP0, -, hdare, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  obtain rfl : P = P0 := tendsto_nhds_unique hP hP0
  exact hdare

-- The value function is V(z) = zᵀPz
/-- With `(A, B)` stabilizable (`IsStabilizableDT`) and `P` the limit of the Riccati iterates
`P^{(N)} = (riccatiStep A B Q R)^[N] 0`, the infinite-horizon value function (`ihlqrValue`) is
the quadratic form of `P`: `V(z) = zᵀPz` for every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:ihlqrValue-eq-of-tendsto-iterate-riccatiStep"
  (title := "The infinite-horizon value function is quadratic")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$, let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, and
    let $P^{(N)} \to P$ (\cref{thm:exists-tendsto-iterate-riccatiStep}). Then the value function
    of the infinite-horizon LQR problem (\cref{def:ihlqrValue}) is, for every
    $z \in \mathbb{R}^n$,
    \[
    V(z) = z^{\mathsf{T}} Pz .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- \emph{Lower bound.} Let $(x, u)$ be a trajectory from $z$. For each $N$ the first
    $N$ stage costs sum to at most $J(x, u)$ (\cref{def:ihlqrCost}) and to at least
    $z^{\mathsf{T}} P^{(N)}z$, the least $N$-step cost
    (\cref{thm:lqrValue-eq-iterate-riccatiStep}). Letting $N \to \infty$,
    $J(x, u) \ge z^{\mathsf{T}} Pz$; hence $V(z) \ge z^{\mathsf{T}} Pz$.

    \emph{Upper bound.} $P$ solves the DARE
    (\cref{thm:isDARESolution-of-tendsto-iterate-riccatiStep}); let $K$ be its gain
    (\cref{def:lqrGain}) and let $x(0) = z$, $x(t+1) = (A + BK)x(t)$. By the completion of
    squares (\cref{thm:dare-telescope}) with $u = Kx$ the penalty term vanishes, and since
    $P \ge 0$ (\cref{thm:posSemidef-of-tendsto-iterate-riccatiStep}),
    \[
    \sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr) =
    z^{\mathsf{T}} Pz - x(N)^{\mathsf{T}} Px(N) \le z^{\mathsf{T}} Pz
    \]
    for every $N$. So $V(z) \le J(x, Kx) \le z^{\mathsf{T}} Pz$. -/)]
theorem ihlqrValue_eq_of_tendsto_iterate_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) (z : Fin n → ℝ) :
    ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
  obtain ⟨-, -, -, -, P0, hP0, -, -, hV, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  obtain rfl : P = P0 := tendsto_nhds_unique hP hP0
  exact hV z

-- The constant feedback u = Kx is optimal
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), `P` the limit of the Riccati iterates
`P^{(N)} = (riccatiStep A B Q R)^[N] 0` and `K = -(R + BᵀPB)⁻¹BᵀPA` its gain (`lqrGain`), the
constant state feedback `u(t) = Kx(t)` is optimal from every initial state: along
`x(0) = z`, `x(t + 1) = (A + BK)x(t)`, its cost `J(x, Kx)` (`ihlqrCost`) is `V(z)`
(`ihlqrValue`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:ihlqrCost-lqrGain-eq-ihlqrValue"
  (title := "The constant LQR feedback is optimal")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$, let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, let
    $P^{(N)} \to P$ (\cref{thm:exists-tendsto-iterate-riccatiStep}), and let
    \[
    K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA
    \]
    (\cref{def:lqrGain}). Let $z \in \mathbb{R}^n$ and let $x : \mathbb{N} \to \mathbb{R}^n$ satisfy
    $x(0) = z$ and $x(t+1) = (A + BK)x(t)$ for all $t$. Then the input $u(t) = Kx(t)$ is optimal:
    its infinite-horizon cost (\cref{def:ihlqrCost}) is the value (\cref{def:ihlqrValue}),
    \[
    J(x, Kx) = V(z) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- The pair $(x, Kx)$ is a trajectory from $z$, since
    $(A + BK)x(t) = Ax(t) + B(Kx(t))$, so $V(z) \le J(x, Kx)$. The upper bound in the proof of
    \cref{thm:ihlqrValue-eq-of-tendsto-iterate-riccatiStep} gives
    $J(x, Kx) \le z^{\mathsf{T}} Pz = V(z)$. -/)]
theorem ihlqrCost_lqrGain_eq_ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) (z : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (hx0 : x 0 = z)
    (hx : ∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) :
    ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z := by
  obtain ⟨-, -, -, -, P0, hP0, -, -, -, -, hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  obtain rfl : P = P0 := tendsto_nhds_unique hP hP0
  exact (hopt z).1 x hx0 hx

-- The constant feedback u = Kx is the unique optimal input
/-- With `(A, B)` stabilizable (`IsStabilizableDT`), `P` the limit of the Riccati iterates
`P^{(N)} = (riccatiStep A B Q R)^[N] 0` and `K = -(R + BᵀPB)⁻¹BᵀPA` its gain (`lqrGain`), the
feedback `u(t) = Kx(t)` is the unique optimal input: every trajectory `(x, u)` from `z` whose
cost `J(x, u)` (`ihlqrCost`) equals `V(z)` (`ihlqrValue`) has `u(t) = Kx(t)` for all `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.1. -/
@[blueprint "thm:eq-lqrGain-mulVec-of-ihlqrCost-eq-ihlqrValue"
  (title := "The optimal input is unique")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizableDT}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Let
    $P^{(0)} = 0$, let $P^{(N+1)}$ be the Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, let
    $P^{(N)} \to P$ (\cref{thm:exists-tendsto-iterate-riccatiStep}), and let
    $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}). Let
    $z \in \mathbb{R}^n$ and let $x : \mathbb{N} \to \mathbb{R}^n$, $u : \mathbb{N} \to
    \mathbb{R}^m$ satisfy $x(0) = z$ and $x(t+1) = Ax(t) + Bu(t)$ for all $t$. If the
    infinite-horizon cost (\cref{def:ihlqrCost}) is the value (\cref{def:ihlqrValue}),
    $J(x, u) = V(z)$, then
    \[
    u(t) = Kx(t) \qquad \text{for every } t \in \mathbb{N} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.1.
  -/)
  (proof := /-- $V(z) = z^{\mathsf{T}} Pz$
    (\cref{thm:ihlqrValue-eq-of-tendsto-iterate-riccatiStep}), so $J(x, u) = z^{\mathsf{T}} Pz$
    is finite. Fix $t$ and put $S = R + B^{\mathsf{T}} PB > 0$
    (\cref{thm:isDARESolution-of-tendsto-iterate-riccatiStep}). For every $M$, the first
    $t + 1$ stage costs plus the least $M$-step cost from $x(t+1)$,
    $x(t+1)^{\mathsf{T}} P^{(M)}x(t+1)$ (\cref{thm:lqrValue-eq-iterate-riccatiStep}), are at most
    the first $t + 1 + M$ stage costs, hence at most $J(x, u) = z^{\mathsf{T}} Pz$. Letting
    $M \to \infty$,
    \[
    \sum_{s=0}^{t}\bigl(x(s)^{\mathsf{T}} Qx(s) + u(s)^{\mathsf{T}} Ru(s)\bigr) +
    x(t+1)^{\mathsf{T}} Px(t+1) \le z^{\mathsf{T}} Pz .
    \]
    By the completion of squares (\cref{thm:dare-telescope}) with $N = t + 1$, the left side is
    $z^{\mathsf{T}} Pz + \sum_{s=0}^{t}(u(s) - Kx(s))^{\mathsf{T}} S(u(s) - Kx(s))$. So this sum
    of nonnegative terms is at most $0$; every term vanishes, and since $S > 0$,
    $u(t) = Kx(t)$. -/)]
theorem eq_lqrGain_mulVec_of_ihlqrCost_eq_ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizableDT A B)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) (z : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (hx0 : x 0 = z)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (hopt : ihlqrCost Q R x u = ihlqrValue A B Q R z) (t : ℕ) :
    u t = lqrGain A B R P *ᵥ x t := by
  obtain ⟨-, -, -, -, P0, hP0, -, -, -, -, hP0opt⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
  obtain rfl : P = P0 := tendsto_nhds_unique hP hP0
  exact (hP0opt z).2 x u hx0 hx hopt t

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

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 21 results, one theorem per part (stabilizing solution, closed-loop stability
and uniqueness, convergence from any terminal weight, the value function as a Lyapunov function)

Each theorem below is one part of one of George's results above (closed-loop stability and
uniqueness, Theorem 21.2, `ihlqr_stabilizing_solution`; convergence from any terminal weight,
Corollary 21.1, `riccatiSeq_tendsto_of_terminal`; decrease of the value function,
Proposition 21.5, `dare_lyapunov`), stated as he states it and proved from it. Some parts get no
theorem here:
- Definition 21.4 (`isStabilizingDARESolution_spec`) is the unfolding of
  `IsStabilizingDARESolution` (with `lqrGain` unfolded), `Iff.rfl`;
- "`P` is the stabilizing solution" in Corollary 21.1 is part (i) of Theorem 21.2,
  `isStabilizingDARESolution_of_tendsto_riccati` below (the corollary only adds the unused
  hypothesis `Q_f ≥ 0`);
- the stage inequality `-(x(t)ᵀQx(t) + u(t)ᵀRu(t)) ≤ 0` of Proposition 21.5 is George's helper
  `ihlqr_stage_nonneg`, for every `x`, `u` and every `Q ≥ 0` (tagged in `attrs_C.lean`);
- "`A + BK` is Schur" under `Q > 0` in Proposition 21.5 holds without `Q > 0`: it is the second
  half of `isStabilizingDARESolution_of_tendsto_riccati`.

Conventions: the standing hypotheses are George's: `Q = CᵀC` (so `Q ≥ 0`), `R > 0`
(`PosDef`, which includes symmetry), `(A, B)` stabilizable and `(A, C)` detectable in discrete
time (`IsStabilizableDT`, `IsDetectableDT`); "the limit of Theorem 21.1" is the hypothesis that
the Riccati iterates from `0`, `P^{(N)} = (riccatiStep A B Q R)^[N] 0`, tend to `P`;
`K = lqrGain A B R P = -(R + BᵀPB)⁻¹BᵀPA`; "observable" is `rank 𝒪(A, C) = n`. -/

/-! ### Closed-loop stability and uniqueness (Theorem 21.2) -/

-- The limit of the Riccati iterates is a stabilizing DARE solution
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then `P` is a stabilizing
solution of the DARE (`IsStabilizingDARESolution`): it solves the DARE and `A + BK` is Schur,
`K = -(R + BᵀPB)⁻¹BᵀPA` (`lqrGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.2. -/
@[blueprint "thm:isStabilizingDARESolution-of-tendsto-riccati"
  (title := "The limit of the Riccati iterates is stabilizing")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. Then $P$ is a stabilizing solution of the DARE
    (\cref{def:isStabilizingDARESolution}): $P$ solves the DARE (\cref{def:isDARESolution}) and
    $A + BK$ is Schur (\cref{def:stability-isSchur}), where
    $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.2.
  -/)
  (proof := /-- By Theorem~21.1, $P = P^{\mathsf{T}} \ge 0$ solves the DARE. Write
    $A_K = A + BK$. The DARE in Joseph form reads
    $P = A_K^{\mathsf{T}} PA_K + Q + K^{\mathsf{T}} RK$. Let $A_Kv = \lambda v$ with
    $v \in \mathbb{C}^n$, $v \ne 0$. Multiplying by $v^*$ and $v$ gives
    $\bigl(1 - \lvert\lambda\rvert^2\bigr)v^*Pv = \lVert Cv\rVert^2 + (Kv)^*R(Kv)$. If
    $\lvert\lambda\rvert \ge 1$, the left side is at most $0$ and the right side at least $0$,
    so $Cv = 0$ and, as $R > 0$, $Kv = 0$; then $Av = A_Kv = \lambda v$ with $Cv = 0$ and
    $\lvert\lambda\rvert \ge 1$, contradicting the discrete-time PBH test for detectability. So
    every eigenvalue of $A_K$ has $\lvert\lambda\rvert < 1$. -/)]
theorem isStabilizingDARESolution_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    IsStabilizingDARESolution A B Q R P :=
  (ihlqr_stabilizing_solution A B Q R C hR hQC hAB hAC P hP).1.1

-- The optimal closed loop is exponentially stable
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then the closed loop
`x(t + 1) = (A + BK)x(t)`, `K = -(R + BᵀPB)⁻¹BᵀPA` (`lqrGain`), is exponentially stable on `ℝⁿ`
(`IsExponentiallyStableDT` of `y ↦ (A + BK)y`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.2. -/
@[blueprint "thm:isExponentiallyStableDT-of-tendsto-riccati"
  (title := "The optimal closed loop is exponentially stable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$, and let $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$
    (\cref{def:lqrGain}). Then the closed loop $x(t+1) = (A + BK)x(t)$ is exponentially stable:
    there are $M \ge 1$, $\mu > 0$ and $\delta_0 > 0$ such that for every
    $x_0 \in \mathbb{R}^n$ with $\lVert x_0\rVert_2 < \delta_0$ and every
    $t \in \{0, 1, 2, \dots\}$,
    \[
    \bigl\lVert (A + BK)^t x_0\bigr\rVert_2 \le M e^{-\mu t}\lVert x_0\rVert_2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.2.
  -/)
  (proof := /-- By \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, $A + BK$ is Schur, so
    there are $c \ge 1$ and $0 < \rho < 1$ with $\lVert (A + BK)^t\rVert_2 \le c\rho^t$ for every
    $t$. Take $M = c$, $\mu = -\log\rho > 0$ (so $e^{-\mu t} = \rho^t$) and $\delta_0 = 1$. -/)]
theorem isExponentiallyStableDT_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ :=
  (ihlqr_stabilizing_solution A B Q R C hR hQC hAB hAC P hP).1.2

-- The limit is the only positive semidefinite DARE solution
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then every positive
semidefinite solution `P'` of the DARE (`IsDARESolution`) equals `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.2. -/
@[blueprint "thm:eq-of-isDARESolution-of-posSemidef-of-tendsto-riccati"
  (title := "Uniqueness among positive semidefinite DARE solutions")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. If $P' \in \mathbb{R}^{n\times n}$ solves the DARE
    (\cref{def:isDARESolution}) and $P' \ge 0$, then $P' = P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.2.
  -/)
  (proof := /-- Write $K' = -(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}} P'A$. Since $P'$ solves
    the DARE, along its own closed loop $x(t+1) = (A + BK')x(t)$ from $x(0) = z$ the stage costs
    telescope: $\sum_{t<N}\bigl(x(t)^{\mathsf{T}} Qx(t) + (K'x(t))^{\mathsf{T}} RK'x(t)\bigr) =
    z^{\mathsf{T}} P'z - x(N)^{\mathsf{T}} P'x(N) \le z^{\mathsf{T}} P'z$, as $P' \ge 0$. The
    $N$-step cost with terminal weight $0$ bounds $z^{\mathsf{T}} P^{(N)}z$ from above, so in
    the limit $z^{\mathsf{T}} Pz \le z^{\mathsf{T}} P'z$. Conversely, along the closed loop
    $x(t+1) = (A + BK)x(t)$, which tends to $0$ by
    \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, completing the square with $P'$
    gives $z^{\mathsf{T}} P'z - x(N)^{\mathsf{T}} P'x(N) \le
    \sum_{t<N}\bigl(x(t)^{\mathsf{T}} Qx(t) + (Kx(t))^{\mathsf{T}} RKx(t)\bigr)$, and letting
    $N \to \infty$ the right side tends to $z^{\mathsf{T}} Pz$, so
    $z^{\mathsf{T}} P'z \le z^{\mathsf{T}} Pz$. The two symmetric matrices have the same
    quadratic form, so $P' = P$. -/)]
theorem eq_of_isDARESolution_of_posSemidef_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsDARESolution A B Q R P')
    (hP'psd : P'.PosSemidef) : P' = P :=
  (ihlqr_stabilizing_solution A B Q R C hR hQC hAB hAC P hP).2.1 P' hP' hP'psd

-- The limit is the only stabilizing DARE solution
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then every stabilizing
solution `P'` of the DARE (`IsStabilizingDARESolution`) equals `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.2. -/
@[blueprint "thm:eq-of-isStabilizingDARESolution-of-tendsto-riccati"
  (title := "Uniqueness of the stabilizing DARE solution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. If $P' \in \mathbb{R}^{n\times n}$ is a stabilizing solution of the DARE
    (\cref{def:isStabilizingDARESolution}), then $P' = P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.2.
  -/)
  (proof := /-- Write $K' = -(R + B^{\mathsf{T}} P'B)^{-1}B^{\mathsf{T}} P'A$. Along the closed
    loop $x(t+1) = (A + BK')x(t)$ from $x(0) = z$, which tends to $0$ because $A + BK'$ is
    Schur, the stage costs telescope to
    $z^{\mathsf{T}} P'z - x(N)^{\mathsf{T}} P'x(N) \to z^{\mathsf{T}} P'z$, and they increase
    with $N$; so every $N$-step cost of this input is at most $z^{\mathsf{T}} P'z$, and as in
    \cref{thm:eq-of-isDARESolution-of-posSemidef-of-tendsto-riccati},
    $z^{\mathsf{T}} Pz \le z^{\mathsf{T}} P'z$. The reverse inequality
    $z^{\mathsf{T}} P'z \le z^{\mathsf{T}} Pz$ holds for every DARE solution, by completing the
    square along the optimal closed loop as there. So $P' = P$. -/)]
theorem eq_of_isStabilizingDARESolution_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsStabilizingDARESolution A B Q R P') : P' = P :=
  (ihlqr_stabilizing_solution A B Q R C hR hQC hAB hAC P hP).2.2.1 P' hP'

-- The limit is positive definite iff (A, C) is observable
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then `P > 0` if and only
if `(A, C)` is observable: the observability matrix `𝒪(A, C)` (`observabilityMatrix`) has
rank `n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 21.2. -/
@[blueprint "thm:posDef-iff-rank-observabilityMatrix-of-tendsto-riccati"
  (title := "The stabilizing solution is positive definite iff observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. Then
    \[
    P > 0 \iff \operatorname{rank}\mathcal{O}(A, C) = n ,
    \]
    where $\mathcal{O}(A, C)$ is the observability matrix (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~21.2.
  -/)
  (proof := /-- ($\Rightarrow$) If $\mathcal{O}(A, C)z = 0$ with $z \ne 0$, then $CA^tz = 0$ for
    every $t$, so the input $u = 0$ from $z$, with states $A^tz$, has cost
    $\sum_t\lVert CA^tz\rVert^2 = 0$; hence $z^{\mathsf{T}} Pz = V(z) \le 0$ by
    Theorem~21.1, contradicting $P > 0$. ($\Leftarrow$) $P \ge 0$ by Theorem~21.1. Suppose
    $z^{\mathsf{T}} Pz = 0$ and let $x(t+1) = (A + BK)x(t)$, $x(0) = z$. The stage costs along
    this loop telescope to $z^{\mathsf{T}} Pz - x(N)^{\mathsf{T}} Px(N) \le 0$, so each vanishes:
    $Cx(t) = 0$ and, as $R > 0$, $Kx(t) = 0$. Then $x(t+1) = Ax(t)$, so $x(t) = A^tz$ and
    $CA^tz = 0$ for every $t$, that is $\mathcal{O}(A, C)z = 0$; observability gives
    $z = 0$. -/)]
theorem posDef_iff_rank_observabilityMatrix_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    P.PosDef ↔ (observabilityMatrix A C).rank = n :=
  (ihlqr_stabilizing_solution A B Q R C hR hQC hAB hAC P hP).2.2.2

/-! ### Convergence from any terminal weight (Corollary 21.1) -/

-- The Riccati iterates from any terminal weight Q_f ≥ 0 tend to P
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. Then for every
`Q_f ≥ 0` the iterates started from `Q_f`, `(riccatiStep A B Q R)^[N] Q_f`, also tend to `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 21.1. -/
@[blueprint "thm:tendsto-iterate-riccatiStep-of-posSemidef"
  (title := "Convergence from any terminal weight")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. Let $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Then
    \[
    F^N(Q_f) \to P \qquad (N \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~21.1.
  -/)
  (proof := /-- By Theorem~20.2, $z^{\mathsf{T}} F^N(Q_f)z$ is the least $N$-step cost from $z$
    with terminal weight $Q_f$. \emph{Lower bound.} Every input's cost with terminal weight
    $Q_f$ is at least its cost with terminal weight $0$, so
    $z^{\mathsf{T}} F^N(Q_f)z \ge z^{\mathsf{T}} F^N(0)z \to z^{\mathsf{T}} Pz$.
    \emph{Upper bound.} The input $u = Kx$, with $x(t+1) = (A + BK)x(t)$, $x(0) = z$ and
    $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$, has $N$-step stage cost
    $z^{\mathsf{T}} Pz - x(N)^{\mathsf{T}} Px(N) \le z^{\mathsf{T}} Pz$, so
    $z^{\mathsf{T}} F^N(Q_f)z \le z^{\mathsf{T}} Pz + x(N)^{\mathsf{T}} Q_fx(N)$, and the right
    side tends to $z^{\mathsf{T}} Pz$ because $A + BK$ is Schur
    (\cref{thm:isStabilizingDARESolution-of-tendsto-riccati}). So
    $z^{\mathsf{T}} F^N(Q_f)z \to z^{\mathsf{T}} Pz$ for every $z$, and polarization gives
    convergence entry by entry. -/)]
theorem tendsto_iterate_riccatiStep_of_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (hQf : Qf.PosSemidef) :
    Tendsto (fun N => (riccatiStep A B Q R)^[N] Qf) atTop (𝓝 P) :=
  (riccatiSeq_tendsto_of_terminal A B Q R C hR hQC hAB hAC P hP Qf hQf).1

/-! ### Decrease of the value function (Proposition 21.5) -/

-- Along the optimal closed loop, V(x(t+1)) - V(x(t)) is minus the stage cost
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, let `P` be the limit
of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0` and `K = -(R + BᵀPB)⁻¹BᵀPA`
(`lqrGain`). Along every trajectory of `x(t + 1) = (A + BK)x(t)`, the value function
`V(x) = xᵀPx` satisfies `V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) + u(t)ᵀRu(t))` with
`u(t) = Kx(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.5. -/
@[blueprint "thm:dotProduct-mulVec-succ-sub-eq-of-tendsto-riccati"
  (title := "Decrease of the value function along the optimal closed loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$, and let $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$
    (\cref{def:lqrGain}). Then for every sequence $x : \mathbb{N} \to \mathbb{R}^n$ with
    $x(t+1) = (A + BK)x(t)$ for all $t$, and every $t$,
    \[
    x(t+1)^{\mathsf{T}} Px(t+1) - x(t)^{\mathsf{T}} Px(t) =
    -\bigl(x(t)^{\mathsf{T}} Qx(t) + (Kx(t))^{\mathsf{T}} RKx(t)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.5.
  -/)
  (proof := /-- By \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, $P$ solves the DARE,
    which in Joseph form reads $P = (A + BK)^{\mathsf{T}} P(A + BK) + Q + K^{\mathsf{T}} RK$.
    Multiply on both sides by $x(t)$ and use $x(t+1) = (A + BK)x(t)$. -/)]
theorem dotProduct_mulVec_succ_sub_eq_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    let K := lqrGain A B R P
    ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) → ∀ t,
      x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) - x t ⬝ᵥ (P *ᵥ x t) =
        -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) := by
  intro K x hx t
  exact ((dare_lyapunov A B Q R C hR hQC hAB hAC P hP).1 x hx t).1

-- With Q > 0, the limit P is positive definite
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the
limit of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. If moreover `Q > 0`,
then `P > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.5. -/
@[blueprint "thm:posDef-of-tendsto-riccati-of-posDef"
  (title := "With Q > 0 the value function is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), and let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$. If $Q > 0$, then $P > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.5.
  -/)
  (proof := /-- Let $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}).
    By \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, $P$ solves the DARE, so
    $P = (A + BK)^{\mathsf{T}} P(A + BK) + (Q + K^{\mathsf{T}} RK)$. Here $P \ge 0$
    (Theorem~21.1), so $(A + BK)^{\mathsf{T}} P(A + BK) \ge 0$, and $Q + K^{\mathsf{T}} RK > 0$
    as $Q > 0$ and $R > 0$; the sum is positive definite. -/)]
theorem posDef_of_tendsto_riccati_of_posDef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) (hQ : Q.PosDef) :
    P.PosDef :=
  ((dare_lyapunov A B Q R C hR hQC hAB hAC P hP).2 hQ).1

-- With Q > 0, the closed-loop Lyapunov residual is negative definite
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable and `(A, C)` detectable, let `P` be the limit
of the Riccati iterates `P^{(N)} = (riccatiStep A B Q R)^[N] 0` and `K = -(R + BᵀPB)⁻¹BᵀPA`
(`lqrGain`). If moreover `Q > 0`, then `(A + BK)ᵀP(A + BK) - P < 0`: with `P > 0`
(`posDef_of_tendsto_riccati_of_posDef`), `V(x) = xᵀPx` is a strict quadratic Lyapunov function
for the closed loop `x(t + 1) = (A + BK)x(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.5. -/
@[blueprint "thm:posDef-neg-discreteLyapunovResidual-of-tendsto-riccati"
  (title := "With Q > 0 the value function is a strict Lyapunov function")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable
    (\cref{def:isStabilizableDT}) and $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $F$
    be the Riccati step of $A, B, Q, R$ (\cref{def:riccatiStep}), let
    $P \in \mathbb{R}^{n\times n}$ be the limit of the iterates $P^{(N)} = F^N(0)$ as
    $N \to \infty$, and let $K = -(R + B^{\mathsf{T}} PB)^{-1}B^{\mathsf{T}} PA$
    (\cref{def:lqrGain}). If $Q > 0$, then
    \[
    (A + BK)^{\mathsf{T}} P(A + BK) - P < 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.5.
  -/)
  (proof := /-- By \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, $P$ solves the DARE,
    which in Joseph form reads
    $-\bigl((A + BK)^{\mathsf{T}} P(A + BK) - P\bigr) = Q + K^{\mathsf{T}} RK$; the right side
    is positive definite as $Q > 0$ and $K^{\mathsf{T}} RK \ge 0$. -/)]
theorem posDef_neg_discreteLyapunovResidual_of_tendsto_riccati (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) (hQ : Q.PosDef) :
    let K := lqrGain A B R P
    (-((A + B * K)ᵀ * P * (A + B * K) - P)).PosDef := by
  intro K
  exact ((dare_lyapunov A B Q R C hR hQC hAB hAC P hP).2 hQ).2.1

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

/-! ## The chapter 21 results, one theorem per part (optimality among stabilizing gains,
receding-horizon control)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Proposition 21.6 (`lqrGain_dare_optimal`, wrapped by `bestgain`) and
Proposition 21.7 (`recedingHorizon_lqrGain`, wrapped by `rhc`). Definition 21.5 is the
definition `IsRecedingHorizonLaw`, which carries its own blueprint node; its unfolding
`isRecedingHorizonLaw_spec` (wrapped by `rhc_spec`) is `Iff.rfl` and gets no theorem here.

Conventions: the standing hypotheses are `Q ≥ 0` (for Proposition 21.6, `Q = CᵀC`), `Q_f ≥ 0`
and `R > 0` (`PosSemidef`, `PosDef`, which include symmetry); `P^{(N)}` is the `N`-th iterate of
the Riccati step from `P^{(0)} = 0` (`(riccatiStep A B Q R)^[N] 0`), and `P` its limit; `P_K̃` is
any solution of the closed-loop Stein equation `P_K̃ = (A + BK̃)ᵀP_K̃(A + BK̃) + Q + K̃ᵀRK̃`
(unique when `A + BK̃` is Schur). -/

/-! ### Optimality among stabilizing gains (Proposition 21.6) -/

-- The optimal cost matrix is below the cost matrix of every stabilizing gain
/-- Let `Q = CᵀC` with `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the limit of
the Riccati iterates `P^{(N)}` from `P^{(0)} = 0`. For every gain `K̃` with `A + BK̃` Schur and
every solution `P_K̃` of the Stein equation `P_K̃ = (A + BK̃)ᵀP_K̃(A + BK̃) + Q + K̃ᵀRK̃`,
`P ≤ P_K̃`, that is, `P_K̃ - P ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.6. -/
@[blueprint "thm:posSemidef-stein-sub-riccatiLimit"
  (title := "The optimal cost matrix is below every stabilizing gain's")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizableDT}) and
    $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $P^{(0)} = 0$, let $P^{(N+1)}$ be the
    Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, and let
    $P = \lim_{N\to\infty} P^{(N)}$. Let $\tilde K \in \mathbb{R}^{m\times n}$ with
    $A + B\tilde K$ Schur (\cref{def:stability-isSchur}), and let
    $P_{\tilde K} \in \mathbb{R}^{n\times n}$ satisfy
    \[
    P_{\tilde K} = (A + B\tilde K)^{\mathsf{T}} P_{\tilde K}(A + B\tilde K) + Q +
    \tilde K^{\mathsf{T}} R\tilde K .
    \]
    Then $P_{\tilde K} - P \ge 0$, that is, $P \le P_{\tilde K}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.6.
  -/)
  (proof := /-- $Q = C^{\mathsf{T}} C \ge 0$. By Theorem~21.1, $P = P^{\mathsf{T}} \ge 0$ solves
    the DARE (\cref{def:isDARESolution}) and the value function of the infinite-horizon problem
    (\cref{def:ihlqrValue}) is $V(z) = z^{\mathsf{T}} Pz$. By
    \cref{thm:posSemidef-stein-stateFeedback}, $P_{\tilde K}$ is symmetric, so
    $P_{\tilde K} - P$ is symmetric. Fix $z$ and let $x(0) = z$,
    $x(t+1) = (A + B\tilde K)x(t)$; then $x(t+1) = Ax(t) + B\tilde Kx(t)$, and by
    \cref{thm:ihlqrCost-stateFeedback-eq} the input $u = \tilde Kx$ has cost
    $z^{\mathsf{T}} P_{\tilde K}z$. The value is the least cost, so
    $z^{\mathsf{T}} Pz = V(z) \le z^{\mathsf{T}} P_{\tilde K}z$, i.e.
    $z^{\mathsf{T}}(P_{\tilde K} - P)z \ge 0$. -/)]
theorem posSemidef_stein_sub_riccatiLimit (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    (PKt - P).PosSemidef :=
  (lqrGain_dare_optimal A B Q R C hR hQC hAB hAC P hP Kt hKt PKt hPKt).1

-- Equality holds exactly for the optimal gain
/-- Let `Q = CᵀC` with `(A, B)` stabilizable and `(A, C)` detectable, and let `P` be the limit of
the Riccati iterates `P^{(N)}` from `P^{(0)} = 0`. For every gain `K̃` with `A + BK̃` Schur and
every solution `P_K̃` of the Stein equation `P_K̃ = (A + BK̃)ᵀP_K̃(A + BK̃) + Q + K̃ᵀRK̃`,
`P_K̃ = P` iff `K̃ = K`, the optimal gain `K = -(R + BᵀPB)⁻¹BᵀPA` (`lqrGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.6. -/
@[blueprint "thm:stein-eq-riccatiLimit-iff"
  (title := "Optimality among stabilizing gains")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizableDT}) and
    $(A, C)$ detectable (\cref{def:isDetectableDT}). Let $P^{(0)} = 0$, let $P^{(N+1)}$ be the
    Riccati step (\cref{def:riccatiStep}) of $P^{(N)}$, let
    $P = \lim_{N\to\infty} P^{(N)}$, and let
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}). Let
    $\tilde K \in \mathbb{R}^{m\times n}$ with $A + B\tilde K$ Schur
    (\cref{def:stability-isSchur}), and let $P_{\tilde K} \in \mathbb{R}^{n\times n}$ satisfy
    \[
    P_{\tilde K} = (A + B\tilde K)^{\mathsf{T}} P_{\tilde K}(A + B\tilde K) + Q +
    \tilde K^{\mathsf{T}} R\tilde K .
    \]
    Then
    \[
    P_{\tilde K} = P \iff \tilde K = K .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.6.
  -/)
  (proof := /-- By Theorem~21.1, $P$ solves the DARE (\cref{def:isDARESolution}), the value
    function (\cref{def:ihlqrValue}) is $V(z) = z^{\mathsf{T}} Pz$, and an input from $z$ whose
    cost is $V(z)$ satisfies $u(t) = Kx(t)$ for every $t$.
    ($\Rightarrow$) Let $P_{\tilde K} = P$, fix $j$, and let $x(0) = e_j$,
    $x(t+1) = (A + B\tilde K)x(t)$. By \cref{thm:ihlqrCost-stateFeedback-eq} the input
    $u = \tilde Kx$ has cost $e_j^{\mathsf{T}} P_{\tilde K}e_j = e_j^{\mathsf{T}} Pe_j = V(e_j)$,
    so it is optimal, and at $t = 0$ this gives $\tilde Ke_j = Ke_j$. As $j$ is arbitrary,
    $\tilde K = K$.
    ($\Leftarrow$) Let $\tilde K = K$. At its fixed point the DARE in Joseph form
    (Proposition~20.1) reads $P = (A + BK)^{\mathsf{T}} P(A + BK) + Q + K^{\mathsf{T}} RK$, so
    $P$ and $P_{\tilde K}$ solve the same Stein equation, whose solution is unique
    (\cref{thm:existsUnique-stein-stateFeedback}); hence $P_{\tilde K} = P$. -/)]
theorem stein_eq_riccatiLimit_iff_eq_lqrGain (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizableDT A B) (hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    PKt = P ↔ Kt = lqrGain A B R P :=
  (lqrGain_dare_optimal A B Q R C hR hQC hAB hAC P hP Kt hKt PKt hPKt).2

/-! ### Receding-horizon control is a constant feedback (Proposition 21.7) -/

-- The receding-horizon law is the constant feedback of P₁
/-- Let `N ≥ 1`, `Q ≥ 0`, `Q_f ≥ 0`, `R > 0`, let `P_N = Q_f, P_{N-1}, …, P_1` be the backward
Riccati recursion (`riccatiSeq`) and `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. A law `κ` is the
receding-horizon control law with horizon `N` and terminal weight `Q_f`
(`IsRecedingHorizonLaw`) iff `κ_t(z) = K^{rh}_N z` for every `t` and `z`. So the RHC law exists,
is unique, and is the constant linear state feedback `u(t) = K^{rh}_N x(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.7. -/
@[blueprint "thm:isRecedingHorizonLaw-iff"
  (title := "RHC is a constant feedback")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$. Let
    $P_N = Q_f, P_{N-1}, \dots, P_1$ be the backward Riccati recursion of the constant data
    $A, B, Q, R$ over the horizon $N$ (\cref{def:riccatiSeq}), and
    \[
    K^{\rm rh}_N = -\bigl(R + B^{\mathsf{T}} P_1B\bigr)^{-1}B^{\mathsf{T}} P_1A .
    \]
    Then for every $\kappa : \mathbb{N} \times \mathbb{R}^n \to \mathbb{R}^m$, $\kappa$ is a
    receding-horizon control law with horizon $N$ and terminal weight $Q_f$
    (\cref{def:isRecedingHorizonLaw}) if and only if
    \[
    \kappa_t(z) = K^{\rm rh}_Nz \quad\text{for all } t \in \mathbb{N},\ z \in \mathbb{R}^n .
    \]
    In particular the receding-horizon control law exists, is unique, and is the constant
    linear state feedback $u(t) = K^{\rm rh}_Nx(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.7.
  -/)
  (proof := /-- The data are constant, so the backward Riccati recursion over the horizon
    $t + N$ at time $t + 1$ and the recursion over the horizon $N$ at time $1$ are both $N - 1$
    Riccati steps (\cref{def:riccatiStep}) from $Q_f$, hence equal $P_1$; the gain it yields
    (\cref{def:lqrGain}) is $K^{\rm rh}_N$. Fix $t$ and $z$. By
    \cref{thm:lqrCost-eq-value-iff} at time $t$ over the horizon $t + N$, a plan $(x, u)$
    from $x(t) = z$ attains the value $V_t(z)$ (\cref{def:lqrValue}) if and only if
    $u(j) = K_jx(j)$ for $t \le j < t + N$; in particular every minimizing plan has first input
    $u(t) = K^{\rm rh}_Nz$, and the closed-loop plan $u(j) = K_jx(j)$ from $z$ is minimizing.
    So a minimizing plan exists, and its first input is always $K^{\rm rh}_Nz$: $\kappa$ is a
    receding-horizon law exactly when $\kappa_t(z) = K^{\rm rh}_Nz$. -/)]
theorem isRecedingHorizonLaw_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ t z, κ t z = Krh *ᵥ z :=
  (recedingHorizon_lqrGain A B Q Qf R N hN hQ hQf hR).1 κ

-- With Q_f = Q the receding-horizon gain is K⁽ᴺ⁾
/-- Let `N ≥ 1`, `Q ≥ 0`, `Q_f ≥ 0`, `R > 0`, let `P_1` be the backward Riccati recursion
(`riccatiSeq`) at time `1` with `P_N = Q_f`, and `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. If
`Q_f = Q`, then `K^{rh}_N = K^{(N)}`, the LQR gain (`lqrGain`) of the `N`-th Riccati iterate
`P^{(N)}` from `P^{(0)} = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.7. -/
@[blueprint "thm:recedingHorizon-gain-eq-lqrGain-iterate"
  (title := "With terminal weight Q the RHC gain is the gain of the N-th iterate")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$. Let $P_1$ be the
    backward Riccati recursion of the constant data $A, B, Q, R$ over the horizon $N$ with
    $P_N = Q_f$ (\cref{def:riccatiSeq}) at time $1$, and
    $K^{\rm rh}_N = -\bigl(R + B^{\mathsf{T}} P_1B\bigr)^{-1}B^{\mathsf{T}} P_1A$. Let
    $P^{(0)} = 0$ and $P^{(k+1)}$ the Riccati step (\cref{def:riccatiStep}) of $P^{(k)}$. If
    $Q_f = Q$, then
    \[
    K^{\rm rh}_N = K^{(N)} = -\bigl(R + B^{\mathsf{T}} P^{(N)}B\bigr)^{-1}B^{\mathsf{T}} P^{(N)}A ,
    \]
    the gain (\cref{def:lqrGain}) of $P^{(N)}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.7.
  -/)
  (proof := /-- The data are constant, so $P_1$ is obtained from $P_N = Q_f = Q$ by $N - 1$
    Riccati steps. One Riccati step from $0$ gives
    $Q + A^{\mathsf{T}} 0A - A^{\mathsf{T}} 0B(R + B^{\mathsf{T}} 0B)^{-1}B^{\mathsf{T}} 0A = Q$,
    so $Q = P^{(1)}$ and $P_1 = P^{(N)}$. Hence $K^{\rm rh}_N$, the gain built from $P_1$, is the
    gain $K^{(N)}$ built from $P^{(N)}$. -/)]
theorem recedingHorizon_gain_eq_lqrGain_iterate (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (hQfQ : Qf = Q) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    Krh = lqrGain A B R ((riccatiStep A B Q R)^[N] 0) :=
  (recedingHorizon_lqrGain A B Q Qf R N hN hQ hQf hR).2.1 hQfQ

-- With Q_f = 0 the receding-horizon gain is K⁽ᴺ⁻¹⁾
/-- Let `N ≥ 1`, `Q ≥ 0`, `Q_f ≥ 0`, `R > 0`, let `P_1` be the backward Riccati recursion
(`riccatiSeq`) at time `1` with `P_N = Q_f`, and `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. If
`Q_f = 0`, then `K^{rh}_N = K^{(N-1)}`, the LQR gain (`lqrGain`) of the `(N - 1)`-th Riccati
iterate `P^{(N-1)}` from `P^{(0)} = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 21.7. -/
@[blueprint "thm:recedingHorizon-gain-eq-lqrGain-iterate-pred"
  (title := "With zero terminal weight the RHC gain is the gain of the (N-1)-th iterate")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \ge 1$. Let $P_1$ be the
    backward Riccati recursion of the constant data $A, B, Q, R$ over the horizon $N$ with
    $P_N = Q_f$ (\cref{def:riccatiSeq}) at time $1$, and
    $K^{\rm rh}_N = -\bigl(R + B^{\mathsf{T}} P_1B\bigr)^{-1}B^{\mathsf{T}} P_1A$. Let
    $P^{(0)} = 0$ and $P^{(k+1)}$ the Riccati step (\cref{def:riccatiStep}) of $P^{(k)}$. If
    $Q_f = 0$, then
    \[
    K^{\rm rh}_N = K^{(N-1)} = -\bigl(R + B^{\mathsf{T}} P^{(N-1)}B\bigr)^{-1}B^{\mathsf{T}}
    P^{(N-1)}A ,
    \]
    the gain (\cref{def:lqrGain}) of $P^{(N-1)}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~21.7.
  -/)
  (proof := /-- The data are constant, so $P_1$ is obtained from $P_N = Q_f = 0$ by $N - 1$
    Riccati steps, that is, $P_1 = P^{(N-1)}$. Hence $K^{\rm rh}_N$, the gain built from $P_1$,
    is the gain $K^{(N-1)}$ built from $P^{(N-1)}$. -/)]
theorem recedingHorizon_gain_eq_lqrGain_iterate_pred (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (hN : 1 ≤ N) (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (hQf0 : Qf = 0) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    Krh = lqrGain A B R ((riccatiStep A B Q R)^[N - 1] 0) :=
  (recedingHorizon_lqrGain A B Q Qf R N hN hQ hQf hR).2.2 hQf0

end PartsD

end PartsD

end LinearSystems
