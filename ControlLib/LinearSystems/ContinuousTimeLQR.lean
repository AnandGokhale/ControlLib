/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.InfiniteHorizonLQR
public import Architect

/-!
# Continuous-time linear quadratic regulation

Chapter 22 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the Riccati differential equation as the limit of the discrete Riccati step (Euler); completion
of squares; the finite-horizon continuous-time LQR problem and its solution by the Riccati
differential equation; the infinite-horizon cost and the cost of a stabilizing feedback through
the Lyapunov equation; the continuous algebraic Riccati equation as the limit of the Riccati
differential equation; the stabilizing solution; gain margins; Kleinman's policy iteration.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Stability/Lyapunov.lean` -/

section S15

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l10:pro:qderivative` For `P = Pᵀ` and `V(x) = xᵀPx`, the derivative of `V` along the
trajectories of `ẋ = Ax` is `V̇(x) = xᵀ(AᵀP + PA)x`, and `AᵀP + PA` is symmetric. -/
private theorem lieDeriv_quadForm_linear (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    (∀ x : Fin n → ℝ, lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) (fun y => A *ᵥ y) x =
      x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x)) ∧
    (Aᵀ * P + P * A)ᵀ = Aᵀ * P + P * A := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [lieDeriv_quadForm, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Aᵀ, vecMul_transpose]
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP, add_comm]

open Polynomial (X C) in
/-- `l10:thm:quadratic` (part: (ii)) If moreover `Q > 0` the origin is globally exponentially
stable, with `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-μt} ‖x₀‖₂`, `μ = λ_min(Q)/(2λ_max(P))`, for all
`t ≥ 0` and all `x₀`.
DECISION: as part (i); `λ_min(Q)` through an eigenvalue list of `Q`. -/
private theorem isGloballyExponentiallyStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n)
    ℝ)
    (hP : P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i))) (hQ : Q.PosDef) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ
  have hlpos := (definite_eigenvalue_test P hPs lamP hlamP).1.1 hP
  have hlqpos := (definite_eigenvalue_test Q hQs lamQ hlamQ).1.1 hQ
  have hbound : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    intro x hx t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hqmin := ciInf_pos_of_forall_pos hn lamQ hlqpos
    set k := (⨅ i, lamQ i) / (⨆ i, lamP i)
    have hV : x t ⬝ᵥ (P *ᵥ x t) ≤ Real.exp (-k * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
      refine le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) k
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2)
        (fun s _ => ?_) t ht
      simp only [hPQ, neg_mulVec, dotProduct_neg]
      have hq := (hbQ (x s)).1
      have hp := (hb (x s)).2
      have : k * (x s ⬝ᵥ (P *ᵥ x s)) ≤ (⨅ i, lamQ i) * (x s ⬝ᵥ x s) := by
        simp only [k]
        rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
        nlinarith
      nlinarith
    have h1 := (hb (x t)).1
    have h2 := (hb (x 0)).2
    have hE := Real.exp_pos (-k * t)
    set E := Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t)
    have hE2 : E ^ 2 = Real.exp (-k * t) := by
      simp only [E, k, ← Real.exp_nat_mul]; congr 1; field_simp; ring
    have key : x t ⬝ᵥ x t ≤ (⨆ i, lamP i) / (⨅ i, lamP i) * E ^ 2 * (x 0 ⬝ᵥ x 0) := by
      rw [hE2, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
      have := mul_le_mul_of_nonneg_left h2 hE.le
      nlinarith
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    rw [← Real.sqrt_sq hE0, ← Real.sqrt_mul (div_pos hmax hmin).le,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt key
  refine ⟨?_, hbound⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, le_rfl, one_pos, fun x₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀,
      by simp⟩, fun x _ _ t _ => ?_⟩⟩
    rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
  have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
  have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
  have hqmin := ciInf_pos_of_forall_pos hn lamQ hlqpos
  refine ⟨Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)), (⨅ i, lamQ i) / (2 * ⨆ i, lamP i), ?_,
    by positivity, fun x₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀, by simp⟩,
    fun x hx h0 t ht => ?_⟩⟩
  · rw [Real.one_le_sqrt, one_le_div hmin]
    exact ciInf_le_ciSup_fin hn lamP
  · rw [← h0]; exact hbound x hx t ht

/-- `l10:thm:lyapunov` (part: integral formula) When the origin is asymptotically stable, the
solution is `P = ∫_0^∞ e^{Aᵀt} Q e^{At} dt`.
DECISION: the integral is entrywise over `(0, ∞)`, with the integrability of every entry stated;
"the solution is given by" is: the integral is a symmetric solution and every symmetric solution
equals it. -/
theorem lyapunov_eq_solution_integral (A Q : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) (hQ : Q.PosDef) :
    (∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) •
        A)) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
        ((t : ℝ) • A)) i j)ᵀ =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
          ((t : ℝ) • A)) i j) ∧
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
        NormedSpace.exp ((t : ℝ) • A)) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
          ((t : ℝ) • A)) i j) * A = -Q ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P → Aᵀ * P + P * A = -Q →
      P = Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
          NormedSpace.exp ((t : ℝ) • A)) i j := by
  have hA := isHurwitz_of_isAsymptoticallyStable A h
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨hint, hsym, heq⟩ := lyapunov_integral_aux A Q hA hQs
  exact ⟨hint, hsym, heq, fun P hP hPeq => lyapunov_unique_aux A Q _ P hA hQs hsym hP heq hPeq⟩

/-- `l10:pro:cost` Let `A` be Hurwitz, `Q = Qᵀ` any symmetric matrix and `P` the unique solution of
`AᵀP + PA = -Q`. Then for every `x₀`, `x(t) = e^{At}x₀` satisfies
`∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀`; in particular, with `Q = I`, `∫_0^∞ ‖x(t)‖₂² dt = x₀ᵀPx₀`.
DECISION: "the unique solution" is the hypothesis that `P` solves the equation (uniqueness for a
Hurwitz `A` is part of `l10:thm:lyapunov`); the integral over `(0, ∞)`, integrability stated. -/
private theorem integral_quadForm_expm_eq (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q)
    (hPQ : Aᵀ * P + P * A = -Q) :
    (∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((t :
          ℝ) • A) *ᵥ x₀))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((t : ℝ) •
          A) *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    (Q = 1 → ∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (NormedSpace.exp ((t : ℝ) •
          A) *ᵥ x₀)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ
          x₀)) = x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  refine ⟨fun x₀ => quadForm_integral_aux A P Q hA hQ hPQ x₀, fun h1 x₀ => ?_⟩
  subst h1
  simpa only [one_mulVec] using quadForm_integral_aux A P 1 hA hQ hPQ x₀

end S15

/-! ## From `Structure/Controllability.lean` -/

section S18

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

end S18

/-! ## From `Structure/Observability.lean` -/

section S19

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

end S19

/-! ## From `Structure/Kalman.lean` -/

section S22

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

end S22

/-! ## From `Structure/Stabilizability.lean` -/

section S24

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

/-- `l15:thm:pbhstab` (part: ii) `(A, C)` is detectable iff `rank [sI - A; C] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no eigenvector `Aη = λη` with `Re λ ≥ 0` has `Cη = 0`. -/
private theorem pbh_detectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n) ∧
    (IsDetectable A C ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ complexify A *ᵥ η = μ • η ∧ 0 ≤ μ.re ∧ complexify C *ᵥ η = 0) := by
  have hmodes : ∀ k : ℕ, (observabilityMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  have e1 : IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n :=
    (unobservable_modes_iff_pbh_rank A C (fun μ => μ.re < 0) hmodes).trans
      (forall_congr' fun s => by simp only [not_lt])
  refine ⟨e1, e1.trans ?_⟩
  simp only [rank_fromRows_eq, rank_pbh_iff]
  simp only [complexify_transpose, vecMul_transpose]
  constructor
  · rintro H ⟨η, μ, hη, hA, hre, hC⟩
    exact hη (H μ hre η hA hC)
  · intro H s hs η hA hC
    by_contra hη
    exact H ⟨η, s, hη, hA, hs, hC⟩

end S24

/-! ## From `Feedback/StateFeedback.lean` -/

section S27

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

end S27

/-! ## From `OptimalControl/LQRContinuous.lean` -/

section S36

open Matrix MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `lqrValueCT A B Q Qf R T t z`: the least continuous-time LQR cost-to-go `V_T(t, z)` from
state `z` at time `t` over `[t, T]`, the infimum of
`∫_t^T (xᵀQx + uᵀRu) ds + x(T)ᵀQ_f x(T)` over all piecewise-continuous inputs `u`
(`IsPiecewiseContinuous t u`) and all solutions `x` of `ẋ = Ax + Bu` on `[t, ∞)` with `x(t) = z`
(`IsCTSolutionOn A B t u x`); only `[t, T]` enters the cost. The infimum is the real `sInf`,
which is `0` for an empty or unbounded-below set; for `t ≤ T` and the book's weights
`Q, Q_f ≥ 0`, `R > 0` the set is nonempty and bounded below by `0`. The optimal cost of the
finite-horizon problem from `x(0) = x₀` is `J⋆ = lqrValueCT A B Q Qf R T 0 x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "def:lqrValueCT"
  (title := "Continuous-time LQR cost-to-go")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q, Q_f \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$, $T, t \in \mathbb{R}$
    and $z \in \mathbb{R}^n$. The \emph{least cost-to-go} from state $z$ at time $t$ over the
    horizon $[t, T]$ is
    \[
    V_T(t, z) = \inf_{(x, u)}\ \Bigl(\int_t^T\bigl(x(s)^{\mathsf{T}} Qx(s) +
    u(s)^{\mathsf{T}} Ru(s)\bigr)ds + x(T)^{\mathsf{T}} Q_fx(T)\Bigr) ,
    \]
    the infimum over all inputs $u : \mathbb{R} \to \mathbb{R}^m$ that are piecewise continuous
    on $[t, \infty)$ (\cref{def:isPiecewiseContinuous}) and all solutions
    $x : \mathbb{R} \to \mathbb{R}^n$ of $\dot x = Ax + Bu$ on $[t, \infty)$
    (\cref{def:isCTSolutionOn}) with $x(t) = z$; only the values on $[t, T]$ enter the cost.
    The infimum is the real infimum of the set of these costs, taken to be $0$ when that set is
    empty or unbounded below; for $t \le T$, $Q = Q^{\mathsf{T}} \ge 0$,
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ and $R = R^{\mathsf{T}} > 0$ the set is nonempty and bounded
    below by $0$. The \emph{optimal cost} of the continuous-time finite-horizon LQR problem from
    $x(0) = x_0$ is $J^\star = V_T(0, x_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)]
noncomputable def lqrValueCT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (T t : ℝ) (z : Fin n → ℝ) :
    ℝ :=
  sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u ∧
    IsCTSolutionOn A B t u x ∧ x t = z ∧
    c = (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T)}

/-- `ihlqrCostCT Q R x u`: the continuous-time infinite-horizon LQR cost
`J(x, u) = ∫_0^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t)) dt` of a state `x` and an input `u`, in `EReal`,
defined as the supremum over `T ≥ 0` of the integrals `∫_0^T`. For `Q ≥ 0`, `R > 0`, a
piecewise-continuous input and a solution of `ẋ = Ax + Bu` on `[0, ∞)`, the integrand is
nonnegative, so `J` is the integral over `[0, ∞)` when the integrand is integrable there and `⊤`
when it is not (`ihlqrCostCT_eq_integral`, `ihlqrCostCT_eq_top_of_not_integrableOn`); no junk
value of the integral enters. The book's standing hypotheses (`Q ≥ 0`, `R > 0`) are not part of
the definition; the theorems assume them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 22.1. -/
@[blueprint "def:ihlqrCostCT"
  (title := "Continuous-time infinite-horizon LQR cost")
  (statement := /-- Let $Q \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$, and let
    $x : \mathbb{R} \to \mathbb{R}^n$ and $u : \mathbb{R} \to \mathbb{R}^m$. The
    \emph{continuous-time infinite-horizon LQR cost} is the extended real number
    \[
    J(x, u) = \sup_{T \ge 0}\ \int_0^T\bigl(x(t)^{\mathsf{T}} Qx(t) +
    u(t)^{\mathsf{T}} Ru(t)\bigr)dt \in [-\infty, \infty] .
    \]
    For $Q = Q^{\mathsf{T}} \ge 0$, $R = R^{\mathsf{T}} > 0$, $u$ piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}) and $x$ a solution of $\dot x = Ax + Bu$ on
    $[0, \infty)$ (\cref{def:isCTSolutionOn}), the integrand is nonnegative, so
    \[
    J(x, u) = \int_0^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)dt
    \]
    when the integrand is integrable on $[0, \infty)$
    (\cref{thm:ihlqrCostCT-eq-integral}), and $J(x, u) = \infty$ when it is not
    (\cref{thm:ihlqrCostCT-eq-top-of-not-integrableOn}). With $x(0) = x_0$ this is the cost
    $J(u)$ of the \emph{continuous-time infinite-horizon LQR problem}: minimize $J(u)$ over
    piecewise continuous inputs $u$. Its least value is the value function $V(x_0)$
    (\cref{def:ihlqrValueCT}); the associated algebraic Riccati equation is the CARE
    (\cref{def:isCARESolution}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~22.1.
  -/)]
noncomputable def ihlqrCostCT (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : EReal :=
  ⨆ T : Set.Ici (0 : ℝ),
    (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)

/-- `ihlqrValueCT A B Q R z`: the value function `V(z)` of the continuous-time infinite-horizon
LQR problem, the infimum in `EReal` of the cost `J(x, u)` (`ihlqrCostCT`) over all inputs `u`
piecewise continuous on `[0, ∞)` (`IsPiecewiseContinuous`) and all solutions `x` of
`ẋ = Ax + Bu` on `[0, ∞)` (`IsCTSolutionOn`) with `x(0) = z`. It is `⊤` when no input has
finite cost.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 22.1. -/
@[blueprint "def:ihlqrValueCT"
  (title := "Value function of the continuous-time infinite-horizon LQR problem")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and $z \in \mathbb{R}^n$. The
    \emph{value function} of the continuous-time infinite-horizon LQR problem is
    \[
    V(z) = \inf\bigl\{\, J(x, u) \;:\; u \text{ piecewise continuous on } [0, \infty),\
    \dot x = Ax + Bu \text{ on } [0, \infty),\ x(0) = z \,\bigr\} \in [-\infty, \infty] ,
    \]
    the infimum of the infinite-horizon cost (\cref{def:ihlqrCostCT}) over all inputs
    $u : \mathbb{R} \to \mathbb{R}^m$ piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}) and all solutions $x : \mathbb{R} \to \mathbb{R}^n$ of
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(0) = z$; that is,
    $V(z) = \inf_uJ(u)$ subject to $x(0) = z$. $V(z) = \infty$ when no input has finite cost.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~22.1.
  -/)]
noncomputable def ihlqrValueCT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) : EReal :=
  sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
    IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}

/-- `IsRiccatiDESolution A B Q R t₁ T P`: `P` solves the Riccati differential equation
`-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP` on `[t₁, T]`: `P` is continuous on `[t₁, T]` and at every
`t ∈ [t₁, T]` has the derivative `-(Q + AᵀP(t) + P(t)A - P(t)BR⁻¹BᵀP(t))` within `[t₁, T]`
(one-sided at the end points). A continuous `P` with this derivative is continuously
differentiable on `[t₁, T]`. `R⁻¹` is Mathlib's inverse (`0` for singular `R`); the theorems
take `R > 0`. The terminal condition `P(T) = Q_f` and symmetry are not part of the definition;
the theorems state them where they are used.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 22.1 and Theorem 22.1. -/
@[blueprint "def:isRiccatiDESolution"
  (title := "Solution of the Riccati differential equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and $t_1, T \in \mathbb{R}$.
    A function $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ \emph{solves the Riccati differential
    equation on $[t_1, T]$} if $P$ is continuous on $[t_1, T]$ and at every $t \in [t_1, T]$ its
    derivative within $[t_1, T]$ (one-sided at $t_1$ and $T$) is
    \[
    \dot P(t) = -\bigl(Q + A^{\mathsf{T}} P(t) + P(t)A - P(t)BR^{-1}B^{\mathsf{T}} P(t)\bigr) .
    \]
    Such a $P$ is continuously differentiable on $[t_1, T]$. Here $R^{-1}$ is taken to be $0$
    when $R$ is singular; the results assume $R > 0$. A terminal condition $P(T) = Q_f$ and the
    symmetry of $P$ are not part of the definition and are stated where they are used.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~22.1 and Theorem~22.1.
  -/)]
def IsRiccatiDESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (t₁ T : ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn P (Set.Icc t₁ T) ∧ ∀ t ∈ Set.Icc t₁ T,
    HasDerivWithinAt P (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t)) (Set.Icc t₁ T) t

/-- `IsCARESolution A B Q R P`: `P = Pᵀ` solves the continuous-time algebraic Riccati equation
(CARE) `AᵀP + PA - PBR⁻¹BᵀP + Q = 0`. The gain of `P` is `K = -R⁻¹BᵀP` and its closed-loop
matrix `A + BK`; both are written out where they are used.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 22.1. -/
@[blueprint "def:isCARESolution"
  (title := "Continuous-time algebraic Riccati equation")
  (latexEnv := "definition")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$ and $R \in \mathbb{R}^{m\times m}$. A matrix
    $P \in \mathbb{R}^{n\times n}$ is a \emph{solution of the continuous-time algebraic Riccati
    equation} (CARE) if $P = P^{\mathsf{T}}$ and
    \[
    A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P + Q = 0 .
    \]
    The associated gain is $K = -R^{-1}B^{\mathsf{T}} P$ and the closed-loop matrix is $A + BK$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~22.1.
  -/)]
def IsCARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0

/-- Helper (no book label, l22:pro:euler): the Euler step of the Riccati recursion, written
through `M(h) = R + h BᵀPB`. -/
lemma riccatiStep_euler_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (hh : h ≠ 0) (hM : IsUnit (R + h • (Bᵀ * P * B)).det) :
    riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P - P =
      h • (Q + Aᵀ * P + P * A + h • (Aᵀ * P * A) -
        (P * B + h • (Aᵀ * P * B)) * (R + h • (Bᵀ * P * B))⁻¹ * (Bᵀ * P + h • (Bᵀ * P * A))) := by
  have hR' : h • R + (h • B)ᵀ * P * (h • B) = h • (R + h • (Bᵀ * P * B)) := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  have hinv : (h • R + (h • B)ᵀ * P * (h • B))⁻¹ = h⁻¹ • (R + h • (Bᵀ * P * B))⁻¹ := by
    rw [hR']
    have := Matrix.inv_smul' (k := Units.mk0 h hh) (h := hM)
    rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    exact this
  unfold riccatiStep
  rw [hinv]
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
    smul_smul]
  simp only [Matrix.mul_assoc]
  match_scalars <;> field_simp
  ring

/-- Helper (no book label, l22:pro:euler): the resolvent identity
`M⁻¹ = R⁻¹ - h M⁻¹ N R⁻¹` for `M = R + hN`. -/
lemma inv_add_smul_eq {R N : Matrix (Fin m) (Fin m) ℝ} {h : ℝ} (hR : IsUnit R.det)
    (hM : IsUnit (R + h • N).det) :
    (R + h • N)⁻¹ = R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by
  have e1 : (R + h • N)⁻¹ * (R + h • N) = 1 := Matrix.nonsing_inv_mul _ hM
  have e2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  calc (R + h • N)⁻¹ = (R + h • N)⁻¹ * (R * R⁻¹) := by rw [e2, Matrix.mul_one]
    _ = ((R + h • N)⁻¹ * (R + h • N)) * R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        abel
    _ = R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by rw [e1, Matrix.one_mul]

/-- Helper (no book label, l22:def:infinite): `t ↦ g(t, x(t), u(t))` is integrable on every
`Ioc t₀ T` for continuous `g`, `x` continuous on `[t₀, ∞)` and `u` piecewise continuous. -/
lemma integrableOn_Ioc_comp_of_isPiecewiseContinuous {t₀ : ℝ} {x : ℝ → Fin n → ℝ}
    {u : ℝ → Fin m → ℝ} (hx : ContinuousOn x (Ici t₀)) (hu : IsPiecewiseContinuous t₀ u)
    {g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hg : Continuous g) (T : ℝ) :
    IntegrableOn (fun t => g (t, x t, u t)) (Ioc t₀ T) := by
  have hxm : AEStronglyMeasurable x (volume.restrict (Ioc t₀ T)) :=
    (hx.mono fun t (ht : t ∈ Ioc t₀ T) => le_of_lt ht.1).aestronglyMeasurable measurableSet_Ioc
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc t₀ T)) := by
    have := aestronglyMeasurable_Ioc_of_isPiecewiseContinuous hu T
    exact this
  have hm : AEStronglyMeasurable (fun t => g (t, x t, u t)) (volume.restrict (Ioc t₀ T)) :=
    hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (hxm.prodMk hum))
  obtain ⟨Kx, hKx⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (hx.mono Icc_subset_Ici_self)
  obtain ⟨Ku, hKu⟩ := exists_norm_le_Icc_of_isPiecewiseContinuous hu T
  have hK : IsCompact (Icc t₀ T ×ˢ (Metric.closedBall (0 : Fin n → ℝ) Kx ×ˢ
      Metric.closedBall (0 : Fin m → ℝ) Ku)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc t₀ T)) := ⟨by simp⟩
  refine Integrable.of_bound hm M ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hM _ ?_
  exact ⟨Ioc_subset_Icc_self ht, mem_closedBall_zero_iff.mpr (hKx t (Ioc_subset_Icc_self ht)),
    mem_closedBall_zero_iff.mpr (hKu t (Ioc_subset_Icc_self ht))⟩

/-- Helper (no book label, l22:def:infinite): the LQR stage cost `xᵀQx + uᵀRu`. -/
lemma continuous_lqrStage (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      p.2.1 ⬝ᵥ (Q *ᵥ p.2.1) + p.2.2 ⬝ᵥ (R *ᵥ p.2.2) := by
  fun_prop

/-- Helper (no book label, l22:def:infinite): the stage cost is interval integrable on
`[t₀, T]`. -/
lemma intervalIntegrable_lqrStage {t₀ : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Ici t₀)) (hu : IsPiecewiseContinuous t₀ u)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (integrableOn_Ioc_comp_of_isPiecewiseContinuous hx hu (continuous_lqrStage Q R) T)

/-- Helper (no book label, l22:def:infinite): a real function monotone on `[0, ∞)` with limit
`L` has `EReal` supremum `L` over `T ≥ 0`. -/
lemma ereal_iSup_Ici_eq_of_tendsto {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {L : ℝ}
    (h : Tendsto f atTop (𝓝 L)) : ⨆ T : Ici (0 : ℝ), (f T : EReal) = L := by
  apply le_antisymm
  · refine iSup_le fun T => EReal.coe_le_coe_iff.mpr ?_
    exact ge_of_tendsto h (eventually_atTop.2 ⟨T, fun s hs => hf T.2 (T.2.trans hs) hs⟩)
  · refine le_of_tendsto ((continuous_coe_real_ereal.tendsto L).comp h)
      (eventually_atTop.2 ⟨0, fun T hT => ?_⟩)
    exact le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl

/-- Helper (no book label, l22:def:infinite): an `EReal` supremum over `T ≥ 0` of reals that
exceed every bound is `⊤`. -/
lemma ereal_iSup_Ici_eq_top {f : ℝ → ℝ} (h : ∀ c : ℝ, ∃ T, 0 ≤ T ∧ c < f T) :
    ⨆ T : Ici (0 : ℝ), (f T : EReal) = ⊤ := by
  refine EReal.eq_top_iff_forall_lt _ |>.mpr fun c => ?_
  obtain ⟨T, hT, hc⟩ := h c
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc)
    (le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl)

/-- Helper (no book label, l22:def:infinite): the LQR stage cost is nonnegative. -/
lemma lqrStage_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  add_nonneg (quad_nonneg hQ x) (lqr_res_nonneg hR u)

/-- Helper (no book label, l22:def:infinite): for a nonnegative `f` integrable on every
`Ioc 0 T`, the `EReal` supremum of `∫_0^T f` is `∫_{[0,∞)} f` if `f` is integrable on `[0, ∞)`,
and `⊤` otherwise. -/
lemma ereal_iSup_integral_eq {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hfi : ∀ T, IntegrableOn f (Ioc 0 T)) :
    (IntegrableOn f (Ici 0) →
      ⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal) =
        (((∫ t in Ici (0 : ℝ), f t) : ℝ) : EReal)) ∧
    (¬ IntegrableOn f (Ici 0) →
      ⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal) = ⊤) := by
  have hmono : MonotoneOn (fun T => ∫ t in (0 : ℝ)..T, f t) (Ici 0) := by
    intro a ha b _ hab
    exact intervalIntegral.integral_mono_interval le_rfl ha hab
      (Eventually.of_forall fun t => hf0 t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mpr (hfi b))
  refine ⟨fun hint => ?_, fun hint => ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]
    exact ereal_iSup_Ici_eq_of_tendsto hmono
      (intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi (f := f)).mp hint)
        tendsto_id)
  · refine ereal_iSup_Ici_eq_top (f := fun T => ∫ t in (0 : ℝ)..T, f t) fun c => ?_
    by_contra hcon
    push Not at hcon
    apply hint
    rw [integrableOn_Ici_iff_integrableOn_Ioi (f := f)]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) c 0 hfi tendsto_id
      (eventually_atTop.2 ⟨0, fun T hT => ?_⟩)
    have : (∫ x in (0 : ℝ)..id T, ‖f x‖) = ∫ x in (0 : ℝ)..T, f x := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    rw [this]; exact hcon T hT

/-- Helper (no book label, l22:pro:finitecost): for Hurwitz `F`, the homogeneous Lyapunov
equation `FᵀX + XF = 0` has only `X = 0` (no symmetry assumed). -/
lemma eq_zero_of_lyap_hom {F X : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F)
    (h : Fᵀ * X + X * F = 0) : X = 0 := by
  have hconst : ∀ t, NormedSpace.exp ((t : ℝ) • Fᵀ) * X * NormedSpace.exp ((t : ℝ) • F) = X := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => NormedSpace.exp ((s : ℝ) • Fᵀ) * X * NormedSpace.exp ((s :
        ℝ) • F)) 0 s := by
      intro s
      have := hasDerivAt_expm_transpose_conj F X s
      rwa [h, Matrix.mul_zero, Matrix.zero_mul] at this
    have := is_const_of_deriv_eq_zero (f := fun s => NormedSpace.exp ((s : ℝ) • Fᵀ) * X *
        NormedSpace.exp ((s : ℝ) • F))
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa [expm_zero] using this
  obtain ⟨K, β, hβ, hb⟩ := expm_transpose_conj_decay F hF X
  ext i j
  have hlim : Tendsto (fun t => K * Real.exp (-β * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -β * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul K
  have hle : ∀ t, 0 ≤ t → |X i j| ≤ K * Real.exp (-β * t) := fun t ht => by
    simpa [hconst t] using hb t ht i j
  have : |X i j| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, hle⟩)
  simpa using abs_nonpos_iff.mp this

/-- Helper (no book label, l22:pro:finitecost): for Hurwitz `F` and symmetric `W`, a solution of
`FᵀP + PF = -W` is symmetric. -/
lemma lyap_transpose_eq {F P W : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F) (hW : Wᵀ = W)
    (h : Fᵀ * P + P * F = -W) : Pᵀ = P := by
  have ht : Fᵀ * Pᵀ + Pᵀ * F = -W := by
    have := congrArg Matrix.transpose h
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_neg, hW]
      at this
    rw [← this]; abel
  have key : Fᵀ * (Pᵀ - P) + (Pᵀ - P) * F = (Fᵀ * Pᵀ + Pᵀ * F) - (Fᵀ * P + P * F) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have := eq_zero_of_lyap_hom (X := Pᵀ - P) hF (by rw [key, ht, h, sub_self])
  exact sub_eq_zero.mp this

/-- Helper (no book label, l22:pro:finitecost): `xᵀQx + (Kx)ᵀR(Kx) = xᵀ(Q + KᵀRK)x`. -/
lemma stage_feedback_eq (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Kᵀ, Matrix.vecMul_transpose]

/-- Helper (no book label, l22:pro:finitecost): a trajectory of `u = Kx` is `e^{(A+BK)t}x(0)`. -/
lemma eq_expm_of_isCTSolutionOn_feedback {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x) :
    ∀ t, 0 ≤ t → x t = NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ x 0 := by
  refine eq_expm_mulVec_of_isODESolutionOn fun t ht => ⟨mem_univ _, ?_⟩
  have hc : ContinuousWithinAt (fun t => K *ᵥ x t) (Ici 0) t :=
    (Matrix.mulVecLin K).continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
      (hx.1 t ht)
  convert hx.2 t ht hc using 1
  simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Helper (no book label, l22:pro:finitecost): `e^{Ft}x₀` is a trajectory of `u = Kx`. -/
lemma isCTSolutionOn_expm_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    IsCTSolutionOn A B 0 (fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z))
      (fun t => NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z) := by
  refine ⟨((continuous_expm _).matrix_mulVec continuous_const).continuousOn, fun t _ _ => ?_⟩
  have := (isODESolutionOn_expm_mulVec (A + B * K) z t (by assumption)).2
  convert this using 1
  simp only [Matrix.mulVec_mulVec]
  rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l22:pro:finitecost): a continuous input is piecewise continuous. -/
lemma isPiecewiseContinuous_of_continuous {ι : Type*} {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : Continuous u) : IsPiecewiseContinuous t₀ u :=
  fun _ => ⟨∅, fun _ _ _ => hu.continuousWithinAt, fun s hs => absurd hs (Finset.notMem_empty s)⟩

/-- Helper (no book label, l22:pro:finitecost): `W = Q + KᵀRK` is symmetric positive
semidefinite. -/
lemma feedbackWeight_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ) :
    (Q + Kᵀ * R * K).PosSemidef := by
  have := hR.posSemidef.conjTranspose_mul_mul_same K
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact hQ.add this

/-- Helper (no book label, l22:lem:square): `v ⬝ (M w) = (Mᵀ v) ⬝ w`. -/
lemma dotProduct_mulVec_eq_transpose {k l : ℕ} (v : Fin k → ℝ) (M : Matrix (Fin k) (Fin l) ℝ)
    (w : Fin l → ℝ) : v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

/-- Helper (no book label, l22:lem:square): the pointwise completion of squares along
`ẋ = Ax + Bu` for a symmetric `P` with `Ṗ = -(Q + AᵀP + PA - PBR⁻¹BᵀP)`. -/
lemma riccati_square_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) =
      (u + (R⁻¹ * Bᵀ * P) *ᵥ x) ⬝ᵥ (R *ᵥ (u + (R⁻¹ * Bᵀ * P) *ᵥ x)) -
        ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ
          ((-(Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P)) *ᵥ x + P *ᵥ (A *ᵥ x + B *ᵥ u))) := by
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef hR.posSemidef
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRi : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRu
  set y := (R⁻¹ * Bᵀ * P) *ᵥ x with hy
  have hRy : R *ᵥ y = Bᵀ *ᵥ (P *ᵥ x) := by
    rw [hy, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul,
      mulVec_mulVec]
  have e1 : y ⬝ᵥ (R *ᵥ u) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec_eq_transpose, hRs, hRy, dotProduct_comm, dotProduct_mulVec_eq_transpose,
      transpose_transpose]
  have e2 : u ⬝ᵥ (R *ᵥ y) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := by
    rw [hRy, dotProduct_mulVec_eq_transpose, transpose_transpose]
  have e3 : y ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [hRy, dotProduct_mulVec_eq_transpose y Bᵀ, transpose_transpose, hy, mulVec_mulVec,
      show P * B * R⁻¹ * Bᵀ * P = P * (B * (R⁻¹ * Bᵀ * P)) by simp only [Matrix.mul_assoc],
      ← mulVec_mulVec x P, dotProduct_mulVec_eq_transpose x P, hP, dotProduct_comm]
  have e4 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_eq_transpose, transpose_transpose]
  have e5 : x ⬝ᵥ ((P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_eq_transpose, hP, dotProduct_comm]
  have e6 : ∀ v : Fin n → ℝ, x ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ x) := fun v => by
    rw [dotProduct_mulVec_eq_transpose, hP, dotProduct_comm]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, neg_mulVec, sub_mulVec, add_mulVec,
    dotProduct_neg, dotProduct_sub]
  rw [e1, e2, e3, e4, e5, e6 (A *ᵥ x), e6 (B *ᵥ u)]
  ring

/-- Helper (no book label, l22:lem:square): product rule for `f ⬝ g`. -/
lemma hasDerivAt_dotProduct_fun {k : ℕ} {f g : ℝ → Fin k → ℝ} {f' g' : Fin k → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => f r ⬝ᵥ g r) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hasDerivAt_pi.1 hf i).fun_mul (hasDerivAt_pi.1 hg i)
  simpa only [dotProduct, Finset.sum_add_distrib] using this

/-- Helper (no book label, l22:lem:square, l22:lem:aresquare): the integrated completion of
squares on `[t₁, T]` for a symmetric `P` with `Ṗ = -(Q + AᵀP + PA - PBR⁻¹BᵀP)` inside. -/
lemma riccati_square_integral (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef) {t₁ T : ℝ}
    (hT : t₁ ≤ T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P (Icc t₁ T))
    (hPd : ∀ t ∈ Ioo t₁ T,
      HasDerivAt P (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t)) t)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₁ u) (hx : IsCTSolutionOn A B t₁ u x) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      x t₁ ⬝ᵥ (P t₁ *ᵥ x t₁) - x T ⬝ᵥ (P T *ᵥ x T) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) := by
  set sq : ℝ → ℝ := fun t =>
    (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) with hsq
  set st : ℝ → ℝ := fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) with hst
  -- a continuous extension of `P` off `[t₁, T]`
  set Pe : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P (max t₁ (min t T)) with hPe
  have hmem : ∀ t, max t₁ (min t T) ∈ Icc t₁ T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hPec : Continuous Pe :=
    hPc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hPeq : ∀ t ∈ Icc t₁ T, Pe t = P t := fun t ht => by
    simp only [hPe, min_eq_left ht.2, max_eq_right ht.1]
  have hsqi : IntervalIntegrable sq volume t₁ T := by
    have hg : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
        (q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1) ⬝ᵥ
          (R *ᵥ (q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1)) := by
      have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
          q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1 :=
        continuous_snd.snd.add
          ((continuous_const.matrix_mul (hPec.comp continuous_fst)).matrix_mulVec
            continuous_snd.fst)
      exact hv.dotProduct (continuous_const.matrix_mulVec hv)
    have := integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu hg T
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (this.congr_fun (fun t ht => ?_) measurableSet_Ioc)
    simp only [hsq, hPeq t (Ioc_subset_Icc_self ht)]
  have hsti : IntervalIntegrable st volume t₁ T := intervalIntegrable_lqrStage hx.1 hu Q R hT
  obtain ⟨S, hS, -⟩ := hu T
  have hFc : ContinuousOn (fun t => x t ⬝ᵥ (P t *ᵥ x t)) (Icc t₁ T) := by
    have hg : Continuous fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ => q.1 ⬝ᵥ (q.2 *ᵥ q.1) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    exact fun t ht => hg.continuousAt.comp_continuousWithinAt (f := fun t => (x t, P t))
      (((hx.1.mono Icc_subset_Ici_self) t ht).prodMk (hPc t ht))
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => x t ⬝ᵥ (P t *ᵥ x t)) (fun t => sq t - st t) hT S.countable_toSet hFc
    (fun t ht => by
      have htI : t ∈ Icc t₁ T := Ioo_subset_Icc_self ht.1
      have hxd : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t :=
        (hx.2 t htI.1 (hS t htI ht.2)).hasDerivAt (Ici_mem_nhds ht.1.1)
      have hPx := (hasDerivWithinAt_mulVec (s := univ) (hPd t ht.1).hasDerivWithinAt
        hxd.hasDerivWithinAt).hasDerivAt Filter.univ_mem
      have := hasDerivAt_dotProduct_fun hxd hPx
      convert this using 1
      have hpt := riccati_square_pointwise A B Q R hR (P t) (hsym t htI) (x t) (u t)
      simp only [hsq, hst]
      linarith)
    (hsqi.sub hsti)
  rw [intervalIntegral.integral_sub hsqi hsti] at hFTC
  linarith

/-- Helper (no book label, l22:thm:finite): the forward Riccati vector field
`M ↦ Q + AᵀM + MA - MBR⁻¹BᵀM` (time-reversed Riccati differential equation). -/
noncomputable def ricF (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * M + M * A - M * B * R⁻¹ * Bᵀ * M

/-- Helper (no book label, l22:thm:finite): unfolding `ricF`. -/
lemma ricF_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ricF A B Q R M = Q + Aᵀ * M + M * A - M * B * R⁻¹ * Bᵀ * M := rfl

/-- Helper (no book label, l22:thm:finite): the forward Riccati field is locally Lipschitz. -/
lemma ricF_locallyLipschitzOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (D : Set _) :
    LocallyLipschitzOn D (ricF A B Q R) := by
  have h : ricF A B Q R = fun M => Q + Aᵀ * M + M * A - M * (B * R⁻¹ * Bᵀ) * M := by
    funext M; simp only [ricF, Matrix.mul_assoc]
  have hc : ContDiff ℝ 1 (ricF A B Q R) := by
    rw [h]
    exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_id.mul contDiff_const)).sub ((contDiff_id.mul contDiff_const).mul contDiff_id)
  exact (hc.locallyLipschitz).locallyLipschitzOn

/-- Helper (no book label, l22:thm:finite): a solution of the Riccati differential equation on
`[t₁, T]`, read backward from `T`, solves the forward equation `Ẇ = ricF W` on `[0, T - t₁]`. -/
lemma riccatiDE_forward {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) :
    ∀ τ ∈ Icc 0 (T - t₁), HasDerivWithinAt (fun τ => P (T - τ)) (ricF A B Q R (P (T - τ)))
      (Icc 0 (T - t₁)) τ := by
  intro τ hτ
  have hmaps : MapsTo (fun τ : ℝ => T - τ) (Icc 0 (T - t₁)) (Icc t₁ T) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hh : HasDerivWithinAt (fun τ : ℝ => T - τ) (-1) (Icc 0 (T - t₁)) τ :=
    ((hasDerivAt_id τ).const_sub T).hasDerivWithinAt
  have := (hP.2 (T - τ) (hmaps hτ)).scomp τ hh hmaps
  exact this.congr_deriv (by rw [ricF_def, neg_one_smul, neg_neg])

/-- Helper (no book label, l22:thm:finite): a forward solution on `[0, L]` read backward from
`T` solves the Riccati differential equation on `[T - L, T]`. -/
lemma riccatiDE_of_forward {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {L T : ℝ}
    {W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ τ ∈ Icc 0 L, HasDerivWithinAt W (ricF A B Q R (W τ)) (Icc 0 L) τ) :
    IsRiccatiDESolution A B Q R (T - L) T (fun t => W (T - t)) := by
  have hmaps : MapsTo (fun t : ℝ => T - t) (Icc (T - L) T) (Icc 0 L) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : ∀ t ∈ Icc (T - L) T, HasDerivWithinAt (fun t => W (T - t))
      (-(Q + Aᵀ * W (T - t) + W (T - t) * A - W (T - t) * B * R⁻¹ * Bᵀ * W (T - t)))
      (Icc (T - L) T) t := by
    intro t ht
    have hh : HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc (T - L) T) t :=
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    have := (hW (T - t) (hmaps ht)).scomp t hh hmaps
    exact this.congr_deriv (by rw [ricF_def, neg_one_smul])
  exact ⟨fun t ht => (hd t ht).continuousWithinAt, hd⟩

/-- Two solutions of the Riccati differential equation on `[t₁, T]` (`IsRiccatiDESolution`)
with the same terminal value `P(T) = P'(T)` agree on `[t₁, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:riccatiDE-unique"
  (title := "The solution of the Riccati differential equation is unique")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and $t_1, T \in \mathbb{R}$,
    and let $P, P' : \mathbb{R} \to \mathbb{R}^{n\times n}$ both solve the Riccati differential
    equation on $[t_1, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = P'(T)$. Then
    \[
    P(t) = P'(t) \qquad \text{for every } t \in [t_1, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- Reverse time: $W(s) = P(T - s)$ and $W'(s) = P'(T - s)$ solve the forward
    equation $\dot W = Q + A^{\mathsf{T}} W + WA - WBR^{-1}B^{\mathsf{T}} W$ on $[0, T - t_1]$
    with the same initial value. Its right side is polynomial in the entries of $W$, hence
    locally Lipschitz, so the two solutions agree on $[0, T - t_1]$ (uniqueness for
    differential equations with a locally Lipschitz right side, by Gr\"onwall's inequality).
    -/)]
lemma riccatiDE_unique {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hP' : IsRiccatiDESolution A B Q R t₁ T P') (hT : P T = P' T) :
    ∀ t ∈ Icc t₁ T, P t = P' t := by
  intro t ht
  have h := eqOn_Icc_of_locallyLipschitzOn (ricF_locallyLipschitzOn A B Q R univ)
    (fun τ hτ => ⟨mem_univ _, riccatiDE_forward hP τ hτ⟩)
    (fun τ hτ => ⟨mem_univ _, riccatiDE_forward hP' τ hτ⟩) (by simpa using hT)
  have := h ⟨by linarith [ht.2], by linarith [ht.1]⟩ (x := T - t)
  simpa using this

/-- Helper (no book label, l22:thm:finite): the transpose of a solution of the Riccati
differential equation is a solution. -/
lemma riccatiDE_transpose {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ = Q) (hR : Rᵀ = R)
    {t₁ T : ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) :
    IsRiccatiDESolution A B Q R t₁ T (fun t => (P t)ᵀ) := by
  refine ⟨fun t ht => continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt
    (hP.1 t ht), fun t ht => ?_⟩
  have h := (hP.2 t ht)
  have hT : HasDerivWithinAt (fun t => (P t)ᵀ)
      (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t))ᵀ (Icc t₁ T) t :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivWithinAt t h
  convert hT using 1
  have hRi : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR]
  simp only [transpose_neg, transpose_sub, transpose_add, transpose_mul, transpose_transpose,
    hQ, hRi, Matrix.mul_assoc]
  abel

/-- `l22:pro:euler` For symmetric `P`, let `P⁻` be one step of the Riccati recursion of
l20:thm:riccati with `A_h = I + hA`, `B_h = hB`, `Q_h = hQ`, `R_h = hR`. Then
`(P⁻ - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)` with `E(h)` bounded as `h → 0`.
DECISION: `P⁻` is the approved `riccatiStep (1 + hA) (hB) (hQ) (hR) P`; `E(h)` is defined by the
displayed identity, so the claim is its boundedness: entrywise `|E(h)ᵢⱼ| ≤ C` for all
`0 < h < δ`, some `C` and `δ > 0` (as `h → 0⁺`, the Euler step size). -/
private theorem riccatiStep_euler (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    let Pminus : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      h⁻¹ • (h⁻¹ • (Pminus h - P) - (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P))
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ →
      h⁻¹ • (Pminus h - P) = Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + h • E h ∧
      ∀ i j, |E h i j| ≤ C := by
  intro Pminus E
  set N := Bᵀ * P * B with hN
  let Mi : ℝ → Matrix (Fin m) (Fin m) ℝ := fun h => (R + h • N)⁻¹
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
    Aᵀ * P * A + P * B * (Mi h * N * R⁻¹) * (Bᵀ * P) - Aᵀ * P * B * Mi h * (Bᵀ * P) -
      P * B * Mi h * (Bᵀ * P * A) - h • (Aᵀ * P * B * Mi h * (Bᵀ * P * A))
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp _hR.isUnit
  have hcM : Continuous fun h : ℝ => R + h • N := continuous_const.add (continuous_id.smul
    continuous_const)
  have hMi : ContinuousAt Mi 0 := by
    have hinv : ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) (R + (0 : ℝ) • N) := by
      rw [zero_smul, add_zero]
      refine continuousAt_matrix_inv R ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hRdet.ne_zero
    exact hinv.comp (f := fun h : ℝ => R + h • N) hcM.continuousAt
  have hF : ContinuousAt F 0 := by
    have hc : ∀ (X : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ),
        ContinuousAt (fun h => X * Mi h * Y) 0 := fun X Y =>
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt.comp
        (f := Mi) (g := fun Z => X * Z * Y) hMi
    have hc2 : ContinuousAt (fun h => P * B * (Mi h * N * R⁻¹) * (Bᵀ * P)) 0 :=
      ((continuous_const.matrix_mul ((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_const)).matrix_mul continuous_const).continuousAt.comp
        (f := Mi) (g := fun Z => P * B * (Z * N * R⁻¹) * (Bᵀ * P)) hMi
    exact (((continuousAt_const.add hc2).sub (hc _ _)).sub (hc _ _)).sub
      (continuousAt_id.smul (hc _ _))
  have hev1 : ∀ᶠ h in 𝓝 (0 : ℝ), IsUnit (R + h • N).det := by
    have : ContinuousAt (fun h : ℝ => (R + h • N).det) 0 := hcM.matrix_det.continuousAt
    have hne : ∀ᶠ h in 𝓝 (0 : ℝ), (R + h • N).det ≠ 0 :=
      this.eventually_ne (by simpa using hRdet.ne_zero)
    exact hne.mono fun h hh => isUnit_iff_ne_zero.mpr hh
  have hev2 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i j, |F h i j - F 0 i j| < 1 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hcij : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    have hij : ContinuousAt (fun h => F h i j) 0 := hcij.continuousAt.comp (f := F) hF
    have := hij.eventually (Metric.ball_mem_nhds (F 0 i j) one_pos)
    exact this.mono fun h hh => by simpa [Real.dist_eq] using hh
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  refine ⟨∑ i, ∑ j, |F 0 i j| + 1, δ, hδ, fun h hh0 hhδ => ?_⟩
  have hdist : dist h 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hhδ
  obtain ⟨hMu, hclose⟩ := hball hdist
  have hne : h ≠ 0 := hh0.ne'
  have hstep := riccatiStep_euler_eq A B Q R P h hne hMu
  have hres := inv_add_smul_eq (N := N) (h := h) hRdet hMu
  have hEF : E h = F h := by
    change h⁻¹ • (h⁻¹ • (Pminus h - P) - _) = F h
    have hPm : Pminus h - P = _ := hstep
    rw [hPm, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have key : P * B * Mi h * (Bᵀ * P) =
        P * B * R⁻¹ * (Bᵀ * P) - h • (P * B * (Mi h * N * R⁻¹) * (Bᵀ * P)) := by
      change P * B * (R + h • N)⁻¹ * (Bᵀ * P) = _
      conv_lhs => rw [hres]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have expand : (P * B + h • (Aᵀ * P * B)) * Mi h * (Bᵀ * P + h • (Bᵀ * P * A)) =
        P * B * Mi h * (Bᵀ * P) + h • (Aᵀ * P * B * Mi h * (Bᵀ * P) +
          P * B * Mi h * (Bᵀ * P * A)) + (h * h) • (Aᵀ * P * B * Mi h * (Bᵀ * P * A)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        smul_smul]
      abel
    change h⁻¹ • (Q + Aᵀ * P + P * A + h • (Aᵀ * P * A) -
        (P * B + h • (Aᵀ * P * B)) * Mi h * (Bᵀ * P + h • (Bᵀ * P * A)) -
        (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P)) = F h
    rw [expand, key]
    simp only [F, Matrix.mul_assoc]
    rw [← sub_eq_zero]
    match_scalars <;> field_simp
    all_goals ring
  refine ⟨?_, fun i j => ?_⟩
  · simp only [E]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  · rw [hEF]
    have h1 := hclose i j
    have h2 : |F h i j| ≤ |F 0 i j| + 1 := by
      have := abs_sub_abs_le_abs_sub (F h i j) (F 0 i j); linarith
    have h3 : |F 0 i j| ≤ ∑ i, ∑ j, |F 0 i j| :=
      (Finset.single_le_sum (f := fun j => |F 0 i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |F 0 i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith

/-- Completing the square along trajectories: let `P` solve the Riccati differential equation on
`[t₁, T]` (`IsRiccatiDESolution`), be symmetric there and satisfy `P(T) = Q_f`. Then for every
piecewise-continuous input `u` and every solution `x` of `ẋ = Ax + Bu` from `x(t₁) = z`,
`∫_{t₁}^T (xᵀQx + uᵀRu) dt + x(T)ᵀQ_f x(T) = zᵀP(t₁)z + ∫_{t₁}^T (u + R⁻¹BᵀPx)ᵀR(u + R⁻¹BᵀPx) dt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 22.1. -/
@[blueprint "thm:riccatiDE-completion-of-squares"
  (title := "Completing the square along trajectories")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $t_1 \le T$. Let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation on
    $[t_1, T]$ (\cref{def:isRiccatiDESolution}), with $P(t)^{\mathsf{T}} = P(t)$ for
    $t \in [t_1, T]$ and $P(T) = Q_f$. Let $z \in \mathbb{R}^n$, let
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[t_1, \infty)$
    (\cref{def:isPiecewiseContinuous}), and let $x : \mathbb{R} \to \mathbb{R}^n$ solve
    $\dot x = Ax + Bu$ on $[t_1, \infty)$ (\cref{def:isCTSolutionOn}) with $x(t_1) = z$. Then
    \[
    \begin{aligned}
    &\int_{t_1}^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt + x(T)^{\mathsf{T}} Q_fx(T)\\
    &\qquad = z^{\mathsf{T}} P(t_1)z + \int_{t_1}^T\bigl(u + R^{-1}B^{\mathsf{T}}
    Px\bigr)^{\mathsf{T}} R\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)dt .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~22.1.
  -/)
  (proof := /-- Along the trajectory, the product rule and symmetry of $P$ give, at every point
    of continuity of $u$,
    \[
    \frac{d}{dt}\bigl(x^{\mathsf{T}} Px\bigr) = x^{\mathsf{T}}(A^{\mathsf{T}} P + PA)x +
    2u^{\mathsf{T}} B^{\mathsf{T}} Px + x^{\mathsf{T}}\dot Px .
    \]
    By the Riccati equation, $A^{\mathsf{T}} P + PA = -\dot P - Q + PBR^{-1}B^{\mathsf{T}} P$, so
    \[
    \frac{d}{dt}\bigl(x^{\mathsf{T}} Px\bigr) = -x^{\mathsf{T}} Qx + x^{\mathsf{T}}
    PBR^{-1}B^{\mathsf{T}} Px + 2u^{\mathsf{T}} B^{\mathsf{T}} Px .
    \]
    Completing the square in $u$ (with $R = R^{\mathsf{T}}$),
    \[
    x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru = -\frac{d}{dt}\bigl(x^{\mathsf{T}} Px\bigr) +
    \bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)^{\mathsf{T}} R\bigl(u + R^{-1}B^{\mathsf{T}}
    Px\bigr) .
    \]
    The integrands are piecewise continuous and $x^{\mathsf{T}} Px$ is continuous and piecewise
    $C^1$ on $[t_1, T]$, so integrating from $t_1$ to $T$ the first term contributes
    $z^{\mathsf{T}} P(t_1)z - x(T)^{\mathsf{T}} P(T)x(T) = z^{\mathsf{T}} P(t_1)z -
    x(T)^{\mathsf{T}} Q_fx(T)$; moving the final-state term to the left side gives the
    identity. -/)]
theorem riccatiDE_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (t₁ T : ℝ) (_hT : t₁ ≤ T)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (_hP : IsRiccatiDESolution A B Q R t₁ T P)
    (_hsym : ∀ t ∈ Set.Icc t₁ T, (P t)ᵀ = P t) (_hPT : P T = Qf)
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (_hu : IsPiecewiseContinuous t₁ u)
    (_hx : IsCTSolutionOn A B t₁ u x) (_hx₀ : x t₁ = z) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t₁ *ᵥ z) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) := by
  have h := riccati_square_integral A B Q R _hR _hT P _hP.1
    (fun t ht => (_hP.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    _hsym x u _hu _hx
  rw [h, _hPT, _hx₀]; ring

/-- Helper (no book label, l22:thm:finite): `ẋ = F(r)x` with continuous `F` has a solution on
`ℝ` through any `(t, z)` (the state transition matrix of l08). -/
lemma exists_ltv_solution (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (hF : Continuous F) (t : ℝ)
    (z : Fin n → ℝ) : ∃ x : ℝ → Fin n → ℝ, x t = z ∧ ∀ r, HasDerivAt x (F r *ᵥ x r) r := by
  have hpc : IsPiecewiseContinuousOn univ F := isPiecewiseContinuousOn_of_continuousOn
    hF.continuousOn
  obtain ⟨-, -, hd⟩ := stm_global ordConnected_univ hpc (mem_univ t)
  refine ⟨fun r => stm F r t *ᵥ z, by simp [stm_self], fun r => ?_⟩
  have hX : HasDerivWithinAt (fun r => stm F r t) (F r * stm F r t) univ r :=
    hasDerivWithinAt_matrix_of_entries fun i j => by
      simpa [Matrix.mul_apply] using hd r (mem_univ r) hF.continuousWithinAt i j
  have := hasDerivWithinAt_mulVec hX (hasDerivWithinAt_const r univ z)
  rw [hasDerivWithinAt_univ] at this
  simpa [Matrix.mulVec_mulVec] using this

/-- Helper (no book label, l22:thm:finite): the continuous extension `P(clamp r)` of a matrix
function continuous on `[t₁, T]`. -/
lemma continuous_clampExt {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) : Continuous fun r => P (max t₁ (min r T)) :=
  hP.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun _ => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

/-- Helper (no book label, l22:thm:finite): the clamp extension agrees on `[t₁, T]`. -/
lemma clampExt_eq {t₁ T r : ℝ} (hr : r ∈ Icc t₁ T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    P (max t₁ (min r T)) = P r := by
  rw [min_eq_left hr.2, max_eq_right hr.1]

/-- Helper (no book label, l22:thm:finite): the feedback `u = -R⁻¹BᵀP(t)x` (with `P` frozen at
its end values off `[t₁, T]`) has a trajectory from any `(t, z)`; its input is continuous. -/
lemma exists_feedback_trajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) (t : ℝ) (z : Fin n → ℝ) :
    ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧ IsCTSolutionOn A B t u x ∧
      x t = z ∧ ∀ r ∈ Icc t₁ T, u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r := by
  have hPe := continuous_clampExt hT hP
  set M : ℝ → Matrix (Fin m) (Fin n) ℝ := fun r => R⁻¹ * Bᵀ * P (max t₁ (min r T)) with hM
  have hMc : Continuous M := continuous_const.matrix_mul hPe
  obtain ⟨x, hx0, hx⟩ := exists_ltv_solution (fun r => A - B * M r)
    (continuous_const.sub (continuous_const.matrix_mul hMc)) t z
  have huc : Continuous fun r => -M r *ᵥ x r :=
    hMc.neg.matrix_mulVec (continuous_iff_continuousAt.2 fun r => (hx r).continuousAt)
  refine ⟨x, fun r => -M r *ᵥ x r, huc, ⟨fun r _ => (hx r).continuousAt.continuousWithinAt,
    fun r _ _ => ?_⟩, hx0, fun r hr => by simp only [hM, clampExt_eq hr]⟩
  have := (hx r).hasDerivWithinAt (s := Ici t)
  convert this using 1
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]

/-- Helper (no book label, l22:thm:finite): a Riccati solution on `[t₁, T]` solves it on every
`[t, T] ⊆ [t₁, T]`. -/
lemma IsRiccatiDESolution.mono_left {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ t T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) (ht : t₁ ≤ t) :
    IsRiccatiDESolution A B Q R t T P :=
  ⟨hP.1.mono (Icc_subset_Icc_left ht), fun r hr =>
    (hP.2 r ⟨ht.trans hr.1, hr.2⟩).mono (Icc_subset_Icc_left ht)⟩

/-- Helper (no book label, l22:thm:finite): the completed square `(u + R⁻¹BᵀPx)ᵀR(·)` is interval
integrable on `[t₁, T]` for `P` continuous there. -/
lemma intervalIntegrable_riccatiSquare (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Ici t₁)) (hu : IsPiecewiseContinuous t₁ u) :
    IntervalIntegrable (fun t =>
      (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t))) volume t₁ T := by
  have hPec := continuous_clampExt hT hP
  have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      q.2.2 + (R⁻¹ * Bᵀ * P (max t₁ (min q.1 T))) *ᵥ q.2.1 :=
    continuous_snd.snd.add
      ((continuous_const.matrix_mul (hPec.comp continuous_fst)).matrix_mulVec continuous_snd.fst)
  have := integrableOn_Ioc_comp_of_isPiecewiseContinuous hx hu
    (hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)) T
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (this.congr_fun (fun t ht => ?_) measurableSet_Ioc)
  simp only [clampExt_eq (Ioc_subset_Icc_self ht)]

/-- Helper (no book label, l22:thm:finite): with `P` solving the Riccati differential equation on
`[t₁, T]`, symmetric, `P(T) = Q_f`, the least cost-to-go from `z` at `t ∈ [t₁, T]` is `zᵀP(t)z`:
every input costs at least that much and the feedback `u = -R⁻¹BᵀPx` attains it. -/
lemma lqrValueCT_eq_of_riccatiDE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {t₁ T : ℝ} (hT : t₁ ≤ T)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (hPT : P T = Qf) {t : ℝ} (ht : t ∈ Icc t₁ T)
    (z : Fin n → ℝ) :
    lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u →
      IsCTSolutionOn A B t u x → x t = z →
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) + ∫ s in t..T,
          (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) ∧
    ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧ IsCTSolutionOn A B t u x ∧
      x t = z ∧ (∀ r ∈ Icc t₁ T, u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r) ∧
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) := by
  have hPt := hP.mono_left ht.1
  have hsq : ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u →
      IsCTSolutionOn A B t u x → x t = z →
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) + ∫ s in t..T,
          (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s)) :=
    fun x u hu hx hx0 => riccatiDE_completion_of_squares A B Q Qf R hQ hQf hR t T ht.2 P hPt
      (fun s hs => hsym s ⟨ht.1.trans hs.1, hs.2⟩) hPT z x u hu hx hx0
  obtain ⟨x, u, huc, hx, hx0, hfb⟩ := exists_feedback_trajectory A B R hT hP.1 t z
  have hopt : (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t *ᵥ z) := by
    rw [hsq x u (isPiecewiseContinuous_of_continuous huc) hx hx0]
    have : (∫ s in t..T,
        (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) = 0 := by
      rw [← intervalIntegral.integral_zero (a := t) (b := T)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.2] at hs
      simp only [hfb s ⟨ht.1.trans hs.1, hs.2⟩, neg_mulVec, neg_add_cancel, zero_dotProduct]
    rw [this, add_zero]
  refine ⟨?_, hsq, x, u, huc, hx, hx0, hfb, hopt⟩
  refine IsLeast.csInf_eq ⟨⟨x, u, isPiecewiseContinuous_of_continuous huc, hx, hx0, hopt.symm⟩,
    ?_⟩
  rintro c ⟨x', u', hu', hx', hx0', rfl⟩
  rw [hsq x' u' hu' hx' hx0']
  have : 0 ≤ ∫ s in t..T,
      (u' s + (R⁻¹ * Bᵀ * P s) *ᵥ x' s) ⬝ᵥ (R *ᵥ (u' s + (R⁻¹ * Bᵀ * P s) *ᵥ x' s)) :=
    intervalIntegral.integral_nonneg ht.2 fun s _ => lqr_res_nonneg hR _
  linarith

/-- Helper (no book label, l22:thm:finite): an input attaining `zᵀP(t)z` from `(t, z)` agrees with
the feedback `-R⁻¹BᵀPx` on `[t, T]` outside a finite set. -/
lemma riccatiDE_optimal_eq_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {t₁ T : ℝ} (hT : t₁ ≤ T)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (hPT : P T = Qf) {t : ℝ} (ht : t ∈ Icc t₁ T)
    (htT : t < T) {z : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t u) (hx : IsCTSolutionOn A B t u x) (hx0 : x t = z)
    (hcost : (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t *ᵥ z)) :
    ∃ S : Finset ℝ, ∀ r ∈ Icc t T, r ∉ S → u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r := by
  have h := (lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ hQf hR hT hP hsym hPT ht z).2.1 x u hu hx
    hx0
  have hzero : (∫ s in t..T,
      (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) = 0 := by
    linarith
  have hPc : ContinuousOn P (Icc t T) := hP.1.mono (Icc_subset_Icc_left ht.1)
  obtain ⟨S, hS, -⟩ := hu T
  refine ⟨S, fun r hr hrS => ?_⟩
  have hF : Continuous fun q : (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      (q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2) ⬝ᵥ (R *ᵥ (q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2)) := by
    have hv : Continuous fun q : (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2 :=
      continuous_fst.add ((continuous_const.matrix_mul continuous_snd.fst).matrix_mulVec
        continuous_snd.snd)
    exact hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)
  have hcont := hF.continuousAt.comp_continuousWithinAt (f := fun s => (u s, P s, x s))
    (((hS r hr hrS).mono Icc_subset_Ici_self).prodMk
      ((hPc r hr).prodMk ((hx.1 r hr.1).mono Icc_subset_Ici_self)))
  have hg0 := eq_zero_of_integral_eq_zero htT (fun s _ => lqr_res_nonneg hR _)
    (intervalIntegrable_riccatiSquare B R ht.2 hPc hx.1 hu) hzero hr hcont
  have hv0 := (lqr_res_eq_zero hR _).mp hg0
  rw [neg_mulVec]
  exact eq_neg_of_add_eq_zero_left hv0

/-- Helper (no book label, l22:thm:finite): existence on `[0, L]` for a locally Lipschitz
autonomous field when every solution on `[0, a]`, `a ≤ L`, from `x₀` ends in a fixed compact
set (stepping with the uniform local existence time and gluing). -/
lemma exists_solution_Icc_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} (hf : LocallyLipschitzOn univ f) {K : Set E} (hK : IsCompact K)
    {x₀ : E} (hx₀ : x₀ ∈ K) {L : ℝ}
    (hconf : ∀ a ∈ Icc 0 L, ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 a, HasDerivWithinAt x (f (x t)) (Icc 0 a) t) → x a ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 L, HasDerivWithinAt x (f (x t)) (Icc 0 L) t := by
  obtain ⟨ε, hε, hloc⟩ := exists_forall_mem_exists_solution_Icc isOpen_univ hf hK (subset_univ K)
  have claim : ∀ k : ℕ, ∃ a, 0 ≤ a ∧ ((k : ℝ) * ε ≤ a ∨ L ≤ a) ∧ ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 a, HasDerivWithinAt x (f (x t)) (Icc 0 a) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc x₀ hx₀ 0
      refine ⟨ε, hε.le, Or.inl (by simp [hε.le]), y, hy0, fun t ht => ?_⟩
      simpa using (hy t (by simpa using ht)).2
    | succ k ih =>
      obtain ⟨a, ha0, hka, x, hx0, hx⟩ := ih
      by_cases hLa : L ≤ a
      · exact ⟨a, ha0, Or.inr hLa, x, hx0, hx⟩
      · push Not at hLa
        have hka' : (k : ℝ) * ε ≤ a := hka.resolve_right (not_le.mpr hLa)
        have hxa : x a ∈ K := hconf a ⟨ha0, hLa.le⟩ x hx0 hx
        obtain ⟨y, hya, hy⟩ := hloc (x a) hxa a
        have hg := solution_Icc_glue (D := univ) ha0 hε.le
          (fun t ht => ⟨mem_univ _, hx t ht⟩) hy hya
        refine ⟨a + ε, by linarith, Or.inl (by push_cast; linarith), _, by simp [ha0, hx0],
          fun t ht => (hg t ht).2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (L / ε)
  obtain ⟨a, ha0, hka, x, hx0, hx⟩ := claim k
  have hLa : L ≤ a := by
    rcases hka with h | h
    · have : L ≤ (k : ℝ) * ε := by rwa [div_le_iff₀ hε] at hk
      linarith
    · exact h
  exact ⟨x, hx0, fun t ht => (hx t ⟨ht.1, ht.2.trans hLa⟩).mono (Icc_subset_Icc_right hLa)⟩

/-- Helper (no book label, l22:thm:finite): the cost of `u = 0` from `z` over `[0, a]`. -/
noncomputable def zeroInputCost (A Q Qf : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..a, (NormedSpace.exp ((r : ℝ) • A) *ᵥ z) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((r : ℝ) • A)
      *ᵥ z))) +
    (NormedSpace.exp ((a : ℝ) • A) *ᵥ z) ⬝ᵥ (Qf *ᵥ (NormedSpace.exp ((a : ℝ) • A) *ᵥ z))

/-- Helper (no book label, l22:thm:finite): the zero-input cost is continuous in the horizon. -/
lemma continuous_zeroInputCost (A Q Qf : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Continuous fun a => zeroInputCost A Q Qf a z := by
  have hx : Continuous fun r => NormedSpace.exp ((r : ℝ) • A) *ᵥ z := (continuous_expm
      A).matrix_mulVec continuous_const
  have hg : Continuous fun r => (NormedSpace.exp ((r : ℝ) • A) *ᵥ z) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((r
      : ℝ) • A) *ᵥ z)) :=
    hx.dotProduct (continuous_const.matrix_mulVec hx)
  exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0).add
    (hx.dotProduct (continuous_const.matrix_mulVec hx))

/-- Helper (no book label, l22:thm:finite): a priori bounds for the Riccati differential equation
on `[0, a]` with `P(a) = Q_f`: `P(0)` is symmetric and `0 ≤ zᵀP(0)z ≤` the zero-input cost. -/
lemma riccatiDE_quad_bounds (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {a : ℝ} (ha : 0 ≤ a)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R 0 a P) (hPa : P a = Qf) :
    (∀ t ∈ Icc 0 a, (P t)ᵀ = P t) ∧
      ∀ z, 0 ≤ z ⬝ᵥ (P 0 *ᵥ z) ∧ z ⬝ᵥ (P 0 *ᵥ z) ≤ zeroInputCost A Q Qf a z := by
  have hQs := transpose_eq_of_posSemidef hQ
  have hQfs := transpose_eq_of_posSemidef hQf
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 a, (P t)ᵀ = P t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPa, hQfs])
  refine ⟨hsym, fun z => ?_⟩
  obtain ⟨-, hsq, x, u, -, -, -, -, hopt⟩ :=
    lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ hQf hR ha hP hsym hPa (t := 0) ⟨le_rfl, ha⟩ z
  constructor
  · rw [← hopt]
    exact add_nonneg (intervalIntegral.integral_nonneg ha fun s _ => lqrStage_nonneg hQ hR _ _)
      (quad_nonneg hQf _)
  · have hsol : IsCTSolutionOn A B 0 (fun _ => (0 : Fin m → ℝ)) (fun r => NormedSpace.exp ((r : ℝ)
      • A) *ᵥ z) := by
      refine ⟨((continuous_expm A).matrix_mulVec continuous_const).continuousOn,
        fun t ht _ => ?_⟩
      have := (isODESolutionOn_expm_mulVec A z t ht).2
      simpa using this
    have h0 := hsq _ _ (isPiecewiseContinuous_of_continuous continuous_const) hsol
      (by simp)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..a, ((fun _ => (0 : Fin m → ℝ)) s +
        (R⁻¹ * Bᵀ * P s) *ᵥ (NormedSpace.exp ((s : ℝ) • A) *ᵥ z)) ⬝ᵥ (R *ᵥ ((fun _ => (0 : Fin m →
            ℝ)) s +
          (R⁻¹ * Bᵀ * P s) *ᵥ (NormedSpace.exp ((s : ℝ) • A) *ᵥ z))) :=
      intervalIntegral.integral_nonneg ha fun s _ => lqr_res_nonneg hR _
    have hJ : zeroInputCost A Q Qf a z = (∫ s in (0 : ℝ)..a, ((NormedSpace.exp ((s : ℝ) • A) *ᵥ z)
        ⬝ᵥ (Q *ᵥ
        (NormedSpace.exp ((s : ℝ) • A) *ᵥ z)) + (fun _ => (0 : Fin m → ℝ)) s ⬝ᵥ (R *ᵥ (fun _ => (0
            : Fin m → ℝ)) s))) +
        (NormedSpace.exp ((a : ℝ) • A) *ᵥ z) ⬝ᵥ (Qf *ᵥ (NormedSpace.exp ((a : ℝ) • A) *ᵥ z)) := by
      simp [zeroInputCost]
    linarith

/-- Helper (no book label, l22:thm:finite): a symmetric `X` with `0 ≤ zᵀXz ≤ J(z)` has entries
bounded by `J(eᵢ + eⱼ) + J(eᵢ) + J(eⱼ)`. -/
lemma abs_entry_le_of_quad_bounds {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X)
    {J : (Fin n → ℝ) → ℝ} (h : ∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z) ∧ z ⬝ᵥ (X *ᵥ z) ≤ J z) (i j : Fin n) :
    |X i j| ≤ J (Pi.single i 1 + Pi.single j 1) + J (Pi.single i 1) + J (Pi.single j 1) := by
  rw [polar_entry X hX i j, abs_le]
  obtain ⟨a1, b1⟩ := h (Pi.single i 1 + Pi.single j 1)
  obtain ⟨a2, b2⟩ := h (Pi.single i 1)
  obtain ⟨a3, b3⟩ := h (Pi.single j 1)
  constructor <;> linarith

/-- The Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP` with `P(T) = Q_f` has a
solution on the whole interval `[0, T]` (`IsRiccatiDESolution`), for every `T ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:exists-riccatiDE-solution"
  (title := "The Riccati differential equation has a solution on the whole horizon")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T \ge 0$. Then there is
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ that solves the Riccati differential equation
    \[
    -\dot P = Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P
    \]
    on $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- Reverse time, $W(s) = P(T - s)$: then $\dot W = Q + A^{\mathsf{T}} W + WA -
    WBR^{-1}B^{\mathsf{T}} W$, $W(0) = Q_f$, whose right side is polynomial in the entries of $W$,
    hence locally Lipschitz; the Picard--Lindel\"of theorem gives a solution on a short
    interval, and solutions on adjacent intervals glue. On any interval $[0, s_1]$ where it
    exists, the solution is symmetric (its transpose solves the same equation with the same
    initial value $Q_f^{\mathsf{T}} = Q_f$) and, by \cref{thm:riccatiDE-completion-of-squares},
    $z^{\mathsf{T}} W(s)z$ is the least cost-to-go from $z$ over a horizon of length $s$. So
    \[
    0 \le z^{\mathsf{T}} W(s)z \le \int_0^{s}\bigl(e^{Ar}z\bigr)^{\mathsf{T}} Q\,e^{Ar}z\,dr +
    \bigl(e^{As}z\bigr)^{\mathsf{T}} Q_f\,e^{As}z ,
    \]
    the cost of the input $u = 0$; the right side is continuous in $s$, hence bounded on
    $[0, T]$, and with symmetry this bounds every entry of $W(s)$ by a constant independent of
    the interval. A solution that stays in a fixed bounded set can be restarted with a step
    length independent of the starting point (no finite escape), so finitely many steps reach
    $s = T$. Then $P(t) = W(T - t)$ solves the equation on $[0, T]$ with $P(T) = Q_f$. -/)]
lemma exists_riccatiDE_solution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf := by
  set G : ℝ → ℝ := fun a => ∑ i, ∑ j, (zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
    zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1)) with hG
  have hz : ∀ z, Continuous fun a => zeroInputCost A Q Qf a z := continuous_zeroInputCost A Q Qf
  have hGc : Continuous G := by simp only [hG]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hGc.continuousOn
  -- entry bound for any `X` squeezed by the zero-input cost of some horizon `a ∈ [0, T]`
  have hbound : ∀ a ∈ Icc 0 (T), ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = X →
      (∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z) ∧ z ⬝ᵥ (X *ᵥ z) ≤ zeroInputCost A Q Qf a z) →
      ∀ i j, |X i j| ≤ C := by
    intro a ha X hX h i j
    have hD : ∀ i j, 0 ≤ zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
        zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1) :=
      fun i j => add_nonneg (add_nonneg ((h _).1.trans (h _).2) ((h _).1.trans (h _).2))
        ((h _).1.trans (h _).2)
    calc |X i j| ≤ _ := abs_entry_le_of_quad_bounds hX h i j
      _ ≤ ∑ j, (zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
          zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1)) :=
        Finset.single_le_sum (f := fun j => _) (fun j _ => hD i j) (Finset.mem_univ j)
      _ ≤ G a := Finset.single_le_sum (f := fun i => ∑ j, _)
          (fun i _ => Finset.sum_nonneg fun j _ => hD i j) (Finset.mem_univ i)
      _ ≤ C := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC a ha)
  set K : Set (Matrix (Fin n) (Fin n) ℝ) := {M | ∀ i j, |M i j| ≤ C} with hK
  have hKc : IsCompact K := by
    have : K = univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Icc (-C) C := by
      ext M
      simp only [hK, mem_ofPred_eq, abs_le]
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (mem_univ _) j (mem_univ _)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hQfs := transpose_eq_of_posSemidef hQf
  have hQfK : Qf ∈ K := hbound 0 ⟨le_rfl, hT⟩ Qf hQfs fun z =>
    ⟨quad_nonneg hQf z, by simp [zeroInputCost]⟩
  have hconf : ∀ a ∈ Icc 0 (T), ∀ W : ℝ → Matrix (Fin n) (Fin n) ℝ, W 0 = Qf →
      (∀ t ∈ Icc 0 a, HasDerivWithinAt W (ricF A B Q R (W t)) (Icc 0 a) t) → W a ∈ K := by
    intro a ha W hW0 hW
    have hP : IsRiccatiDESolution A B Q R 0 a (fun t => W (a - t)) := by
      simpa using riccatiDE_of_forward (L := a) (T := a) hW
    obtain ⟨hsym, hq⟩ := riccatiDE_quad_bounds A B Q Qf R hQ hQf hR ha.1 hP (by simpa using hW0)
    have := hbound a ha (W a) (by simpa using hsym 0 ⟨le_rfl, ha.1⟩) (by simpa using hq)
    exact this
  obtain ⟨W, hW0, hW⟩ := exists_solution_Icc_of_bound (ricF_locallyLipschitzOn A B Q R univ)
    hKc hQfK hconf
  refine ⟨fun t => W (T - t), ?_, by simpa using hW0⟩
  simpa using riccatiDE_of_forward (L := T) (T := T) hW

/-- `l22:thm:finite` The Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP`,
`P(T) = Q_f`, has a unique solution on `[0, T]`, symmetric and positive semidefinite for every `t`.
The optimal input, unique up to its values at finitely many points, is `u(t) = K(t)x(t)`,
`K(t) = -R⁻¹BᵀP(t)`; `J⋆ = x₀ᵀP(0)x₀`, and the least cost-to-go from `z` at `t` is `zᵀP(t)z`.
DECISION: `T > 0` (the horizon of §22.1); uniqueness is equality on `[0, T]`; "the optimal input"
is the standing reading: an optimal trajectory from `x₀` with `u(t) = K(t)x(t)` on `[0, T]` exists,
and every optimal one agrees with `K(t)x(t)` on `[0, T]` outside a finite set; the minimum cost is
the `lqrValueCT`. -/
private theorem lqrValueCT_riccatiDE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (T : ℝ) (_hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf ∧
      (∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P' → P' T = Qf →
        ∀ t ∈ Set.Icc 0 T, P' t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).PosSemidef) ∧
      (∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀) ∧
      (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x → x 0 = x₀ →
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀ →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ S → u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
      lqrValueCT A B Q Qf R T 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z, lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) := by
  obtain ⟨P, hP, hPT⟩ := exists_riccatiDE_solution A B Q Qf R _hQ _hQf _hR _hT.le
  have hQs := transpose_eq_of_posSemidef _hQ
  have hQfs := transpose_eq_of_posSemidef _hQf
  have hRs := transpose_eq_of_posSemidef _hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 T, (P t)ᵀ = P t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPT, hQfs])
  have hval := fun t (ht : t ∈ Icc 0 T) z =>
    lqrValueCT_eq_of_riccatiDE A B Q Qf R _hQ _hQf _hR _hT.le hP hsym hPT ht z
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, _hT.le⟩
  obtain ⟨hv0, -, x, u, huc, hx, hx0, hfb, hopt⟩ := hval 0 h0 x₀
  refine ⟨P, hP, hPT, fun P' hP' hP'T t ht => riccatiDE_unique hP' hP (hP'T.trans hPT.symm) t ht,
    fun t ht => psd_of_quad (hsym t ht) fun z => ?_,
    ⟨x, u, isPiecewiseContinuous_of_continuous huc, hx, hx0, fun t ht => hfb t ht,
      by rw [hopt, hv0]⟩,
    fun x' u' hu' hx' hx0' hc => ?_, hv0, fun t ht z => (hval t ht z).1⟩
  · obtain ⟨-, -, y, v, -, -, -, -, hopt'⟩ := hval t ht z
    rw [← hopt']
    exact add_nonneg (intervalIntegral.integral_nonneg ht.2 fun s _ => lqrStage_nonneg _hQ _hR _ _)
      (quad_nonneg _hQf _)
  · exact riccatiDE_optimal_eq_feedback A B Q Qf R _hQ _hQf _hR _hT.le hP hsym hPT h0 _hT hu' hx'
      hx0' (hc.trans hv0)

/-- `l22:def:infinite` For `ẋ = Ax + Bu`, `x(0) = x₀`, `Q ≥ 0`, `R > 0` and piecewise-continuous
`u` on `[0, ∞)`, `J(u) = ∫_0^∞ (xᵀQx + uᵀRu) dt`; `V(z) = inf_u J(u)` subject to `x(0) = z`; the
CARE is `AᵀP + PA - PBR⁻¹BᵀP + Q = 0` in `P = Pᵀ`, with gain `K = -R⁻¹BᵀP` and closed-loop matrix
`A + BK`.
DECISION: the `ihlqrCostCT` (stated: the supremum of `∫_0^T`, the integral's value when
`t ↦ xᵀQx + uᵀRu` is integrable on `[0, ∞)`, and `⊤` when it is not), `ihlqrValueCT` and
`IsCARESolution`, as their unfoldings; gain and closed-loop matrix are names. -/
private theorem ihlqrCT_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), ihlqrCostCT Q R x u =
      ⨆ T : Set.Ici (0 : ℝ),
        (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      (MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) →
        ihlqrCostCT Q R x u =
          (((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
      (¬ MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
          (Set.Ici 0) → ihlqrCostCT Q R x u = ⊤)) ∧
    (∀ z, ihlqrValueCT A B Q R z =
      sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ,
      IsCARESolution A B Q R P ↔ Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 := by
  refine ⟨fun _ _ => rfl, fun x u hu hx => ?_, fun _ => rfl, fun _ => Iff.rfl⟩
  exact ereal_iSup_integral_eq (fun t => lqrStage_nonneg _hQ _hR (x t) (u t))
    (fun T => integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu (continuous_lqrStage Q R) T)

/-- `l22:pro:finitecost` Let `A + BK` be Hurwitz and `P_K` solve
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. Then `P_K = P_Kᵀ ≥ 0` and `u = Kx` has cost
`J = x₀ᵀP_Kx₀`.
DECISION: `P_K` is any solution (unique for Hurwitz `A + BK`, Ch. 12); the cost is that of every
trajectory of `u = Kx` from `x₀`; the consequence is `finitecost_stabilizable`. -/
private theorem ihlqrCostCT_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (_hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (_hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) :
    PK.PosSemidef ∧
    ∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ), IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x →
      x 0 = x₀ → ihlqrCostCT Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) := by
  have hW := feedbackWeight_posSemidef _hQ _hR K
  have hWs := transpose_eq_of_posSemidef hW
  have hsym := lyap_transpose_eq _hK hWs _hPK
  have hI := (integral_quadForm_expm_eq (A + B * K) PK (Q + Kᵀ * R * K) _hK hWs _hPK).1
  refine ⟨psd_of_quad hsym fun z => ?_, fun x₀ x hx hx0 => ?_⟩
  · rw [← (hI z).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => quad_nonneg hW _
  · have hxe := eq_expm_of_isCTSolutionOn_feedback hx
    let f : ℝ → ℝ := fun t => x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))
    let g : ℝ → ℝ := fun t =>
      (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ x₀) ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ (NormedSpace.exp ((t
          : ℝ) • (A + B * K)) *ᵥ x₀))
    have hfg : EqOn f g (Ici 0) := fun t ht => by
      simp only [f, g]; rw [stage_feedback_eq, hxe t ht, hx0]
    have hgi : IntegrableOn g (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (f := g)).mpr (hI x₀).1
    have hfi : IntegrableOn f (Ici 0) := hgi.congr_fun hfg.symm measurableSet_Ici
    have h0 : ∀ t, 0 ≤ f t := fun t => lqrStage_nonneg _hQ _hR _ _
    have key := (ereal_iSup_integral_eq h0
      (fun T => hfi.mono_set fun _ (ht : _ ∈ Ioc 0 T) => le_of_lt ht.1)).1 hfi
    change (⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal)) = _
    rw [key, setIntegral_congr_fun measurableSet_Ici hfg, integral_Ici_eq_integral_Ioi,
      (hI x₀).2]

/-- If `(A, B)` is stabilizable (`IsStabilizable`), the optimal infinite-horizon cost of the
continuous-time LQR problem is finite from every initial state: `V(z) < ∞` (`ihlqrValueCT`) for
every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 22.2. -/
@[blueprint "thm:ihlqrValueCT-lt-top-of-stabilizable"
  (title := "Stabilizability gives finite optimal cost in continuous time")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), and let $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Then for
    every $z \in \mathbb{R}^n$ the value function (\cref{def:ihlqrValueCT}) is finite:
    \[
    V(z) < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~22.2.
  -/)
  (proof := /-- By \cref{thm:isStabilizable-iff-exists-isHurwitz-add-mul} there is a gain $K$
    with $A_K = A + BK$ Hurwitz (\cref{def:stability-isHurwitz}). The Lyapunov equation
    $A_K^{\mathsf{T}} P_K + P_KA_K = -(Q + K^{\mathsf{T}} RK)$ has a solution, since
    $Q + K^{\mathsf{T}} RK$ is symmetric: the Lyapunov integral
    $P_K = \int_0^\infty e^{A_K^{\mathsf{T}} t}(Q + K^{\mathsf{T}} RK)e^{A_Kt}dt$
    (\cref{thm:integral-exp-transpose-mul-mul-exp-solves-lyapunov}). The closed-loop trajectory
    $x(t) = e^{A_Kt}z$ with the continuous, hence piecewise continuous, input $u(t) = Kx(t)$
    solves $\dot x = Ax + Bu$ on $[0, \infty)$ with $x(0) = z$, and its cost is
    $z^{\mathsf{T}} P_Kz$ (\cref{thm:ihlqrCostCT-stateFeedback-eq}). Hence
    $V(z) \le z^{\mathsf{T}} P_Kz < \infty$. -/)]
theorem ihlqrValueCT_lt_top_of_stabilizable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B) :
    ∀ z : Fin n → ℝ, ihlqrValueCT A B Q R z < ⊤ := by
  obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.mp _hAB
  have hAS := isAsymptoticallyStable_linear_of_isHurwitz _ hK
  have hW := feedbackWeight_posSemidef _hQ _hR K
  obtain ⟨P1, h1⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K + 1) :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) _ hAS
      (Matrix.PosDef.posSemidef_add hW PosDef.one)).2.2.1⟩
  obtain ⟨P2, h2⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -1 :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) 1 hAS PosDef.one).2.2.1⟩
  have hPK : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) = -(Q + Kᵀ * R * K) := by
    have e : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) =
        ((A + B * K)ᵀ * P1 + P1 * (A + B * K)) - ((A + B * K)ᵀ * P2 + P2 * (A + B * K)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e, h1, h2]; abel
  intro z
  have hsol := isCTSolutionOn_expm_feedback A B K z
  have hcost := (ihlqrCostCT_stateFeedback A B Q R _hQ _hR K hK _ hPK).2 z _ hsol
    (by simp)
  have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  calc ihlqrValueCT A B Q R z ≤ ihlqrCostCT Q R (fun t => NormedSpace.exp ((t : ℝ) • (A + B * K))
      *ᵥ z)
        (fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z)) :=
      sInf_le ⟨_, _, hpc, hsol, by simp, rfl⟩
    _ < ⊤ := by rw [hcost]; exact EReal.coe_lt_top _

/-- Let `P = Pᵀ` solve the CARE (`IsCARESolution`) and let `K = -R⁻¹BᵀP`. For every `T > 0`,
every input `u` piecewise continuous on `[0, ∞)` and every solution `x` of `ẋ = Ax + Bu` on
`[0, ∞)` with `x(0) = z`,
`∫_0^T (xᵀQx + uᵀRu) dt = zᵀPz - x(T)ᵀPx(T) + ∫_0^T (u - Kx)ᵀR(u - Kx) dt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 22.2. -/
@[blueprint "thm:care-completion-of-squares"
  (title := "Completing the square with a CARE solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Let $P = P^{\mathsf{T}}$ solve the CARE
    $A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P + Q = 0$ (\cref{def:isCARESolution}) and
    let $K = -R^{-1}B^{\mathsf{T}} P$. Let $T > 0$ and $z \in \mathbb{R}^n$, let
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}), and let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution
    of $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(0) = z$. Then
    \[
    \begin{aligned}
    &\int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt\\
    &\qquad = z^{\mathsf{T}} Pz - x(T)^{\mathsf{T}} Px(T) + \int_0^T\bigl(u - Kx\bigr)^{\mathsf{T}}
    R\bigl(u - Kx\bigr)dt .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~22.2.
  -/)
  (proof := /-- The constant function $P(t) \equiv P$ is continuously differentiable and
    symmetric, and by the CARE it satisfies
    $-\dot P = 0 = Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P$, the Riccati differential
    equation on $[0, T]$. Completing the square along it, as in Lemma~22.1 with $t_1 = 0$, gives
    \[
    \int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt = x(0)^{\mathsf{T}} Px(0) -
    x(T)^{\mathsf{T}} Px(T) + \int_0^T\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)^{\mathsf{T}}
    R\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)dt ,
    \]
    and $x(0) = z$, $u + R^{-1}B^{\mathsf{T}} Px = u - Kx$. -/)]
theorem care_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsCARESolution A B Q R P) :
    let K := -(R⁻¹ * Bᵀ * P)
    ∀ (T : ℝ), 0 < T → ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) +
          ∫ t in (0 : ℝ)..T, (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) := by
  intro K T hT z x u hu hx hx0
  have h0 : Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P = 0 := by rw [← _hP.2]; abel
  have h := riccati_square_integral A B Q R _hR hT.le (fun _ => P) continuousOn_const
    (fun t _ => by rw [h0, neg_zero]; exact hasDerivAt_const t P) (fun _ _ => _hP.1) x u hu hx
  simp only [K, neg_mulVec, sub_neg_eq_add]
  rw [h, hx0]

/-- Helper (no book label, l22:thm:care): a time shift of a solution of the Riccati differential
equation is a solution. -/
lemma IsRiccatiDESolution.shift {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) (c : ℝ) :
    IsRiccatiDESolution A B Q R (t₁ - c) (T - c) (fun r => P (r + c)) := by
  have hmaps : MapsTo (fun r : ℝ => r + c) (Icc (t₁ - c) (T - c)) (Icc t₁ T) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : ∀ r ∈ Icc (t₁ - c) (T - c), HasDerivWithinAt (fun r => P (r + c))
      (-(Q + Aᵀ * P (r + c) + P (r + c) * A - P (r + c) * B * R⁻¹ * Bᵀ * P (r + c)))
      (Icc (t₁ - c) (T - c)) r := by
    intro r hr
    have hh : HasDerivWithinAt (fun r : ℝ => r + c) 1 (Icc (t₁ - c) (T - c)) r :=
      ((hasDerivAt_id r).add_const c).hasDerivWithinAt
    have := (hP.2 (r + c) (hmaps hr)).scomp r hh hmaps
    exact this.congr_deriv (one_smul _ _)
  exact ⟨fun r hr => (hd r hr).continuousWithinAt, hd⟩

/-- Helper (no book label, l22:thm:care): time invariance of the Riccati family with zero terminal
value: `P(t; T) = P(0; T - t)` for `0 ≤ t < T`. -/
lemma riccatiDE_family_shift {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t < T) : Pf T t = Pf (T - t) 0 := by
  have h1 := ((hPf T (by linarith)).1.mono_left ht).shift t
  rw [sub_self] at h1
  have := riccatiDE_unique h1 (hPf (T - t) (by linarith)).1
    (by simp [(hPf T (by linarith)).2, (hPf (T - t) (by linarith)).2]) 0
    ⟨le_rfl, by linarith⟩
  simpa using this

/-- Helper (no book label, l22:thm:care): facts on the zero-terminal Riccati family at horizon
`T > 0`: symmetry, the lower bound `zᵀP(0; T)z ≤ ∫_0^T (xᵀQx + uᵀRu)` for every input, and its
attainment by the feedback. -/
lemma riccati_family_facts {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) {T : ℝ}
    (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, (Pf T t)ᵀ = Pf T t) ∧
    (∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (Pf T 0 *ᵥ z)) ∧
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = z →
      z ⬝ᵥ (Pf T 0 *ᵥ z) ≤ ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ∧
    ∀ z : Fin n → ℝ, ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧
      IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) = z ⬝ᵥ (Pf T 0 *ᵥ z) := by
  obtain ⟨hP, hPT⟩ := hPf T hT
  have hQs := transpose_eq_of_posSemidef hQ
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 T, (Pf T t)ᵀ = Pf T t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPT])
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv := fun z => lqrValueCT_eq_of_riccatiDE A B Q 0 R hQ PosSemidef.zero hR hT.le hP hsym
    hPT h0 z
  refine ⟨hsym, fun z => (hv z).1, fun z x u hu hx hx0 => ?_, fun z => ?_⟩
  · have h := (hv z).2.1 x u hu hx hx0
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T,
        (u s + (R⁻¹ * Bᵀ * Pf T s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * Pf T s) *ᵥ x s)) :=
      intervalIntegral.integral_nonneg hT.le fun s _ => lqr_res_nonneg hR _
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h
    linarith
  · obtain ⟨-, -, x, u, huc, hx, hx0, -, hopt⟩ := hv z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at hopt
    exact ⟨x, u, huc, hx, hx0, hopt⟩

/-- Helper (no book label, l22:thm:care): a real-indexed family of symmetric matrices whose
quadratic forms increase and are bounded converges, to a symmetric limit above every member. -/
lemma exists_tendsto_of_quad_mono {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ T, 0 < T → (X T)ᵀ = X T)
    (hmono : ∀ z T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → z ⬝ᵥ (X T₁ *ᵥ z) ≤ z ⬝ᵥ (X T₂ *ᵥ z))
    (hbdd : ∀ z, ∃ c, ∀ T, 0 < T → z ⬝ᵥ (X T *ᵥ z) ≤ c) :
    ∃ P, Tendsto X atTop (𝓝 P) ∧ Pᵀ = P ∧
      ∀ z, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) ∧
        ∀ T, 0 < T → z ⬝ᵥ (X T *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
  have hlim : ∀ z, ∃ c, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 c) := by
    intro z
    obtain ⟨c, hc⟩ := hbdd z
    have hm : Monotone fun T => z ⬝ᵥ (X (max T 1) *ᵥ z) := fun a b hab =>
      hmono z _ _ (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max hab le_rfl)
    have hb : BddAbove (range fun T => z ⬝ᵥ (X (max T 1) *ᵥ z)) :=
      ⟨c, by rintro _ ⟨T, rfl⟩; exact hc _ (lt_of_lt_of_le one_pos (le_max_right _ _))⟩
    refine ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [max_eq_left hT]
  choose c hc using hlim
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (c (Pi.single i 1 + Pi.single j 1) - c (Pi.single i 1) - c (Pi.single j 1)) / 2 with hPdef
  have hX : Tendsto X atTop (𝓝 P) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := (((hc (Pi.single i 1 + Pi.single j 1)).sub (hc (Pi.single i 1))).sub
      (hc (Pi.single j 1))).div_const 2
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [polar_entry (X T) (hs T hT) i j]
  have hPs : Pᵀ = P := by
    ext i j
    simp only [hPdef, transpose_apply, of_apply]
    rw [add_comm (Pi.single j (1 : ℝ) : Fin n → ℝ)]
    ring
  have hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := fun z =>
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hX
  refine ⟨P, hX, hPs, fun z => ⟨hq z, fun T hT => ?_⟩⟩
  exact ge_of_tendsto (hq z) (eventually_atTop.2 ⟨T, fun T' hT' => hmono z T T' hT hT'⟩)

/-- Helper (no book label, l22:thm:care): `Π(τ) = P(0; τ)` solves the forward equation
`Π̇ = ricF Π` on `(0, ∞)`. -/
lemma riccati_family_hasDerivAt {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf) {τ : ℝ}
    (hτ : 0 < τ) : HasDerivAt (fun s => Pf s 0) (ricF A B Q R (Pf τ 0)) τ := by
  set T := τ + 1
  have hT : 0 < T := by linarith
  have hg := riccatiDE_forward (hPf T hT).1 τ ⟨hτ.le, by simp; linarith⟩
  have hshift : ∀ s, 0 < s → s ≤ T → Pf T (T - s) = Pf s 0 := fun s hs hsT => by
    rw [riccatiDE_family_shift hPf (by linarith) (by linarith), sub_sub_cancel]
  rw [← hshift τ hτ (by linarith)]
  refine (hg.hasDerivAt (Icc_mem_nhds (by linarith) (by simp; linarith))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ (show τ < T by linarith)] with s hs
  exact (hshift s hs.1 hs.2.le).symm

/-- Helper (no book label, l22:thm:care): the limit of `P(0; T)` as `T → ∞` is a zero of the
Riccati field, i.e. solves the CARE. -/
lemma ricF_eq_zero_of_tendsto {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    ricF A B Q R P = 0 := by
  have hcont : Continuous (ricF A B Q R) :=
    continuousOn_univ.1 (ricF_locallyLipschitzOn A B Q R univ).continuousOn
  ext i j
  set f : ℝ → ℝ := fun s => Pf s 0 i j
  have hent : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j :=
    (continuous_apply j).comp (continuous_apply i)
  have hf' : ∀ s, 0 < s → HasDerivAt f (ricF A B Q R (Pf s 0) i j) s := fun s hs => by
    have := hasDerivWithinAt_entries_of_matrix
      ((riccati_family_hasDerivAt hPf hs).hasDerivWithinAt (s := univ)) i j
    exact this.hasDerivAt Filter.univ_mem
  have hZ : Tendsto (fun s => ricF A B Q R (Pf s 0) i j) atTop (𝓝 (ricF A B Q R P i j)) :=
    (hent.tendsto _).comp ((hcont.tendsto P).comp hP)
  have hfP : Tendsto f atTop (𝓝 (P i j)) := (hent.tendsto P).comp hP
  by_contra hne
  set Z := ricF A B Q R P i j
  have hε : 0 < |Z| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hZ.eventually (Metric.ball_mem_nhds _ hε)).and
    ((hfP.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and (eventually_gt_atTop 0)))
  have ha := hs₀ s₀ le_rfl
  have hb := hs₀ (s₀ + 1) (by linarith)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun s => ricF A B Q R (Pf s 0) i j)
    (show s₀ < s₀ + 1 by linarith)
    (fun s hs => (hf' s (by linarith [ha.2.2, hs.1])).continuousAt.continuousWithinAt)
    (fun s hs => hf' s (by linarith [ha.2.2, hs.1]))
  have hξZ := (hs₀ ξ hξ.1.le).1
  have h1 := ha.2.1; have h2 := hb.2.1
  rw [Real.dist_eq] at hξZ h1 h2
  rw [hslope, add_sub_cancel_left, div_one] at hξZ
  have : |Z| < |Z| := by
    calc |Z| = |(f (s₀ + 1) - f s₀) - ((f (s₀ + 1) - f s₀) - Z)| := by ring_nf
      _ ≤ |f (s₀ + 1) - f s₀| + |(f (s₀ + 1) - f s₀) - Z| := abs_sub _ _
      _ < |Z| / 2 + |Z| / 2 := by
          gcongr
          · calc |f (s₀ + 1) - f s₀| = |(f (s₀ + 1) - P i j) - (f s₀ - P i j)| := by ring_nf
              _ ≤ |f (s₀ + 1) - P i j| + |f s₀ - P i j| := abs_sub _ _
              _ < |Z| / 2 / 2 + |Z| / 2 / 2 := add_lt_add h2 h1
              _ = |Z| / 2 := by ring
      _ = |Z| := by ring
  exact lt_irrefl _ this

/-- Helper (no book label, l22:thm:care): for Hurwitz `A + BK` the Lyapunov equation
`(A + BK)ᵀP + P(A + BK) = -(Q + KᵀRK)` has a solution. -/
lemma exists_lyap_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsHurwitz (A + B * K)) :
    ∃ PK : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) := by
  have hAS := isAsymptoticallyStable_linear_of_isHurwitz _ hK
  have hW := feedbackWeight_posSemidef hQ hR K
  obtain ⟨P1, h1⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K + 1) :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) _ hAS
      (Matrix.PosDef.posSemidef_add hW PosDef.one)).2.2.1⟩
  obtain ⟨P2, h2⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -1 :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) 1 hAS PosDef.one).2.2.1⟩
  refine ⟨P1 - P2, ?_⟩
  have e : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) =
      ((A + B * K)ᵀ * P1 + P1 * (A + B * K)) - ((A + B * K)ᵀ * P2 + P2 * (A + B * K)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e, h1, h2]; abel

/-- Helper (no book label, l22:thm:care): over `[0, T]` a trajectory costs at most its
infinite-horizon cost. -/
lemma integral_le_ihlqrCostCT {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) ≤
      ihlqrCostCT Q R x u :=
  le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl

/-- Helper (no book label, l22:thm:care): `zᵀP(0; T)z ≤ zᵀP_Kz` for every stabilizing `K` and
solution `P_K` of its Lyapunov equation. -/
lemma riccati_family_le_lyap {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsHurwitz (A + B * K)) {PK : Matrix (Fin n) (Fin n) ℝ}
    (hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) {T : ℝ} (hT : 0 < T)
    (z : Fin n → ℝ) : z ⬝ᵥ (Pf T 0 *ᵥ z) ≤ z ⬝ᵥ (PK *ᵥ z) := by
  have hsol := isCTSolutionOn_expm_feedback A B K z
  have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  have hx0 : NormedSpace.exp ((0 : ℝ) • (A + B * K)) *ᵥ z = z := by simp
  have h1 := (riccati_family_facts hQ hR hPf hT).2.2.1 z _ _ hpc hsol hx0
  have h2 := integral_le_ihlqrCostCT (Q := Q) (R := R) (fun t => NormedSpace.exp ((t : ℝ) • (A + B
      * K)) *ᵥ z)
    (fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z)) hT.le
  rw [(ihlqrCostCT_stateFeedback A B Q R hQ hR K hK PK hPK).2 z _ hsol hx0,
    EReal.coe_le_coe_iff] at h2
  linarith

/-- Helper (no book label, l22:thm:care): a piecewise-continuous input from `t₀` is piecewise
continuous from any later `t₁`. -/
lemma IsPiecewiseContinuous.mono_start {ι : Type*} {t₀ t₁ : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (h : t₀ ≤ t₁) : IsPiecewiseContinuous t₁ u := by
  intro T
  obtain ⟨S, hc, hl⟩ := hu T
  refine ⟨S, fun t ht htS => (hc t ⟨h.trans ht.1, ht.2⟩ htS).mono (Ici_subset_Ici.2 h),
    fun s hs hsI => ⟨fun hs' => (hl s hs ⟨h.trans hsI.1, hsI.2⟩).1 (by linarith),
      (hl s hs ⟨h.trans hsI.1, hsI.2⟩).2⟩⟩

/-- Helper (no book label, l22:thm:care): a trajectory from `t₀` is a trajectory from any later
`T` at which the input is continuous. -/
lemma IsCTSolutionOn.restrict_start {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {t₀ T : ℝ} {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsCTSolutionOn A B t₀ u x)
    (h : t₀ ≤ T) (huT : ContinuousWithinAt u (Ici t₀) T) : IsCTSolutionOn A B T u x := by
  refine ⟨hx.1.mono (Ici_subset_Ici.2 h), fun t ht hc => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (hx.2 T h huT).mono (Ici_subset_Ici.2 h)
  · have hca : ContinuousAt u t := (continuousWithinAt_iff_continuousAt (Ici_mem_nhds hlt)).1 hc
    exact (hx.2 t (h.trans ht) hca.continuousWithinAt).mono (Ici_subset_Ici.2 h)

/-- Helper (no book label, l22:thm:care): an input continuous on `[t₀, ∞)` is piecewise
continuous from `t₀`. -/
lemma isPiecewiseContinuous_of_continuousOn {ι : Type*} {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : ContinuousOn u (Ici t₀)) : IsPiecewiseContinuous t₀ u :=
  fun _ => ⟨∅, fun t ht _ => hu t ht.1, fun s hs => absurd hs (Finset.notMem_empty s)⟩

/-- Helper (no book label, l22:thm:care): for the limit `P` of `P(0; T)` (a positive
semidefinite CARE solution), every input costs at least `zᵀPz`, the feedback `-R⁻¹BᵀPx` costs
exactly `zᵀPz`, and `V(z) = zᵀPz`. -/
lemma care_limit_value {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hpsd : P.PosSemidef) (hcare : IsCARESolution A B Q R P)
    (hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (Pf T 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = z → ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) ≤ ihlqrCostCT Q R x u) ∧
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x → x 0 = z →
      ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
    ∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
  have hlow : ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) ≤ ihlqrCostCT Q R x u := by
    intro z x u hu hx hx0
    refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp (hq z)) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (EReal.coe_le_coe_iff.mpr
      ((riccati_family_facts hQ hR hPf hT).2.2.1 z x u hu hx hx0)).trans
      (integral_le_ihlqrCostCT x u hT.le)
  have hfb : ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x → x 0 = z →
      ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
    intro z x hx hx0
    have hpc : IsPiecewiseContinuous 0 fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t :=
      isPiecewiseContinuous_of_continuousOn
        (continuous_const.matrix_mulVec continuous_id |>.comp_continuousOn hx.1)
    refine le_antisymm (iSup_le fun T => ?_) (hlow z x _ hpc hx hx0)
    rw [EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ T from T.2) with h | h
    · rw [← h, intervalIntegral.integral_same]; exact quad_nonneg hpsd z
    · have hsq := care_completion_of_squares A B Q R hQ hR P hcare T h z x _ hpc hx hx0
      simp only [sub_self, zero_dotProduct, intervalIntegral.integral_zero, add_zero] at hsq
      rw [hsq]
      linarith [quad_nonneg hpsd (x T)]
  refine ⟨hlow, hfb, fun z => ?_⟩
  obtain hsol := isCTSolutionOn_expm_feedback A B (-(R⁻¹ * Bᵀ * P)) z
  have hpc : IsPiecewiseContinuous 0
      fun t => -(R⁻¹ * Bᵀ * P) *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * -(R⁻¹ * Bᵀ * P))) *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  have hx0 : NormedSpace.exp ((0 : ℝ) • (A + B * -(R⁻¹ * Bᵀ * P))) *ᵥ z = z := by simp
  refine IsLeast.csInf_eq ⟨⟨_, _, hpc, hsol, hx0, (hfb z _ hsol hx0).symm⟩, ?_⟩
  rintro c ⟨x, u, hu, hx, hx0', rfl⟩
  exact hlow z x u hu hx hx0'

/-- Helper (no book label, l22:thm:care): an optimal input for the limit `P` agrees with
`-R⁻¹BᵀPx` on every `[0, T']` outside a finite set. -/
lemma care_limit_optimal_unique {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hcare : IsCARESolution A B Q R P)
    (hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (Pf T 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))))
    {z : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuous 0 u)
    (hx : IsCTSolutionOn A B 0 u x) (hx0 : x 0 = z)
    (hopt : ihlqrCostCT Q R x u = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) (T' : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t := by
  set a := max T' 0
  obtain ⟨S₁, hS₁, -⟩ := hu (a + 1)
  obtain ⟨T, hT, hTS⟩ := (Ioo_infinite (show a < a + 1 by linarith)).exists_notMem_finset S₁
  have ha0 : 0 ≤ a := le_max_right _ _
  have hTpos : 0 < T := by linarith [hT.1]
  have huT : ContinuousWithinAt u (Ici 0) T := hS₁ T ⟨hTpos.le, hT.2.le⟩ hTS
  set K := -(R⁻¹ * Bᵀ * P) with hK
  set g : ℝ → ℝ := fun t => (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) with hg
  have hsq : (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) + ∫ t in (0 : ℝ)..T, g t :=
    care_completion_of_squares A B Q R hQ hR P hcare T hTpos z x u hu hx hx0
  -- the tail bound from the finite-horizon values started at `T`
  have htail : ∀ T₂, T < T₂ → (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
      x T ⬝ᵥ (Pf (T₂ - T) 0 *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro T₂ hT₂
    have hT₂0 : 0 < T₂ := by linarith
    obtain ⟨hP₂, hP₂T⟩ := hPf T₂ hT₂0
    have hv := (lqrValueCT_eq_of_riccatiDE A B Q 0 R hQ PosSemidef.zero hR hT₂0.le hP₂
      (riccati_family_facts hQ hR hPf hT₂0).1 hP₂T (t := T) ⟨hTpos.le, hT₂.le⟩ (x T)).2.1 x u
      (hu.mono_start hTpos.le) (hx.restrict_start hTpos.le huT) rfl
    simp only [zero_mulVec, dotProduct_zero, add_zero] at hv
    have hnn : 0 ≤ ∫ s in T..T₂,
        (u s + (R⁻¹ * Bᵀ * Pf T₂ s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * Pf T₂ s) *ᵥ x s)) :=
      intervalIntegral.integral_nonneg hT₂.le fun s _ => lqr_res_nonneg hR _
    rw [riccatiDE_family_shift hPf hTpos.le hT₂] at hv
    have hint := intervalIntegrable_lqrStage hx.1 hu Q R hT₂0.le
    have h1 : uIcc 0 T ⊆ uIcc 0 T₂ := by
      rw [uIcc_of_le hTpos.le, uIcc_of_le hT₂0.le]; exact Icc_subset_Icc le_rfl hT₂.le
    have h2 : uIcc T T₂ ⊆ uIcc 0 T₂ := by
      rw [uIcc_of_le hT₂.le, uIcc_of_le hT₂0.le]; exact Icc_subset_Icc hTpos.le le_rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set h1)
      (hint.mono_set h2)
    have hle := integral_le_ihlqrCostCT (Q := Q) (R := R) x u hT₂0.le
    rw [hopt, EReal.coe_le_coe_iff] at hle
    linarith
  have hsub : Tendsto (fun T₂ : ℝ => T₂ - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  have hlimT : Tendsto (fun T₂ => x T ⬝ᵥ (Pf (T₂ - T) 0 *ᵥ x T)) atTop
      (𝓝 (x T ⬝ᵥ (P *ᵥ x T))) := (hq (x T)).comp hsub
  have hbound : (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
      x T ⬝ᵥ (P *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) :=
    le_of_tendsto (tendsto_const_nhds.add hlimT) (eventually_gt_atTop T |>.mono htail)
  have hgnn : ∀ t ∈ Icc 0 T, 0 ≤ g t := fun t _ => lqr_res_nonneg hR _
  have hzero : ∫ t in (0 : ℝ)..T, g t = 0 :=
    le_antisymm (by linarith) (intervalIntegral.integral_nonneg hTpos.le hgnn)
  have hF : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      (q.2.2 - K *ᵥ q.2.1) ⬝ᵥ (R *ᵥ (q.2.2 - K *ᵥ q.2.1)) := by
    have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) => q.2.2 - K *ᵥ q.2.1 :=
      continuous_snd.snd.sub (continuous_const.matrix_mulVec continuous_snd.fst)
    exact hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)
  have hgi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTpos.le).mpr
      (integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu hF T)
  obtain ⟨S, hS, -⟩ := hu T
  refine ⟨S, fun t ht htS => ?_⟩
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ((le_max_left _ _).trans hT.1.le)⟩
  have hcont : ContinuousWithinAt g (Icc 0 T) t :=
    hF.continuousAt.comp_continuousWithinAt (f := fun s => (s, x s, u s))
      (continuousWithinAt_id.prodMk (((hx.1 t htT.1).mono Icc_subset_Ici_self).prodMk
        ((hS t htT htS).mono Icc_subset_Ici_self)))
  have hg0 := eq_zero_of_integral_eq_zero hTpos hgnn hgi hzero htT hcont
  exact sub_eq_zero.mp ((lqr_res_eq_zero hR _).mp hg0)

/-- `l22:thm:care` Let `(A, B)` be stabilizable; for `T > 0` let `P(·; T)` solve the Riccati
differential equation on `[0, T]` with `P(T; T) = 0`, and `Π(T) = P(0; T)`, so that `zᵀΠ(T)z` is
the least cost over `[0, T]` from `z` with no terminal cost. (i) `0 ≤ Π(T₁) ≤ Π(T₂) ≤ P_K` for
`0 < T₁ ≤ T₂` and every `K` with `A + BK` Hurwitz, and `Π(T) → P = Pᵀ ≥ 0`; (ii) `P` solves the
CARE; (iii) `V(z) = zᵀPz`, and `u = Kx`, `K = -R⁻¹BᵀP`, is the unique optimal input (up to its
values at isolated points).
DECISION: the family `P(·; T)` is a hypothesis (it exists and is unique by l22:thm:finite);
"the least cost" is the `lqrValueCT` with `Q_f = 0` (a stated conjunct); `P_K` is any
solution of the Lyapunov equation of l22:pro:finitecost; the limit is `T → ∞` in the matrix
topology; uniqueness "up to isolated points" is: every optimal input agrees with `Kx` on each
`[0, T']` outside a finite set. -/
private theorem riccatiDE_tendsto_care (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) :
    let PiT : ℝ → Matrix (Fin n) (Fin n) ℝ := fun T => Pf T 0
    (∀ T, 0 < T → ∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (PiT T *ᵥ z)) ∧
    (∀ T, 0 < T → (PiT T).PosSemidef) ∧
    (∀ T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → (PiT T₂ - PiT T₁).PosSemidef) ∧
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (PK : Matrix (Fin n) (Fin n) ℝ), IsHurwitz (A + B * K) →
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) →
      ∀ T, 0 < T → (PK - PiT T).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto PiT atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsCARESolution A B Q R P ∧
      (∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x →
          x 0 = z →
          ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ihlqrValueCT A B Q R z) ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
          IsCTSolutionOn A B 0 u x → x 0 = z → ihlqrCostCT Q R x u = ihlqrValueCT A B Q R z →
          ∀ T', ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t := by
  intro PiT
  have facts := fun T (hT : 0 < T) => riccati_family_facts _hQ _hR _hPf hT
  have hmono : ∀ z T₁ T₂, 0 < T₁ → T₁ ≤ T₂ →
      z ⬝ᵥ (PiT T₁ *ᵥ z) ≤ z ⬝ᵥ (PiT T₂ *ᵥ z) := by
    intro z T₁ T₂ h₁ h₁₂
    have h₂ : 0 < T₂ := lt_of_lt_of_le h₁ h₁₂
    obtain ⟨x, u, huc, hx, hx0, hopt⟩ := (facts T₂ h₂).2.2.2 z
    have hlow := (facts T₁ h₁).2.2.1 z x u (isPiecewiseContinuous_of_continuous huc) hx hx0
    have hint := intervalIntegrable_lqrStage hx.1 (isPiecewiseContinuous_of_continuous huc) Q R
      h₂.le
    have hle : (∫ t in (0 : ℝ)..T₁, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ≤
        ∫ t in (0 : ℝ)..T₂, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) :=
      intervalIntegral.integral_mono_interval le_rfl h₁.le h₁₂
        (Eventually.of_forall fun t => lqrStage_nonneg _hQ _hR _ _) hint
    change _ ≤ z ⬝ᵥ (Pf T₂ 0 *ᵥ z)
    linarith
  have hsymT : ∀ T, 0 < T → (PiT T)ᵀ = PiT T := fun T hT => (facts T hT).1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨K₀, hK₀⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.mp _hAB
  obtain ⟨PK₀, hPK₀⟩ := exists_lyap_feedback A B _hQ _hR hK₀
  obtain ⟨P, hlim, hPs, hq⟩ := exists_tendsto_of_quad_mono hsymT hmono fun z =>
    ⟨z ⬝ᵥ (PK₀ *ᵥ z), fun T hT => riccati_family_le_lyap _hQ _hR _hPf hK₀ hPK₀ hT z⟩
  have hpsdT : ∀ T, 0 < T → (PiT T).PosSemidef := fun T hT => psd_of_quad (hsymT T hT) fun z => by
    obtain ⟨x, u, -, -, -, hopt⟩ := (facts T hT).2.2.2 z
    change 0 ≤ z ⬝ᵥ (Pf T 0 *ᵥ z)
    rw [← hopt]
    exact intervalIntegral.integral_nonneg hT.le fun s _ => lqrStage_nonneg _hQ _hR _ _
  have hpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    (quad_nonneg (hpsdT 1 one_pos) z).trans ((hq z).2 1 one_pos)
  have hcare : IsCARESolution A B Q R P := by
    refine ⟨hPs, ?_⟩
    have h := ricF_eq_zero_of_tendsto _hPf hlim
    rw [ricF_def] at h
    rw [← h]; abel
  obtain ⟨-, hfb, hV⟩ := care_limit_value _hQ _hR _hPf hpsd hcare fun z => (hq z).1
  refine ⟨fun T hT z => (facts T hT).2.1 z, hpsdT, fun T₁ T₂ h₁ h₁₂ => ?_,
    fun K PK hK hPK T hT => ?_, P, hlim, hpsd, hcare, hV, fun z => ⟨fun x hx hx0 => ?_,
      fun x u hu hx hx0 hopt T' => ?_⟩⟩
  · have hs : (PiT T₂ - PiT T₁)ᵀ = PiT T₂ - PiT T₁ := by
      rw [transpose_sub, hsymT T₂ (lt_of_lt_of_le h₁ h₁₂), hsymT T₁ h₁]
    exact psd_of_quad hs fun z => by
      rw [sub_mulVec, dotProduct_sub, sub_nonneg]; exact hmono z T₁ T₂ h₁ h₁₂
  · have hW := feedbackWeight_posSemidef _hQ _hR K
    have hs : (PK - PiT T)ᵀ = PK - PiT T := by
      rw [transpose_sub, lyap_transpose_eq hK (transpose_eq_of_posSemidef hW) hPK, hsymT T hT]
    exact psd_of_quad hs fun z => by
      rw [sub_mulVec, dotProduct_sub, sub_nonneg]
      exact riccati_family_le_lyap _hQ _hR _hPf hK hPK hT z
  · rw [hfb z x hx hx0, hV]
  · rw [hV] at hopt
    exact care_limit_optimal_unique _hQ _hR _hPf hcare (fun z => (hq z).1) hu hx hx0 hopt T'

/-- Helper (no book label, l22:thm:stability): a CARE solution solves the Lyapunov equation of
its own closed loop: with `K = -R⁻¹BᵀP`, `(A + BK)ᵀP + P(A + BK) = -(Q + KᵀRK)`. -/
lemma care_lyap_feedback {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsCARESolution A B Q R P) :
    (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P)) := by
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hGs : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hGR : R⁻¹ * R = 1 := nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR.det_pos.ne')
  have hKt : (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) := by
    rw [transpose_neg, transpose_mul, transpose_mul, hP.1, hGs, transpose_transpose,
      Matrix.mul_assoc]
  have hKRK : (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P) = P * B * R⁻¹ * Bᵀ * P := by
    rw [hKt]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R⁻¹ R, hGR, Matrix.one_mul]
  have hQ : Q = -(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P) := eq_neg_of_add_eq_zero_right hP.2
  rw [hKRK, transpose_add, transpose_mul, hKt, hQ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- Helper (no book label, l22:thm:stability): for Hurwitz `M`, `e^{Mt}c → 0` (as
`Feedback/OutputRegulation`'s `tendsto_expm_mulVec`, which this layer does not import). -/
lemma expm_mulVec_tendsto_zero_of_isHurwitz {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHurwitz M)
    (c : Fin n → ℝ) : Tendsto (fun t => NormedSpace.exp ((t : ℝ) • M) *ᵥ c) atTop (𝓝 0) := by
  obtain ⟨K, β, hβ, hK⟩ := expm_decay M hM
  have hent : ∀ i j, Tendsto (fun t => NormedSpace.exp ((t : ℝ) • M) i j) atTop (𝓝 0) := fun i j =>
    tendsto_zero_of_bound hβ fun t ht => hK t ht i j
  rw [tendsto_pi_nhds]
  intro i
  have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => (hent i j).mul_const (c j)
  simpa [mulVec, dotProduct] using this

/-- Helper (no book label, l22:thm:stability): if `(A + BK)ᵀP + P(A + BK) = -(CᵀC + KᵀRK)` with
`P = Pᵀ ≥ 0`, `R > 0` and `(A, C)` detectable, then `A + BK` is Hurwitz. -/
lemma isHurwitz_of_lyap_detectable {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hAC : IsDetectable A C) (hPs : Pᵀ = P) (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v))
    (hL : (A + B * K)ᵀ * P + P * (A + B * K) = -(Cᵀ * C + Kᵀ * R * K)) :
    IsHurwitz (A + B * K) := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  by_contra hre
  push Not at hre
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
  have hq : ∀ v, 2 * (v ⬝ᵥ (P *ᵥ (F *ᵥ v))) =
      -((C *ᵥ v) ⬝ᵥ (C *ᵥ v) + (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v))) := fun v => by
    rw [← obsg_quad_lyap F P hPs v, hL, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      obsg_quad_gram, lqr_bil]
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqb
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hprod : 0 ≤ μ.re * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg hre (add_nonneg (hPn a) (hPn b))
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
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
  exact (pbh_detectable A C).2.1 hAC ⟨η, μ, hη0, hAη, hre, hCη⟩

/-- `l22:thm:stability` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
limit of l22:thm:care and `K = -R⁻¹BᵀP`. (i) `A + BK` is Hurwitz; (ii) `P` is the only positive
semidefinite solution of the CARE and the only stabilizing one; (iii) `P > 0` iff `(A, C)` is
observable.
DECISION: "the limit of l22:thm:care" is the hypothesis `P(0; T) → P` for a family as there;
"stabilizing" is: the gain's closed-loop matrix is Hurwitz; "observable" is
`∀ T > 0, ObservableOn A C T`. -/
private theorem ihlqrCT_stabilizing_solution {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → P' = P) ∧
    (P.PosDef ↔ ∀ T, 0 < T → ObservableOn A C T) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hc := riccatiDE_tendsto_care A B Q R hQ _hR _hAB Pf _hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, hpsd, hcare, hV, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hlim
  have hPs : Pᵀ = P := hcare.1
  -- every positive semidefinite CARE solution is stabilizing
  have hHur : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      (∀ v, 0 ≤ v ⬝ᵥ (P' *ᵥ v)) → IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) := fun P' hP' hn => by
    have h := care_lyap_feedback _hR hP'
    rw [_hQC] at h
    exact isHurwitz_of_lyap_detectable _hR _hAC hP'.1 hn h
  have hS := hHur P hcare (quad_nonneg hpsd)
  -- the feedback trajectory of a gain
  have hloop : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ),
      IsPiecewiseContinuous 0 (fun t => G *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * G)) *ᵥ z)) ∧
      IsCTSolutionOn A B 0 (fun t => G *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * G)) *ᵥ z))
        (fun t => NormedSpace.exp ((t : ℝ) • (A + B * G)) *ᵥ z) ∧ NormedSpace.exp ((0 : ℝ) • (A + B
            * G)) *ᵥ z = z := fun G z =>
    ⟨isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const)),
      isCTSolutionOn_expm_feedback A B G z, by simp⟩
  -- every CARE solution is below `P`
  have hle : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      ∀ z, z ⬝ᵥ (P' *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro P' hP' z
    set K := -(R⁻¹ * Bᵀ * P)
    obtain ⟨hpc, hsol, hx0⟩ := hloop K z
    set x : ℝ → Fin n → ℝ := fun t => NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z with hxdef
    have hcost := (ihlqrCostCT_stateFeedback A B Q R hQ _hR K hS P
      (care_lyap_feedback _hR hcare)).2 z _ hsol hx0
    have hxT : Tendsto x atTop (𝓝 0) := expm_mulVec_tendsto_zero_of_isHurwitz hS z
    have hq0 : Tendsto (fun T => x T ⬝ᵥ (P' *ᵥ x T)) atTop (𝓝 0) := by
      have hc : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P' *ᵥ v) :=
        continuous_id.dotProduct ((continuous_const (y := P')).matrix_mulVec continuous_id)
      have h0 := (hc.tendsto 0).comp hxT
      rw [mulVec_zero, dotProduct_zero] at h0
      exact h0
    have hbound : ∀ T, 0 < T → z ⬝ᵥ (P' *ᵥ z) - x T ⬝ᵥ (P' *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) := by
      intro T hT
      have hsq := care_completion_of_squares A B Q R hQ _hR P' hP' T hT z x _ hpc hsol hx0
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (K *ᵥ x t - -(R⁻¹ * Bᵀ * P') *ᵥ x t) ⬝ᵥ
          (R *ᵥ (K *ᵥ x t - -(R⁻¹ * Bᵀ * P') *ᵥ x t)) :=
        intervalIntegral.integral_nonneg hT.le fun s _ => lqr_res_nonneg _hR _
      have h2 := integral_le_ihlqrCostCT (Q := Q) (R := R) x (fun t => K *ᵥ x t) hT.le
      rw [hcost, EReal.coe_le_coe_iff] at h2
      linarith
    have := le_of_tendsto (tendsto_const_nhds.sub hq0)
      ((eventually_gt_atTop 0).mono hbound)
    simpa using this
  -- `P` is below every stabilizing CARE solution
  have hge : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (P' *ᵥ z) := by
    intro P' hP' hS' z
    obtain ⟨hpc, hsol, hx0⟩ := hloop (-(R⁻¹ * Bᵀ * P')) z
    have hcost := (ihlqrCostCT_stateFeedback A B Q R hQ _hR _ hS' P'
      (care_lyap_feedback _hR hP')).2 z _ hsol hx0
    have h := sInf_le (show ihlqrCostCT Q R _ _ ∈ {c | ∃ (x : ℝ → Fin n → ℝ)
      (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
        c = ihlqrCostCT Q R x u} from ⟨_, _, hpc, hsol, hx0, rfl⟩)
    rw [← ihlqrValueCT, hV, hcost, EReal.coe_le_coe_iff] at h
    exact h
  refine ⟨hS, fun P' hP' hP'psd => eq_of_quad_eq hP'.1 hPs fun z =>
      le_antisymm (hle P' hP' z) (hge P' hP' (hHur P' hP' (quad_nonneg hP'psd)) z),
    fun P' hP' hS' => eq_of_quad_eq hP'.1 hPs fun z =>
      le_antisymm (hle P' hP' z) (hge P' hP' hS' z), ⟨fun hPd T hT => ?_, fun hobs => ?_⟩⟩
  · rw [observableOn_iff_rank A C hT, rank_eq_iff_mulVec]
    intro z hz
    by_contra hz0
    have hCk := (obsMatrix_mulVec_eq_zero_iff A C z).1 hz
    have hCt : ∀ t, 0 ≤ t → C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ z) = 0 := fun t ht =>
      (obs_expm_iff_pow A C (T := t + 1) (by linarith) z).2 hCk t ⟨ht, by linarith⟩
    obtain ⟨hpc, hsol, hx0⟩ := hloop 0 z
    have hA0 : A + B * (0 : Matrix (Fin m) (Fin n) ℝ) = A := by simp
    rw [hA0] at hpc hsol hx0
    have hcost : ihlqrCostCT Q R (fun t => NormedSpace.exp ((t : ℝ) • A) *ᵥ z)
        (fun t => (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ z)) ≤ ((0 :
            ℝ) : EReal) := by
      refine iSup_le fun T => EReal.coe_le_coe_iff.2 (le_of_eq ?_)
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      have ht0 : 0 ≤ t := by
        have := T.2; rw [uIcc_of_le this] at ht; exact ht.1
      simp only [zero_mulVec, mulVec_zero, dotProduct_zero, add_zero, _hQC, obsg_quad_gram,
        hCt t ht0]
    have h := sInf_le (show ihlqrCostCT Q R _ _ ∈ {c | ∃ (x : ℝ → Fin n → ℝ)
      (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
        c = ihlqrCostCT Q R x u} from ⟨_, _, hpc, hsol, hx0, rfl⟩)
    rw [← ihlqrValueCT, hV] at h
    have h1 := EReal.coe_le_coe_iff.1 (h.trans hcost)
    have h2 := hPd.dotProduct_mulVec_pos hz0
    simp only [star_trivial] at h2
    linarith
  · refine PosDef.of_dotProduct_mulVec_pos
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPs]) fun z hz0 => ?_
    simp only [star_trivial]
    by_contra hle0
    have hz : z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (not_lt.1 hle0) (quad_nonneg hpsd z)
    have hker : ∀ v, P *ᵥ v = 0 → C *ᵥ v = 0 ∧ P *ᵥ (A *ᵥ v) = 0 := by
      intro v hv
      have h := congrArg (· *ᵥ v) hcare.2
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add, sub_zero,
        zero_mulVec, _hQC] at h
      have h2 := congrArg (v ⬝ᵥ ·) h
      simp only [dotProduct_add, dotProduct_zero] at h2
      rw [obsg_dot_symm P hPs v, hv, dotProduct_zero, zero_add, mulVec_mulVec,
        obsg_quad_gram] at h2
      have hCv : C *ᵥ v = 0 := dotProduct_self_eq_zero.1 h2
      refine ⟨hCv, ?_⟩
      rw [hCv, mulVec_zero, add_zero] at h
      exact h
    have hpow : ∀ k : ℕ, P *ᵥ (A ^ k *ᵥ z) = 0 := by
      intro k
      induction k with
      | zero => simpa using (hpsd.dotProduct_mulVec_zero_iff (x := z)).1 (by simpa using hz)
      | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact (hker _ ih).2
    have hz0' : observabilityMatrix A C *ᵥ z = 0 :=
      (obsMatrix_mulVec_eq_zero_iff A C z).2 fun k => (hker _ (hpow k)).1
    exact hz0 ((rank_eq_iff_mulVec _).1 ((observableOn_iff_rank A C one_pos).1 (hobs 1 one_pos))
      z hz0')

/-- Helper (no book label, l22:cor:anyterminal): a real-indexed family of matrices, symmetric for
positive index, whose quadratic forms converge to those of a symmetric `P`, converges to `P`. -/
lemma tendsto_of_quad_tendsto_atTop {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hs : ∀ s, 0 < s → (X s)ᵀ = X s) (hP : Pᵀ = P)
    (h : ∀ z, Tendsto (fun s => z ⬝ᵥ (X s *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    Tendsto X atTop (𝓝 P) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [polar_entry P hP i j]
  refine ((((h _).sub (h _)).sub (h _)).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs'
  exact (polar_entry (X s) (hs s hs') i j).symm

/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable (`IsStabilizable`) and `(A, C)` detectable
(`IsDetectable`), and let `P` be the stabilizing solution of the CARE: `P` solves the CARE
(`IsCARESolution`) and `A + BK` is Hurwitz (`IsHurwitz`), `K = -R⁻¹BᵀP`. Let `Q_f ≥ 0` and, for
every `T`, let `P(·; T, Q_f)` (`Pq T`) solve the Riccati differential equation on `[t, T]`
(`IsRiccatiDESolution`) for every `t < T`, with `P(T; T, Q_f) = Q_f`. Then `P(t; T, Q_f) → P`
uniformly as `T - t → ∞`: for every `ε > 0` there is `L` with `|P(t; T, Q_f)ᵢⱼ - Pᵢⱼ| < ε` for all
entries whenever `t < T` and `T - t ≥ L`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 22.1. -/
@[blueprint "thm:riccatiDE-tendsto-of-terminal"
  (title := "Convergence of the Riccati differential equation from any terminal weight")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ be a stabilizing
    solution of the CARE: $P$ solves the CARE (\cref{def:isCARESolution}) and $A + BK$ is Hurwitz
    (\cref{def:stability-isHurwitz}), where $K = -R^{-1}B^{\mathsf{T}} P$. Let
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, and for every $T \in \mathbb{R}$
    let $P(\,\cdot\,;T,Q_f) : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati
    differential equation on $[t, T]$ (\cref{def:isRiccatiDESolution}) for every $t < T$, with
    $P(T;T,Q_f) = Q_f$. Then $P(t;T,Q_f) \to P$ as $T - t \to \infty$, uniformly: for every
    $\varepsilon > 0$ there is $L \in \mathbb{R}$ such that
    \[
    \bigl\lvert P(t;T,Q_f)_{ij} - P_{ij}\bigr\rvert < \varepsilon
    \]
    for all $i, j$ and all $t < T$ with $T - t \ge L$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~22.1.
  -/)
  (proof := /-- Write $\tau = T - t$. The Riccati equation has constant coefficients, so by
    uniqueness of its solutions $P(t;T,Q_f) = P(0;\tau,Q_f)$, a function of $\tau$ alone, and
    $z^{\mathsf{T}} P(0;\tau,Q_f)z$ is the least cost from $z$ over $[0, \tau]$ with terminal
    weight $Q_f$ (Theorem~22.1). Let $\Pi(\tau)$ be the solution at time $0$ with terminal value
    $0$ on $[0, \tau]$; it converges to a limit $P_0$
    (\cref{thm:exists-tendsto-riccatiDE-family}), and $P_0 = P$ because $P$ is a stabilizing
    CARE solution (\cref{thm:eq-of-isCARESolution-of-isHurwitz-of-tendsto-riccatiDE-family}).
    \emph{Lower bound.} Dropping the nonnegative terminal term lowers the cost of every input,
    so $z^{\mathsf{T}} P(0;\tau,Q_f)z \ge z^{\mathsf{T}}\Pi(\tau)z \to z^{\mathsf{T}} Pz$.
    \emph{Upper bound.} Under $u = Kx$ from $z$ the state at time $\tau$ is
    $e^{A_K\tau}z$, $A_K = A + BK$, and the completion of squares (Lemma~22.2) gives
    \[
    z^{\mathsf{T}} P(0;\tau,Q_f)z \le z^{\mathsf{T}}\bigl(P + e^{A_K^{\mathsf{T}}\tau}(Q_f -
    P)e^{A_K\tau}\bigr)z ,
    \]
    whose right side tends to $z^{\mathsf{T}} Pz$ since $A_K$ is Hurwitz. So
    $z^{\mathsf{T}} P(0;\tau,Q_f)z \to z^{\mathsf{T}} Pz$ for every $z$; by polarization every
    entry of $P(0;\tau,Q_f)$ converges to that of $P$ as $\tau \to \infty$, which is the uniform
    statement since $P(t;T,Q_f)$ depends only on $\tau$. -/)]
theorem riccatiDE_tendsto_of_terminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef)
    (Pq : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPq : ∀ T t, t < T → IsRiccatiDESolution A B Q R t T (Pq T) ∧ Pq T T = Qf) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ T t, t < T → L ≤ T - t → ∀ i j, |Pq T t i j - P i j| < ε := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hQs := transpose_eq_of_posSemidef hQ
  have hRs := transpose_eq_of_posSemidef _hR.posSemidef
  have hQfs := transpose_eq_of_posSemidef _hQf
  -- time invariance: `P(t; T, Q_f) = P(0; T - t, Q_f)`
  have hshift : ∀ T t, t < T → Pq T t = Pq (T - t) 0 := by
    intro T t htT
    have h1 := (_hPq T t htT).1.shift t
    rw [sub_self] at h1
    have h2 := _hPq (T - t) 0 (by linarith)
    have := riccatiDE_unique h1 h2.1 (by simp [(_hPq T t htT).2, h2.2]) 0 ⟨le_rfl, by linarith⟩
    simpa using this
  have hsymq : ∀ s, 0 < s → ∀ r ∈ Icc 0 s, (Pq s r)ᵀ = Pq s r := fun s hs =>
    riccatiDE_unique (riccatiDE_transpose hQs hRs (_hPq s 0 hs).1) (_hPq s 0 hs).1
      (by simp [(_hPq s 0 hs).2, hQfs])
  -- the zero-terminal family converges to `P`
  have hex : ∀ T : ℝ, ∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      0 < T → IsRiccatiDESolution A B Q R 0 T P' ∧ P' T = 0 := fun T => by
    by_cases hT : 0 < T
    · obtain ⟨P', hP'⟩ := exists_riccatiDE_solution A B Q 0 R hQ PosSemidef.zero _hR hT.le
      exact ⟨P', fun _ => hP'⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Pf hPf using hex
  have hc := riccatiDE_tendsto_care A B Q R hQ _hR _hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, -, -, -⟩ := hc
  obtain ⟨-, -, huniq, -⟩ := ihlqrCT_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC Pf hPf P0
    hlim
  obtain rfl : P = P0 := huniq P _hP _hPs
  have hqc : ∀ z : Fin n → ℝ, Continuous fun X : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (X *ᵥ z) :=
    fun z => continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  -- lower bound
  have hlow : ∀ s, 0 < s → ∀ z, z ⬝ᵥ (Pf s 0 *ᵥ z) ≤ z ⬝ᵥ (Pq s 0 *ᵥ z) := by
    intro s hs z
    obtain ⟨-, -, x, u, huc, hx, hx0, -, hopt⟩ := lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ _hQf
      _hR hs.le (_hPq s 0 hs).1 (hsymq s hs) (_hPq s 0 hs).2 (t := 0) ⟨le_rfl, hs.le⟩ z
    have := (riccati_family_facts hQ _hR hPf hs).2.2.1 z x u
      (isPiecewiseContinuous_of_continuous huc) hx hx0
    linarith [quad_nonneg _hQf (x s)]
  -- upper bound along the stabilizing feedback
  set K := -(R⁻¹ * Bᵀ * P)
  have hup : ∀ s, 0 < s → ∀ z, z ⬝ᵥ (Pq s 0 *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) -
      (NormedSpace.exp ((s : ℝ) • (A + B * K)) *ᵥ z) ⬝ᵥ (P *ᵥ (NormedSpace.exp ((s : ℝ) • (A + B *
          K)) *ᵥ z)) +
      (NormedSpace.exp ((s : ℝ) • (A + B * K)) *ᵥ z) ⬝ᵥ (Qf *ᵥ (NormedSpace.exp ((s : ℝ) • (A + B *
          K)) *ᵥ z)) := by
    intro s hs z
    have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (NormedSpace.exp ((t : ℝ) • (A + B * K)) *ᵥ z)
        :=
      isPiecewiseContinuous_of_continuous
        (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
    have hsol := isCTSolutionOn_expm_feedback A B K z
    have hx0 : NormedSpace.exp ((0 : ℝ) • (A + B * K)) *ᵥ z = z := by simp
    have hsq := (lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ _hQf _hR hs.le (_hPq s 0 hs).1
      (hsymq s hs) (_hPq s 0 hs).2 (t := 0) ⟨le_rfl, hs.le⟩ z).2.1 _ _ hpc hsol hx0
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..s, (K *ᵥ (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z) +
        (R⁻¹ * Bᵀ * Pq s r) *ᵥ (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z)) ⬝ᵥ (R *ᵥ (K *ᵥ
            (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z) +
        (R⁻¹ * Bᵀ * Pq s r) *ᵥ (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z))) :=
      intervalIntegral.integral_nonneg hs.le fun r _ => lqr_res_nonneg _hR _
    have hcs := care_completion_of_squares A B Q R hQ _hR P _hP s hs z _ _ hpc hsol hx0
    have h0 : ∫ r in (0 : ℝ)..s, (K *ᵥ (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z) - K *ᵥ
        (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z))
        ⬝ᵥ (R *ᵥ (K *ᵥ (NormedSpace.exp ((r : ℝ) • (A + B * K)) *ᵥ z) - K *ᵥ (NormedSpace.exp ((r :
            ℝ) • (A + B * K)) *ᵥ z))) = 0 := by
      simp
    rw [h0, add_zero] at hcs
    linarith
  have hupl : ∀ z, Tendsto (fun s => z ⬝ᵥ (P *ᵥ z) -
      (NormedSpace.exp ((s : ℝ) • (A + B * K)) *ᵥ z) ⬝ᵥ (P *ᵥ (NormedSpace.exp ((s : ℝ) • (A + B *
          K)) *ᵥ z)) +
      (NormedSpace.exp ((s : ℝ) • (A + B * K)) *ᵥ z) ⬝ᵥ (Qf *ᵥ (NormedSpace.exp ((s : ℝ) • (A + B *
          K)) *ᵥ z))) atTop
        (𝓝 (z ⬝ᵥ (P *ᵥ z))) := by
    intro z
    have hy := expm_mulVec_tendsto_zero_of_isHurwitz _hPs z
    have hc : ∀ M : Matrix (Fin n) (Fin n) ℝ, Continuous fun v : Fin n → ℝ => v ⬝ᵥ (M *ᵥ v) :=
      fun M => continuous_id.dotProduct ((continuous_const (y := M)).matrix_mulVec continuous_id)
    have h1 := ((hc P).tendsto 0).comp hy
    have h2 := ((hc Qf).tendsto 0).comp hy
    rw [mulVec_zero, dotProduct_zero] at h1 h2
    simpa using (tendsto_const_nhds (x := z ⬝ᵥ (P *ᵥ z))).sub h1 |>.add h2
  have hquad : ∀ z, Tendsto (fun s => z ⬝ᵥ (Pq s 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := fun z =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (((hqc z).tendsto P).comp hlim) (hupl z)
      ((eventually_gt_atTop 0).mono fun s hs => hlow s hs z)
      ((eventually_gt_atTop 0).mono fun s hs => hup s hs z)
  have hconv : Tendsto (fun s => Pq s 0) atTop (𝓝 P) :=
    tendsto_of_quad_tendsto_atTop (fun s hs => hsymq s hs 0 ⟨le_rfl, hs.le⟩) _hP.1 hquad
  intro ε hε
  have hall : ∀ᶠ s in atTop, ∀ i j, |Pq s 0 i j - P i j| < ε :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hconv i) j
      filter_upwards [Metric.tendsto_nhds.1 h ε hε] with s hs
      rwa [Real.dist_eq] at hs
  obtain ⟨L, hL⟩ := eventually_atTop.1 hall
  exact ⟨L, fun T t htT hLT i j => by rw [hshift T t htT]; exact hL _ hLT i j⟩

/-- The continuous-time LQR loop tolerates any diagonal input gain above one half. Let
`(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, and `R = diag(r₁, …, rₘ) > 0`. For
every `T > 0` let `P(·; T)` solve the Riccati differential equation on `[0, T]`
(`IsRiccatiDESolution`) with `P(T; T) = 0`, and let `P` be the limit of `P(0; T)` as `T → ∞`,
with gain `K = -R⁻¹BᵀP`. If `Γ = diag(γ₁, …, γₘ)` with every `γᵢ > ½`, then `A + BΓK` is
Hurwitz.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 22.3. -/
@[blueprint "thm:lqrCT-gain-margin"
  (title := "Gain margin of the LQR loop")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $Q = C^{\mathsf{T}} C$, and let
    $R = \operatorname{Diag}(r_1, \dots, r_m) > 0$. Let $(A, B)$ be stabilizable
    (\cref{def:isStabilizable}) and $(A, C)$ detectable (\cref{def:isDetectable}). For every
    $T > 0$ let $P_f(\,\cdot\,; T) : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati
    differential equation on $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P_f(T; T) = 0$, and
    let $P \in \mathbb{R}^{n\times n}$ be the limit of $P_f(0; T)$ as $T \to \infty$. Let
    $K = -R^{-1}B^{\mathsf{T}} P$. If $\Gamma = \operatorname{Diag}(\gamma_1, \dots, \gamma_m)$
    with $\gamma_i > \tfrac12$ for every $i$, then $A + B\Gamma K$ is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~22.3.
  -/)
  (proof := /-- By Theorem~22.2, $P = P^{\mathsf{T}} \ge 0$ solves the CARE
    (\cref{def:isCARESolution}). Every $r_i > 0$ and every $\gamma_i > 0$. Write
    $A_\Gamma = A + B\Gamma K = A - B\Gamma R^{-1}B^{\mathsf{T}} P$ and
    $K' = \Gamma K$. Diagonal matrices commute, so with the diagonal
    $W = \operatorname{Diag}(w_1, \dots, w_m)$, $w_i = r_i(2\gamma_i - 1)/\gamma_i^2 > 0$, one
    has $R^{-1}\Gamma W\Gamma R^{-1} = 2R^{-1}\Gamma - R^{-1}$, and the CARE
    $A^{\mathsf{T}} P + PA = PBR^{-1}B^{\mathsf{T}} P - C^{\mathsf{T}} C$ gives
    \[
    A_\Gamma^{\mathsf{T}} P + PA_\Gamma = -\bigl(C^{\mathsf{T}} C + K'^{\mathsf{T}} WK'\bigr) .
    \]
    Let $A_\Gamma v = \lambda v$ with $v \in \mathbb{C}^n$, $v \ne 0$, and multiply on the left
    by $v^*$ and on the right by $v$:
    \[
    2\operatorname{Re}(\lambda)\,v^*Pv = -\left\lVert Cv\right\rVert^2 - (K'v)^*W(K'v) .
    \]
    If $\operatorname{Re}\lambda \ge 0$ the left side is nonnegative, since $P \ge 0$, and the
    right side is nonpositive, so both vanish: $Cv = 0$ and, $W$ being positive definite,
    $K'v = 0$. Then $Av = A_\Gamma v = \lambda v$ with $Cv = 0$ and
    $\operatorname{Re}\lambda \ge 0$, which detectability forbids. Hence $A_\Gamma$ is
    Hurwitz. -/)]
theorem lqrCT_gain_margin {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin m → ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : (diagonal r).PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B)
    (_hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q (diagonal r) 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (γ : Fin m → ℝ) (_hγ : ∀ i, 1 / 2 < γ i) :
    IsHurwitz (A + B * diagonal γ * -((diagonal r)⁻¹ * Bᵀ * P)) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hc := riccatiDE_tendsto_care A B Q (diagonal r) hQ _hR _hAB Pf _hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, hpsd, hcare, -, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hlim
  have hr : ∀ i, 0 < r i := Matrix.posDef_diagonal_iff.1 _hR
  have hγ0 : ∀ i, 0 < γ i := fun i => by linarith [_hγ i]
  set g : Fin m → ℝ := fun i => (r i)⁻¹ with hg
  have hG : (diagonal r)⁻¹ = diagonal g := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [hg, inv_mul_cancel₀ (hr i).ne']
  set w : Fin m → ℝ := fun i => r i * (2 * γ i - 1) / γ i ^ 2 with hw
  have hwpos : (diagonal w).PosDef := Matrix.posDef_diagonal_iff.2 fun i => by
    have := _hγ i
    exact div_pos (mul_pos (hr i) (by linarith)) (pow_pos (hγ0 i) 2)
  have hcare2 := hcare.2
  rw [hG] at hcare2 ⊢
  set G := diagonal g
  set Γ := diagonal γ
  have hPs : Pᵀ = P := hcare.1
  have hD : G * Γ * diagonal w * Γ * G = -(G - G * Γ - Γ * G) := by
    simp only [G, Γ, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have := (hr i).ne'; have := (hγ0 i).ne'
      simp only [Matrix.neg_apply, Matrix.sub_apply, diagonal_apply_eq, hg, hw]
      field_simp
      ring
    · simp [diagonal_apply_ne _ hij]
  set K' := Γ * -(G * Bᵀ * P) with hK'
  have hK't : K'ᵀ = -(P * B * G * Γ) := by
    simp only [hK', G, Γ, transpose_mul, transpose_neg, diagonal_transpose, hPs,
      transpose_transpose, Matrix.mul_neg, Matrix.mul_assoc]
  have hKRK : K'ᵀ * diagonal w * K' = P * B * (G * Γ * diagonal w * Γ * G) * Bᵀ * P := by
    rw [hK't, hK']
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hQe : Cᵀ * C = -(Aᵀ * P + P * A - P * B * G * Bᵀ * P) := by
    rw [← _hQC]; exact eq_neg_of_add_eq_zero_right hcare2
  have hL : (A + B * K')ᵀ * P + P * (A + B * K') = -(Cᵀ * C + K'ᵀ * diagonal w * K') := by
    rw [hKRK, hD, hQe, transpose_add, transpose_mul, hK't, hK']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [Matrix.mul_assoc B]
  exact isHurwitz_of_lyap_detectable hwpos _hAC hPs (quad_nonneg hpsd) hL

/-- Helper (no book label, l22:thm:kleinman): for symmetric `P` and `K = -R⁻¹BᵀP`:
`Kᵀ = -PBR⁻¹`, `BᵀP = -RK`, `PB = -KᵀR`, `R⁻¹(RX) = X`. -/
lemma lqr_gain_facts {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P) :
    (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) ∧ Bᵀ * P = -(R * -(R⁻¹ * Bᵀ * P)) ∧
      P * B = -((-(R⁻¹ * Bᵀ * P))ᵀ * R) ∧ ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ),
        R⁻¹ * (R * X) = X := by
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hGs : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hGR : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hRG : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hKt : (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) := by
    rw [transpose_neg, transpose_mul, transpose_mul, hPs, hGs, transpose_transpose,
      Matrix.mul_assoc]
  refine ⟨hKt, ?_, ?_, fun X => by rw [← Matrix.mul_assoc, hGR, Matrix.one_mul]⟩
  · rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRG, Matrix.one_mul]
  · rw [hKt, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hGR, Matrix.mul_one]

/-- Helper (no book label, l22:thm:kleinman): for a CARE solution `P` with gain
`K = -R⁻¹BᵀP` and any gain `K'`:
`(A + BK')ᵀP + P(A + BK') = -(Q + K'ᵀRK') + (K' - K)ᵀR(K' - K)`. -/
lemma care_lyap_any_gain {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsCARESolution A B Q R P)
    (K' : Matrix (Fin m) (Fin n) ℝ) :
    (A + B * K')ᵀ * P + P * (A + B * K') =
      -(Q + K'ᵀ * R * K') + (K' - -(R⁻¹ * Bᵀ * P))ᵀ * R * (K' - -(R⁻¹ * Bᵀ * P)) := by
  obtain ⟨-, hBP, hPB, hRRK⟩ := lqr_gain_facts (B := B) hR hP.1
  set K := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(Kᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  have hQ : Q = -(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P) := eq_neg_of_add_eq_zero_right hP.2
  rw [hQ, transpose_add, transpose_mul, transpose_sub]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc, hBP, hPB', hRRK, neg_neg]
  abel

/-- Helper (no book label, l22:thm:kleinman): a symmetric `P` solving the Lyapunov equation of its
own gain `K = -R⁻¹BᵀP` solves the CARE. -/
lemma care_of_lyap_feedback {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P)
    (h : (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P))) : IsCARESolution A B Q R P := by
  obtain ⟨-, hBP, hPB, hRRK⟩ := lqr_gain_facts (B := B) hR hPs
  set K := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(Kᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  refine ⟨hPs, ?_⟩
  have e : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q =
      ((A + B * K)ᵀ * P + P * (A + B * K)) + (Q + Kᵀ * R * K) := by
    rw [transpose_add, transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hBP, hPB', hRRK, neg_neg]
    abel
  rw [e, h, neg_add_cancel]

/-- Helper (no book label, l22:thm:kleinman): for Hurwitz `F` and `W ≥ 0`, a solution of
`FᵀX + XF = -W` is positive semidefinite. -/
lemma posSemidef_of_lyap {F X W : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F)
    (hW : W.PosSemidef) (h : Fᵀ * X + X * F = -W) : X.PosSemidef := by
  have hF0 : F + (0 : Matrix (Fin n) (Fin 1) ℝ) * (0 : Matrix (Fin 1) (Fin n) ℝ) = F := by simp
  refine (ihlqrCostCT_stateFeedback F 0 W 1 hW PosDef.one 0 (by rw [hF0]; exact hF) X
    (by rw [hF0, h]; simp)).1

/-- Helper (no book label, l22:thm:kleinman): if `(A + BK)ᵀP + P(A + BK) = -(CᵀC + KᵀRK + N)`
with `P = Pᵀ ≥ 0`, `N ≥ 0`, `R > 0` and `(A, C)` detectable, then `A + BK` is Hurwitz. -/
lemma isHurwitz_of_lyap_detectable_add {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P N : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hAC : IsDetectable A C) (hPs : Pᵀ = P) (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v))
    (hN : ∀ v, 0 ≤ v ⬝ᵥ (N *ᵥ v))
    (hL : (A + B * K)ᵀ * P + P * (A + B * K) = -(Cᵀ * C + Kᵀ * R * K + N)) :
    IsHurwitz (A + B * K) := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  by_contra hre
  push Not at hre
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
  have hq : ∀ v, 2 * (v ⬝ᵥ (P *ᵥ (F *ᵥ v))) =
      -((C *ᵥ v) ⬝ᵥ (C *ᵥ v) + (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) + v ⬝ᵥ (N *ᵥ v)) := fun v => by
    rw [← obsg_quad_lyap F P hPs v, hL, neg_mulVec, dotProduct_neg, add_mulVec, add_mulVec,
      dotProduct_add, dotProduct_add, obsg_quad_gram, lqr_bil]
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqb
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hna := hN a
  have hnb := hN b
  have hprod : 0 ≤ μ.re * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg hre (add_nonneg (hPn a) (hPn b))
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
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
  exact (pbh_detectable A C).2.1 hAC ⟨η, μ, hη0, hAη, hre, hCη⟩

/-- Helper (no book label, l22:thm:kleinman): one policy-iteration step. If `Pⱼ = Pⱼᵀ` solves
the Lyapunov equation of `Kⱼ` and `Kⱼ₊₁ = -R⁻¹BᵀPⱼ`, then for `Fⱼ₊₁ = A + BKⱼ₊₁`:
`Fⱼ₊₁ᵀPⱼ + PⱼFⱼ₊₁ = -(Q + Kⱼ₊₁ᵀRKⱼ₊₁ + (Kⱼ - Kⱼ₊₁)ᵀR(Kⱼ - Kⱼ₊₁))`. -/
lemma kleinman_step {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P)
    (h : (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K)) :
    (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P) +
        (K - -(R⁻¹ * Bᵀ * P))ᵀ * R * (K - -(R⁻¹ * Bᵀ * P))) := by
  obtain ⟨-, hBP, hPB, -⟩ := lqr_gain_facts (B := B) hR hPs
  set K' := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(K'ᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  have hQ : Q = -((A + B * K)ᵀ * P + P * (A + B * K)) - Kᵀ * R * K := by
    rw [h]; abel
  rw [hQ]
  simp only [transpose_add, transpose_mul, transpose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc, hBP, hPB']
  abel

/-- `l22:thm:kleinman` Policy iteration: `(A, B)` stabilizable, `(A, C)` detectable, `Q = CᵀC`,
`P` the stabilizing CARE solution, `K₀` with `A + BK₀` Hurwitz; `P_j` solves
`(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and `K_{j+1} = -R⁻¹BᵀP_j`. Then for every `j`:
(i) `A + BK_{j+1}` is Hurwitz, so the iteration is well defined; (ii) `P ≤ P_{j+1} ≤ P_j`;
(iii) `P_j → P`, `K_j → K = -R⁻¹BᵀP`.
DECISION: the sequences are hypotheses (`K₀ = K₀`, the Lyapunov equation for each `j`, the gain
update); "well defined" is stated: for every `j` the Lyapunov equation has exactly one solution. -/
private theorem kleinman_policy_iteration {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_hK0 : IsHurwitz (A + B * Kj 0))
    (_hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (_hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    (∀ j, IsHurwitz (A + B * Kj (j + 1))) ∧
    (∀ j, ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A + B * Kj j)ᵀ * X + X * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j)) ∧
    (∀ j, (Pj (j + 1) - P).PosSemidef ∧ (Pj j - Pj (j + 1)).PosSemidef) ∧
    Tendsto Pj atTop (𝓝 P) ∧ Tendsto Kj atTop (𝓝 (-(R⁻¹ * Bᵀ * P))) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ
  have hW : ∀ K : Matrix (Fin m) (Fin n) ℝ, (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := fun K =>
    transpose_eq_of_posSemidef (feedbackWeight_posSemidef hQ _hR K)
  have hsub : ∀ F X Y : Matrix (Fin n) (Fin n) ℝ,
      Fᵀ * (X - Y) + (X - Y) * F = (Fᵀ * X + X * F) - (Fᵀ * Y + Y * F) := fun F X Y => by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hD : ∀ D : Matrix (Fin m) (Fin n) ℝ, ∀ v, 0 ≤ v ⬝ᵥ ((Dᵀ * R * D) *ᵥ v) := fun D v => by
    rw [← lqr_bil]; exact lqr_res_nonneg _hR _
  -- every closed loop is Hurwitz
  have hHj : ∀ j, IsHurwitz (A + B * Kj j) := by
    intro j
    induction j with
    | zero => exact _hK0
    | succ j ih =>
      have hPs : (Pj j)ᵀ = Pj j := lyap_transpose_eq ih (hW _) (_hPj j)
      have hpsd := posSemidef_of_lyap ih (feedbackWeight_posSemidef hQ _hR _) (_hPj j)
      have hs := kleinman_step _hR hPs (_hPj j)
      rw [← _hKj j, _hQC] at hs
      rw [_hKj j]
      rw [_hKj j] at hs
      exact isHurwitz_of_lyap_detectable_add _hR _hAC hPs (quad_nonneg hpsd) (hD _) hs
  have hPs : ∀ j, (Pj j)ᵀ = Pj j := fun j => lyap_transpose_eq (hHj j) (hW _) (_hPj j)
  have hP : Pᵀ = P := _hP.1
  -- `Pⱼ₊₁ ≤ Pⱼ`
  have hdec : ∀ j, (Pj j - Pj (j + 1)).PosSemidef := by
    intro j
    have hs := kleinman_step _hR (hPs j) (_hPj j)
    rw [← _hKj j] at hs
    have h1 := _hPj (j + 1)
    refine posSemidef_of_lyap (hHj (j + 1)) (W := (Kj j - Kj (j + 1))ᵀ * R * (Kj j - Kj (j + 1)))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hs, h1]
    abel
  -- `P ≤ Pⱼ`
  have hge : ∀ j, (Pj j - P).PosSemidef := by
    intro j
    have hs := care_lyap_any_gain _hR _hP (Kj j)
    refine posSemidef_of_lyap (hHj j)
      (W := (Kj j - -(R⁻¹ * Bᵀ * P))ᵀ * R * (Kj j - -(R⁻¹ * Bᵀ * P)))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hs, _hPj j]
    abel
  have hquad : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ}, (X - Y).PosSemidef →
      ∀ z, z ⬝ᵥ (Y *ᵥ z) ≤ z ⬝ᵥ (X *ᵥ z) := fun h z => by
    have := quad_nonneg h z
    rw [sub_mulVec, dotProduct_sub] at this
    linarith
  -- the quadratic forms decrease and are bounded below by those of `P`
  have hanti : ∀ z, Antitone fun j => z ⬝ᵥ (Pj j *ᵥ z) := fun z =>
    antitone_nat_of_succ_le fun j => hquad (hdec j) z
  have hlimq : ∀ z, Tendsto (fun j => z ⬝ᵥ (Pj j *ᵥ z)) atTop (𝓝 (⨅ j, z ⬝ᵥ (Pj j *ᵥ z))) :=
    fun z => tendsto_atTop_ciInf (hanti z) ⟨z ⬝ᵥ (P *ᵥ z), by
      rintro _ ⟨j, rfl⟩; exact hquad (hge j) z⟩
  obtain ⟨Pinf, hlim⟩ := exists_tendsto_of_quad hPs fun z => ⟨_, hlimq z⟩
  have hPinfs : Pinfᵀ = Pinf := by
    have h1 : Tendsto (fun j => (Pj j)ᵀ) atTop (𝓝 Pinfᵀ) :=
      ((continuous_id.matrix_transpose).tendsto Pinf).comp hlim
    simp only [hPs] at h1
    exact tendsto_nhds_unique h1 hlim
  have hqc : ∀ z : Fin n → ℝ, Continuous fun X : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (X *ᵥ z) :=
    fun z => continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hge_inf : ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (Pinf *ᵥ z) := fun z =>
    ge_of_tendsto (((hqc z).tendsto Pinf).comp hlim) (Eventually.of_forall fun j => hquad (hge j) z)
  -- the limit solves the Lyapunov equation of its own gain, hence the CARE
  set Kinf := -(R⁻¹ * Bᵀ * Pinf)
  have hKlim : Tendsto (fun j => Kj (j + 1)) atTop (𝓝 Kinf) := by
    have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -(R⁻¹ * Bᵀ * X) :=
      ((continuous_const (y := R⁻¹ * Bᵀ)).matrix_mul continuous_id).neg
    refine ((hc.tendsto Pinf).comp hlim).congr fun j => ?_
    rw [_hKj j]; rfl
  have h1 : Continuous fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      A + B * q.1 := continuous_const.add (continuous_const.matrix_mul continuous_fst)
  set Φ : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun q => (A + B * q.1)ᵀ * q.2 + q.2 * (A + B * q.1) + (Q + q.1ᵀ * R * q.1) with hΦdef
  have hΦ : Continuous Φ :=
    ((h1.matrix_transpose.matrix_mul continuous_snd).add (continuous_snd.matrix_mul h1)).add
      (continuous_const.add
        ((continuous_fst.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_fst))
  have hpair : Tendsto (fun j => (Kj (j + 1), Pj (j + 1))) atTop (𝓝 (Kinf, Pinf)) :=
    hKlim.prodMk_nhds (hlim.comp (tendsto_add_atTop_nat 1))
  have hzero : (A + B * Kinf)ᵀ * Pinf + Pinf * (A + B * Kinf) + (Q + Kinfᵀ * R * Kinf) = 0 := by
    have hT : Tendsto (fun j => Φ (Kj (j + 1), Pj (j + 1))) atTop (𝓝 (Φ (Kinf, Pinf))) :=
      (hΦ.tendsto (Kinf, Pinf)).comp hpair
    have hv : ∀ j, Φ (Kj (j + 1), Pj (j + 1)) = 0 := fun j => by
      simp only [hΦdef]; rw [_hPj (j + 1), neg_add_cancel]
    simp only [hv] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  have hcare : IsCARESolution A B Q R Pinf :=
    care_of_lyap_feedback _hR hPinfs (eq_neg_of_add_eq_zero_left hzero)
  -- `Pinf ≤ P`, using that `P` is stabilizing
  have hle_inf : (P - Pinf).PosSemidef := by
    have hs := care_lyap_any_gain _hR hcare (-(R⁻¹ * Bᵀ * P))
    have hown := care_lyap_feedback _hR _hP
    refine posSemidef_of_lyap _hPs
      (W := (-(R⁻¹ * Bᵀ * P) - Kinf)ᵀ * R * (-(R⁻¹ * Bᵀ * P) - Kinf))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hown, hs]
    abel
  have hPeq : Pinf = P := eq_of_quad_eq hPinfs hP fun z =>
    le_antisymm (hquad hle_inf z) (hge_inf z)
  subst hPeq
  refine ⟨fun j => hHj (j + 1), fun j => ⟨Pj j, _hPj j, fun X hX => ?_⟩, fun j => ⟨hge (j + 1),
    hdec j⟩, hlim, (tendsto_add_atTop_iff_nat 1).1 hKlim⟩
  have h0 := eq_zero_of_lyap_hom (hHj j) (X := X - Pj j) (by rw [hsub, hX, _hPj j, sub_self])
  exact sub_eq_zero.1 h0

end S36

/-! ## From `LinearSystemsBook/Ch22.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics
open scoped Matrix
variable {n m p : ℕ}
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l22:pro:euler` For symmetric `P`, let `P⁻` be one step of the Riccati recursion of
l20:thm:riccati with `A_h = I + hA`, `B_h = hB`, `Q_h = hQ`, `R_h = hR`. Then
`(P⁻ - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)` with `E(h)` bounded as `h → 0`.
DECISION: `P⁻` is the approved `riccatiStep (1 + hA) (hB) (hQ) (hR) P`; `E(h)` is defined by the
displayed identity, so the claim is its boundedness: entrywise `|E(h)ᵢⱼ| ≤ C` for all
`0 < h < δ`, some `C` and `δ > 0` (as `h → 0⁺`, the Euler step size). -/
private theorem euler (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    let Pminus : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      h⁻¹ • (h⁻¹ • (Pminus h - P) - (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P))
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ →
      h⁻¹ • (Pminus h - P) = Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + h • E h ∧
      ∀ i j, |E h i j| ≤ C :=
  LinearSystems.riccatiStep_euler A B Q R _hQ _hR P _hP

/-- `l22:lem:square` Let `P : [t₁, T] → ℝ^{n×n}` be continuously differentiable, symmetric, and
solve the Riccati differential equation on `[t₁, T]` with `P(T) = Q_f`. Then for every piecewise
continuous `u` and the trajectory from `x(t₁) = z`,
`∫_{t₁}^T (xᵀQx + uᵀRu) dt + x(T)ᵀQ_f x(T) = zᵀP(t₁)z + ∫_{t₁}^T (u + R⁻¹BᵀPx)ᵀR(u + R⁻¹BᵀPx) dt`.
DECISION: `t₁ ≤ T`; "continuously differentiable and satisfies the equation" is the
`IsRiccatiDESolution` (continuity plus the derivative on `[t₁, T]`); symmetry on `[t₁, T]`. -/
private theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (t₁ T : ℝ) (_hT : t₁ ≤ T)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (_hP : IsRiccatiDESolution A B Q R t₁ T P)
    (_hsym : ∀ t ∈ Set.Icc t₁ T, (P t)ᵀ = P t) (_hPT : P T = Qf)
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (_hu : IsPiecewiseContinuous t₁ u)
    (_hx : IsCTSolutionOn A B t₁ u x) (_hx₀ : x t₁ = z) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t₁ *ᵥ z) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) :=
  LinearSystems.riccatiDE_completion_of_squares A B Q Qf R _hQ _hQf _hR t₁ T _hT P _hP _hsym _hPT z
    x u _hu _hx _hx₀

/-- `l22:thm:finite` The Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP`,
`P(T) = Q_f`, has a unique solution on `[0, T]`, symmetric and positive semidefinite for every `t`.
The optimal input, unique up to its values at finitely many points, is `u(t) = K(t)x(t)`,
`K(t) = -R⁻¹BᵀP(t)`; `J⋆ = x₀ᵀP(0)x₀`, and the least cost-to-go from `z` at `t` is `zᵀP(t)z`.
DECISION: `T > 0` (the horizon of §22.1); uniqueness is equality on `[0, T]`; "the optimal input"
is the standing reading: an optimal trajectory from `x₀` with `u(t) = K(t)x(t)` on `[0, T]` exists,
and every optimal one agrees with `K(t)x(t)` on `[0, T]` outside a finite set; the minimum cost is
the `lqrValueCT`. -/
private theorem finite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (T : ℝ) (_hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf ∧
      (∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P' → P' T = Qf →
        ∀ t ∈ Set.Icc 0 T, P' t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).PosSemidef) ∧
      (∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀) ∧
      (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x → x 0 = x₀ →
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀ →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ S → u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
      lqrValueCT A B Q Qf R T 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z, lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) :=
  LinearSystems.lqrValueCT_riccatiDE A B Q Qf R _hQ _hQf _hR T _hT x₀

/-- `l22:def:infinite` For `ẋ = Ax + Bu`, `x(0) = x₀`, `Q ≥ 0`, `R > 0` and piecewise-continuous
`u` on `[0, ∞)`, `J(u) = ∫_0^∞ (xᵀQx + uᵀRu) dt`; `V(z) = inf_u J(u)` subject to `x(0) = z`; the
CARE is `AᵀP + PA - PBR⁻¹BᵀP + Q = 0` in `P = Pᵀ`, with gain `K = -R⁻¹BᵀP` and closed-loop matrix
`A + BK`.
DECISION: the `ihlqrCostCT` (stated: the supremum of `∫_0^T`, the integral's value when
`t ↦ xᵀQx + uᵀRu` is integrable on `[0, ∞)`, and `⊤` when it is not), `ihlqrValueCT` and
`IsCARESolution`, as their unfoldings; gain and closed-loop matrix are names. -/
private theorem infinite_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), ihlqrCostCT Q R x u =
      ⨆ T : Set.Ici (0 : ℝ),
        (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      (MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) →
        ihlqrCostCT Q R x u =
          (((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
      (¬ MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
          (Set.Ici 0) → ihlqrCostCT Q R x u = ⊤)) ∧
    (∀ z, ihlqrValueCT A B Q R z =
      sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ,
      IsCARESolution A B Q R P ↔ Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 :=
  LinearSystems.ihlqrCT_problem_spec A B Q R _hQ _hR

/-- `l22:pro:finitecost` Let `A + BK` be Hurwitz and `P_K` solve
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. Then `P_K = P_Kᵀ ≥ 0` and `u = Kx` has cost
`J = x₀ᵀP_Kx₀`.
DECISION: `P_K` is any solution (unique for Hurwitz `A + BK`, Ch. 12); the cost is that of every
trajectory of `u = Kx` from `x₀`; the consequence is `finitecost_stabilizable`. -/
private theorem finitecost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (_hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (_hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) :
    PK.PosSemidef ∧
    ∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ), IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x →
      x 0 = x₀ → ihlqrCostCT Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) :=
  LinearSystems.ihlqrCostCT_stateFeedback A B Q R _hQ _hR K _hK PK _hPK

/-- `l22:pro:finitecost` (part: consequence) If `(A, B)` is stabilizable then `V(z) < ∞` for every
`z`. -/
private theorem finitecost_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B) :
    ∀ z : Fin n → ℝ, ihlqrValueCT A B Q R z < ⊤ :=
  LinearSystems.ihlqrValueCT_lt_top_of_stabilizable A B Q R _hQ _hR _hAB

/-- `l22:lem:aresquare` Let `P = Pᵀ` solve the CARE and `K = -R⁻¹BᵀP`. For every `T > 0`, every
piecewise continuous `u` on `[0, T]` and the trajectory from `x(0) = z`,
`∫_0^T (xᵀQx + uᵀRu) dt = zᵀPz - x(T)ᵀPx(T) + ∫_0^T (u - Kx)ᵀR(u - Kx) dt`. -/
private theorem aresquare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsCARESolution A B Q R P) :
    let K := -(R⁻¹ * Bᵀ * P)
    ∀ (T : ℝ), 0 < T → ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) +
          ∫ t in (0 : ℝ)..T, (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) :=
  LinearSystems.care_completion_of_squares A B Q R _hQ _hR P _hP

/-- `l22:thm:care` Let `(A, B)` be stabilizable; for `T > 0` let `P(·; T)` solve the Riccati
differential equation on `[0, T]` with `P(T; T) = 0`, and `Π(T) = P(0; T)`, so that `zᵀΠ(T)z` is
the least cost over `[0, T]` from `z` with no terminal cost. (i) `0 ≤ Π(T₁) ≤ Π(T₂) ≤ P_K` for
`0 < T₁ ≤ T₂` and every `K` with `A + BK` Hurwitz, and `Π(T) → P = Pᵀ ≥ 0`; (ii) `P` solves the
CARE; (iii) `V(z) = zᵀPz`, and `u = Kx`, `K = -R⁻¹BᵀP`, is the unique optimal input (up to its
values at isolated points).
DECISION: the family `P(·; T)` is a hypothesis (it exists and is unique by l22:thm:finite);
"the least cost" is the `lqrValueCT` with `Q_f = 0` (a stated conjunct); `P_K` is any
solution of the Lyapunov equation of l22:pro:finitecost; the limit is `T → ∞` in the matrix
topology; uniqueness "up to isolated points" is: every optimal input agrees with `Kx` on each
`[0, T']` outside a finite set. -/
private theorem care (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) :
    let PiT : ℝ → Matrix (Fin n) (Fin n) ℝ := fun T => Pf T 0
    (∀ T, 0 < T → ∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (PiT T *ᵥ z)) ∧
    (∀ T, 0 < T → (PiT T).PosSemidef) ∧
    (∀ T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → (PiT T₂ - PiT T₁).PosSemidef) ∧
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (PK : Matrix (Fin n) (Fin n) ℝ), IsHurwitz (A + B * K) →
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) →
      ∀ T, 0 < T → (PK - PiT T).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto PiT atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsCARESolution A B Q R P ∧
      (∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x →
          x 0 = z →
          ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ihlqrValueCT A B Q R z) ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
          IsCTSolutionOn A B 0 u x → x 0 = z → ihlqrCostCT Q R x u = ihlqrValueCT A B Q R z →
          ∀ T', ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t :=
  LinearSystems.riccatiDE_tendsto_care A B Q R _hQ _hR _hAB Pf _hPf

/-- `l22:thm:stability` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
limit of l22:thm:care and `K = -R⁻¹BᵀP`. (i) `A + BK` is Hurwitz; (ii) `P` is the only positive
semidefinite solution of the CARE and the only stabilizing one; (iii) `P > 0` iff `(A, C)` is
observable.
DECISION: "the limit of l22:thm:care" is the hypothesis `P(0; T) → P` for a family as there;
"stabilizing" is: the gain's closed-loop matrix is Hurwitz; "observable" is
`∀ T > 0, ObservableOn A C T`. -/
private theorem stability {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → P' = P) ∧
    (P.PosDef ↔ ∀ T, 0 < T → ObservableOn A C T) :=
  LinearSystems.ihlqrCT_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC Pf _hPf P _hP

/-- `l22:cor:anyterminal` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, and `P` the
stabilizing solution of the CARE. For `Q_f = Q_fᵀ ≥ 0` and `t < T` let `P(t; T, Q_f)` solve the
Riccati differential equation with `P(T; T, Q_f) = Q_f`. Then `P(t; T, Q_f) → P` as
`T - t → ∞`.
DECISION: the family `P(·; T, Q_f)` is a hypothesis (solution on `[t, T]` for every `t < T`);
"the stabilizing solution" is a CARE solution whose gain's closed loop is Hurwitz; the limit
`T - t → ∞` is uniform in `(t, T)`: for every `ε > 0` some `L` with entrywise error `< ε` whenever
`T - t ≥ L`. -/
private theorem anyterminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef)
    (Pq : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPq : ∀ T t, t < T → IsRiccatiDESolution A B Q R t T (Pq T) ∧ Pq T T = Qf) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ T t, t < T → L ≤ T - t → ∀ i j, |Pq T t i j - P i j| < ε :=
  LinearSystems.riccatiDE_tendsto_of_terminal A B Q R C _hR _hQC _hAB _hAC P _hP _hPs Qf _hQf Pq
    _hPq

/-- `l22:pro:margin` Under the hypotheses of l22:thm:stability with `R = diag(r₁, …, rₘ)` and
`K = -R⁻¹BᵀP`: if `Γ = diag(γ₁, …, γₘ)` with every `γᵢ > ½`, then `A + BΓK` is Hurwitz.
DECISION: `R = diagonal r` (positive definite, so every `rᵢ > 0`); `P` is the limit of
l22:thm:care, as in `stability`. -/
private theorem margin {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin m → ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : (diagonal r).PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B)
    (_hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q (diagonal r) 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (γ : Fin m → ℝ) (_hγ : ∀ i, 1 / 2 < γ i) :
    IsHurwitz (A + B * diagonal γ * -((diagonal r)⁻¹ * Bᵀ * P)) :=
  LinearSystems.lqrCT_gain_margin A B Q r C _hR _hQC _hAB _hAC Pf _hPf P _hP γ _hγ

/-- `l22:thm:kleinman` Policy iteration: `(A, B)` stabilizable, `(A, C)` detectable, `Q = CᵀC`,
`P` the stabilizing CARE solution, `K₀` with `A + BK₀` Hurwitz; `P_j` solves
`(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and `K_{j+1} = -R⁻¹BᵀP_j`. Then for every `j`:
(i) `A + BK_{j+1}` is Hurwitz, so the iteration is well defined; (ii) `P ≤ P_{j+1} ≤ P_j`;
(iii) `P_j → P`, `K_j → K = -R⁻¹BᵀP`.
DECISION: the sequences are hypotheses (`K₀ = K₀`, the Lyapunov equation for each `j`, the gain
update); "well defined" is stated: for every `j` the Lyapunov equation has exactly one solution. -/
private theorem kleinman {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_hK0 : IsHurwitz (A + B * Kj 0))
    (_hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (_hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    (∀ j, IsHurwitz (A + B * Kj (j + 1))) ∧
    (∀ j, ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A + B * Kj j)ᵀ * X + X * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j)) ∧
    (∀ j, (Pj (j + 1) - P).PosSemidef ∧ (Pj j - Pj (j + 1)).PosSemidef) ∧
    Tendsto Pj atTop (𝓝 P) ∧ Tendsto Kj atTop (𝓝 (-(R⁻¹ * Bᵀ * P))) :=
  LinearSystems.kleinman_policy_iteration A B Q R C _hR _hQC _hAB _hAC P _hP _hPs Kj Pj _hK0 _hPj
    _hKj

end SChap

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 22 results, one theorem per part (the Euler step of the Riccati recursion,
the Riccati differential equation, the finite-horizon continuous-time LQR problem)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it.

* Proposition 22.1 (George's `riccatiStep_euler`, wrapped by `euler`): the identity
  `(P⁻ - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)` holds by the definition of `E(h)` (George's
  DECISION: `E(h)` is defined by the displayed identity), so the content is the boundedness of
  `E(h)`, the one theorem below.
* Lemma 22.1 (`riccatiDE_completion_of_squares`, wrapped by `square`) has a single conclusion
  and is tagged itself.
* Theorem 22.1 (George's `lqrValueCT_riccatiDE`, wrapped by `finite`): existence and uniqueness
  are George's helpers `exists_riccatiDE_solution` and `riccatiDE_unique`, which state them at
  least as generally and are tagged themselves. The remaining parts are stated for every solution
  `P` of the Riccati differential equation on `[0, T]` with `P(T) = Q_f` (by uniqueness, the
  bundle's `P`). The part `J⋆ = x₀ᵀP(0)x₀` is the value part at `t = 0`, `z = x₀`.

Conventions: the standing hypotheses are `Q, Q_f ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which
include symmetry) and `T > 0`; inputs are piecewise continuous from the initial time
(`IsPiecewiseContinuous`) and trajectories are classical solutions on `[t₀, ∞)`
(`IsCTSolutionOn`), of which only `[t₀, T]` enters the cost; the least cost-to-go is
`lqrValueCT`. -/

/-! ### The Euler step of the Riccati recursion (Proposition 22.1) -/

-- The Euler step of the Riccati recursion: the remainder E(h) stays bounded
/-- Let `P` be symmetric and let `P⁻(h)` be one step of the Riccati recursion (`riccatiStep`)
with `A_h = I + hA`, `B_h = hB`, `Q_h = hQ`, `R_h = hR`. The remainder `E(h)`, defined by
`(P⁻(h) - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)`, stays bounded as `h → 0⁺`: there are `C` and
`δ > 0` with `|E(h)ᵢⱼ| ≤ C` for all `0 < h < δ` and all entries.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 22.1. -/
@[blueprint "thm:riccatiStep-euler-remainder-bounded"
  (title := "Euler discretization of the Riccati recursion")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $P = P^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. For
    $h \in \mathbb{R}$ let $P^-(h)$ be one step of the Riccati recursion
    (\cref{def:riccatiStep}) applied to $P$ with the matrices $A_h = I + hA$, $B_h = hB$,
    $Q_h = hQ$, $R_h = hR$, and let
    \[
    E(h) = \frac{1}{h}\Bigl(\frac{P^-(h) - P}{h} - \bigl(Q + A^{\mathsf{T}} P + PA -
    PBR^{-1}B^{\mathsf{T}} P\bigr)\Bigr),
    \]
    so that for $h \ne 0$
    \[
    \frac{P^-(h) - P}{h} = Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P + hE(h) .
    \]
    Then $E(h)$ remains bounded as $h \to 0^+$: there are $C \in \mathbb{R}$ and $\delta > 0$
    such that $|E(h)_{ij}| \le C$ for all $0 < h < \delta$ and all $i, j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~22.1.
  -/)
  (proof := /-- Since $R_h + B_h^{\mathsf{T}} PB_h = h(R + hB^{\mathsf{T}} PB)$, for $h \ne 0$
    the recursion reads
    \[
    P^-(h) = hQ + A_h^{\mathsf{T}} PA_h - h\,A_h^{\mathsf{T}} PB(R + hB^{\mathsf{T}}
    PB)^{-1}B^{\mathsf{T}} PA_h , \qquad A_h = I + hA .
    \]
    The matrix $R + hB^{\mathsf{T}} PB$ is invertible for small $h$, since $R > 0$, and the
    identity $(R + hM)^{-1} = R^{-1} - h(R + hM)^{-1}MR^{-1}$, verified by multiplying on the
    left by $R + hM$, shows $(R + hB^{\mathsf{T}} PB)^{-1} = R^{-1} + hF(h)$ with $F(h)$ bounded
    as $h \to 0^+$ (the inverse is continuous at $R$). Expanding
    $(I + hA)^{\mathsf{T}} P(I + hA) = P + h(A^{\mathsf{T}} P + PA) + h^2A^{\mathsf{T}} PA$, the
    last term of $P^-(h)$ is $-h\,PBR^{-1}B^{\mathsf{T}} P + h^2(\text{bounded})$. Collecting,
    $P^-(h) - P = h\bigl(Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P\bigr) + h^2E(h)$
    with $E(h)$ bounded for small $h > 0$. -/)]
theorem riccatiStep_euler_remainder_bounded (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      h⁻¹ • (h⁻¹ • (riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P - P) -
        (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P))
    ∃ C : ℝ, ∃ δ > (0 : ℝ), ∀ h : ℝ, 0 < h → h < δ → ∀ i j, |E h i j| ≤ C := by
  intro E
  obtain ⟨C, δ, hδ, hb⟩ := riccatiStep_euler A B Q R hQ hR P hP
  exact ⟨C, δ, hδ, fun h h₀ hh => (hb h h₀ hh).2⟩

/-! ### The finite-horizon continuous-time LQR problem (Theorem 22.1) -/

-- The solution of the Riccati differential equation is positive semidefinite
/-- Let `P` solve the Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP` on `[0, T]`
(`IsRiccatiDESolution`) with `P(T) = Q_f`. Then `P(t)` is symmetric and positive semidefinite
for every `t ∈ [0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:posSemidef-of-isRiccatiDESolution"
  (title := "The Riccati solution is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T > 0$, and let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation
    $-\dot P = Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P$ on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$. Then for every $t \in [0, T]$,
    \[
    P(t) = P(t)^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- Transposing the Riccati equation returns the same equation, since
    $Q$ and $R$ are symmetric, and $Q_f^{\mathsf{T}} = Q_f$; so $t \mapsto P(t)^{\mathsf{T}}$ is a
    solution with the same terminal value, and $P(t)^{\mathsf{T}} = P(t)$ on $[0, T]$ by
    \cref{thm:riccatiDE-unique}. By \cref{thm:lqrValueCT-eq-of-isRiccatiDESolution},
    $z^{\mathsf{T}} P(t)z = V_T(t, z)$ (\cref{def:lqrValueCT}), the infimum of costs that are
    nonnegative because $Q, Q_f \ge 0$ and $R > 0$; so $z^{\mathsf{T}} P(t)z \ge 0$ for every
    $z$. -/)]
theorem posSemidef_of_isRiccatiDESolution (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (T : ℝ) (hT : 0 < T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRiccatiDESolution A B Q R 0 T P) (hPT : P T = Qf) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (P t).PosSemidef := by
  obtain ⟨P₀, -, -, huniq, hpsd, -⟩ := lqrValueCT_riccatiDE A B Q Qf R hQ hQf hR T hT 0
  rw [huniq P hP hPT t ht]
  exact hpsd t ht

-- The least cost-to-go from z at time t is zᵀP(t)z
/-- Let `P` solve the Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with
`P(T) = Q_f`. Then for every `t ∈ [0, T]` and every state `z`, the least cost-to-go from `z` at
time `t` (`lqrValueCT`) is `V_T(t, z) = zᵀP(t)z`; in particular the optimal cost is
`J⋆ = x₀ᵀP(0)x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:lqrValueCT-eq-of-isRiccatiDESolution"
  (title := "The least cost-to-go is the Riccati quadratic form")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T > 0$, and let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation on
    $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$. Then for every
    $t \in [0, T]$ and every $z \in \mathbb{R}^n$ the least cost-to-go
    (\cref{def:lqrValueCT}) is
    \[
    V_T(t, z) = z^{\mathsf{T}} P(t)z .
    \]
    In particular the optimal cost from $x(0) = x_0$ is $J^\star = V_T(0, x_0) =
    x_0^{\mathsf{T}} P(0)x_0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- As in \cref{thm:posSemidef-of-isRiccatiDESolution}, $P(s)$ is symmetric for
    $s \in [0, T]$ (its transpose solves the same equation with the same terminal value, and
    \cref{thm:riccatiDE-unique}). Fix $t \in [0, T]$ and $z$; the restriction of $P$ solves
    the equation on $[t, T]$. By \cref{thm:riccatiDE-completion-of-squares} every admissible
    trajectory from $x(t) = z$ costs
    \[
    z^{\mathsf{T}} P(t)z + \int_t^T\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)^{\mathsf{T}}
    R\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)ds \ \ge\ z^{\mathsf{T}} P(t)z ,
    \]
    since $R > 0$. Extending $P$ continuously by constants outside $[t, T]$, the closed loop
    $\dot x = \bigl(A - BR^{-1}B^{\mathsf{T}} P(s)\bigr)x$, $x(t) = z$, is a linear system with
    continuous coefficients, so it has a solution; with the continuous input
    $u = -R^{-1}B^{\mathsf{T}} Px$ the residual integral vanishes and the cost is
    $z^{\mathsf{T}} P(t)z$. So the infimum is attained and equals $z^{\mathsf{T}} P(t)z$. -/)]
theorem lqrValueCT_eq_of_isRiccatiDESolution (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (T : ℝ) (hT : 0 < T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRiccatiDESolution A B Q R 0 T P) (hPT : P T = Qf) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (z : Fin n → ℝ) :
    lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) := by
  obtain ⟨P₀, -, -, huniq, -, -, -, -, hval⟩ := lqrValueCT_riccatiDE A B Q Qf R hQ hQf hR T hT 0
  rw [huniq P hP hPT t ht]
  exact hval t ht z

-- The Riccati feedback u = -R⁻¹BᵀPx has a closed-loop trajectory
/-- Let `P` solve the Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with
`P(T) = Q_f`. From every initial state `x₀` there are a piecewise-continuous input `u` and a
solution `x` of `ẋ = Ax + Bu` on `[0, ∞)` (`IsCTSolutionOn`) with `x(0) = x₀` and
`u(t) = K(t)x(t)`, `K(t) = -R⁻¹BᵀP(t)`, for every `t ∈ [0, T]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:exists-isCTSolutionOn-riccati-feedback"
  (title := "The Riccati feedback has a closed-loop trajectory")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T > 0$, and let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation on
    $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$. Then for every
    $x_0 \in \mathbb{R}^n$ there are an input $u : \mathbb{R} \to \mathbb{R}^m$, piecewise
    continuous on $[0, \infty)$ (\cref{def:isPiecewiseContinuous}), and a solution
    $x : \mathbb{R} \to \mathbb{R}^n$ of $\dot x = Ax + Bu$ on $[0, \infty)$
    (\cref{def:isCTSolutionOn}) with $x(0) = x_0$ and
    \[
    u(t) = K(t)x(t), \qquad K(t) = -R^{-1}B^{\mathsf{T}} P(t), \qquad \text{for every }
    t \in [0, T] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- Extend $P$ continuously by constants outside $[0, T]$. The closed loop
    $\dot x = \bigl(A - BR^{-1}B^{\mathsf{T}} P(t)\bigr)x$, $x(0) = x_0$, is a linear system with
    continuous coefficients, so it has a solution on $[0, \infty)$. The input
    $u(t) = -R^{-1}B^{\mathsf{T}} P(t)x(t)$ is continuous, hence piecewise continuous, $x$ solves
    $\dot x = Ax + Bu$, and on $[0, T]$ the extension is $P$ itself, so $u(t) = K(t)x(t)$
    there. -/)]
theorem exists_isCTSolutionOn_riccati_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (T : ℝ) (hT : 0 < T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRiccatiDESolution A B Q R 0 T P) (hPT : P T = Qf) (x₀ : Fin n → ℝ) :
    ∃ u ∈ {v : ℝ → Fin m → ℝ | IsPiecewiseContinuous 0 v},
      ∃ x ∈ {y : ℝ → Fin n → ℝ | y 0 = x₀},
        IsCTSolutionOn A B 0 u x ∧ ∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t := by
  obtain ⟨P₀, -, -, huniq, -, ⟨x, u, hu, hx, hx₀, hfb, -⟩, -⟩ :=
    lqrValueCT_riccatiDE A B Q Qf R hQ hQf hR T hT x₀
  refine ⟨u, hu, x, hx₀, hx, fun t ht => ?_⟩
  rw [hfb t ht, huniq P hP hPT t ht]

-- The Riccati feedback is optimal
/-- Let `P` solve the Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with
`P(T) = Q_f`. Every trajectory from `x(0) = x₀` driven by the feedback `u(t) = K(t)x(t)`,
`K(t) = -R⁻¹BᵀP(t)`, on `[0, T]` is optimal: its cost
`∫_0^T (xᵀQx + uᵀRu) dt + x(T)ᵀQ_f x(T)` is the least cost-to-go `V_T(0, x₀)` (`lqrValueCT`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:cost-eq-lqrValueCT-of-riccati-feedback"
  (title := "The Riccati feedback is optimal")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T > 0$, and let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation on
    $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$. Let $x_0 \in \mathbb{R}^n$,
    let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}) and let $x : \mathbb{R} \to \mathbb{R}^n$ solve
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(0) = x_0$ and
    $u(t) = -R^{-1}B^{\mathsf{T}} P(t)x(t)$ for every $t \in [0, T]$. Then
    \[
    \int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt + x(T)^{\mathsf{T}} Q_fx(T) =
    V_T(0, x_0),
    \]
    the least cost-to-go (\cref{def:lqrValueCT}): the feedback is optimal.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- $P(t)$ is symmetric on $[0, T]$ by \cref{thm:posSemidef-of-isRiccatiDESolution}.
    By \cref{thm:riccatiDE-completion-of-squares} with $t_1 = 0$, the cost is
    $x_0^{\mathsf{T}} P(0)x_0$ plus the integral of
    $\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)^{\mathsf{T}} R\bigl(u + R^{-1}B^{\mathsf{T}}
    Px\bigr)$ over $[0, T]$, whose integrand vanishes on $[0, T]$ because
    $u = -R^{-1}B^{\mathsf{T}} Px$ there. So the cost is $x_0^{\mathsf{T}} P(0)x_0 = V_T(0, x_0)$
    by \cref{thm:lqrValueCT-eq-of-isRiccatiDESolution}. -/)]
theorem cost_eq_lqrValueCT_of_riccati_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (T : ℝ) (hT : 0 < T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRiccatiDESolution A B Q R 0 T P) (hPT : P T = Qf) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u)
    (hx : IsCTSolutionOn A B 0 u x) (hx₀ : x 0 = x₀)
    (hfb : ∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) :
    (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      lqrValueCT A B Q Qf R T 0 x₀ := by
  have hsym : ∀ t ∈ Set.Icc 0 T, (P t)ᵀ = P t := fun t ht =>
    transpose_eq_of_posSemidef
      (posSemidef_of_isRiccatiDESolution A B Q Qf R hQ hQf hR T hT P hP hPT t ht)
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) T,
      (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s)) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs
    simp only [hfb s hs, neg_mulVec, neg_add_cancel, zero_dotProduct]
  have hres : (∫ t in (0 : ℝ)..T,
      (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t))) = 0 := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [riccatiDE_completion_of_squares A B Q Qf R hQ hQf hR 0 T hT.le P hP hsym hPT x₀ x u hu hx
      hx₀, hres, add_zero,
    lqrValueCT_eq_of_isRiccatiDESolution A B Q Qf R hQ hQf hR T hT P hP hPT 0
      ⟨le_rfl, hT.le⟩ x₀]

-- Optimal inputs agree with the Riccati feedback outside a finite set
/-- Let `P` solve the Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with
`P(T) = Q_f`. If a piecewise-continuous input `u` and its trajectory `x` from `x(0) = x₀` are
optimal (their cost is the least cost-to-go `V_T(0, x₀)`, `lqrValueCT`), then `u` agrees with the
feedback `K(t)x(t)`, `K(t) = -R⁻¹BᵀP(t)`, on `[0, T]` outside a finite set.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.1. -/
@[blueprint "thm:eq-riccati-feedback-of-cost-eq-lqrValueCT"
  (title := "The optimal input is unique up to finitely many points")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $T > 0$, and let
    $P : \mathbb{R} \to \mathbb{R}^{n\times n}$ solve the Riccati differential equation on
    $[0, T]$ (\cref{def:isRiccatiDESolution}) with $P(T) = Q_f$. Let $x_0 \in \mathbb{R}^n$,
    let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuous}) and let $x : \mathbb{R} \to \mathbb{R}^n$ solve
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(0) = x_0$ and
    \[
    \int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt + x(T)^{\mathsf{T}} Q_fx(T) =
    V_T(0, x_0)
    \]
    (\cref{def:lqrValueCT}). Then there is a finite set $S \subset \mathbb{R}$ such that
    \[
    u(t) = -R^{-1}B^{\mathsf{T}} P(t)x(t) \qquad \text{for every } t \in [0, T] \setminus S .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.1.
  -/)
  (proof := /-- By \cref{thm:lqrValueCT-eq-of-isRiccatiDESolution} the cost equals
    $x_0^{\mathsf{T}} P(0)x_0$, so by \cref{thm:riccatiDE-completion-of-squares} (with $P$
    symmetric by \cref{thm:posSemidef-of-isRiccatiDESolution})
    \[
    \int_0^T\bigl(u + R^{-1}B^{\mathsf{T}} Px\bigr)^{\mathsf{T}} R\bigl(u + R^{-1}B^{\mathsf{T}}
    Px\bigr)dt = 0 .
    \]
    Let $S$ be the finite set of points of $[0, T]$ where $u$ may fail to be continuous. The
    integrand is nonnegative ($R > 0$) and continuous at every point of $[0, T] \setminus S$,
    so it vanishes there; since $R > 0$, $u + R^{-1}B^{\mathsf{T}} Px = 0$ at those points. -/)]
theorem eq_riccati_feedback_of_cost_eq_lqrValueCT (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef)
    (T : ℝ) (hT : 0 < T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : IsRiccatiDESolution A B Q R 0 T P) (hPT : P T = Qf) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u)
    (hx : IsCTSolutionOn A B 0 u x) (hx₀ : x 0 = x₀)
    (hopt : (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
      x T ⬝ᵥ (Qf *ᵥ x T) = lqrValueCT A B Q Qf R T 0 x₀) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ S → u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t := by
  obtain ⟨P₀, -, -, huniq, -, -, hfb, -⟩ := lqrValueCT_riccatiDE A B Q Qf R hQ hQf hR T hT x₀
  obtain ⟨S, hS⟩ := hfb x u hu hx hx₀ hopt
  refine ⟨S, fun t ht htS => ?_⟩
  rw [hS t ht htS, huniq P hP hPT t ht]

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

/-! ## The chapter 22 results, one theorem per part (the continuous-time infinite-horizon LQR
problem, the cost of a stabilizing feedback)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 22.1 (`ihlqrCT_problem_spec`, wrapped by `infinite_spec`) and
Proposition 22.2 (`ihlqrCostCT_stateFeedback`, wrapped by `finitecost`). Of Definition 22.1, the
cost as the supremum of `∫_0^T` is the definition of `ihlqrCostCT`, the value `V(z)` is the
definition of `ihlqrValueCT`, and the CARE is the definition of `IsCARESolution`: none of these
gets a theorem here. The consequence of Proposition 22.2 (`ihlqrValueCT_lt_top_of_stabilizable`,
wrapped by `finitecost_stabilizable`) and Lemma 22.2 (`care_completion_of_squares`, wrapped by
`aresquare`) have a single conclusion and carry their own blueprint nodes.

Conventions: the standing hypotheses are `Q ≥ 0` and `R > 0` (`PosSemidef`, `PosDef`, which
include symmetry); the cost `J` and the value `V` take values in `EReal` (`⊤` = infinite cost);
inputs are piecewise continuous on `[0, ∞)` (`IsPiecewiseContinuous 0 u`) and trajectories are
solutions of `ẋ = Ax + Bu` on `[0, ∞)` (`IsCTSolutionOn A B 0 u x`). -/

/-! ### The continuous-time infinite-horizon LQR cost (Definition 22.1) -/

-- An integrable stage cost gives the cost as an integral
/-- For `Q ≥ 0` and `R > 0`, a piecewise-continuous input `u` and a solution `x` of
`ẋ = Ax + Bu` on `[0, ∞)`: if `t ↦ x(t)ᵀQx(t) + u(t)ᵀRu(t)` is integrable on `[0, ∞)`, the
infinite-horizon cost `J(x, u)` (`ihlqrCostCT`) is its integral `∫_0^∞ (xᵀQx + uᵀRu) dt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 22.1. -/
@[blueprint "thm:ihlqrCostCT-eq-integral"
  (title := "An integrable stage cost gives the cost as an integral")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}) and let $x : \mathbb{R} \to \mathbb{R}^n$
    be a solution of $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}). If the
    function $t \mapsto x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)$ is integrable on
    $[0, \infty)$, then the infinite-horizon cost (\cref{def:ihlqrCostCT}) is its integral:
    \[
    J(x, u) = \int_0^\infty\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~22.1.
  -/)
  (proof := /-- Write $f(t) = x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)$. Since
    $Q \ge 0$ and $R > 0$, $f \ge 0$, so $T \mapsto \int_0^Tf(t)\,dt$ is nondecreasing on
    $[0, \infty)$; each of these integrals is finite, $x$ being continuous and $u$ piecewise
    continuous, hence bounded, on $[0, T]$. As $f$ is integrable on $[0, \infty)$,
    $\int_0^Tf \to \int_0^\infty f$ as $T \to \infty$. The supremum in the extended reals of a
    nondecreasing real function with limit $L$ is $L$, so
    $J(x, u) = \sup_{T \ge 0}\int_0^Tf = \int_0^\infty f$. -/)]
theorem ihlqrCostCT_eq_integral (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous 0 u) (hx : IsCTSolutionOn A B 0 u x)
    (hi : IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0)) :
    ihlqrCostCT Q R x u =
      (((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) :=
  ((ihlqrCT_problem_spec A B Q R hQ hR).2.1 x u hu hx).1 hi

-- A nonintegrable stage cost has infinite cost
/-- For `Q ≥ 0` and `R > 0`, a piecewise-continuous input `u` and a solution `x` of
`ẋ = Ax + Bu` on `[0, ∞)`: if `t ↦ x(t)ᵀQx(t) + u(t)ᵀRu(t)` is not integrable on `[0, ∞)`, the
infinite-horizon cost `J(x, u)` (`ihlqrCostCT`) is `∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 22.1. -/
@[blueprint "thm:ihlqrCostCT-eq-top-of-not-integrableOn"
  (title := "A nonintegrable stage cost has infinite cost")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. Let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}) and let $x : \mathbb{R} \to \mathbb{R}^n$
    be a solution of $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}). If the
    function $t \mapsto x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)$ is not integrable on
    $[0, \infty)$, then the infinite-horizon cost (\cref{def:ihlqrCostCT}) is infinite:
    \[
    J(x, u) = \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~22.1.
  -/)
  (proof := /-- Write $f(t) = x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)$; then
    $f \ge 0$, and $f$ is integrable on every $[0, T]$ since $x$ is continuous and $u$ piecewise
    continuous. If $\int_0^Tf \le c$ for all $T \ge 0$, then $\int_0^T|f| = \int_0^Tf \le c$ for
    all $T$, and a function integrable on every $[0, T]$ with bounded $\int_0^T|f|$ is integrable
    on $(0, \infty)$, hence on $[0, \infty)$, a contradiction. So the integrals $\int_0^Tf$ are
    unbounded and their supremum $J(x, u)$ is $\infty$. -/)]
theorem ihlqrCostCT_eq_top_of_not_integrableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous 0 u) (hx : IsCTSolutionOn A B 0 u x)
    (hi : ¬ IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0)) :
    ihlqrCostCT Q R x u = ⊤ :=
  ((ihlqrCT_problem_spec A B Q R hQ hR).2.1 x u hu hx).2 hi

/-! ### The cost of a stabilizing feedback (Proposition 22.2) -/

-- The closed-loop Lyapunov solution is positive semidefinite
/-- Let `A + BK` be Hurwitz and let `P_K` solve the Lyapunov equation
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. Then `P_K = P_Kᵀ ≥ 0`. No symmetry of `P_K` is
assumed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 22.2. -/
@[blueprint "thm:posSemidef-lyapunov-stateFeedback"
  (title := "The closed-loop Lyapunov solution is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Hurwitz
    (\cref{def:stability-isHurwitz}). If $P_K \in \mathbb{R}^{n\times n}$ satisfies the Lyapunov
    equation (\cref{def:continuousLyapunovEquation})
    \[
    (A + BK)^{\mathsf{T}} P_K + P_K(A + BK) = -\bigl(Q + K^{\mathsf{T}} RK\bigr) ,
    \]
    then $P_K = P_K^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~22.2.
  -/)
  (proof := /-- Write $A_K = A + BK$ and $W = Q + K^{\mathsf{T}} RK$, which is symmetric and
    positive semidefinite. Transposing the equation shows that $P_K^{\mathsf{T}}$ solves it too,
    so $X = P_K^{\mathsf{T}} - P_K$ satisfies $A_K^{\mathsf{T}} X + XA_K = 0$. Then
    $t \mapsto e^{A_K^{\mathsf{T}} t}Xe^{A_Kt}$ has derivative zero, so it is constantly $X$;
    since $A_K$ is Hurwitz it tends to $0$ as $t \to \infty$, hence $X = 0$ and
    $P_K^{\mathsf{T}} = P_K$. For every $z$,
    \cref{thm:integral-quadForm-exp-smul-mulVec-eq} gives
    \[
    z^{\mathsf{T}} P_Kz = \int_0^\infty\bigl(e^{A_Kt}z\bigr)^{\mathsf{T}} W\bigl(e^{A_Kt}z\bigr)dt
    \ge 0 ,
    \]
    the integrand being nonnegative. -/)]
theorem posSemidef_lyapunov_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) :
    PK.PosSemidef :=
  (ihlqrCostCT_stateFeedback A B Q R hQ hR K hK PK hPK).1

-- The cost of a stabilizing state feedback in continuous time
/-- Let `A + BK` be Hurwitz and let `P_K` solve the Lyapunov equation
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. For every solution `x` of `ẋ = Ax + BKx` on
`[0, ∞)` with `x(0) = x₀`, the input `u = Kx` has cost `J = x₀ᵀP_Kx₀` (`ihlqrCostCT`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 22.2. -/
@[blueprint "thm:ihlqrCostCT-stateFeedback-eq"
  (title := "Cost of a stabilizing feedback in continuous time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, and let $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $P_K \in \mathbb{R}^{n\times n}$ satisfy
    \[
    (A + BK)^{\mathsf{T}} P_K + P_K(A + BK) = -\bigl(Q + K^{\mathsf{T}} RK\bigr) .
    \]
    Let $x_0 \in \mathbb{R}^n$ and let $x : \mathbb{R} \to \mathbb{R}^n$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) for the input $u(t) = Kx(t)$,
    with $x(0) = x_0$. Then the infinite-horizon cost (\cref{def:ihlqrCostCT}) of $u = Kx$ is
    \[
    J(x, Kx) = x_0^{\mathsf{T}} P_Kx_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~22.2.
  -/)
  (proof := /-- Write $A_K = A + BK$ and $W = Q + K^{\mathsf{T}} RK$. Since $u = Kx$ is
    continuous wherever $x$ is, $x$ solves $\dot x = A_Kx$ on $[0, \infty)$, so
    $x(t) = e^{A_Kt}x_0$ for $t \ge 0$. The stage cost of $u = Kx$ is
    $x^{\mathsf{T}} Qx + (Kx)^{\mathsf{T}} R(Kx) = x^{\mathsf{T}} Wx$, which by
    \cref{thm:integral-quadForm-exp-smul-mulVec-eq} is integrable on $(0, \infty)$ with
    \[
    \int_0^\infty x(t)^{\mathsf{T}} Wx(t)\,dt = x_0^{\mathsf{T}} P_Kx_0 .
    \]
    The stage cost is nonnegative, so $T \mapsto \int_0^T$ is nondecreasing with limit this
    integral, and its supremum, the cost $J(x, Kx)$, is $x_0^{\mathsf{T}} P_Kx_0$. -/)]
theorem ihlqrCostCT_stateFeedback_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x) (hx0 : x 0 = x₀) :
    ihlqrCostCT Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) :=
  (ihlqrCostCT_stateFeedback A B Q R hQ hR K hK PK hPK).2 x₀ x hx hx0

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

/-! ## The chapter 22 results, one theorem per part (the CARE as the limit of the Riccati
differential equation, closed-loop stability and uniqueness)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: the infinite-horizon LQR solution (Theorem 22.2, `riccatiDE_tendsto_care`, wrapped
by `care`) and closed-loop stability and uniqueness (Theorem 22.3,
`ihlqrCT_stabilizing_solution`, wrapped by `stability`). Convergence from any terminal weight
(Corollary 22.1, `riccatiDE_tendsto_of_terminal`, wrapped by `anyterminal`) has a single
conclusion and carries its own blueprint node (`attrs_C.lean`). Parts with no theorem here: the
name `Π(T) = P(0; T)` (George's `let PiT`) is written out as `Pf T 0`; `P = Pᵀ` in Theorem 22.2(i)
is part of `PosSemidef`.

Conventions: the standing hypotheses are George's: `Q ≥ 0` (or `Q = CᵀC`) and `R > 0`
(`PosSemidef`, `PosDef`, which include symmetry), `(A, B)` stabilizable (`IsStabilizable`) and,
for Theorem 22.3, `(A, C)` detectable (`IsDetectable`); the family `P(·; T)` of Theorem 22.2 is
the hypothesis `Pf`: for every `T > 0`, `Pf T` solves the Riccati differential equation on
`[0, T]` (`IsRiccatiDESolution`) with `Pf T T = 0`; its limit `P` enters as the hypothesis
`Pf T 0 → P` as `T → ∞` (limits are unique); the gain is `K = -R⁻¹BᵀP`, written out; "optimal"
means that the cost `J` (`ihlqrCostCT`) equals the value `V(z)` (`ihlqrValueCT`), and "unique up
to isolated points" means agreement with `Kx` on every `[0, T']` outside a finite set;
"observable" is `∀ T > 0, ObservableOn A C T`. The value part of Theorem 22.2(i) does not use
stabilizability, which is dropped there. -/

/-! ### The infinite-horizon LQR solution (Theorem 22.2) -/

-- The finite-horizon value with no terminal cost is zᵀΠ(T)z
/-- For `T > 0` let `P(·; T)` (`Pf T`) solve the Riccati differential equation on `[0, T]`
(`IsRiccatiDESolution`) with `P(T; T) = 0`, and put `Π(T) = P(0; T)`. Then the least cost over
`[0, T]` from `z` with no terminal cost (`lqrValueCT` with `Q_f = 0`) is `zᵀΠ(T)z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:lqrValueCT-eq-riccatiDE-family"
  (title := "The finite-horizon value is the quadratic form of the Riccati solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$. For every $T > 0$ let $P(\,\cdot\,;T) : \mathbb{R} \to
    \mathbb{R}^{n\times n}$ solve the Riccati differential equation
    $-\dot P = Q + A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P$ on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and put $\Pi(T) = P(0;T)$. Then for every
    $T > 0$ and $z \in \mathbb{R}^n$, the least cost over $[0, T]$ from $x(0) = z$ with terminal
    weight $Q_f = 0$ (\cref{def:lqrValueCT}) is
    \[
    V_T(z) = z^{\mathsf{T}}\Pi(T)z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- The transpose of $P(\,\cdot\,;T)$ solves the same Riccati differential equation
    with the same terminal value $0$, so by uniqueness $P(t;T)$ is symmetric. Theorem~22.1 with
    $Q_f = 0$ then applies: by the completion of squares (Lemma~22.1) every piecewise continuous
    input from $z$ costs $z^{\mathsf{T}} P(0;T)z$ plus a nonnegative integral, and the feedback
    $u(t) = -R^{-1}B^{\mathsf{T}} P(t;T)x(t)$ makes that integral vanish. -/)]
theorem lqrValueCT_eq_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) (T : ℝ)
    (hT : 0 < T) (z : Fin n → ℝ) :
    lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (Pf T 0 *ᵥ z) :=
  (riccati_family_facts hQ hR hPf hT).2.1 z

-- Π(T) is positive semidefinite
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and put
`Π(T) = P(0; T)`. Then `Π(T) = Π(T)ᵀ ≥ 0` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:riccatiDE-family-posSemidef"
  (title := "The Riccati solution with zero terminal value is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and put $\Pi(T) = P(0;T)$. Then for
    every $T > 0$,
    \[
    \Pi(T) = \Pi(T)^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- $\Pi(T)$ is symmetric (the transpose of $P(\,\cdot\,;T)$ solves the same
    equation with the same terminal value). By
    \cref{thm:lqrValueCT-eq-riccatiDE-family}, $z^{\mathsf{T}}\Pi(T)z$ is the cost over
    $[0, T]$ of an optimal input, an integral of $x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru \ge 0$,
    hence nonnegative. -/)]
theorem riccatiDE_family_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) (T : ℝ)
    (hT : 0 < T) :
    (Pf T 0).PosSemidef := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, h, -⟩ := hc
  exact h T hT

-- Π(T) is nondecreasing in T
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and put
`Π(T) = P(0; T)`. Then `Π(T₁) ≤ Π(T₂)` for `0 < T₁ ≤ T₂`: `Π(T₂) - Π(T₁)` is positive
semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:riccatiDE-family-sub-posSemidef-of-le"
  (title := "The Riccati solution with zero terminal value increases with the horizon")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and put $\Pi(T) = P(0;T)$. Then for
    $0 < T_1 \le T_2$,
    \[
    \Pi(T_1) \le \Pi(T_2) ,
    \]
    that is, $\Pi(T_2) - \Pi(T_1)$ is positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- Fix $z$ and let $u$ be an optimal input over $[0, T_2]$ from $z$, with state $x$,
    so that its cost over $[0, T_2]$ is $z^{\mathsf{T}}\Pi(T_2)z$
    (\cref{thm:lqrValueCT-eq-riccatiDE-family}). The integrand
    $x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru$ is nonnegative, so the cost of the same input over
    $[0, T_1]$ is at most $z^{\mathsf{T}}\Pi(T_2)z$, and it is at least the least cost
    $z^{\mathsf{T}}\Pi(T_1)z$. So $z^{\mathsf{T}}(\Pi(T_2) - \Pi(T_1))z \ge 0$ for every $z$, and
    $\Pi(T_2) - \Pi(T_1)$ is symmetric. -/)]
theorem riccatiDE_family_sub_posSemidef_of_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) (T₁ T₂ : ℝ)
    (h₁ : 0 < T₁) (h₁₂ : T₁ ≤ T₂) :
    (Pf T₂ 0 - Pf T₁ 0).PosSemidef := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, h, -⟩ := hc
  exact h T₁ T₂ h₁ h₁₂

-- Π(T) is bounded by the cost matrix of every stabilizing gain
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and put
`Π(T) = P(0; T)`. If `A + BK` is Hurwitz (`IsHurwitz`) and `P_K` solves the Lyapunov equation
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`, then `Π(T) ≤ P_K` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:sub-riccatiDE-family-posSemidef-of-isHurwitz"
  (title := "The Riccati solution is bounded by every stabilizing feedback cost")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and put $\Pi(T) = P(0;T)$. Let
    $K \in \mathbb{R}^{m\times n}$ with $A + BK$ Hurwitz (\cref{def:stability-isHurwitz}), and let
    $P_K \in \mathbb{R}^{n\times n}$ solve
    \[
    (A + BK)^{\mathsf{T}} P_K + P_K(A + BK) = -\bigl(Q + K^{\mathsf{T}} RK\bigr) .
    \]
    Then $\Pi(T) \le P_K$ for every $T > 0$, that is, $P_K - \Pi(T)$ is positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- Let $x(t) = e^{(A + BK)t}z$ and $u = Kx$. Over $[0, T]$ this input costs at least
    the least cost $z^{\mathsf{T}}\Pi(T)z$ (\cref{thm:lqrValueCT-eq-riccatiDE-family}), and at
    most its infinite-horizon cost (\cref{def:ihlqrCostCT}), which is $z^{\mathsf{T}} P_Kz$ by
    Proposition~22.2. So $z^{\mathsf{T}}(P_K - \Pi(T))z \ge 0$ for every $z$. Both matrices are
    symmetric: $\Pi(T)$ as in \cref{thm:riccatiDE-family-posSemidef}, and $P_K$ because
    $P_K^{\mathsf{T}}$ solves the same Lyapunov equation, whose solution is unique since $A + BK$
    is Hurwitz. -/)]
theorem sub_riccatiDE_family_posSemidef_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (K : Matrix (Fin m) (Fin n) ℝ) (PK : Matrix (Fin n) (Fin n) ℝ) (hK : IsHurwitz (A + B * K))
    (hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) (T : ℝ) (hT : 0 < T) :
    (PK - Pf T 0).PosSemidef := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, h, -⟩ := hc
  exact h K PK hK hPK T hT

-- Π(T) converges as T → ∞
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`. Then
`Π(T) = P(0; T)` converges to some matrix `P` as `T → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:exists-tendsto-riccatiDE-family"
  (title := "The Riccati solution with zero terminal value converges")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and put $\Pi(T) = P(0;T)$. Then there is
    $P \in \mathbb{R}^{n\times n}$ with
    \[
    \Pi(T) \to P \qquad (T \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- Since $(A, B)$ is stabilizable there is $K$ with $A + BK$ Hurwitz (Theorem~17.6),
    and its Lyapunov equation has a solution $P_K$. For each $z$ the function
    $T \mapsto z^{\mathsf{T}}\Pi(T)z$ is nondecreasing
    (\cref{thm:riccatiDE-family-sub-posSemidef-of-le}) and bounded above by
    $z^{\mathsf{T}} P_Kz$ (\cref{thm:sub-riccatiDE-family-posSemidef-of-isHurwitz}), hence
    convergent. Since every $\Pi(T)$ is symmetric, polarization,
    \[
    \Pi(T)_{ij} = \tfrac12\bigl((e_i + e_j)^{\mathsf{T}}\Pi(T)(e_i + e_j) -
    e_i^{\mathsf{T}}\Pi(T)e_i - e_j^{\mathsf{T}}\Pi(T)e_j\bigr) ,
    \]
    shows that every entry converges. -/)]
theorem exists_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto (fun T => Pf T 0) atTop (𝓝 P) := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P, hlim, -⟩ := hc
  exact ⟨P, hlim⟩

-- The limit of Π(T) is positive semidefinite
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let
`Π(T) = P(0; T) → P` as `T → ∞`. Then `P = Pᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:posSemidef-of-tendsto-riccatiDE-family"
  (title := "The limit of the Riccati solutions is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and let $\Pi(T) = P(0;T) \to P$ as
    $T \to \infty$ (\cref{thm:exists-tendsto-riccatiDE-family}). Then
    \[
    P = P^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- Every $\Pi(T)$ is symmetric positive semidefinite
    (\cref{thm:riccatiDE-family-posSemidef}). Transposition is continuous, so $P^{\mathsf{T}}$
    is the limit of $\Pi(T)^{\mathsf{T}} = \Pi(T)$, and $P^{\mathsf{T}} = P$. For each $z$,
    $z^{\mathsf{T}} Pz$ is the limit of $z^{\mathsf{T}}\Pi(T)z \ge 0$, hence nonnegative. -/)]
theorem posSemidef_of_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    P.PosSemidef := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, hpsd, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique hP hlim
  exact hpsd

-- The limit of Π(T) solves the CARE
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let
`Π(T) = P(0; T) → P` as `T → ∞`. Then `P` solves the CARE (`IsCARESolution`):
`P = Pᵀ` and `AᵀP + PA - PBR⁻¹BᵀP + Q = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:isCARESolution-of-tendsto-riccatiDE-family"
  (title := "The limit of the Riccati solutions solves the CARE")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and let $\Pi(T) = P(0;T) \to P$ as
    $T \to \infty$ (\cref{thm:exists-tendsto-riccatiDE-family}). Then $P$ solves the CARE
    (\cref{def:isCARESolution}): $P = P^{\mathsf{T}}$ and
    \[
    A^{\mathsf{T}} P + PA - PBR^{-1}B^{\mathsf{T}} P + Q = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- $P$ is symmetric by \cref{thm:posSemidef-of-tendsto-riccatiDE-family}. Write
    $\mathcal F(X) = Q + A^{\mathsf{T}} X + XA - XBR^{-1}B^{\mathsf{T}} X$. With
    $\Sigma(s) = P(T - s;T)$, the time-to-go, $\Sigma(0) = 0$ and $\Sigma' = \mathcal F(\Sigma)$;
    this initial value problem does not involve $T$ and has a unique solution, so $\Sigma$ is the
    same function for every $T$ and $\Pi(T) = \Sigma(T)$. Hence $\Pi$ is differentiable on
    $(0, \infty)$ with $\Pi'(T) = \mathcal F(\Pi(T)) \to \mathcal F(P)$. If an entry $c$ of
    $\mathcal F(P)$ were nonzero, the corresponding entry of $\Pi'(T)$ would exceed
    $\lvert c\rvert/2$ in absolute value for all large $T$, and that entry of $\Pi(T)$ would be
    unbounded, contradicting convergence. So $\mathcal F(P) = 0$, which is the CARE. -/)]
theorem isCARESolution_of_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsCARESolution A B Q R P := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, hcare, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique hP hlim
  exact hcare

-- The infinite-horizon value function is V(z) = zᵀPz
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let
`Π(T) = P(0; T) → P` as `T → ∞`. Then the infinite-horizon value function (`ihlqrValueCT`) is
`V(z) = zᵀPz` for every `z`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family"
  (title := "The continuous-time infinite-horizon value function is quadratic")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, and let $\Pi(T) = P(0;T) \to P$ as
    $T \to \infty$ (\cref{thm:exists-tendsto-riccatiDE-family}). Then the value function of the
    continuous-time infinite-horizon LQR problem (\cref{def:ihlqrValueCT}) is, for every
    $z \in \mathbb{R}^n$,
    \[
    V(z) = z^{\mathsf{T}} Pz .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- \emph{Lower bound.} Let $u$ be piecewise continuous with state $x$ from
    $x(0) = z$. For every $T > 0$ its cost $J(u)$ (\cref{def:ihlqrCostCT}) is at least its cost
    over $[0, T]$, which is at least $z^{\mathsf{T}}\Pi(T)z$
    (\cref{thm:lqrValueCT-eq-riccatiDE-family}); letting $T \to \infty$,
    $J(u) \ge z^{\mathsf{T}} Pz$. \emph{Upper bound.} $P$ solves the CARE
    (\cref{thm:isCARESolution-of-tendsto-riccatiDE-family}); let $K = -R^{-1}B^{\mathsf{T}} P$
    and $x(t) = e^{(A + BK)t}z$. By the completion of squares (Lemma~22.2) with $u = Kx$, and
    since $P \ge 0$ (\cref{thm:posSemidef-of-tendsto-riccatiDE-family}),
    \[
    \int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt = z^{\mathsf{T}} Pz -
    x(T)^{\mathsf{T}} Px(T) \le z^{\mathsf{T}} Pz
    \]
    for every $T$, so $V(z) \le J(Kx) \le z^{\mathsf{T}} Pz$. -/)]
theorem ihlqrValueCT_eq_of_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (z : Fin n → ℝ) :
    ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, -, hV, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique hP hlim
  exact hV z

-- The constant feedback u = Kx is optimal
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, let
`Π(T) = P(0; T) → P` as `T → ∞`, and `K = -R⁻¹BᵀP`. Then the constant state feedback `u = Kx` is
optimal from every `z`: along every solution `x` of `ẋ = (A + BK)x` (`IsCTSolutionOn` with input
`Kx`) from `x(0) = z`, its cost `J` (`ihlqrCostCT`) is the value `V(z)` (`ihlqrValueCT`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:ihlqrCostCT-feedback-eq-ihlqrValueCT"
  (title := "The constant continuous-time LQR feedback is optimal")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, let $\Pi(T) = P(0;T) \to P$ as
    $T \to \infty$ (\cref{thm:exists-tendsto-riccatiDE-family}), and let
    $K = -R^{-1}B^{\mathsf{T}} P$. Let $z \in \mathbb{R}^n$ and let $x$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ with input $u = Kx$ (\cref{def:isCTSolutionOn}) and
    $x(0) = z$. Then the input $u = Kx$ is optimal: its infinite-horizon cost
    (\cref{def:ihlqrCostCT}) is the value (\cref{def:ihlqrValueCT}),
    \[
    J(Kx) = V(z) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- The input $Kx$ is continuous, so $V(z) = z^{\mathsf{T}} Pz \le J(Kx)$ by the
    lower bound in the proof of \cref{thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family}. By the
    completion of squares (Lemma~22.2) with $u = Kx$, the cost over $[0, T]$ is
    $z^{\mathsf{T}} Pz - x(T)^{\mathsf{T}} Px(T) \le z^{\mathsf{T}} Pz$ for every $T > 0$, as
    $P \ge 0$ (\cref{thm:posSemidef-of-tendsto-riccatiDE-family}). So
    $J(Kx) = z^{\mathsf{T}} Pz = V(z)$
    (\cref{thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family}). -/)]
theorem ihlqrCostCT_feedback_eq_ihlqrValueCT (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (hx : IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x) (hx0 : x 0 = z) :
    ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ihlqrValueCT A B Q R z := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, -, -, hopt⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique hP hlim
  exact (hopt z).1 x hx hx0

-- The constant feedback u = Kx is the unique optimal input, up to isolated points
/-- Let `(A, B)` be stabilizable (`IsStabilizable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the
Riccati differential equation on `[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, let
`Π(T) = P(0; T) → P` as `T → ∞`, and `K = -R⁻¹BᵀP`. If a piecewise continuous input `u`
(`IsPiecewiseContinuous`) with state `x` from `x(0) = z` (`IsCTSolutionOn`) is optimal, its cost
`J` (`ihlqrCostCT`) being the value `V(z)` (`ihlqrValueCT`), then on every `[0, T']` it agrees
with `Kx` outside a finite set.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.2. -/
@[blueprint "thm:eq-feedback-of-ihlqrCostCT-eq-ihlqrValueCT"
  (title := "The continuous-time optimal input is unique up to isolated points")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ with
    $(A, B)$ stabilizable (\cref{def:isStabilizable}), $Q = Q^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. For every
    $T > 0$ let $P(\,\cdot\,;T)$ solve the Riccati differential equation on $[0, T]$
    (\cref{def:isRiccatiDESolution}) with $P(T;T) = 0$, let $\Pi(T) = P(0;T) \to P$ as
    $T \to \infty$ (\cref{thm:exists-tendsto-riccatiDE-family}), and let
    $K = -R^{-1}B^{\mathsf{T}} P$. Let $z \in \mathbb{R}^n$, let $u$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuous}), and let $x$ be a solution of
    $\dot x = Ax + Bu$ on $[0, \infty)$ (\cref{def:isCTSolutionOn}) with $x(0) = z$. If $u$ is
    optimal, $J(u) = V(z)$ (\cref{def:ihlqrCostCT}, \cref{def:ihlqrValueCT}), then for every
    $T' \in \mathbb{R}$ there is a finite set $S \subset \mathbb{R}$ with
    \[
    u(t) = Kx(t) \qquad \text{for every } t \in [0, T'] \setminus S .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.2.
  -/)
  (proof := /-- $V(z) = z^{\mathsf{T}} Pz$
    (\cref{thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family}), so $J(u) = z^{\mathsf{T}} Pz$ is
    finite. Choose $T > \max(T', 0)$ at which $u$ is continuous. For every $T_2 > T$, the cost of
    $u$ over $[0, T]$ plus the least cost from $x(T)$ over an interval of length $T_2 - T$,
    $x(T)^{\mathsf{T}}\Pi(T_2 - T)x(T)$ (\cref{thm:lqrValueCT-eq-riccatiDE-family}, by time
    invariance), is at most the cost of $u$ over $[0, T_2]$, hence at most $z^{\mathsf{T}} Pz$.
    Letting $T_2 \to \infty$,
    \[
    \int_0^T\bigl(x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru\bigr)dt + x(T)^{\mathsf{T}} Px(T) \le
    z^{\mathsf{T}} Pz .
    \]
    By the completion of squares (Lemma~22.2) the left side is
    $z^{\mathsf{T}} Pz + \int_0^T(u - Kx)^{\mathsf{T}} R(u - Kx)dt$. So this integral of a
    nonnegative function vanishes; the integrand is continuous wherever $u$ is, so it vanishes
    there, and since $R > 0$, $u(t) = Kx(t)$ at every $t \in [0, T]$ outside the finite set of
    discontinuities of $u$. -/)]
theorem eq_feedback_of_ihlqrCostCT_eq_ihlqrValueCT (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u)
    (hx : IsCTSolutionOn A B 0 u x) (hx0 : x 0 = z)
    (hJ : ihlqrCostCT Q R x u = ihlqrValueCT A B Q R z) (T' : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t := by
  have hc := riccatiDE_tendsto_care A B Q R hQ hR hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, -, -, hopt⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique hP hlim
  exact (hopt z).2 x u hu hx hx0 hJ T'

/-! ### Closed-loop stability and uniqueness (Theorem 22.3) -/

-- The limit P is stabilizing
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable (`IsStabilizable`) and `(A, C)` detectable
(`IsDetectable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the Riccati differential equation on
`[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let `P(0; T) → P` as `T → ∞`. Then
`A + BK` is Hurwitz (`IsHurwitz`), `K = -R⁻¹BᵀP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.3. -/
@[blueprint "thm:isHurwitz-of-tendsto-riccatiDE-family"
  (title := "The limit of the Riccati solutions is stabilizing")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). For every $T > 0$ let $P(\,\cdot\,;T)$ solve the
    Riccati differential equation on $[0, T]$ (\cref{def:isRiccatiDESolution}) with
    $P(T;T) = 0$, and let $P(0;T) \to P$ as $T \to \infty$
    (\cref{thm:exists-tendsto-riccatiDE-family}). Then, with $K = -R^{-1}B^{\mathsf{T}} P$,
    \[
    A + BK \text{ is Hurwitz}
    \]
    (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.3.
  -/)
  (proof := /-- $P = P^{\mathsf{T}} \ge 0$ solves the CARE
    (\cref{thm:posSemidef-of-tendsto-riccatiDE-family},
    \cref{thm:isCARESolution-of-tendsto-riccatiDE-family}). With $A_K = A + BK$ and
    $PBR^{-1}B^{\mathsf{T}} P = K^{\mathsf{T}} RK$, the CARE gives
    $A_K^{\mathsf{T}} P + PA_K = -(Q + K^{\mathsf{T}} RK)$. Let $A_Kv = \lambda v$ with
    $v \in \mathbb{C}^n$, $v \ne 0$. Multiplying by $v^*$ and $v$,
    \[
    2\operatorname{Re}(\lambda)\,v^*Pv = -\lVert Cv\rVert^2 - (Kv)^*R(Kv) .
    \]
    If $\operatorname{Re}\lambda \ge 0$ the left side is nonnegative and the right side
    nonpositive, so $Cv = 0$ and, as $R > 0$, $Kv = 0$. Then $Av = A_Kv = \lambda v$ with
    $\operatorname{Re}\lambda \ge 0$ and $Cv = 0$, contradicting the PBH test for detectability.
    So $A_K$ is Hurwitz. -/)]
theorem isHurwitz_of_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizable A B) (hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)) :=
  (ihlqrCT_stabilizing_solution A B Q R C hR hQC hAB hAC Pf hPf P hP).1

-- The limit is the only positive semidefinite CARE solution
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable (`IsStabilizable`) and `(A, C)` detectable
(`IsDetectable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the Riccati differential equation on
`[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let `P(0; T) → P` as `T → ∞`. Then every
positive semidefinite solution `P'` of the CARE (`IsCARESolution`) equals `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.3. -/
@[blueprint "thm:eq-of-isCARESolution-of-posSemidef-of-tendsto-riccatiDE-family"
  (title := "Uniqueness among positive semidefinite CARE solutions")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). For every $T > 0$ let $P(\,\cdot\,;T)$ solve the
    Riccati differential equation on $[0, T]$ (\cref{def:isRiccatiDESolution}) with
    $P(T;T) = 0$, and let $P(0;T) \to P$ as $T \to \infty$
    (\cref{thm:exists-tendsto-riccatiDE-family}). If $P' \in \mathbb{R}^{n\times n}$ solves the
    CARE (\cref{def:isCARESolution}) and $P' \ge 0$, then $P' = P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.3.
  -/)
  (proof := /-- The proof of \cref{thm:isHurwitz-of-tendsto-riccatiDE-family} used only the
    CARE, positive semidefiniteness and detectability, so it applies to $P'$: with
    $K' = -R^{-1}B^{\mathsf{T}} P'$, $A + BK'$ is Hurwitz. Then $P' = P$ by
    \cref{thm:eq-of-isCARESolution-of-isHurwitz-of-tendsto-riccatiDE-family}. -/)]
theorem eq_of_isCARESolution_of_posSemidef_of_tendsto_riccatiDE_family
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsCARESolution A B Q R P')
    (hP'psd : P'.PosSemidef) : P' = P :=
  (ihlqrCT_stabilizing_solution A B Q R C hR hQC hAB hAC Pf hPf P hP).2.1 P' hP' hP'psd

-- The limit is the only stabilizing CARE solution
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable (`IsStabilizable`) and `(A, C)` detectable
(`IsDetectable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the Riccati differential equation on
`[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let `P(0; T) → P` as `T → ∞`. Then every
stabilizing solution `P'` of the CARE (`IsCARESolution`, with `A + BK'` Hurwitz for
`K' = -R⁻¹BᵀP'`) equals `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.3. -/
@[blueprint "thm:eq-of-isCARESolution-of-isHurwitz-of-tendsto-riccatiDE-family"
  (title := "Uniqueness of the stabilizing CARE solution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). For every $T > 0$ let $P(\,\cdot\,;T)$ solve the
    Riccati differential equation on $[0, T]$ (\cref{def:isRiccatiDESolution}) with
    $P(T;T) = 0$, and let $P(0;T) \to P$ as $T \to \infty$
    (\cref{thm:exists-tendsto-riccatiDE-family}). If $P' \in \mathbb{R}^{n\times n}$ solves the
    CARE (\cref{def:isCARESolution}) and $A + BK'$ is Hurwitz (\cref{def:stability-isHurwitz}),
    where $K' = -R^{-1}B^{\mathsf{T}} P'$, then $P' = P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.3.
  -/)
  (proof := /-- Let $z \in \mathbb{R}^n$. By the completion of squares (Lemma~22.2) with $P'$
    and $u = K'x$, $x(t) = e^{(A + BK')t}z \to 0$, the cost of this input is
    $z^{\mathsf{T}} P'z$, so $z^{\mathsf{T}} P'z \ge V(z) = z^{\mathsf{T}} Pz$
    (\cref{thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family}). By the same lemma with $P'$ and
    $u = Kx$, $K = -R^{-1}B^{\mathsf{T}} P$, whose state tends to zero by
    \cref{thm:isHurwitz-of-tendsto-riccatiDE-family}, the cost over $[0, T]$ is at least
    $z^{\mathsf{T}} P'z - x(T)^{\mathsf{T}} P'x(T)$; letting $T \to \infty$,
    $z^{\mathsf{T}} Pz = J(Kx) \ge z^{\mathsf{T}} P'z$
    (\cref{thm:ihlqrCostCT-feedback-eq-ihlqrValueCT}). Both matrices are symmetric with the
    same quadratic form, so $P' = P$. -/)]
theorem eq_of_isCARESolution_of_isHurwitz_of_tendsto_riccatiDE_family
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsCARESolution A B Q R P')
    (hP'K : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P'))) : P' = P :=
  (ihlqrCT_stabilizing_solution A B Q R C hR hQC hAB hAC Pf hPf P hP).2.2.1 P' hP' hP'K

-- The limit is positive definite iff (A, C) is observable
/-- Let `Q = CᵀC`, `R > 0`, `(A, B)` stabilizable (`IsStabilizable`) and `(A, C)` detectable
(`IsDetectable`); for `T > 0` let `P(·; T)` (`Pf T`) solve the Riccati differential equation on
`[0, T]` (`IsRiccatiDESolution`) with `P(T; T) = 0`, and let `P(0; T) → P` as `T → ∞`. Then
`P > 0` if and only if `(A, C)` is observable on every `[0, T]`, `T > 0` (`ObservableOn`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.3. -/
@[blueprint "thm:posDef-iff-observableOn-of-tendsto-riccatiDE-family"
  (title := "The stabilizing CARE solution is positive definite iff observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). For every $T > 0$ let $P(\,\cdot\,;T)$ solve the
    Riccati differential equation on $[0, T]$ (\cref{def:isRiccatiDESolution}) with
    $P(T;T) = 0$, and let $P(0;T) \to P$ as $T \to \infty$
    (\cref{thm:exists-tendsto-riccatiDE-family}). Then
    \[
    P > 0 \iff (A, C) \text{ is observable on } [0, T] \text{ for every } T > 0
    \]
    (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.3.
  -/)
  (proof := /-- ($\Leftarrow$) $P \ge 0$ (\cref{thm:posSemidef-of-tendsto-riccatiDE-family}).
    If $z^{\mathsf{T}} Pz = 0$, the optimal input $u = Kx$ from $z$
    (\cref{thm:ihlqrCostCT-feedback-eq-ihlqrValueCT}) has cost $V(z) = 0$
    (\cref{thm:ihlqrValueCT-eq-of-tendsto-riccatiDE-family}), so $Cx \equiv 0$ and, as $R > 0$,
    $Kx \equiv 0$; then $x(t) = e^{At}z$ and $Ce^{At}z = 0$ for all $t \ge 0$, so
    differentiating at $t = 0$ gives $CA^kz = 0$ for every $k$, and observability forces
    $z = 0$. ($\Rightarrow$) If $z \ne 0$ is in the null space of the observability matrix, then
    $CA^kz = 0$ for every $k$ by the Cayley--Hamilton theorem, so
    $Ce^{At}z = \sum_k t^kCA^kz/k! = 0$; the input $u \equiv 0$ costs nothing and
    $z^{\mathsf{T}} Pz = V(z) = 0$, contradicting $P > 0$. So the observability matrix has full
    rank and $(A, C)$ is observable on every $[0, T]$, $T > 0$. -/)]
theorem posDef_iff_observableOn_of_tendsto_riccatiDE_family (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hR : R.PosDef) (hQC : Q = Cᵀ * C)
    (hAB : IsStabilizable A B) (hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    P.PosDef ↔ ∀ T, 0 < T → ObservableOn A C T :=
  (ihlqrCT_stabilizing_solution A B Q R C hR hQC hAB hAC Pf hPf P hP).2.2.2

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

open Matrix Filter Topology
open scoped Matrix

variable {n m : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 22 results, one theorem per part (policy iteration)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Theorem 22.4 (Kleinman's policy iteration for the CARE,
`kleinman_policy_iteration`, wrapped by `kleinman`). Its part (ii), `P ≤ P_{j+1} ≤ P_j`, is split
into its two inequalities, and its part (iii) into the convergence of `P_j` and of `K_j`. The
gain margin, Proposition 22.3 (`lqrCT_gain_margin`, wrapped by `margin`), has a single
conclusion and carries its own blueprint node.

Conventions: `X ≤ Y` is `(Y - X).PosSemidef`; the CARE is `IsCARESolution`; the gain of `P` is
`K = -R⁻¹BᵀP`, written out; the policy-iteration sequences `K_j`, `P_j` are hypotheses (`Kj`, `Pj`),
with the Lyapunov equation `(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and the gain update
`K_{j+1} = -R⁻¹BᵀP_j` for every `j`. -/

/-! ### Policy iteration (Theorem 22.4) -/

-- Policy iteration: every new closed loop is Hurwitz
/-- Kleinman's policy iteration for the CARE keeps the closed loop stable. Let `(A, B)` be
stabilizable, `(A, C)` detectable, `Q = CᵀC`, `R > 0`, and `P` a stabilizing solution of the CARE
(`IsCARESolution`, with `A - BR⁻¹BᵀP` Hurwitz). Start from a gain `K_0` with `A + BK_0` Hurwitz,
let `P_j` solve `(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and set
`K_{j+1} = -R⁻¹BᵀP_j`. Then `A + BK_{j+1}` is Hurwitz for every `j`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-isHurwitz-succ"
  (title := "Policy iteration: every new closed loop is Hurwitz")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then $A + BK_{[j+1]}$ is Hurwitz for every $j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- By induction on $j$ every $A_{[j]} = A + BK_{[j]}$ is Hurwitz; $j = 0$ is a
    hypothesis. If $A_{[j]}$ is Hurwitz, $P_{[j]}$ is symmetric and positive semidefinite, being
    the solution of a Lyapunov equation of a Hurwitz matrix with weight
    $Q + K_{[j]}^{\mathsf{T}} RK_{[j]} \ge 0$. Write $\Delta_{[j]} = K_{[j]} - K_{[j+1]}$.
    Substituting $A_{[j]} = A_{[j+1]} + B\Delta_{[j]}$ and $B^{\mathsf{T}} P_{[j]} =
    -RK_{[j+1]}$ into the equation for $P_{[j]}$ and expanding
    $K_{[j]}^{\mathsf{T}} RK_{[j]} = (K_{[j+1]} + \Delta_{[j]})^{\mathsf{T}} R(K_{[j+1]} +
    \Delta_{[j]})$ gives
    \[
    A_{[j+1]}^{\mathsf{T}} P_{[j]} + P_{[j]}A_{[j+1]} = -\bigl(C^{\mathsf{T}} C +
    K_{[j+1]}^{\mathsf{T}} RK_{[j+1]} + \Delta_{[j]}^{\mathsf{T}} R\Delta_{[j]}\bigr) .
    \]
    Let $A_{[j+1]}v = \lambda v$ with $v \in \mathbb{C}^n$, $v \ne 0$, and
    $\operatorname{Re}\lambda \ge 0$. Multiplying by $v^*$ and $v$,
    \[
    2\operatorname{Re}(\lambda)\,v^*P_{[j]}v = -\left\lVert Cv\right\rVert^2 -
    (K_{[j+1]}v)^*R(K_{[j+1]}v) - (\Delta_{[j]}v)^*R(\Delta_{[j]}v) ;
    \]
    the left side is nonnegative and the right side nonpositive, so $Cv = 0$ and
    $K_{[j+1]}v = 0$. Then $Av = A_{[j+1]}v = \lambda v$ with $Cv = 0$ and
    $\operatorname{Re}\lambda \ge 0$, which detectability of $(A, C)$ forbids. -/)]
theorem kleinman_care_isHurwitz_succ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    ∀ j, IsHurwitz (A + B * Kj (j + 1)) :=
  (kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).1

-- Policy iteration: each Lyapunov equation has exactly one solution
/-- Kleinman's policy iteration for the CARE is well defined. Under the hypotheses of
`kleinman_care_isHurwitz_succ`, for every `j` the Lyapunov equation
`(A + BK_j)ᵀX + X(A + BK_j) = -(Q + K_jᵀRK_j)` has exactly one solution `X` (namely `P_j`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-existsUnique-lyapunov"
  (title := "Policy iteration is well defined")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then for every $j$ there is exactly one $X \in \mathbb{R}^{n\times n}$ with
    \[
    (A + BK_{[j]})^{\mathsf{T}} X + X(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- $X = P_{[j]}$ is a solution by hypothesis. Every $A + BK_{[j]}$ is Hurwitz:
    for $j = 0$ by hypothesis, for $j \ge 1$ by \cref{thm:kleinman-care-isHurwitz-succ}. If $X$
    is another solution, $D = X - P_{[j]}$ solves the homogeneous equation
    $(A + BK_{[j]})^{\mathsf{T}} D + D(A + BK_{[j]}) = 0$, and for a Hurwitz matrix its only
    solution is $D = 0$. -/)]
theorem kleinman_care_existsUnique_lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    ∀ j, ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A + B * Kj j)ᵀ * X + X * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j) :=
  (kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).2.1

-- Policy iteration: the iterates stay above the CARE solution
/-- Kleinman's policy iteration for the CARE never undershoots: under the hypotheses of
`kleinman_care_isHurwitz_succ`, `P ≤ P_{j+1}` for every `j`, that is, `P_{j+1} - P` is positive
semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-posSemidef-succ-sub"
  (title := "Policy iteration: the iterates stay above the CARE solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then $P \le P_{[j+1]}$, that is, $P_{[j+1]} - P \ge 0$, for every $j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- Let $K = -R^{-1}B^{\mathsf{T}} P$. Since $P$ solves the CARE, for every gain
    $K'$
    \[
    (A + BK')^{\mathsf{T}} P + P(A + BK') = -\bigl(Q + K'^{\mathsf{T}} RK'\bigr) +
    (K' - K)^{\mathsf{T}} R(K' - K) .
    \]
    Subtracting this with $K' = K_{[j]}$ from the equation for $P_{[j]}$,
    \[
    (A + BK_{[j]})^{\mathsf{T}}(P_{[j]} - P) + (P_{[j]} - P)(A + BK_{[j]}) =
    -(K_{[j]} - K)^{\mathsf{T}} R(K_{[j]} - K) .
    \]
    The right side is $-W$ with $W \ge 0$, and $A + BK_{[j]}$ is Hurwitz
    (\cref{thm:kleinman-care-isHurwitz-succ}), so $P_{[j]} - P =
    \int_0^\infty e^{(A + BK_{[j]})^{\mathsf{T}} t}We^{(A + BK_{[j]})t}dt \ge 0$. Apply this to
    $j + 1$. -/)]
theorem kleinman_care_posSemidef_succ_sub {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    ∀ j, (Pj (j + 1) - P).PosSemidef := fun j =>
  ((kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).2.2.1 j).1

-- Policy iteration: the iterates decrease
/-- Kleinman's policy iteration for the CARE is monotone: under the hypotheses of
`kleinman_care_isHurwitz_succ`, `P_{j+1} ≤ P_j` for every `j`, that is, `P_j - P_{j+1}` is
positive semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-posSemidef-sub-succ"
  (title := "Policy iteration: the iterates decrease")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then $P_{[j+1]} \le P_{[j]}$, that is, $P_{[j]} - P_{[j+1]} \ge 0$, for every $j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- Write $A_{[j+1]} = A + BK_{[j+1]}$ and $\Delta_{[j]} = K_{[j]} - K_{[j+1]}$. As
    in the proof of \cref{thm:kleinman-care-isHurwitz-succ},
    \[
    A_{[j+1]}^{\mathsf{T}} P_{[j]} + P_{[j]}A_{[j+1]} = -\bigl(Q + K_{[j+1]}^{\mathsf{T}}
    RK_{[j+1]} + \Delta_{[j]}^{\mathsf{T}} R\Delta_{[j]}\bigr) ,
    \]
    and $P_{[j+1]}$ solves the same equation without the last term. Subtracting,
    \[
    A_{[j+1]}^{\mathsf{T}}(P_{[j]} - P_{[j+1]}) + (P_{[j]} - P_{[j+1]})A_{[j+1]} =
    -\Delta_{[j]}^{\mathsf{T}} R\Delta_{[j]} .
    \]
    Since $A_{[j+1]}$ is Hurwitz (\cref{thm:kleinman-care-isHurwitz-succ}) and
    $\Delta_{[j]}^{\mathsf{T}} R\Delta_{[j]} \ge 0$,
    $P_{[j]} - P_{[j+1]} = \int_0^\infty e^{A_{[j+1]}^{\mathsf{T}} t}\Delta_{[j]}^{\mathsf{T}}
    R\Delta_{[j]}e^{A_{[j+1]}t}dt \ge 0$. -/)]
theorem kleinman_care_posSemidef_sub_succ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    ∀ j, (Pj j - Pj (j + 1)).PosSemidef := fun j =>
  ((kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).2.2.1 j).2

-- Policy iteration: the iterates converge to the CARE solution
/-- Kleinman's policy iteration for the CARE converges: under the hypotheses of
`kleinman_care_isHurwitz_succ`, `P_j → P` as `j → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-tendsto"
  (title := "Policy iteration: the iterates converge to the CARE solution")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then $P_{[j]} \to P$ as $j \to \infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- By \cref{thm:kleinman-care-posSemidef-sub-succ} and
    \cref{thm:kleinman-care-posSemidef-succ-sub} (and its argument for $j = 0$), the sequence
    $P_{[j]}$ is nonincreasing and bounded below by $P$, so $z^{\mathsf{T}} P_{[j]}z$ converges
    for every $z$; by polarization $P_{[j]} \to P_\infty$ for a symmetric $P_\infty \ge P$. Then
    $K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} \to K_\infty = -R^{-1}B^{\mathsf{T}} P_\infty$, and
    passing to the limit in the equation for $P_{[j+1]}$,
    \[
    (A + BK_\infty)^{\mathsf{T}} P_\infty + P_\infty(A + BK_\infty) = -\bigl(Q +
    K_\infty^{\mathsf{T}} RK_\infty\bigr) ;
    \]
    with $K_\infty = -R^{-1}B^{\mathsf{T}} P_\infty$ this is the CARE for $P_\infty$. Now let
    $K = -R^{-1}B^{\mathsf{T}} P$. Since both $P$ and $P_\infty$ solve the CARE,
    \[
    (A + BK)^{\mathsf{T}}(P - P_\infty) + (P - P_\infty)(A + BK) = -(K - K_\infty)^{\mathsf{T}}
    R(K - K_\infty) ,
    \]
    and $A + BK$ is Hurwitz, so $P - P_\infty \ge 0$. Hence $P_\infty = P$. -/)]
theorem kleinman_care_tendsto {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    Tendsto Pj atTop (𝓝 P) :=
  (kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).2.2.2.1

-- Policy iteration: the gains converge to the optimal gain
/-- Kleinman's policy iteration for the CARE recovers the optimal gain: under the hypotheses of
`kleinman_care_isHurwitz_succ`, `K_j → K = -R⁻¹BᵀP` as `j → ∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 22.4. -/
@[blueprint "thm:kleinman-care-tendsto-gain"
  (title := "Policy iteration: the gains converge to the optimal gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = C^{\mathsf{T}} C$ and $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, with $(A, B)$ stabilizable (\cref{def:isStabilizable}) and $(A, C)$
    detectable (\cref{def:isDetectable}). Let $P \in \mathbb{R}^{n\times n}$ solve the CARE
    (\cref{def:isCARESolution}) with $A - BR^{-1}B^{\mathsf{T}} P$ Hurwitz
    (\cref{def:stability-isHurwitz}). Let $K_{[j]} \in \mathbb{R}^{m\times n}$ and
    $P_{[j]} \in \mathbb{R}^{n\times n}$, $j = 0, 1, 2, \dots$, satisfy: $A + BK_{[0]}$ is
    Hurwitz, and for every $j$
    \[
    (A + BK_{[j]})^{\mathsf{T}} P_{[j]} + P_{[j]}(A + BK_{[j]}) = -\bigl(Q + K_{[j]}^{\mathsf{T}}
    RK_{[j]}\bigr), \qquad K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} .
    \]
    Then $K_{[j]} \to K = -R^{-1}B^{\mathsf{T}} P$ as $j \to \infty$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~22.4.
  -/)
  (proof := /-- By \cref{thm:kleinman-care-tendsto}, $P_{[j]} \to P$; since
    $X \mapsto -R^{-1}B^{\mathsf{T}} X$ is continuous,
    $K_{[j+1]} = -R^{-1}B^{\mathsf{T}} P_{[j]} \to -R^{-1}B^{\mathsf{T}} P$, and a sequence
    converges when its shift by one does. -/)]
theorem kleinman_care_tendsto_gain {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hR : R.PosDef) (hQC : Q = Cᵀ * C) (hAB : IsStabilizable A B) (hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCARESolution A B Q R P)
    (hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hK0 : IsHurwitz (A + B * Kj 0))
    (hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    Tendsto Kj atTop (𝓝 (-(R⁻¹ * Bᵀ * P))) :=
  (kleinman_policy_iteration A B Q R C hR hQC hAB hAC P hP hPs Kj Pj hK0 hPj hKj).2.2.2.2

end PartsD

end PartsD

end LinearSystems
