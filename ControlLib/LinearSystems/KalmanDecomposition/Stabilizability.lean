/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.Observability.Gramian
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Architect

/-!
# Kalman decomposition, stabilizability and detectability

Chapter 15 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the reachable and unobservable subspaces of `(A, B, C)` over `ℝ`; the controllability and
observability decompositions and the modes they separate; the Kalman decomposition with an
explicit real change of basis, the block zero pattern, the dimensions of the four blocks and the
input–output map of the controllable and observable part; genericity of controllable and
observable pairs; BIBO stability through the Kalman form; stabilizability and detectability,
their PBH tests and duality, in continuous and discrete time.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib's
`KalmanDecomposition` (`KalmanDecomposition/Defs.lean`) works over `ℂ` with abstract
complements; George's form here is over `ℝ`, with a real basis matrix `P` and orthogonal
complements, and keeps his real unobservable subspace `unobsSub`. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Matrix.lean` -/

section S0

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l15:thm:ctrb): a sum over `Fin n` of a function vanishing off a
finset `s` is the sum over the increasing enumeration of `s`. -/
lemma sum_eq_sum_orderEmbOfFin_of_eq_zero {M : Type*} [AddCommMonoid M] (s : Finset (Fin n)) (f :
    Fin n → M)
    (hf : ∀ r, r ∉ s → f r = 0) : ∑ r, f r = ∑ b, f (s.orderEmbOfFin rfl b) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun r _ hr => hf r hr)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.sum_map]
  rfl

/-- Helper (no book label, l15:cor:ctrbmodes): rank–nullity for the left kernel: a matrix with
`r` rows has rank `r - dim {η | ηᵀM = 0}`. -/
lemma rank_add_finrank_ker_transpose_mulVecLin {K : Type*} [Field K] {r : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin r) ι K) :
    M.rank + Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = r := by
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l15:cor:ctrbmodes): a square matrix over a field has full rank iff
it is invertible. -/
lemma rank_eq_card_iff_isUnit {K : Type*} [Field K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K) :
    M.rank = r ↔ IsUnit M := by
  rw [rank_eq_iff_vecMul, ← vecMul_injective_iff_isUnit]
  constructor
  · intro h x y hxy
    change x ᵥ* M = y ᵥ* M at hxy
    have := h (x - y) (by rw [sub_vecMul, hxy, sub_self])
    exact sub_eq_zero.mp this
  · intro h η hη
    exact h (show η ᵥ* M = 0 ᵥ* M by rw [hη, zero_vecMul])

/-- Helper (no book label, l15:thm:dt): the `q`-th column of `MNK`. -/
lemma mul_mul_apply_eq_mulVec_mulVec_col {a b c d : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) (K : Matrix (Fin c) (Fin d) ℝ) (l : Fin a) (q : Fin d) :
    (M * N * K) l q = (M *ᵥ (N *ᵥ fun i => K i q)) l := by
  rw [Matrix.mul_assoc]
  rfl

/-- Helper (no book label, l15:thm:dt): a sum over the indices of `s`, in increasing order, is
the sum over `s`. -/
lemma sum_orderEmbOfFin_eq_sum_finset {M : Type*} [AddCommMonoid M] (s : Finset (Fin n)) (g : Fin n
    → M) :
    ∑ b : Fin s.card, g (s.orderEmbOfFin rfl b) = ∑ j ∈ s, g j := by
  rw [← Finset.sum_image (fun x _ y _ h => (s.orderEmbOfFin rfl).injective h)]
  congr 1
  have := Finset.range_orderEmbOfFin s rfl
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_coe, ← this]
  rfl

/-- Helper (no book label, l15:pro:generic): a real matrix with `n` rows has rank `n` iff
`det(MMᵀ) ≠ 0`. -/
lemma rank_eq_iff_det_mul_transpose_ne_zero {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ (M * Mᵀ).det ≠ 0 := by
  rw [rank_eq_iff_vecMul, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro h ⟨η, hη, h0⟩
    apply hη (h η ?_)
    have h2 : (η ᵥ* M) ⬝ᵥ (η ᵥ* M) = 0 := by
      calc (η ᵥ* M) ⬝ᵥ (η ᵥ* M) = (η ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ η) := by rw [mulVec_transpose]
        _ = (η ᵥ* (M * Mᵀ)) ⬝ᵥ η := by rw [dotProduct_mulVec, vecMul_vecMul]
        _ = 0 := by rw [h0, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp h2
  · rintro h η hη
    by_contra hne
    exact h ⟨η, hne, by rw [← vecMul_vecMul, hη, zero_vecMul]⟩

/-- Helper (no book label, l15:thm:io): a sum over a finite set of indices is the sum over its
increasing enumeration. -/
lemma sum_finset_eq_sum_orderEmbOfFin_real {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ j ∈ s, f j = ∑ a, f (s.orderEmbOfFin rfl a) := by
  conv_lhs => rw [← s.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

end S0

/-! ## From `Foundations/MatrixExp.lean` -/

section S4

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l15:thm:io): if `CAʲB = C'A'ʲB'` for every `j`, then
`Ce^{At}B = C'e^{A't}B'` for every `t` (term by term in the exponential series). -/
lemma mul_expm_mul_eq_of_mul_pow_mul_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) (h : ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B') (t : ℝ) :
    C * NormedSpace.exp ((t : ℝ) • A) * B = C' * NormedSpace.exp ((t : ℝ) • A') * B' := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin p) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C * M * B
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  let L' : Matrix (Fin k) (Fin k) ℝ →L[ℝ] Matrix (Fin p) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C' * M * B'
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL L
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A')).mapL L'
  have heq : (fun j : ℕ => L ((j.factorial⁻¹ : ℝ) • (t • A) ^ j)) =
      fun j : ℕ => L' ((j.factorial⁻¹ : ℝ) • (t • A') ^ j) := by
    funext j
    change C * ((j.factorial⁻¹ : ℝ) • (t • A) ^ j) * B =
      C' * ((j.factorial⁻¹ : ℝ) • (t • A') ^ j) * B'
    simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, h j]
  rw [heq] at h1
  exact h1.unique h2

end S4

/-! ## From `Foundations/Spectrum.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l15:cor:ctrbmodes): `s ∈ σ(M)` iff `rank (sI - M) < r`. -/
lemma mem_spectrum_iff_rank_lt {K : Type*} [Field K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (s : K) : s ∈ spectrum K M ↔ (s • (1 : Matrix (Fin r) (Fin r) K) - M).rank < r := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← rank_eq_card_iff_isUnit]
  have := (s • (1 : Matrix (Fin r) (Fin r) K) - M).rank_le_card_width
  rw [Fintype.card_fin] at this
  omega

end S7

/-! ## From `Stability/Lyapunov.lean` -/

section S11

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

end S11

/-! ## From `Structure/Controllability.lean` -/

section S13

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ControllableIn A B N`: the discrete-time system `x(t+1) = Ax(t) + Bu(t)` is controllable in
`N` steps, that is, every `x(0)` can be carried to every `x(N)` by some input sequence.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 13.6. -/
@[blueprint "def:controllableIn"
  (title := "Controllability in N steps")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $N \in \mathbb{N}$. The system $x(t+1) = Ax(t) + Bu(t)$ is \emph{controllable in $N$ steps}
    if for all $x_0, x_1 \in \mathbb{R}^n$ there is an input sequence $u$ with $x(0) = x_0$ and
    $x(N) = x_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~13.6.
  -/)]
def ControllableIn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, dtState A B x₀ u N = x₁

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
private theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* complexify A = μ • η ∧ η ᵥ* complexify B = 0 :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  (not_controllableOn_iff_exists_left_eigenvector A B hT).trans
    ⟨fun ⟨η, h0, μ, hA, hB⟩ => ⟨η, μ, h0, hA, hB⟩, fun ⟨η, μ, h0, hA, hB⟩ => ⟨η, h0, μ, hA, hB⟩⟩

/-- `l13:thm:dt` (part: rank 𝒞 = n, and then n steps suffice) — if every state
is reachable in some number of steps,
then `n` steps suffice, and this happens iff `rank 𝒞(A,B) = n`. -/
private theorem dt_reachable_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∃ N, ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (controllabilityMatrix A B).rank =
        n) ∧
      ((controllabilityMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨dt_controllable_exists_iff_rank_controllabilityMatrix A B,
    dt_controllable_of_rank_controllabilityMatrix A B⟩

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

end S13

/-! ## From `Structure/Observability.lean` -/

section S14

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:pbheig` Not observable iff some `λ ∈ ℂ` and nonzero `η ∈ ℂⁿ` have `Aη = λη` and
`Cη = 0`.
DECISION: "observable" on a fixed `[0, T]`, `T > 0`, as in the approved Ch. 13 PBH statements
(`not_controllableOn_iff_exists_left_eigvec`). -/
private theorem pbh_eigenvector_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ¬ ObservableOn A C T ↔
      ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ complexify A *ᵥ η = μ • η ∧ complexify C *ᵥ η = 0 :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  (not_observableOn_iff_exists_eigenvector A C T hT).trans
    ⟨fun ⟨η, h0, μ, hA, hC⟩ => ⟨μ, η, h0, hA, hC⟩, fun ⟨μ, η, h0, hA, hC⟩ => ⟨η, h0, μ, hA, hC⟩⟩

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

/-- `l14:thm:dt` (part: rank test, monotonicity, `n` steps) Observable in `N` steps iff
`rank 𝒪_N = n`; `𝓝(𝒪_N)` is nonincreasing in `N` and constant for `N ≥ n`; so observable in some
number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`, and then `n` steps suffice.
DECISION: "observable in some number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`" is stated as
`(∃ N, ObservableIn A C N) ↔ rank 𝒪 = n` together with `rank 𝒪 = rank 𝒪_n`. -/
private theorem dt_observable_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ N : ℕ, ObservableIn A C N ↔ (obsMatrixN A C N).rank = n) ∧
    (∀ N N' : ℕ, N ≤ N' →
      LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin) ∧
    (∀ N : ℕ, n ≤ N →
      LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin) ∧
    ((∃ N, ObservableIn A C N) ↔ (observabilityMatrix A C).rank = n) ∧
    (observabilityMatrix A C).rank = (obsMatrixN A C n).rank ∧
    ((observabilityMatrix A C).rank = n → ObservableIn A C n) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨fun N => observableIn_iff_rank_obsMatrixN A C N, fun N N' h => ker_obsMatrixN_antitone A C N N'
      h,
    fun N h => ker_obsMatrixN_eq_of_le A C N h, exists_observableIn_iff_rank_observabilityMatrix A
        C,
    rfl, observableIn_of_rank_observabilityMatrix A C⟩

end S14

/-! ## From `Structure/CanonicalForms.lean` -/

section S16

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l13:pro:companion` The controllable canonical form `(A_c, B_c)` (`Matrix.companion`,
`ccfB`) with `β₀ ≠ 0` is controllable for every choice of `α₀, …, α_{n-1}`, and
`det 𝒞(A_c, B_c) = (-1)^{n(n-1)/2} β₀ⁿ`.
DECISION: `𝒞` (single input) is made square by reindexing columns `(k, 0) ↦ k`. -/
private theorem companion_controllable (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    (∀ T : ℝ, 0 < T → ControllableOn (Matrix.companion α) (ccfB β₀) T) ∧
    ((controllabilityMatrix (Matrix.companion α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 :
        Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨controllableOn_companion α β₀ hβ, det_controllabilityMatrix_companion α β₀ hβ⟩

end S16

/-! ## From `Structure/Kalman.lean` -/

section S17

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `unobsSub A C`, the unobservable subspace `𝓝(A, C) = 𝓝(𝒪)` of `ẋ = Ax`, `y = Cx`: the null
space of the observability matrix `[C; CA; …; CA^{n-1}]`, a subspace of `ℝⁿ`. ControlLib's
`unobservableSubspace` is the same notion for complex matrices, written `⋂ₖ 𝓝(CAᵏ)`. With
`reachableSubspace` (`ℛ(A, B) = ℛ(𝒞)`) this is the book's Definition 15.1.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.1. -/
@[blueprint "def:unobsSub"
  (title := "Unobservable subspace (real)")
  (statement := /-- For $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, the
    \emph{unobservable subspace} of $(A, C)$ is the null space of the observability matrix
    (\cref{def:observabilityMatrix}):
    \[
    \mathcal N(A, C) = \mathcal N(\mathcal O)
    = \mathcal N\begin{bmatrix} C \\ CA \\ \vdots \\ CA^{n-1} \end{bmatrix}
    = \{ x \in \mathbb{R}^n : \mathcal O(A, C)x = 0 \} .
    \]
    Together with the reachable subspace $\mathcal R(A, B) = \mathcal R(\mathcal C)$
    (\cref{def:reachableSubspace}) this is Definition~15.1; \cref{def:unobservableSubspace} is
    the complex counterpart.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.1.
  -/)]
def unobsSub (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (observabilityMatrix A C).mulVecLin

/-- `dotPerp S`, the orthogonal complement `S^⊥ = {x | yᵀx = 0 for all y ∈ S}` of a subspace `S`
of `ℝⁿ` for the Euclidean inner product, written with the dot product. It equals Mathlib's
`(Matrix.toBilin' 1).orthogonal S` (`dotPerp_eq_orthogonal`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "def:dotPerp"
  (title := "Orthogonal complement in R^n")
  (statement := /-- For a subspace $S \subseteq \mathbb{R}^n$, its \emph{orthogonal complement}
    is
    \[
    S^\perp = \{ x \in \mathbb{R}^n : y^{\mathsf T}x = 0 \text{ for every } y \in S \} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)]
def dotPerp (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ y ∈ S, y ⬝ᵥ x = 0}
  add_mem' := by
    intro a b ha hb y hy
    simp [dotProduct_add, ha y hy, hb y hy]
  zero_mem' := by
    intro y _
    simp
  smul_mem' := by
    intro c x hx y hy
    simp [dotProduct_smul, hx y hy]

/-- `idxSet lo hi`, the index range `{i ∈ {0, …, n-1} | lo ≤ i < hi}`, indices counted from `0`.
In Theorems 15.1 and 15.2 the book's block `z₁ ∈ ℝᵏ` occupies `idxSet 0 k` and `z₂` occupies
`idxSet k n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "def:idxSet"
  (title := "Index range of a block")
  (statement := /-- For $a, b \in \mathbb{N}$, the \emph{index range} from $a$ to $b$ is the set
    of indices
    \[
    \{ i \in \{0, \dots, n-1\} : a \le i < b \} ,
    \]
    indices counted from $0$. In Theorem~15.1 the coordinates $z_1 \in \mathbb{R}^k$ occupy the
    range from $0$ to $k$ and $z_2$ the range from $k$ to $n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)]
def idxSet (lo hi : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo ≤ (i : ℕ) ∧ (i : ℕ) < hi

/-- `blk S T M`, the block `M_{ST}` of a matrix `M`: its entries in the rows of `S` and the
columns of `T`, both in increasing order. A block such as the book's `A₂₂` in Theorem 15.1 is
`blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "def:blk"
  (title := "Block of a matrix")
  (statement := /-- Let $M$ be a $k \times l$ matrix with entries in a set $R$, and let
    $S \subseteq \{0, \dots, k-1\}$ and $T \subseteq \{0, \dots, l-1\}$ have elements
    $s_0 < s_1 < \dots < s_{|S|-1}$ and $t_0 < t_1 < \dots < t_{|T|-1}$. The \emph{block}
    $M_{ST} \in R^{|S| \times |T|}$ is
    \[
    (M_{ST})_{ab} = M_{s_a t_b} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)]
def blk {R : Type*} {k l : ℕ} (S : Finset (Fin k)) (T : Finset (Fin l))
    (M : Matrix (Fin k) (Fin l) R) : Matrix (Fin S.card) (Fin T.card) R :=
  M.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)

/-- `rowsOf S M`, the block row `M_{S,:}` of a matrix `M`: its rows in `S`, in increasing order.
The book's `B₁` in Theorem 15.1 is `rowsOf (idxSet 0 k) (P⁻¹ * B)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "def:rowsOf"
  (title := "Block row of a matrix")
  (statement := /-- Let $M$ be a $k \times l$ matrix with entries in a set $R$, and let
    $S \subseteq \{0, \dots, k-1\}$ have elements $s_0 < s_1 < \dots < s_{|S|-1}$. The
    \emph{block row} $M_{S,:} \in R^{|S| \times l}$ is
    \[
    (M_{S,:})_{aj} = M_{s_a j} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)]
def rowsOf {R : Type*} {k l : ℕ} (S : Finset (Fin k)) (M : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin S.card) (Fin l) R :=
  M.submatrix (S.orderEmbOfFin rfl) id

/-- `colsOf T M`, the block column `M_{:,T}` of a matrix `M`: its columns in `T`, in increasing
order. The book's `C₁` in Theorem 15.2 is `colsOf (idxSet 0 k) (C * P)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "def:colsOf"
  (title := "Block column of a matrix")
  (statement := /-- Let $M$ be a $k \times l$ matrix with entries in a set $R$, and let
    $T \subseteq \{0, \dots, l-1\}$ have elements $t_0 < t_1 < \dots < t_{|T|-1}$. The
    \emph{block column} $M_{:,T} \in R^{k \times |T|}$ is
    \[
    (M_{:,T})_{ib} = M_{i t_b} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)]
def colsOf {R : Type*} {k l : ℕ} (T : Finset (Fin l)) (M : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin k) (Fin T.card) R :=
  M.submatrix id (T.orderEmbOfFin rfl)

/-- `IsCtrbBasis A B P`: `P` is the matrix of a basis `p₀, …, pₙ₋₁` of `ℝⁿ` whose first
`k = dim ℛ(A, B)` vectors lie in `ℛ(A, B)`, hence form a basis of it; that is, `P` is invertible
and its columns `pⱼ`, `j < k`, lie in `ℛ(A, B)`. These are the coordinates of the
controllability decomposition.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "def:isCtrbBasis"
  (title := "Basis adapted to the reachable subspace")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}). A matrix
    $P = [p_0\ \cdots\ p_{n-1}] \in \mathbb{R}^{n\times n}$ is a \emph{controllability basis
    matrix} for $(A, B)$ if $P$ is invertible and $p_j \in \mathcal R(A, B)$ for every $j < k$.
    Then $p_0, \dots, p_{k-1}$ is a basis of $\mathcal R(A, B)$ extended to a basis of
    $\mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)]
def IsCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧
    ∀ j : Fin n, (j : ℕ) < Module.finrank ℝ (reachableSubspace A B) → (fun i => P i j) ∈
        reachableSubspace A B

/-- `IsObsvBasis A C P`: `P` is the matrix of a basis `p₀, …, pₙ₋₁` of `ℝⁿ` whose last `n - k`
vectors, `k = rank 𝒪`, lie in `𝓝(A, C)`, hence form a basis of it; that is, `P` is invertible
and its columns `pⱼ`, `j ≥ k`, lie in `𝓝(A, C)`. These are the coordinates of the
observability decomposition.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "def:isObsvBasis"
  (title := "Basis adapted to the unobservable subspace")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$ and
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}). A matrix
    $P = [p_0\ \cdots\ p_{n-1}] \in \mathbb{R}^{n\times n}$ is an \emph{observability basis
    matrix} for $(A, C)$ if $P$ is invertible and $p_j \in \mathcal N(A, C)$
    (\cref{def:unobsSub}) for every $j \ge k$. Then $p_k, \dots, p_{n-1}$ is a basis of
    $\mathcal N(A, C)$ extended to a basis of $\mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)]
def IsObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧
    ∀ j : Fin n, (observabilityMatrix A C).rank ≤ (j : ℕ) → (fun i => P i j) ∈ unobsSub A C

/-- `kalZ A B C`, the four Kalman subspaces, indexed `0, 1, 2, 3` for the book's
`Z₁, Z₂, Z₃, Z₄`: with `𝒱_r = ℛ(A, B)` and `𝒱_uo = 𝓝(A, C)`, `Z₂ = 𝒱_r ∩ 𝒱_uo`,
`Z₁ = 𝒱_r ∩ Z₂^⊥`, `Z₃ = (𝒱_r + 𝒱_uo)^⊥` and `Z₄ = 𝒱_uo ∩ Z₂^⊥`. They form a direct sum
decomposition of `ℝⁿ` (`isInternal_kalZ`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "def:kalZ"
  (title := "Kalman subspaces")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $\mathcal V_{\mathrm r} = \mathcal R(A, B)$
    (\cref{def:reachableSubspace}) and $\mathcal V_{\mathrm{uo}} = \mathcal N(A, C)$
    (\cref{def:unobsSub}). The \emph{Kalman subspaces} of $(A, B, C)$ are
    \[
    Z_2 = \mathcal V_{\mathrm r} \cap \mathcal V_{\mathrm{uo}}, \qquad
    Z_1 = \mathcal V_{\mathrm r} \cap Z_2^\perp, \qquad
    Z_3 = (\mathcal V_{\mathrm r} + \mathcal V_{\mathrm{uo}})^\perp, \qquad
    Z_4 = \mathcal V_{\mathrm{uo}} \cap Z_2^\perp ,
    \]
    with $\perp$ the orthogonal complement in $\mathbb{R}^n$ (\cref{def:dotPerp}). In Lean they
    are indexed by $r - 1 \in \{0, 1, 2, 3\}$ for $Z_r$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)]
noncomputable def kalZ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Fin 4 → Submodule ℝ (Fin n → ℝ) :=
  ![reachableSubspace A B ⊓ dotPerp (reachableSubspace A B ⊓ unobsSub A C),
    reachableSubspace A B ⊓ unobsSub A C,
    dotPerp (reachableSubspace A B ⊔ unobsSub A C),
    unobsSub A C ⊓ dotPerp (reachableSubspace A B ⊓ unobsSub A C)]

/-- `kalIdx A B C r`, the indices of the block `z_{r+1}` of `z = (z₁, z₂, z₃, z₄)`,
`zᵢ ∈ ℝ^{nᵢ}`, `nᵢ = dim Zᵢ` (`kalZ`): block `r` (`r = 0, 1, 2, 3`) is the index range
`n₁ + ⋯ + n_r ≤ i < n₁ + ⋯ + n_{r+1}` (`idxSet`). It has `n_{r+1}` elements
(`card_kalIdx`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "def:kalIdx"
  (title := "Index blocks of the Kalman decomposition")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $n_i = \dim Z_i$. For $r = 1, \dots, 4$ the \emph{index block}
    $I_r$ of $z_r$ is the index range (\cref{def:idxSet})
    \[
    I_r = \{ i \in \{0, \dots, n-1\} : n_1 + \dots + n_{r-1} \le i < n_1 + \dots + n_r \} .
    \]
    In Lean the blocks are indexed by $r - 1 \in \{0, 1, 2, 3\}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)]
noncomputable def kalIdx (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r : Fin 4) : Finset (Fin n) :=
  idxSet (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < r), Module.finrank ℝ (kalZ A B C i))
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i ≤ r), Module.finrank ℝ (kalZ A B C i))

/-- `IsKalmanBasis A B C P`: `P` is the matrix of a basis of `ℝⁿ` formed by a basis of `Z₁`
followed by bases of `Z₂`, `Z₃`, `Z₄`; that is, `P` is invertible and its columns with indices
in block `r` (`kalIdx A B C r`) lie in `Zᵣ₊₁` (`kalZ A B C r`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "def:isKalmanBasis"
  (title := "Kalman basis")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $I_1, \dots, I_4$ their index blocks (\cref{def:kalIdx}). A matrix
    $P = [p_0\ \cdots\ p_{n-1}] \in \mathbb{R}^{n\times n}$ is a \emph{Kalman basis matrix} if
    $P$ is invertible and $p_j \in Z_r$ for every $r$ and every $j \in I_r$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)]
def IsKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧ ∀ r : Fin 4, ∀ j ∈ kalIdx A B C r, (fun i => P i j) ∈ kalZ A B C r

/-- Helper (no book label, l15:pro:extremal): `𝒞v = ∑ₖ AᵏB vₖ`, the product of the
controllability matrix with a vector, split by block columns. -/
lemma ctrbMatrix_mulVec_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n × Fin m → ℝ) :
    controllabilityMatrix A B *ᵥ v = ∑ k : Fin n, (A ^ (k : ℕ) * B) *ᵥ fun j => v (k, j) := by
  ext i
  simp only [mulVec, dotProduct, controllabilityMatrix, of_apply, Fintype.sum_prod_type,
      Finset.sum_apply]

/-- Helper (no book label, l15:thm:ctrb): the index range `lo ≤ i < hi` of `Fin n`, `hi ≤ n`,
has `hi - lo` elements. -/
lemma idxSet_card (lo hi : ℕ) (h : hi ≤ n) :
    (idxSet lo hi : Finset (Fin n)).card = hi - lo := by
  have : (idxSet lo hi : Finset (Fin n)).map Fin.valEmbedding = Finset.Ico lo hi := by
    ext x
    simp only [idxSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi', rfl⟩; exact hi'
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

/-- Helper (no book label, l15:thm:ctrb): the `a`-th element of the index range `lo ≤ i < hi`
is `lo + a`. -/
lemma idxSet_orderEmbOfFin_val (lo hi : ℕ) (h : hi ≤ n)
    (a : Fin (idxSet lo hi : Finset (Fin n)).card) :
    (((idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl a : Fin n) : ℕ) = lo + a := by
  have hc := idxSet_card lo hi h
  let f : Fin (idxSet lo hi : Finset (Fin n)).card → Fin n := fun b =>
    ⟨lo + b, by have := lt_of_lt_of_eq b.2 hc; omega⟩
  have hf : f = (idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun b => ?_) (fun b c hbc => ?_)
    · have := lt_of_lt_of_eq b.2 hc
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, f]
      omega
    · change lo + (b : ℕ) < lo + c
      have : (b : ℕ) < c := hbc
      omega
  rw [← hf]

/-- Helper (no book label, l15:thm:ctrb): `P⁻¹` applied to the `j`-th column of `P` is the
`j`-th unit vector. -/
lemma inv_mulVec_col_eq_single (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : Fin n) :
    P⁻¹ *ᵥ (fun i => P i j) = Pi.single j 1 := by
  ext i
  rw [show (P⁻¹ *ᵥ fun r => P r j) i = (P⁻¹ * P) i j from rfl, nonsing_inv_mul P hP,
    Matrix.one_apply, Pi.single_apply]

/-- Helper (no book label, l15:thm:ctrb): if the first `k` columns of an invertible `P` lie in a
subspace `W` of dimension `k`, then `P⁻¹v` vanishes below row `k` for every `v ∈ W`. -/
lemma inv_mulVec_apply_eq_zero_of_first_cols_mem (W : Submodule ℝ (Fin n → ℝ)) (P : Matrix (Fin n)
    (Fin n) ℝ)
    (hP : IsUnit P.det) (k : ℕ) (hk : Module.finrank ℝ W = k) (hkn : k ≤ n)
    (hcol : ∀ j : Fin n, (j : ℕ) < k → (fun i => P i j) ∈ W) :
    ∀ v ∈ W, ∀ i : Fin n, k ≤ (i : ℕ) → (P⁻¹ *ᵥ v) i = 0 := by
  let f : Fin k → (Fin n → ℝ) := fun a i => P i (Fin.castLE hkn a)
  have hli : LinearIndependent ℝ f := by
    have h := (linearIndependent_col_iff_isUnit (A := P)).mpr
      ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
    exact h.comp _ (Fin.castLE_injective hkn)
  have hle : Submodule.span ℝ (Set.range f) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hcol _ a.2)
  have heq : Submodule.span ℝ (Set.range f) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hk]
  intro v hv i hi
  rw [← heq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mulVec_smul, Pi.smul_apply, inv_mulVec_col_eq_single P hP, Pi.single_apply, ite_eq_right,
      smul_zero]
  intro h
  have : (i : ℕ) = a := by rw [h]; rfl
  omega

/-- Helper (no book label, l15:thm:ctrb): every index `i < k` is an element of the increasing
enumeration of `idxSet 0 k`, and every `k ≤ i` one of `idxSet k n`. -/
lemma exists_idxSet_orderEmbOfFin_eq (lo hi : ℕ) (i : Fin n) (h : lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) :
    ∃ a, (idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl a = i := by
  have hm : i ∈ (idxSet lo hi : Finset (Fin n)) := by simp [idxSet, h]
  have : i ∈ Set.range ((idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hm
  exact this

/-- Helper (no book label, l15:cor:ctrbmodes): for a block-triangular pair `(Â, B̂)`
(`Â₂₁ = 0`, `B̂₂ = 0`) whose block `(Â₁₁, B̂₁)` passes the PBH test at `s`, the left kernels
of `[sI - Â, B̂]` and of `sI - Â₂₂` have the same dimension. -/
lemma finrank_ker_pbh_transpose_eq_blk {K : Type*} [Field K] (k : ℕ) (hkn : k ≤ n)
    (Ah : Matrix (Fin n) (Fin n) K) (Bh : Matrix (Fin n) (Fin m) K) (s : K)
    (hA : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ah i j = 0)
    (hB : ∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bh i l = 0)
    (hpbh : ∀ x, x ᵥ* blk (idxSet 0 k) (idxSet 0 k) Ah = s • x →
      x ᵥ* rowsOf (idxSet 0 k) Bh = 0 → x = 0) :
    Module.finrank K (LinearMap.ker
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh)ᵀ.mulVecLin) =
    Module.finrank K (LinearMap.ker
      (s • (1 : Matrix _ _ K) - blk (idxSet k n) (idxSet k n) Ah)ᵀ.mulVecLin) := by
  classical
  set e₁ := (idxSet 0 k : Finset (Fin n)).orderEmbOfFin rfl with he₁def
  set e₂ := (idxSet k n : Finset (Fin n)).orderEmbOfFin rfl with he₂def
  have he₁ : ∀ a, ((e₁ a : Fin n) : ℕ) < k := fun a => by
    rw [idxSet_orderEmbOfFin_val 0 k hkn a, Nat.zero_add]
    exact lt_of_lt_of_eq a.2 (by rw [idxSet_card 0 k hkn, Nat.sub_zero])
  have he₂ : ∀ b, k ≤ ((e₂ b : Fin n) : ℕ) := fun b => by
    rw [idxSet_orderEmbOfFin_val k n le_rfl b]; omega
  -- left kernel of a `fromCols`
  have hsplit : ∀ η : Fin n → K,
      η ᵥ* fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh = 0 ↔
        η ᵥ* Ah = s • η ∧ η ᵥ* Bh = 0 := by
    intro η
    have hel : ∀ (f : Fin n → K) (g : Fin m → K), Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
      fun f g => ⟨fun h => ⟨funext fun j => congrFun h (Sum.inl j),
        funext fun j => congrFun h (Sum.inr j)⟩,
        fun ⟨h1, h2⟩ => by rw [h1, h2]; exact Sum.elim_zero_zero⟩
    rw [vecMul_fromCols, hel, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]
  have hsq : ∀ {c : ℕ} (M : Matrix (Fin c) (Fin c) K) (ξ : Fin c → K),
      ξ ᵥ* (s • (1 : Matrix (Fin c) (Fin c) K) - M) = 0 ↔ ξ ᵥ* M = s • ξ := by
    intro c M ξ
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]
  let E : Matrix (Fin (idxSet k n : Finset (Fin n)).card) (Fin n) K :=
    (1 : Matrix (Fin n) (Fin n) K).submatrix e₂ id
  have hφ₂ : ∀ ξ b, (ξ ᵥ* E) (e₂ b) = ξ b := by
    intro ξ b
    simp [E, vecMul, dotProduct, Matrix.one_apply, e₂.injective.eq_iff]
  have hφ₁ : ∀ ξ (i : Fin n), (i : ℕ) < k → (ξ ᵥ* E) i = 0 := by
    intro ξ i hi
    simp only [E, vecMul, dotProduct, submatrix_apply, id, Matrix.one_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right, mul_zero]
    intro h
    have := he₂ b
    rw [h] at this
    omega
  let φ := Eᵀ.mulVecLin
  have hφ : ∀ ξ, φ ξ = ξ ᵥ* E := fun ξ => by
    simp only [φ, mulVecLin_apply, mulVec_transpose]
  have hinj : Function.Injective φ := by
    intro ξ ξ' h
    ext b
    rw [← hφ₂ ξ, ← hφ₂ ξ', ← hφ, ← hφ, h]
  have hmap : LinearMap.ker (fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh)ᵀ.mulVecLin =
      (LinearMap.ker (s • (1 : Matrix _ _ K) -
        blk (idxSet k n) (idxSet k n) Ah)ᵀ.mulVecLin).map φ := by
    ext η
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, Submodule.mem_map]
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      -- the first block of `η` vanishes by PBH for `(Â₁₁, B̂₁)`
      have hx : (fun a => η (e₁ a)) = 0 := by
        refine hpbh _ ?_ ?_
        · ext a
          have := congrFun h1 (e₁ a)
          simp only [vecMul, dotProduct, Pi.smul_apply] at this ⊢
          rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
          · rfl
          · intro r hr
            have : k ≤ (r : ℕ) := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              omega
            rw [hA r _ this (he₁ a), mul_zero]
        · ext l
          have := congrFun h2 l
          simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
          rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
          · rfl
          · intro r hr
            have : k ≤ (r : ℕ) := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              omega
            rw [hB r l this, mul_zero]
      have hη0 : ∀ i : Fin n, (i : ℕ) < k → η i = 0 := by
        intro i hi
        obtain ⟨a, rfl⟩ := exists_idxSet_orderEmbOfFin_eq 0 k i ⟨Nat.zero_le _, hi⟩
        exact congrFun hx a
      refine ⟨fun b => η (e₂ b), ?_, ?_⟩
      · rw [hsq]
        ext b
        have := congrFun h1 (e₂ b)
        simp only [vecMul, dotProduct, Pi.smul_apply] at this ⊢
        rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet k n : Finset (Fin n))]
        · rfl
        · intro r hr
          have : (r : ℕ) < k := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hr
            by_contra h'
            exact hr (by omega) r.2
          rw [hη0 r this, zero_mul]
      · rw [hφ]
        ext i
        by_cases hi : (i : ℕ) < k
        · rw [hφ₁ _ i hi, hη0 i hi]
        · obtain ⟨b, rfl⟩ := exists_idxSet_orderEmbOfFin_eq k n i ⟨by omega, i.2⟩
          rw [hφ₂]
    · rintro ⟨ξ, hξ, rfl⟩
      rw [hsq] at hξ
      rw [hφ]
      have hφ₁' := hφ₁ ξ
      have hφ₂' := hφ₂ ξ
      generalize ξ ᵥ* E = η at hφ₁' hφ₂' ⊢
      constructor
      · ext j
        simp only [vecMul, dotProduct, Pi.smul_apply]
        by_cases hj : (j : ℕ) < k
        · rw [hφ₁' j hj, smul_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : (r : ℕ) < k
          · rw [hφ₁' r hr, zero_mul]
          · rw [hA r j (by omega) hj, mul_zero]
        · obtain ⟨b, rfl⟩ := exists_idxSet_orderEmbOfFin_eq k n j ⟨by omega, j.2⟩
          have hξb := congrFun hξ b
          rw [Pi.smul_apply] at hξb
          rw [hφ₂', ← hξb, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet k n : Finset (Fin n))]
          · simp only [vecMul, dotProduct]
            exact Finset.sum_congr rfl fun b' _ => by rw [← hφ₂' b']; rfl
          · intro r hr
            have : (r : ℕ) < k := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hr
              by_contra h'
              exact hr (by omega) r.2
            rw [hφ₁' r this, zero_mul]
      · ext l
        simp only [vecMul, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : (r : ℕ) < k
        · rw [hφ₁' r hr, zero_mul]
        · rw [hB r l (by omega), mul_zero]
  rw [hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hinj _)).symm

/-- Helper (no book label, l15:cor:ctrbmodes): a change of basis does not change the rank of
the PBH matrix `[sI - A, B]`. -/
lemma rank_pbh_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (s : ℂ) :
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify (P⁻¹ * A * P)) (complexify (P⁻¹ *
        B))).rank =
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank := by
  have hQP : complexify P⁻¹ * complexify P = 1 := by rw [← complexify_mul, nonsing_inv_mul P hP,
      complexify_one]
  have hPQ : complexify P * complexify P⁻¹ = 1 := by rw [← complexify_mul, mul_nonsing_inv P hP,
      complexify_one]
  have hF : fromBlocks (complexify P⁻¹) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ) *
      fromBlocks (complexify P) 0 0 1 = 1 := by
    rw [fromBlocks_multiply, hQP]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    exact fromBlocks_one
  have heq : fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify (P⁻¹ * A * P)) (complexify
      (P⁻¹ * B)) =
      (complexify P⁻¹ * fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)
          :
        Matrix (Fin n) (Fin n ⊕ Fin m) ℂ) *
        (fromBlocks (complexify P) 0 0 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, complexify_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]
  rw [heq, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse hF),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse hQP)]

/-- Helper (no book label, l15:cor:ctrbmodes): the square block of `M` on the indices with
`b i = a` has the characteristic polynomial of `blk s s M` when `s` is that index set. -/
lemma charpoly_toSquareBlock_bool_eq_blk {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (b : Fin n → Bool) (a : Bool) (s : Finset (Fin n)) (hs : ∀ i, i ∈ s ↔ b i = a) :
    (M.toSquareBlock b a).charpoly = (blk s s M).charpoly := by
  let σ : Fin s.card ≃ {i // b i = a} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight hs)
  have hσ : ∀ x, ((σ x : {i // b i = a}) : Fin n) = s.orderEmbOfFin rfl x := fun x => by
    simp [σ, Finset.coe_orderIsoOfFin_apply]
  have : blk s s M = reindex σ.symm σ.symm (M.toSquareBlock b a) := by
    ext x y
    simp [blk, toSquareBlock_def, hσ]
  rw [this, charpoly_reindex]

/-- Helper (no book label, l15:cor:ctrbmodes): if `M i j = 0` for `i ≥ k > j`, then
`det(sI - M) = det(sI - M₁₁) det(sI - M₂₂)` (characteristic polynomials). -/
lemma charpoly_eq_mul_blk_of_blockTriangular {R : Type*} [CommRing R] (k : ℕ) (M : Matrix (Fin n)
    (Fin n) R)
    (hM : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → M i j = 0) :
    M.charpoly = (blk (idxSet 0 k) (idxSet 0 k) M).charpoly *
      (blk (idxSet k n) (idxSet k n) M).charpoly := by
  classical
  let b : Fin n → Bool := fun i => decide (k ≤ (i : ℕ))
  have hb : M.BlockTriangular b := by
    intro i j hij
    have hj : b j = false := by
      cases h : b j
      · rfl
      · rw [h] at hij; exact absurd hij (by simp)
    have hi : b i = true := by
      cases h : b i
      · rw [h] at hij; exact absurd hij (by simp)
      · rfl
    simp only [b, decide_eq_false_iff_not, not_le, decide_eq_true_eq] at hj hi
    exact hM i j hi hj
  rw [hb.charpoly, Finset.prod_subset (Finset.subset_univ (Finset.image b Finset.univ))]
  · rw [Fintype.prod_bool, mul_comm,
      charpoly_toSquareBlock_bool_eq_blk M b false (idxSet 0 k) (fun i => by simp [idxSet, b]),
      charpoly_toSquareBlock_bool_eq_blk M b true (idxSet k n) (fun i => by simp [idxSet, b])]
  · intro a _ ha
    have : IsEmpty {i // b i = a} := ⟨fun ⟨i, hi⟩ => ha (Finset.mem_image.mpr ⟨i, by simp, hi⟩)⟩
    exact charpoly_isEmpty

/-- Helper (no book label, l15:thm:obsv): if the last `n - k` columns of an invertible `P` lie in
a subspace `W` of dimension `n - k`, then `P⁻¹v` vanishes above row `k` for every `v ∈ W`. -/
lemma inv_mulVec_apply_eq_zero_of_last_cols_mem (W : Submodule ℝ (Fin n → ℝ)) (P : Matrix (Fin n)
    (Fin n) ℝ)
    (hP : IsUnit P.det) (k : ℕ) (hk : Module.finrank ℝ W = n - k)
    (hcol : ∀ j : Fin n, k ≤ (j : ℕ) → (fun i => P i j) ∈ W) :
    ∀ v ∈ W, ∀ i : Fin n, (i : ℕ) < k → (P⁻¹ *ᵥ v) i = 0 := by
  let g : Fin (n - k) → Fin n := fun a => ⟨k + a, by omega⟩
  have hg : Function.Injective g := fun a b h => by
    simp only [g, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Fin.ext h
  let f : Fin (n - k) → (Fin n → ℝ) := fun a i => P i (g a)
  have hli : LinearIndependent ℝ f := by
    have h := (linearIndependent_col_iff_isUnit (A := P)).mpr
      ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
    exact h.comp _ hg
  have hle : Submodule.span ℝ (Set.range f) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hcol _ (Nat.le_add_right k a))
  have heq : Submodule.span ℝ (Set.range f) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hk]
  intro v hv i hi
  rw [← heq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hcolv : P⁻¹ *ᵥ f a = Pi.single (g a) 1 := by
    ext r
    rw [show (P⁻¹ *ᵥ f a) r = (P⁻¹ * P) r (g a) from rfl, nonsing_inv_mul P hP,
      Matrix.one_apply, Pi.single_apply]
  rw [mulVec_smul, Pi.smul_apply, hcolv, Pi.single_apply, ite_eq_right, smul_zero]
  intro h
  have : (i : ℕ) = k + a := by rw [h]
  omega

/-- Helper (no book label, l15:thm:obsv): duality for the decompositions: if `P` is an
observability basis of `(A, C)`, then `(P⁻¹)ᵀ` is a controllability basis of `(Aᵀ, Cᵀ)`, and
`dim ℛ(Aᵀ, Cᵀ) = rank 𝒪(A, C)`. -/
lemma isCtrbBasis_transpose_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin
    n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    Module.finrank ℝ (reachableSubspace Aᵀ Cᵀ) = (observabilityMatrix A C).rank ∧
      IsCtrbBasis Aᵀ Cᵀ (P⁻¹)ᵀ := by
  have hR : reachableSubspace Aᵀ Cᵀ = LinearMap.range (observabilityMatrix A C)ᵀ.mulVecLin := by
    rw [reachableSubspace, obsMatrix_transpose]
  have hfin : Module.finrank ℝ (reachableSubspace Aᵀ Cᵀ) = (observabilityMatrix A C).rank := by
    rw [hR, ← rank_transpose]
    rfl
  refine ⟨hfin, ?_, fun j hj => ?_⟩
  · rw [det_transpose, Matrix.det_nonsing_inv]
    exact hP.1.ringInverse
  · rw [hfin] at hj
    rw [hR]
    refine mem_range_of_orth_ker _ _ fun z hz => ?_
    rw [transpose_transpose] at hz
    have hnull := LinearMap.finrank_range_add_finrank_ker (observabilityMatrix A C).mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hdim : Module.finrank ℝ (unobsSub A C) = n - (observabilityMatrix A C).rank := by
      change Module.finrank ℝ (LinearMap.ker (observabilityMatrix A C).mulVecLin) = _
      have : (observabilityMatrix A C).rank =
          Module.finrank ℝ (LinearMap.range (observabilityMatrix A C).mulVecLin) := rfl
      omega
    have := inv_mulVec_apply_eq_zero_of_last_cols_mem (unobsSub A C) P hP.1 _ hdim hP.2 z hz j hj
    rw [← this]
    rfl

/-- Helper (no book label, l15:thm:obsv): with `Q = (P⁻¹)ᵀ`, `Q⁻¹AᵀQ = (P⁻¹AP)ᵀ` and
`Q⁻¹Cᵀ = (CP)ᵀ`. -/
lemma similarity_transpose_inv (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (P⁻¹)ᵀ⁻¹ * Aᵀ * (P⁻¹)ᵀ = (P⁻¹ * A * P)ᵀ ∧ (P⁻¹)ᵀ⁻¹ * Cᵀ = (C * P)ᵀ := by
  rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv P hP]
  exact ⟨by rw [transpose_mul, transpose_mul, Matrix.mul_assoc], by rw [transpose_mul]⟩

/-- Helper (no book label, l15:thm:kalman): `dotPerp` is the orthogonal complement for the
dot-product bilinear form. -/
lemma dotPerp_eq_orthogonal (S : Submodule ℝ (Fin n → ℝ)) :
    dotPerp S = (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) ℝ)).orthogonal S := by
  ext x
  simp [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff,
    Matrix.toBilin'_apply']

/-- Helper (no book label, l15:thm:kalman): `ℝⁿ = S ⊕ S^⊥` for the dot product. -/
lemma isCompl_dotPerp (S : Submodule ℝ (Fin n → ℝ)) : IsCompl S (dotPerp S) := by
  rw [dotPerp_eq_orthogonal]
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ?_).2 ?_
  · intro x y h
    simpa [Matrix.toBilin'_apply', dotProduct_comm] using h
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [← dotPerp_eq_orthogonal] at hx'
    exact dotProduct_self_eq_zero.mp (hx' x hx)

/-- Helper (no book label, l15:thm:kalman): a vector in `S` and in `S^⊥` is zero. -/
lemma eq_zero_of_mem_dotPerp {S : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S)
    (hx' : x ∈ dotPerp S) : x = 0 :=
  dotProduct_self_eq_zero.mp (hx' x hx)

/-- Helper (no book label, l15:thm:kalman): if `W ≤ X`, then `X = (X ∩ W^⊥) ⊕ W`. -/
lemma inf_dotPerp_sup_eq_of_le {W X : Submodule ℝ (Fin n → ℝ)} (h : W ≤ X) :
    X = X ⊓ dotPerp W ⊔ W ∧ Disjoint (X ⊓ dotPerp W) W := by
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left h), ?_⟩
  · have hx' : x ∈ W ⊔ dotPerp W := by rw [(isCompl_dotPerp W).sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx'
    have hbX : b ∈ X := by
      have := X.sub_mem hx (h ha)
      rwa [add_sub_cancel_left] at this
    rw [add_comm]
    exact Submodule.add_mem_sup ⟨hbX, hb⟩ ha
  · exact ((isCompl_dotPerp W).disjoint.symm.mono_left inf_le_right)

/-- Helper (no book label, l15:thm:kalman (iii)): the dimensions of the Kalman subspaces:
`n₁ + n₂ = dim 𝒱_r`, `n₂ + n₄ = dim 𝒱_uo`, `n₁ + n₂ + n₃ + n₄ = n`. -/
lemma finrank_kalZ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) =
      Module.finrank ℝ (reachableSubspace A B) ∧
    Module.finrank ℝ (kalZ A B C 1) + Module.finrank ℝ (kalZ A B C 3) =
      Module.finrank ℝ (unobsSub A C) ∧
    Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n := by
  set R := reachableSubspace A B
  set U := unobsSub A C
  have hR := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := R) inf_le_left
  have hU := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := U) inf_le_right
  have e0 : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) =
      Module.finrank ℝ R := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ dotPerp (R ⊓ U)) (R ⊓ U)
    rw [← hR.1, disjoint_iff.mp hR.2, finrank_bot, add_zero] at this
    exact this.symm
  have e3 : Module.finrank ℝ (kalZ A B C 1) + Module.finrank ℝ (kalZ A B C 3) =
      Module.finrank ℝ U := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ dotPerp (R ⊓ U)) (R ⊓ U)
    rw [← hU.1, disjoint_iff.mp hU.2, finrank_bot, add_zero] at this
    rw [add_comm]
    exact this.symm
  have e2 := Submodule.finrank_add_eq_of_isCompl (isCompl_dotPerp (R ⊔ U))
  have e4 := Submodule.finrank_sup_add_finrank_inf_eq R U
  rw [Module.finrank_fin_fun] at e2
  have e2' : Module.finrank ℝ (R ⊔ U : Submodule ℝ (Fin n → ℝ)) +
      Module.finrank ℝ (kalZ A B C 2) = n := e2
  have e4' : Module.finrank ℝ (R ⊔ U : Submodule ℝ (Fin n → ℝ)) +
      Module.finrank ℝ (kalZ A B C 1) = Module.finrank ℝ R + Module.finrank ℝ U := e4
  refine ⟨e0, e3, ?_⟩
  omega

/-- Helper (no book label, l15:thm:kalman): membership in an index range. -/
lemma mem_idxSet {lo hi : ℕ} {i : Fin n} : i ∈ (idxSet lo hi : Finset (Fin n)) ↔
    lo ≤ (i : ℕ) ∧ (i : ℕ) < hi := by
  simp [idxSet]

/-- The index range `lo ≤ i < hi` of `Fin n`, `hi ≤ n`, has `hi - lo` elements (truncated
subtraction). In Theorems 15.1 and 15.2 this gives the block sizes: `idxSet 0 k` has `k`
elements and `idxSet k n` has `n - k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "thm:card-idxSet"
  (title := "Size of an index range")
  (latexEnv := "lemma")
  (statement := /-- Let $a, b \in \mathbb{N}$ with $b \le n$. The index range
    $\{ i \in \{0, \dots, n-1\} : a \le i < b \}$ (\cref{def:idxSet}) has $\max(b - a, 0)$
    elements. In particular, for $k \le n$, the blocks of $z_1$ and $z_2$ in Theorems~15.1
    and~15.2 have $k$ and $n - k$ indices.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)
  (proof := /-- Since $b \le n$, the range is $\{a, a + 1, \dots, b - 1\}$ read in
    $\{0, \dots, n-1\}$. -/)]
lemma card_idxSet {lo hi : ℕ} (hhi : hi ≤ n) :
    (idxSet lo hi : Finset (Fin n)).card = hi - lo := by
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_map, mem_idxSet, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- Helper (no book label, l15:thm:kalman): if the columns `pⱼ`, `j ∈ J`, of an invertible `P`
lie in `Z` and `|J| = dim Z`, then every `v ∈ Z` has `P⁻¹v` supported in `J`. -/
lemma inv_mulVec_apply_eq_zero_of_notMem (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (J :
    Finset (Fin n))
    (Z : Submodule ℝ (Fin n → ℝ)) (hJ : ∀ j ∈ J, (fun i => P i j) ∈ Z)
    (hcard : J.card = Module.finrank ℝ Z) {v : Fin n → ℝ} (hv : v ∈ Z) {i : Fin n}
    (hi : i ∉ J) : (P⁻¹ *ᵥ v) i = 0 := by
  classical
  set b : J → (Fin n → ℝ) := fun j => fun i => P i j with hb
  have hli : LinearIndependent ℝ b := by
    have := Matrix.linearIndependent_cols_of_det_ne_zero hP.ne_zero
    exact this.comp (fun j : J => (j : Fin n)) Subtype.val_injective
  have hspan : Submodule.span ℝ (Set.range b) = Z := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hJ j j.2
    · rw [finrank_span_eq_card hli, Fintype.card_coe, hcard]
  rw [← hspan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hcol : ∀ j : J, P⁻¹ *ᵥ b j = Pi.single (j : Fin n) 1 := by
    intro j
    have : b j = P *ᵥ Pi.single (j : Fin n) 1 := by
      ext k; simp [hb, Matrix.mulVec_single]
    rw [this, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_smul, hcol, Pi.smul_apply, Pi.single_apply, ite_eq_right]
  · simp
  · rintro rfl; exact hi j.2

/-- Helper (no book label, l15:thm:kalman): the four Kalman index blocks are the consecutive
ranges of lengths `n₁, n₂, n₃, n₄`. -/
lemma kalIdx_eq_idxSet_of_finrank (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {d₀ d₁ d₂ d₃ : ℕ}
    (h₀ : Module.finrank ℝ (kalZ A B C 0) = d₀) (h₁ : Module.finrank ℝ (kalZ A B C 1) = d₁)
    (h₂ : Module.finrank ℝ (kalZ A B C 2) = d₂) (h₃ : Module.finrank ℝ (kalZ A B C 3) = d₃) :
    kalIdx A B C 0 = idxSet 0 d₀ ∧ kalIdx A B C 1 = idxSet d₀ (d₀ + d₁) ∧
    kalIdx A B C 2 = idxSet (d₀ + d₁) (d₀ + d₁ + d₂) ∧
    kalIdx A B C 3 = idxSet (d₀ + d₁ + d₂) (d₀ + d₁ + d₂ + d₃) := by
  subst h₀ h₁ h₂ h₃
  simp [kalIdx, Finset.sum_filter, Fin.sum_univ_four, add_assoc]

/-- Helper (no book label, l15:thm:kalman): the Kalman index blocks partition `{0, …, n-1}`
and have sizes `nᵣ = dim Zᵣ`. -/
lemma kalIdx_partition (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r : Fin 4, (kalIdx A B C r).card = Module.finrank ℝ (kalZ A B C r)) ∧
    (∀ i : Fin n, ∃ r : Fin 4, i ∈ kalIdx A B C r) ∧
    (∀ r r' : Fin 4, r ≠ r' → ∀ i ∈ kalIdx A B C r, i ∉ kalIdx A B C r') := by
  obtain ⟨-, -, e⟩ := finrank_kalZ A B C
  obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet_of_finrank A B C rfl rfl rfl rfl
  have hc : ∀ r : Fin 4, (kalIdx A B C r).card = Module.finrank ℝ (kalZ A B C r) := by
    intro r
    fin_cases r
    · change (kalIdx A B C 0).card = Module.finrank ℝ (kalZ A B C 0)
      rw [k0, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 1).card = Module.finrank ℝ (kalZ A B C 1)
      rw [k1, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 2).card = Module.finrank ℝ (kalZ A B C 2)
      rw [k2, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 3).card = Module.finrank ℝ (kalZ A B C 3)
      rw [k3, card_idxSet (by omega)]; omega
  refine ⟨hc, ?_⟩
  generalize Module.finrank ℝ (kalZ A B C 0) = d₀ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 1) = d₁ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 2) = d₂ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 3) = d₃ at e k0 k1 k2 k3
  refine ⟨fun i => ?_, fun r r' h i hi => ?_⟩
  · have := i.2
    by_cases h0 : (i : ℕ) < d₀
    · exact ⟨0, by rw [k0, mem_idxSet]; omega⟩
    by_cases h1 : (i : ℕ) < d₀ + d₁
    · exact ⟨1, by rw [k1, mem_idxSet]; omega⟩
    by_cases h2 : (i : ℕ) < d₀ + d₁ + d₂
    · exact ⟨2, by rw [k2, mem_idxSet]; omega⟩
    · exact ⟨3, by rw [k3, mem_idxSet]; omega⟩
  · fin_cases r <;> fin_cases r' <;> simp at h <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      first
      | rw [k0] at hi | rw [k1] at hi | rw [k2] at hi | rw [k3] at hi
    all_goals first | rw [k0] | rw [k1] | rw [k2] | rw [k3]
    all_goals rw [mem_idxSet] at hi ⊢; omega

/-- Helper (no book label, l15:thm:kalman (i), (ii)): a diagonal block `(M_{TT}, N_T)` is
controllable when the rows outside `S ⊇ T` of every `MᵏN` vanish, `M_{T, S∖T} = 0`, and every
row vector annihilating all `MᵏN` vanishes on `T`. -/
lemma controllableOn_blk (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (S T : Finset (Fin n)) (h₁ : ∀ k : ℕ, ∀ i ∉ S, ∀ l, (M ^ k * N) i l = 0)
    (h₂ : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → M i j = 0)
    (h₃ : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (M ^ k * N) = 0) → ∀ j ∈ T, ζ j = 0)
    {τ : ℝ} (hτ : 0 < τ) : ControllableOn (blk T T M) (rowsOf T N) τ := by
  set e := T.orderEmbOfFin rfl with he
  have hsum : ∀ f : Fin n → ℝ, ∑ j ∈ T, f j = ∑ b, f (e b) := by
    intro f
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ T rfl]
    rw [Finset.sum_map]
    rfl
  have key : ∀ k : ℕ, rowsOf T (M ^ k * N) = blk T T M ^ k * rowsOf T N := by
    intro k
    induction k with
    | zero => ext a l; simp [rowsOf]
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← ih]
      ext a l
      change ∑ j, M (e a) j * (M ^ k * N) j l = ∑ b, M (e a) (e b) * (M ^ k * N) (e b) l
      rw [← Finset.sum_subset (Finset.subset_univ T), hsum]
      · intro j _ hj
        by_cases hjS : j ∈ S
        · rw [h₂ _ (Finset.orderEmbOfFin_mem T rfl a) j hjS hj, zero_mul]
        · rw [h₁ k j hjS l, mul_zero]
  rw [controllableOn_iff_vecMul _ _ hτ]
  intro η hη
  set E : Matrix (Fin T.card) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id
  have hE : ∀ X : Matrix (Fin n) (Fin m) ℝ, E * X = rowsOf T X := by
    intro X
    ext a l
    simp only [E, rowsOf, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hξ := h₃ (η ᵥ* E) fun k => by rw [vecMul_vecMul, hE, key, hη]
  ext a
  have := hξ (e a) (Finset.orderEmbOfFin_mem T rfl a)
  simp only [E, vecMul, dotProduct, Matrix.submatrix_apply, id, Matrix.one_apply] at this
  simpa [e.injective.eq_iff] using this

/-- Helper (no book label, l15:def:stabilizable): the block of `M` on all indices has the
spectrum of `M`. -/
lemma spectrum_complexify_blk_univ (M : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (complexify (blk (idxSet 0 n) (idxSet 0 n) M)) = spectrum ℂ (complexify M) := by
  set s : Finset (Fin n) := idxSet 0 n with hsdef
  have hs : s = Finset.univ := by
    ext i
    simp [s, idxSet]
  have hc : s.card = n := by rw [hs, Finset.card_univ, Fintype.card_fin]
  have hbij : Function.Bijective (s.orderEmbOfFin rfl) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨(s.orderEmbOfFin rfl).injective, by simp [hc]⟩
  let σ : Fin s.card ≃ Fin n := Equiv.ofBijective _ hbij
  have : complexify (blk s s M) = Matrix.reindexAlgEquiv ℂ ℂ σ.symm (complexify M) := by
    ext i j
    simp [blk, complexify, Matrix.coe_reindexAlgEquiv, σ]
  rw [this, AlgEquiv.spectrum_eq]

/-- Helper (no book label, l15:def:stabilizable): a block on an empty index range has empty
spectrum (an empty matrix is Hurwitz). -/
lemma spectrum_complexify_blk_eq_empty (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : n ≤ k) :
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) M)) = ∅ := by
  have hc : (idxSet k n : Finset (Fin n)).card = 0 := by
    rw [Finset.card_eq_zero]
    ext i
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, not_lt]
    intro h
    have := i.2
    omega
  have : IsEmpty (Fin (idxSet k n : Finset (Fin n)).card) := by
    rw [hc]
    infer_instance
  ext μ
  simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact isUnit_of_subsingleton _

/-- Helper (no book label, l15:thm:dt): a controllable pair is controllable in discrete time in
some number of steps. -/
lemma exists_controllableIn_of_controllableOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (h : ControllableOn A B 1) : ∃ N : ℕ, ControllableIn A B N :=
  (dt_reachable_iff_rank_ctrb A B).1.2 ((controllableOn_iff_rank_ctrb A B one_pos).1 h)

/-- Helper (no book label, l15:thm:dt): an observable pair is observable in discrete time in some
number of steps. -/
lemma exists_observableIn_of_observableOn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ)
    (h : ObservableOn A C 1) : ∃ N : ℕ, ObservableIn A C N :=
  (dt_observable_iff A C).2.2.2.1.2 ((observableOn_iff_rank A C one_pos).1 h)

/-- Helper (no book label, l15:thm:dt): `(P⁻¹AP)ʲ = P⁻¹AʲP`. -/
lemma inv_mul_mul_pow (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : ℕ) :
    (P⁻¹ * A * P) ^ j = P⁻¹ * A ^ j * P := by
  induction j with
  | zero => simp [Matrix.nonsing_inv_mul _ hP]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP]

/-- Helper (no book label, l15:thm:kalman): when `n₁ + n₂ + n₃ + n₄ = n`, the four Kalman blocks
cover all indices. -/
lemma mem_kalIdx_of_finrank_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (hsum : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n) (i : Fin n) :
    i ∈ kalIdx A B C 0 ∨ i ∈ kalIdx A B C 1 ∨ i ∈ kalIdx A B C 2 ∨ i ∈ kalIdx A B C 3 := by
  simp only [kalIdx, idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter,
    Fin.sum_univ_four]
  simp
  have := i.2
  omega

/-- Helper (no book label, l15:pro:generic): along the segment `(A + tΔA, B + tΔB)` the
controllability matrix is the evaluation at `t` of a polynomial matrix. -/
lemma ctrbMatrix_add_smul_eq_map_eval (A ΔA : Matrix (Fin n) (Fin n) ℝ) (B ΔB : Matrix (Fin n) (Fin
    m) ℝ)
    (t : ℝ) :
    (Matrix.of fun i (q : Fin n × Fin m) =>
      ((A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C) ^ (q.1 : ℕ) *
        (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C)) i q.2).map
        (Polynomial.evalRingHom t) = controllabilityMatrix (A + t • ΔA) (B + t • ΔB) := by
  have hA : (A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C).map
      (Polynomial.evalRingHom t) = A + t • ΔA := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]; simp [mul_comm t]
  have hB : (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C).map
      (Polynomial.evalRingHom t) = B + t • ΔB := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]; simp [mul_comm t]
  have hk : ∀ k : ℕ, ((A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C)
      ^ k * (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C)).map
      (Polynomial.evalRingHom t) = (A + t • ΔA) ^ k * (B + t • ΔB) := by
    intro k
    rw [Matrix.map_mul, hB, ← hA]
    congr 1
    exact map_pow (Polynomial.evalRingHom t).mapMatrix _ k
  ext i q
  have := congrFun (congrFun (hk q.1) i) q.2
  simpa [controllabilityMatrix] using this

/-- Helper (no book label, l15:thm:kalman): the four Kalman index blocks are consecutive ranges
of lengths `n₁, n₂, n₃, n₄`. -/
lemma kalIdx_eq_idxSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
    kalIdx A B C 0 = idxSet 0 (d 0) ∧ kalIdx A B C 1 = idxSet (d 0) (d 0 + d 1) ∧
    kalIdx A B C 2 = idxSet (d 0 + d 1) (d 0 + d 1 + d 2) ∧
    kalIdx A B C 3 = idxSet (d 0 + d 1 + d 2) (d 0 + d 1 + d 2 + d 3) := by
  simp [kalIdx, Finset.sum_filter, Fin.sum_univ_four]

/-- Helper (no book label, l15:thm:io): `(P⁻¹AP)ʲ = P⁻¹AʲP`. -/
lemma similarity_pow (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : ℕ) :
    (P⁻¹ * A * P) ^ j = P⁻¹ * A ^ j * P := by
  induction j with
  | zero => simp [Matrix.nonsing_inv_mul _ hP]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc P⁻¹ * A ^ j * P * (P⁻¹ * A * P) = P⁻¹ * A ^ j * (P * P⁻¹) * A * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A ^ j * A) * P := by
          rw [Matrix.mul_nonsing_inv _ hP]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- `l15:def:subspaces` The reachable subspace `ℛ(A, B)` is the range of the controllability
matrix and the unobservable subspace `𝓝(A, C)` is the nullspace of the observability matrix
(`reachableSubspace`, `unobsSub`, unfolded). -/
private theorem subspaces_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachableSubspace A B = LinearMap.range (controllabilityMatrix A B).mulVecLin ∧
    unobsSub A C = LinearMap.ker (observabilityMatrix A C).mulVecLin := by
  exact ⟨rfl, rfl⟩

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

/-- `l15:pro:extremal` (part: ii) `𝓝(𝒪)` is the largest `A`-invariant subspace contained in
`𝓝(C)`: it is `A`-invariant, `C` vanishes on it, and every `A`-invariant subspace on which `C`
vanishes is contained in it. -/
private theorem unobsSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ unobsSub A C, A *ᵥ x ∈ unobsSub A C) ∧
    (∀ x ∈ unobsSub A C, C *ᵥ x = 0) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      (∀ x ∈ V, C *ᵥ x = 0) → V ≤ unobsSub A C := by
  have hmem : ∀ x, x ∈ unobsSub A C ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := fun x =>
    obsMatrix_mulVec_eq_zero_iff A C x
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hmem] at hx ⊢
    intro k
    have := hx (k + 1)
    rwa [pow_succ, ← mulVec_mulVec] at this
  · intro x hx
    have := (hmem x).mp hx 0
    rwa [pow_zero, one_mulVec] at this
  · intro V hV hC x hx
    rw [hmem]
    intro k
    have key : ∀ l : ℕ, A ^ l *ᵥ x ∈ V := by
      intro l
      induction l with
      | zero => rw [pow_zero, one_mulVec]; exact hx
      | succ l ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
    exact hC _ (key k)

/-- Helper (no book label, l15:thm:ctrb): the controllability decomposition for every
`k = dim ℛ(𝒞) ≤ n`, including the trivial cases `k = 0` and `k = n`. -/
lemma ctrb_decomposition_of_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hkn : k ≤ n)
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
  intro Ahat Bhat A₁₁ B₁
  obtain ⟨hPu, hcol⟩ := hP
  have hcol' : ∀ j : Fin n, (j : ℕ) < k → (fun i => P i j) ∈ reachableSubspace A B := fun j hj =>
    hcol j (hk ▸ hj)
  have hzero := inv_mulVec_apply_eq_zero_of_first_cols_mem (reachableSubspace A B) P hPu k hk hkn
      hcol'
  obtain ⟨hinv, hBcol, -⟩ := reachSub_extremal A B
  have hc1 : (idxSet 0 k : Finset (Fin n)).card = k := by
    rw [idxSet_card 0 k hkn, Nat.sub_zero]
  have hc2 : (idxSet k n : Finset (Fin n)).card = n - k := idxSet_card k n le_rfl
  have hA21 : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0 := by
    intro i j hi hj
    have : Ahat i j = (P⁻¹ *ᵥ (A *ᵥ fun r => P r j)) i := by
      simp only [Ahat, mulVec_mulVec]; rfl
    rw [this]
    exact hzero _ (hinv _ (hcol' j hj)) i hi
  have hB2 : ∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0 := by
    intro i l hi
    have : Bhat i l = (P⁻¹ *ᵥ fun r => B r l) i := rfl
    rw [this]
    exact hzero _ (hBcol l) i hi
  let e := (idxSet 0 k : Finset (Fin n)).orderEmbOfFin rfl
  have he : ∀ a, ((e a : Fin n) : ℕ) = a := fun a => by
    rw [idxSet_orderEmbOfFin_val 0 k hkn a, Nat.zero_add]
  have hek : ∀ a, ((e a : Fin n) : ℕ) < k := fun a => by
    rw [he]; exact lt_of_lt_of_eq a.2 hc1
  have hblk : ∀ j : ℕ, (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → (Ahat ^ j * Bhat) i l = 0) ∧
      ∀ a l, (Ahat ^ j * Bhat) (e a) l = (A₁₁ ^ j * B₁) a l := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Matrix.one_mul]
      exact ⟨hB2, fun a l => rfl⟩
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hsum : ∀ i l, (Ahat ^ (j + 1) * Bhat) i l =
          ∑ b, Ahat i (e b) * (A₁₁ ^ j * B₁) b l := by
        intro i l
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply,
          sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
        · exact Finset.sum_congr rfl fun b _ => congrArg _ (ih2 b l)
        · intro r hr
          have : k ≤ (r : ℕ) := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            omega
          rw [ih1 r l this, mul_zero]
      refine ⟨fun i l hi => ?_, fun a l => ?_⟩
      · rw [hsum]
        exact Finset.sum_eq_zero fun b _ => by rw [hA21 i (e b) hi (hek b), zero_mul]
      · rw [hsum, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        rfl
  have hctrl : ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
    intro T hT
    rw [controllableOn_iff_vecMul _ _ hT]
    intro x hx
    let y : Fin n → ℝ := x ᵥ* (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id
    have hy : ∀ b, y (e b) = x b := by
      intro b
      simp [y, vecMul, dotProduct, Matrix.one_apply, e.injective.eq_iff]
    have hyM : ∀ M : Matrix (Fin n) (Fin m) ℝ, y ᵥ* M = x ᵥ* M.submatrix e id := by
      intro M
      rw [vecMul_vecMul]
      congr 1
      ext a l
      simp [Matrix.mul_apply, Matrix.one_apply]
    have hy0 : y ᵥ* controllabilityMatrix Ahat Bhat = 0 := by
      rw [vecMul_ctrbMatrix_eq_zero_iff]
      intro j
      rw [hyM]
      have : (Ahat ^ j * Bhat).submatrix e id = A₁₁ ^ j * B₁ := by
        ext a l
        exact (hblk j).2 a l
      rw [this, hx j]
    have hsim : controllabilityMatrix Ahat Bhat = P⁻¹ * controllabilityMatrix A B :=
        ctrbMatrix_similarity A B P hPu
    rw [hsim, ← vecMul_vecMul] at hy0
    ext b
    obtain ⟨w, hw⟩ := hcol' (e b) (hek b)
    have h1 : (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = 0 := by
      rw [← hw, mulVecLin_apply, dotProduct_mulVec, hy0, zero_dotProduct]
    have h2 : (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = y (e b) := by
      rw [show (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = ((y ᵥ* P⁻¹) ᵥ* P) (e b) from rfl,
        vecMul_vecMul, nonsing_inv_mul P hPu, vecMul_one]
    rw [← hy, ← h2, h1]
    rfl
  refine ⟨hc1, hc2, ?_, hA21, hB2, ?_, hctrl⟩
  · intro t x₀ u _ _
    change P⁻¹ *ᵥ _ = finalState (P⁻¹ * A * P) (P⁻¹ * B) _ _ _
    rw [finalState_similarity A B P hPu, mulVec_mulVec, mul_nonsing_inv P hPu, one_mulVec]
  · rw [(controllableOn_iff_rank_ctrb A₁₁ B₁ one_pos).mp (hctrl 1 one_pos), hc1]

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

/-- `l15:thm:obsv` Observability decomposition. Let `rank 𝒪 = k`, `0 < k < n`, and let `P` be
the matrix of a basis of `ℝⁿ` whose last `n - k` vectors form a basis of `𝓝(𝒪)`. Then
`z = P⁻¹x` turns `ẋ = Ax`, `y = Cx` into `ż = Âz`, `y = Ĉz`, `Â = P⁻¹AP`, `Ĉ = CP`; the blocks
have sizes `k`, `n - k`; `A₁₂ = 0` and `C₂ = 0`; and `(A₁₁, C₁)` is observable:
`rank [C₁; C₁A₁₁; …; C₁A₁₁^{k-1}] = k`.
DECISION: "the system becomes" is `P⁻¹e^{At}x₀ = e^{Ât}P⁻¹x₀` and `Cx = Ĉ(P⁻¹x)`; zero blocks
entrywise. -/
private theorem obsv_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let Ahat := P⁻¹ * A * P
    let Chat := C * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let C₁ := colsOf (idxSet 0 k) Chat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ), P⁻¹ *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) = NormedSpace.exp ((t
        : ℝ) • Ahat) *ᵥ (P⁻¹ *ᵥ x₀)) ∧
    (∀ x : Fin n → ℝ, C *ᵥ x = Chat *ᵥ (P⁻¹ *ᵥ x)) ∧
    (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ahat i j = 0) ∧
    (∀ (l : Fin p) (j : Fin n), k ≤ (j : ℕ) → Chat l j = 0) ∧
    (observabilityMatrix A₁₁ C₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T := by
  dsimp only
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨hc1, hc2, -, hA21, hB2, -, hctrl⟩ :=
    ctrb_decomposition Aᵀ Cᵀ k (hfin.trans hk) hk0 hkn (P⁻¹)ᵀ hQ
  rw [hQA] at hA21 hctrl
  rw [hQC] at hB2 hctrl
  have hobs : ∀ T : ℝ, 0 < T → ObservableOn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
      (colsOf (idxSet 0 k) (C * P)) T :=
    fun T hT => (observableOn_iff_controllableOn _ _ hT).mpr (hctrl T hT)
  refine ⟨hc1, hc2, fun t x₀ => ?_, fun x => ?_, fun i j hi hj => hA21 j i hj hi,
    fun l j hj => hB2 j l hj, ?_, hobs⟩
  · rw [expm_similarity A P hP.1]
    simp only [mulVec_mulVec]
    rw [Matrix.mul_assoc (P⁻¹ * NormedSpace.exp ((t : ℝ) • A)) P P⁻¹, mul_nonsing_inv P hP.1,
        Matrix.mul_one]
  · rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv P hP.1, Matrix.mul_one]
  · rw [(observableOn_iff_rank _ _ one_pos).mp (hobs 1 one_pos), hc1]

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

/-- `l15:lem:intsum` (part: general) Intersections and sums of `A`-invariant subspaces are
`A`-invariant. -/
private theorem invariant_inf_sup (A : Matrix (Fin n) (Fin n) ℝ) (M₁ M₂ : Submodule ℝ (Fin n → ℝ))
    (h₁ : ∀ x ∈ M₁, A *ᵥ x ∈ M₁) (h₂ : ∀ x ∈ M₂, A *ᵥ x ∈ M₂) :
    (∀ x ∈ M₁ ⊓ M₂, A *ᵥ x ∈ M₁ ⊓ M₂) ∧ (∀ x ∈ M₁ ⊔ M₂, A *ᵥ x ∈ M₁ ⊔ M₂) := by
  refine ⟨fun x hx => ⟨h₁ x hx.1, h₂ x hx.2⟩, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add]
  exact Submodule.add_mem_sup (h₁ a ha) (h₂ b hb)

/-- `l15:lem:intsum` (part: in particular) `ℛ(𝒞) ∩ 𝓝(𝒪)` and `ℛ(𝒞) + 𝓝(𝒪)` are
`A`-invariant. -/
private theorem reach_unobs_invariant (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ reachableSubspace A B ⊓ unobsSub A C, A *ᵥ x ∈ reachableSubspace A B ⊓ unobsSub A C) ∧
    (∀ x ∈ reachableSubspace A B ⊔ unobsSub A C, A *ᵥ x ∈ reachableSubspace A B ⊔ unobsSub A C) :=
        by
  exact invariant_inf_sup A _ _ (reachSub_extremal A B).1 (unobsSub_extremal A C).1

/-- `l15:thm:kalman` (part: subspaces) `𝒱_r = Z₁ ⊕ Z₂`, `𝒱_uo = Z₂ ⊕ Z₄` and
`ℝⁿ = Z₁ ⊕ Z₂ ⊕ Z₃ ⊕ Z₄` (`kalZ`: index `r` is the book's `Z_{r+1}`). -/
private theorem kalman_subspaces (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachableSubspace A B = kalZ A B C 0 ⊔ kalZ A B C 1 ∧ Disjoint (kalZ A B C 0) (kalZ A B C 1) ∧
    unobsSub A C = kalZ A B C 1 ⊔ kalZ A B C 3 ∧ Disjoint (kalZ A B C 1) (kalZ A B C 3) ∧
    DirectSum.IsInternal (kalZ A B C) := by
  set R := reachableSubspace A B
  set U := unobsSub A C
  have hR := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := R) inf_le_left
  have hU := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := U) inf_le_right
  have h0 : kalZ A B C 0 = R ⊓ dotPerp (R ⊓ U) := rfl
  have h1 : kalZ A B C 1 = R ⊓ U := rfl
  have h2 : kalZ A B C 2 = dotPerp (R ⊔ U) := rfl
  have h3 : kalZ A B C 3 = U ⊓ dotPerp (R ⊓ U) := rfl
  refine ⟨by rw [h0, h1]; exact hR.1, by rw [h0, h1]; exact hR.2, ?_, ?_, ?_⟩
  · rw [h1, h3, sup_comm]; exact hU.1
  · rw [h1, h3]; exact hU.2.symm
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    classical
    set w : Fin 4 → (Fin n → ℝ) := fun i => if i ∈ s then v i else 0 with hw
    have hwm : ∀ i, w i ∈ kalZ A B C i := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hw, hi, ite_true]; exact hv i hi
      · simp only [hw, hi, ite_false]; exact Submodule.zero_mem _
    have hws : w 0 + w 1 + w 2 + w 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hsum, hw, Finset.sum_ite_mem, Finset.univ_inter]
    have m0 := hwm 0
    have m1 := hwm 1
    have m2 := hwm 2
    have m3 := hwm 3
    rw [h0] at m0
    rw [h1] at m1
    rw [h2] at m2
    rw [h3] at m3
    have e2 : w 2 = 0 := by
      refine eq_zero_of_mem_dotPerp ?_ m2
      have : w 2 = -(w 0 + w 1) + -w 3 := by
        rw [← sub_eq_zero, ← hws]; abel
      rw [this]
      exact Submodule.add_mem_sup (R.neg_mem (R.add_mem m0.1 m1.1)) (U.neg_mem m3.1)
    have e0 : w 0 = 0 := by
      refine eq_zero_of_mem_dotPerp (S := R ⊓ U) ⟨m0.1, ?_⟩ m0.2
      have : w 0 = -(w 1 + w 3) := by
        rw [eq_neg_iff_add_eq_zero, ← hws, e2]; abel
      rw [this]
      exact U.neg_mem (U.add_mem m1.2 m3.1)
    have e3 : w 3 = 0 := by
      refine eq_zero_of_mem_dotPerp ?_ m3.2
      have : w 3 = -w 1 := by
        rw [eq_neg_iff_add_eq_zero, ← hws, e2, e0]; abel
      rw [this]
      exact (R ⊓ U).neg_mem m1
    have e1 : w 1 = 0 := by
      rw [← hws, e0, e2, e3]; abel
    intro i hi
    have : w i = v i := by simp [hw, hi]
    rw [← this]
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ (R ⊔ U) ⊔ dotPerp (R ⊔ U) := by
      rw [(isCompl_dotPerp _).sup_eq_top]; trivial
    have hle : (R ⊔ U) ⊔ dotPerp (R ⊔ U) ≤ ⨆ i, kalZ A B C i := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [hR.1]
        exact sup_le (h0 ▸ le_iSup (kalZ A B C) 0) (h1 ▸ le_iSup (kalZ A B C) 1)
      · rw [hU.1]
        exact sup_le (h3 ▸ le_iSup (kalZ A B C) 3) (h1 ▸ le_iSup (kalZ A B C) 1)
      · exact h2 ▸ le_iSup (kalZ A B C) 2
    exact hle hx

/-- `l15:thm:kalman` (part: the form) In any basis formed by bases of `Z₁, Z₂, Z₃, Z₄` in this
order (`IsKalmanBasis`), `z = P⁻¹x` turns `ẋ = Ax + Bu`, `y = Cx` into `ż = Âz + B̂u`,
`y = Ĉz` with `Â = P⁻¹AP`, `B̂ = P⁻¹B`, `Ĉ = CP` and the zero pattern
`A₁₂ = A₁₄ = 0`, `A₃₁ = A₃₂ = A₃₄ = 0`, `A₄₁ = A₄₂ = 0`, `B₃ = B₄ = 0`, `C₂ = C₄ = 0`.
DECISION: block `r` of the book is `kalIdx A B C (r - 1)`; the zero blocks are stated
entrywise; "the system takes the form" as in `ctrb_decomposition`. -/
private theorem kalman_form (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let Chat := C * P
    let I := kalIdx A B C
    let Z : Fin 4 → Fin 4 → Prop := fun r c => ∀ i ∈ I r, ∀ j ∈ I c, Ahat i j = 0
    (∀ r : Fin 4, (I r).card = Module.finrank ℝ (kalZ A B C r)) ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ x : Fin n → ℝ, C *ᵥ x = Chat *ᵥ (P⁻¹ *ᵥ x)) ∧
    Z 0 1 ∧ Z 0 3 ∧ Z 2 0 ∧ Z 2 1 ∧ Z 2 3 ∧ Z 3 0 ∧ Z 3 1 ∧
    (∀ i ∈ I 2, ∀ l : Fin m, Bhat i l = 0) ∧ (∀ i ∈ I 3, ∀ l : Fin m, Bhat i l = 0) ∧
    (∀ j ∈ I 1, ∀ l : Fin p, Chat l j = 0) ∧ (∀ j ∈ I 3, ∀ l : Fin p, Chat l j = 0) := by
  intro Ahat Bhat Chat I Z
  obtain ⟨hcard, -, hdis⟩ := kalIdx_partition A B C
  obtain ⟨hR, -, hU, -, -⟩ := kalman_subspaces A B C
  have hRinv := (reachSub_extremal A B).1
  have hBcol := (reachSub_extremal A B).2.1
  have hUinv := (unobsSub_extremal A C).1
  have hCU := (unobsSub_extremal A C).2.1
  have hWinv := (reach_unobs_invariant A B C).1
  have hsupp : ∀ r : Fin 4, ∀ v ∈ kalZ A B C r, ∀ i, i ∉ I r → (P⁻¹ *ᵥ v) i = 0 :=
    fun r v hv i hi => inv_mulVec_apply_eq_zero_of_notMem P hP.1 (I r) _ (hP.2 r) (hcard r) hv hi
  have hsupp2 : ∀ r r' : Fin 4, ∀ v ∈ kalZ A B C r ⊔ kalZ A B C r', ∀ i, i ∉ I r → i ∉ I r' →
      (P⁻¹ *ᵥ v) i = 0 := by
    intro r r' v hv i hi hi'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mulVec_add, Pi.add_apply, hsupp r a ha i hi, hsupp r' b hb i hi', add_zero]
  have hA : ∀ i j, Ahat i j = (P⁻¹ *ᵥ (A *ᵥ fun k => P k j)) i := by
    intro i j
    rw [mulVec_mulVec]
    rfl
  have hB : ∀ i l, Bhat i l = (P⁻¹ *ᵥ fun k => B k l) i := fun _ _ => rfl
  have hC : ∀ l j, Chat l j = (C *ᵥ fun k => P k j) l := fun _ _ => rfl
  have hcol : ∀ r, ∀ j ∈ I r, (fun k => P k j) ∈ kalZ A B C r := hP.2
  have hZ1 : ∀ j ∈ I 1, A *ᵥ (fun k => P k j) ∈ kalZ A B C 1 := fun j hj => hWinv _ (hcol 1 j hj)
  have hZ0 : ∀ j ∈ I 0, A *ᵥ (fun k => P k j) ∈ kalZ A B C 0 ⊔ kalZ A B C 1 := by
    intro j hj
    rw [← hR]
    exact hRinv _ (hcol 0 j hj).1
  have hZ3 : ∀ j ∈ I 3, A *ᵥ (fun k => P k j) ∈ kalZ A B C 1 ⊔ kalZ A B C 3 := by
    intro j hj
    rw [← hU]
    exact hUinv _ (hcol 3 j hj).1
  have hne : ∀ r r' : Fin 4, r ≠ r' → ∀ i ∈ I r, i ∉ I r' := hdis
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x₀ u _ _
    rw [finalState_similarity A B P hP.1, mulVec_mulVec, Matrix.mul_nonsing_inv _ hP.1,
      one_mulVec]
  · intro x
    change C *ᵥ x = (C * P) *ᵥ (P⁻¹ *ᵥ x)
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP.1, Matrix.mul_one]
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 0 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 1 3 _ (hZ3 j hj) i (hne 0 1 (by decide) i hi) (hne 0 3 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 0 1 _ (hZ0 j hj) i (hne 2 0 (by decide) i hi) (hne 2 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 2 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 1 3 _ (hZ3 j hj) i (hne 2 1 (by decide) i hi) (hne 2 3 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 0 1 _ (hZ0 j hj) i (hne 3 0 (by decide) i hi) (hne 3 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 3 1 (by decide) i hi)
  · intro i hi l
    rw [hB]
    refine hsupp2 0 1 _ ?_ i (hne 2 0 (by decide) i hi) (hne 2 1 (by decide) i hi)
    rw [← hR]; exact hBcol l
  · intro i hi l
    rw [hB]
    refine hsupp2 0 1 _ ?_ i (hne 3 0 (by decide) i hi) (hne 3 1 (by decide) i hi)
    rw [← hR]; exact hBcol l
  · intro j hj l
    rw [hC, hCU _ (hcol 1 j hj).2]; rfl
  · intro j hj l
    rw [hC, hCU _ (hcol 3 j hj).1]; rfl

/-- `l15:thm:kalman` (part: i, ii) In a Kalman basis: `([A₁₁, 0; A₂₁, A₂₂], [B₁; B₂])` and
`(A₁₁, B₁)` are controllable; `([A₁₁, A₁₃; 0, A₃₃], [C₁, C₃])` and `(A₁₁, C₁)` are
observable. -/
private theorem kalman_pairs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let Chat := C * P
    let I := kalIdx A B C
    (∀ T : ℝ, 0 < T → ControllableOn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) Ahat)
      (rowsOf (I 0 ∪ I 1) Bhat) T) ∧
    (∀ T : ℝ, 0 < T → ControllableOn (blk (I 0) (I 0) Ahat) (rowsOf (I 0) Bhat) T) ∧
    (∀ T : ℝ, 0 < T → ObservableOn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) Ahat)
      (colsOf (I 0 ∪ I 2) Chat) T) ∧
    (∀ T : ℝ, 0 < T → ObservableOn (blk (I 0) (I 0) Ahat) (colsOf (I 0) Chat) T) := by
  intro Ahat Bhat Chat I
  obtain ⟨hcard, hcov, hdis⟩ := kalIdx_partition A B C
  obtain ⟨hR, -, hU, -, -⟩ := kalman_subspaces A B C
  have hform := kalman_form A B C P hP
  have hRinv := (reachSub_extremal A B).1
  have hBcol := (reachSub_extremal A B).2.1
  have hUinv := (unobsSub_extremal A C).1
  have hCU := (unobsSub_extremal A C).2.1
  have hsupp : ∀ r : Fin 4, ∀ v ∈ kalZ A B C r, ∀ i, i ∉ I r → (P⁻¹ *ᵥ v) i = 0 :=
    fun r v hv i hi => inv_mulVec_apply_eq_zero_of_notMem P hP.1 (I r) _ (hP.2 r) (hcard r) hv hi
  have hsupp2 : ∀ r r' : Fin 4, ∀ v ∈ kalZ A B C r ⊔ kalZ A B C r', ∀ i, i ∉ I r → i ∉ I r' →
      (P⁻¹ *ᵥ v) i = 0 := by
    intro r r' v hv i hi hi'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mulVec_add, Pi.add_apply, hsupp r a ha i hi, hsupp r' b hb i hi', add_zero]
  have hcol : ∀ r, ∀ j ∈ I r, (fun k => P k j) ∈ kalZ A B C r := hP.2
  have hpow : ∀ k : ℕ, Ahat ^ k = P⁻¹ * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [Matrix.nonsing_inv_mul _ hP.1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Ahat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
  have hinvpow : ∀ (V : Submodule ℝ (Fin n → ℝ)), (∀ x ∈ V, A *ᵥ x ∈ V) →
      ∀ k : ℕ, ∀ x ∈ V, A ^ k *ᵥ x ∈ V := by
    intro V hV k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ', ← mulVec_mulVec]; exact hV _ (ih x hx)
  have hPe : ∀ j, P⁻¹ *ᵥ (fun k => P k j) = Pi.single j 1 := by
    intro j
    have : (fun k => P k j) = P *ᵥ Pi.single j 1 := by
      ext k; simp [Matrix.mulVec_single]
    rw [this, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec]
  have hlast : ∀ i, i ∉ I 0 → i ∉ I 1 → i ∉ I 2 → i ∉ I 3 → False := by
    intro i h0 h1 h2 h3
    obtain ⟨r, hr⟩ := hcov i
    fin_cases r
    · exact h0 hr
    · exact h1 hr
    · exact h2 hr
    · exact h3 hr
  -- controllable side
  have c1 : ∀ k : ℕ, ∀ i ∉ I 0 ∪ I 1, ∀ l, (Ahat ^ k * Bhat) i l = 0 := by
    intro k i hi l
    rw [Finset.mem_union, not_or] at hi
    have : (Ahat ^ k * Bhat) i l = (P⁻¹ *ᵥ (A ^ k *ᵥ fun r => B r l)) i := by
      have hm : Ahat ^ k * Bhat = P⁻¹ * (A ^ k * B) := by
        rw [hpow]
        simp only [Bhat, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
      rw [hm, ← Matrix.mul_assoc, mulVec_mulVec]
      rfl
    rw [this]
    refine hsupp2 0 1 _ ?_ i hi.1 hi.2
    rw [← hR]
    exact hinvpow _ hRinv k _ (hBcol l)
  have c3 : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (Ahat ^ k * Bhat) = 0) →
      ∀ j ∈ I 0 ∪ I 1, ζ j = 0 := by
    intro ζ hζ j hj
    have hz : (ζ ᵥ* P⁻¹) ᵥ* controllabilityMatrix A B = 0 := by
      rw [vecMul_ctrbMatrix_eq_zero_iff]
      intro k
      rw [vecMul_vecMul, ← hζ k, hpow]
      congr 1
      simp only [Bhat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
    have hjR : (fun k => P k j) ∈ reachableSubspace A B := by
      rw [hR]
      rcases Finset.mem_union.mp hj with h | h
      · exact Submodule.mem_sup_left (hcol 0 j h)
      · exact Submodule.mem_sup_right (hcol 1 j h)
    obtain ⟨w, hw⟩ := hjR
    have : ζ j = ζ ⬝ᵥ (P⁻¹ *ᵥ fun k => P k j) := by
      rw [hPe]; simp
    rw [this, ← hw, mulVecLin_apply, dotProduct_mulVec, dotProduct_mulVec, hz, zero_dotProduct]
  -- observable side
  have hT : ∀ k : ℕ, Ahatᵀ ^ k * Chatᵀ = (C * A ^ k * P)ᵀ := by
    intro k
    rw [← transpose_pow, ← transpose_mul, hpow]
    congr 1
    simp only [Chat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
  have o1 : ∀ k : ℕ, ∀ i ∉ I 0 ∪ I 2, ∀ l, (Ahatᵀ ^ k * Chatᵀ) i l = 0 := by
    intro k i hi l
    rw [Finset.mem_union, not_or] at hi
    rw [hT, transpose_apply]
    have hiU : (fun r => P r i) ∈ unobsSub A C := by
      by_cases h1 : i ∈ I 1
      · exact (hcol 1 i h1).2
      by_cases h3 : i ∈ I 3
      · exact (hcol 3 i h3).1
      exact (hlast i hi.1 h1 hi.2 h3).elim
    have := hCU _ (hinvpow _ hUinv k _ hiU)
    rw [mulVec_mulVec] at this
    exact congrFun this l
  have o3 : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (Ahatᵀ ^ k * Chatᵀ) = 0) →
      ∀ j ∈ I 0 ∪ I 2, ζ j = 0 := by
    intro ζ hζ j hj
    have hU' : P *ᵥ ζ ∈ unobsSub A C := by
      change observabilityMatrix A C *ᵥ (P *ᵥ ζ) = 0
      rw [obsMatrix_mulVec_eq_zero_iff]
      intro k
      have := hζ k
      rw [hT, vecMul_transpose] at this
      rw [mulVec_mulVec, mulVec_mulVec]
      exact this
    rw [hU] at hU'
    rcases Finset.mem_union.mp hj with h | h
    · have := hsupp2 1 3 _ hU' j (hdis 0 1 (by decide) j h) (hdis 0 3 (by decide) j h)
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec] at this
    · have := hsupp2 1 3 _ hU' j (hdis 2 1 (by decide) j h) (hdis 2 3 (by decide) j h)
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec] at this
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact controllableOn_blk Ahat Bhat (I 0 ∪ I 1) (I 0 ∪ I 1) c1
      (fun _ _ j _ hj' => absurd ‹j ∈ I 0 ∪ I 1› hj') c3 hτ
  · refine controllableOn_blk Ahat Bhat (I 0 ∪ I 1) (I 0) c1 ?_
      (fun ζ hζ j hj => c3 ζ hζ j (Finset.mem_union_left _ hj)) hτ
    intro i hi j hj hj'
    have hj1 : j ∈ I 1 := (Finset.mem_union.mp hj).resolve_left hj'
    exact hform.2.2.2.1 i hi j hj1
  · rw [observableOn_iff_controllableOn _ _ hτ]
    exact controllableOn_blk Ahatᵀ Chatᵀ (I 0 ∪ I 2) (I 0 ∪ I 2) o1
      (fun _ _ j _ hj' => absurd ‹j ∈ I 0 ∪ I 2› hj') o3 hτ
  · rw [observableOn_iff_controllableOn _ _ hτ]
    refine controllableOn_blk Ahatᵀ Chatᵀ (I 0 ∪ I 2) (I 0) o1 ?_
      (fun ζ hζ j hj => o3 ζ hζ j (Finset.mem_union_left _ hj)) hτ
    intro i hi j hj hj'
    have hj2 : j ∈ I 2 := (Finset.mem_union.mp hj).resolve_left hj'
    exact hform.2.2.2.2.2.1 j hj2 i hi

/-- `l15:thm:kalman` (part: iii) `n₂ = dim(𝒱_r ∩ 𝒱_uo)`, `n₁ = rank 𝒞 - n₂`,
`n₄ = (n - rank 𝒪) - n₂`, `n₃ = n - n₁ - n₂ - n₄`, with `nᵢ = dim Zᵢ`.
DECISION: the differences are taken in `ℤ` (no truncated subtraction). -/
private theorem kalman_dims (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
    d 1 = Module.finrank ℝ (reachableSubspace A B ⊓ unobsSub A C : Submodule ℝ (Fin n → ℝ)) ∧
    (d 0 : ℤ) = (controllabilityMatrix A B).rank - d 1 ∧
    (d 3 : ℤ) = ((n : ℤ) - (observabilityMatrix A C).rank) - d 1 ∧
    (d 2 : ℤ) = n - d 0 - d 1 - d 3 := by
  intro d
  simp only [d]
  obtain ⟨e0, e3, e⟩ := finrank_kalZ A B C
  have hrk : (controllabilityMatrix A B).rank = Module.finrank ℝ (reachableSubspace A B) := rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker (observabilityMatrix A C).mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have hro : (observabilityMatrix A C).rank + Module.finrank ℝ (unobsSub A C) = n := hnull
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hrk, ← e0]; push_cast; ring
  · have : ((observabilityMatrix A C).rank : ℤ) = n - Module.finrank ℝ (unobsSub A C) := by omega
    rw [this, ← e3]; push_cast; ring
  · omega

/-- `l15:pro:generic` (part: controllable) The controllable pairs are open and dense in
`ℝ^{n×n} × ℝ^{n×m}`: every controllable pair stays controllable under all sufficiently small
perturbations, and every pair is a limit of controllable ones.
DECISION: `m ≥ 1` (for `m = 0` and `n ≥ 1` no pair is controllable; BOOK-FIX candidate). -/
private theorem controllable_generic (hm : 0 < m) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
  let F : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ → ℝ :=
    fun q => (controllabilityMatrix q.1 q.2 * (controllabilityMatrix q.1 q.2)ᵀ).det
  have hS : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} = {q | F q ≠ 0} := by
    refine Set.ext fun q => ?_
    change (∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T) ↔ F q ≠ 0
    constructor
    · intro h
      exact (rank_eq_iff_det_mul_transpose_ne_zero _).mp ((controllableOn_iff_rank_ctrb _ _
          one_pos).mp
        (h 1 one_pos))
    · intro h T hT
      exact (controllableOn_iff_rank_ctrb _ _ hT).mpr ((rank_eq_iff_det_mul_transpose_ne_zero _).mpr
          h)
  have hc : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      controllabilityMatrix q.1 q.2 := by
    refine continuous_matrix fun i r => ?_
    exact ((continuous_fst.pow r.1).matrix_mul continuous_snd).matrix_elem i r.2
  have hFc : Continuous F := (hc.matrix_mul hc.matrix_transpose).matrix_det
  rw [hS]
  refine ⟨isOpen_ne_fun hFc continuous_const, ?_⟩
  -- a controllable pair: the companion pair, padded with zero columns
  let j0 : Fin m := ⟨0, hm⟩
  let A0 : Matrix (Fin n) (Fin n) ℝ := Matrix.companion fun _ => 0
  let B0 : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => if j = j0 then ccfB 1 i 0 else 0
  have hq0 : F (A0, B0) ≠ 0 := by
    have hmem : (A0, B0) ∈ {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
        ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
      intro T hT
      change ControllableOn A0 B0 T
      rw [controllableOn_iff_vecMul _ _ hT]
      intro x hx
      have hc0 := (companion_controllable (n := n) (fun _ => 0) 1 one_ne_zero).1 T hT
      rw [controllableOn_iff_vecMul _ _ hT] at hc0
      apply hc0
      intro k
      ext l
      have := congrFun (hx k) j0
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      simpa [vecMul, dotProduct, Matrix.mul_apply, B0, A0] using this
    rw [hS] at hmem
    exact hmem
  intro q
  let Δ := (A0, B0) - q
  let AX : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    q.1.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • Δ.1.map Polynomial.C
  let BX : Matrix (Fin n) (Fin m) (Polynomial ℝ) :=
    q.2.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • Δ.2.map Polynomial.C
  let CX : Matrix (Fin n) (Fin n × Fin m) (Polynomial ℝ) :=
    Matrix.of fun i r => (AX ^ (r.1 : ℕ) * BX) i r.2
  let g : Polynomial ℝ := (CX * CXᵀ).det
  have heval : ∀ t : ℝ, g.eval t = F (q + t • Δ) := by
    intro t
    have h1 : g.eval t = Polynomial.evalRingHom t g := rfl
    rw [h1, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
    have h2 : CX.map (Polynomial.evalRingHom t) = controllabilityMatrix (q + t • Δ).1 (q + t • Δ).2
        :=
      ctrbMatrix_add_smul_eq_map_eval q.1 Δ.1 q.2 Δ.2 t
    rw [h2]
  have hg : g ≠ 0 := by
    intro h0
    apply hq0
    have := heval 1
    rw [h0, Polynomial.eval_zero, one_smul] at this
    have hq : q + Δ = (A0, B0) := by simp [Δ]
    rw [hq] at this
    exact this.symm
  have hZ : {t : ℝ | g.eval t = 0}.Finite := by
    refine (g.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [Polynomial.mem_roots hg] using ht
  have hD : Dense {t : ℝ | g.eval t = 0}ᶜ := hZ.countable.dense_compl ℝ
  have hline : Continuous fun t : ℝ => q + t • Δ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have := map_mem_closure hline (hD 0) (t := {q | F q ≠ 0}) fun t ht => by
    change F (q + t • Δ) ≠ 0
    rw [← heval]
    exact ht
  simpa using this

/-- `l15:pro:generic` (part: observable) The same for observable pairs `(A, C)`.
DECISION: `p ≥ 1`. -/
private theorem observable_generic (hp : 0 < p) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} := by
  let τ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ ≃ₜ
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ :=
    { toFun := fun q => (q.1ᵀ, q.2ᵀ)
      invFun := fun q => (q.1ᵀ, q.2ᵀ)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := (continuous_fst.matrix_transpose).prodMk
        (continuous_snd.matrix_transpose)
      continuous_invFun := (continuous_fst.matrix_transpose).prodMk
        (continuous_snd.matrix_transpose) }
  have hS : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} =
      τ ⁻¹' {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ |
        ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
    refine Set.ext fun q => ?_
    change (∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T) ↔
      ∀ T : ℝ, 0 < T → ControllableOn q.1ᵀ q.2ᵀ T
    exact forall₂_congr fun T hT => observableOn_iff_controllableOn q.1 q.2 hT
  obtain ⟨ho, hd⟩ := controllable_generic (n := n) hp
  rw [hS]
  exact ⟨ho.preimage τ.continuous, hd.preimage τ.isOpenMap⟩

/-- `l15:thm:io` The input–output map sees only `z₁`. In a Kalman basis, for every `t ≥ 0` and
`j ≥ 0`, `Ce^{At}B = C₁e^{A₁₁t}B₁` and `CAʲB = C₁A₁₁ʲB₁`; consequently the zero-state response
of `ẋ = Ax + Bu`, `y = Cx + Du` to any input is that of `ż₁ = A₁₁z₁ + B₁u`, `y = C₁z₁ + Du`.
DECISION: "any input" is an input admissible on every `[0, T]`; the response is compared at
every `t ≥ 0`. -/
private theorem io_map (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    (∀ t : ℝ, 0 ≤ t → C * NormedSpace.exp ((t : ℝ) • A) * B = C₁ * NormedSpace.exp ((t : ℝ) • A₁₁)
        * B₁) ∧
    (∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁) ∧
    ∀ (D : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin m → ℝ), (∀ T : ℝ, Admissible T u) →
      ∀ t : ℝ, 0 ≤ t → forcedOutput A B C D 0 u t = forcedOutput A₁₁ B₁ C₁ D 0 u t := by
  intro I A₁₁ B₁ C₁
  have hK := kalman_form A B C P hP
  obtain ⟨-, -, -, h01, h03, h20, h21, h23, h30, h31, hB2, hB3, hC1, hC3⟩ := hK
  have hdet : IsUnit P.det := hP.1
  have hsum : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n := by
    have hI := (kalman_subspaces A B C).2.2.2.2
    have h := Module.finrank_eq_card_basis
      (hI.collectedBasis fun r => Module.finBasis ℝ (kalZ A B C r))
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at h
    simp only [Fintype.card_fin, Fin.sum_univ_four] at h
    exact h.symm
  have hcov : ∀ j, j ∈ I 0 ∨ j ∈ I 1 ∨ j ∈ I 2 ∨ j ∈ I 3 := by
    intro j
    obtain ⟨h0, h1, h2, h3⟩ := kalIdx_eq_idxSet A B C
    change j ∈ kalIdx A B C 0 ∨ j ∈ kalIdx A B C 1 ∨ j ∈ kalIdx A B C 2 ∨ j ∈ kalIdx A B C 3
    rw [h0, h1, h2, h3]
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  set Ahat := P⁻¹ * A * P with hAhat
  set Bhat := P⁻¹ * B with hBhat
  set Chat := C * P with hChat
  let e := (I 0).orderEmbOfFin rfl
  let R : (Fin n → ℝ) → Fin (I 0).card → ℝ := fun z a => z (e a)
  let W : (Fin n → ℝ) → Prop := fun z => ∀ i, (i ∈ I 2 ∨ i ∈ I 3) → z i = 0
  have hW : ∀ z, W z → W (Ahat *ᵥ z) := by
    intro z hz i hi
    change ∑ j, Ahat i j * z j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hi with hi | hi
    · rcases hcov j with hj | hj | hj | hj
      · rw [h20 i hi j hj, zero_mul]
      · rw [h21 i hi j hj, zero_mul]
      · rw [hz j (Or.inl hj), mul_zero]
      · rw [h23 i hi j hj, zero_mul]
    · rcases hcov j with hj | hj | hj | hj
      · rw [h30 i hi j hj, zero_mul]
      · rw [h31 i hi j hj, zero_mul]
      · rw [hz j (Or.inl hj), mul_zero]
      · rw [hz j (Or.inr hj), mul_zero]
  have hR : ∀ z, W z → R (Ahat *ᵥ z) = A₁₁ *ᵥ R z := by
    intro z hz
    funext a
    change ∑ j, Ahat (e a) j * z j = ∑ b, Ahat (e a) (e b) * z (e b)
    have he : e a ∈ I 0 := Finset.orderEmbOfFin_mem _ _ a
    rw [← Finset.sum_subset (Finset.subset_univ (I 0)) fun j _ hj => ?_]
    · exact sum_finset_eq_sum_orderEmbOfFin_real (I 0) fun j => Ahat (e a) j * z j
    · rcases hcov j with hj' | hj' | hj' | hj'
      · exact absurd hj' hj
      · rw [h01 _ he j hj', zero_mul]
      · rw [hz j (Or.inl hj'), mul_zero]
      · rw [h03 _ he j hj', zero_mul]
  have hC : ∀ z, W z → Chat *ᵥ z = C₁ *ᵥ R z := by
    intro z hz
    funext l
    change ∑ j, Chat l j * z j = ∑ b, Chat l (e b) * z (e b)
    rw [← Finset.sum_subset (Finset.subset_univ (I 0)) fun j _ hj => ?_]
    · exact sum_finset_eq_sum_orderEmbOfFin_real (I 0) fun j => Chat l j * z j
    · rcases hcov j with hj' | hj' | hj' | hj'
      · exact absurd hj' hj
      · rw [hC1 j hj' l, zero_mul]
      · rw [hz j (Or.inl hj'), mul_zero]
      · rw [hC3 j hj' l, zero_mul]
  have hpow : ∀ j : ℕ, ∀ z, W z → W (Ahat ^ j *ᵥ z) ∧ R (Ahat ^ j *ᵥ z) = A₁₁ ^ j *ᵥ R z := by
    intro j
    induction j with
    | zero => intro z hz; rw [pow_zero, pow_zero, one_mulVec, one_mulVec]; exact ⟨hz, rfl⟩
    | succ j ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      have e1 : Ahat ^ (j + 1) *ᵥ z = Ahat *ᵥ (Ahat ^ j *ᵥ z) := by
        rw [pow_succ', mulVec_mulVec]
      have e2 : A₁₁ ^ (j + 1) *ᵥ R z = A₁₁ *ᵥ (A₁₁ ^ j *ᵥ R z) := by
        rw [pow_succ', mulVec_mulVec]
      rw [e1, e2, ← h2]
      exact ⟨hW _ h1, hR _ h1⟩
  have hjp : ∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ := by
    intro j
    have hconj : C * A ^ j * B = Chat * Ahat ^ j * Bhat := by
      rw [hAhat, similarity_pow A P hdet j, hChat, hBhat]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
        ← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hconj]
    ext k l
    have hb : W fun i => Bhat i l := by
      intro i hi
      rcases hi with hi | hi
      · exact hB2 i hi l
      · exact hB3 i hi l
    obtain ⟨h1, h2⟩ := hpow j _ hb
    have := congrFun (hC _ h1) k
    rw [h2] at this
    rw [Matrix.mul_assoc Chat (Ahat ^ j) Bhat, Matrix.mul_assoc C₁]
    exact this
  have hexp : ∀ t : ℝ, C * NormedSpace.exp ((t : ℝ) • A) * B = C₁ * NormedSpace.exp ((t : ℝ) • A₁₁)
      * B₁ :=
    mul_expm_mul_eq_of_mul_pow_mul_eq A B C A₁₁ B₁ C₁ hjp
  refine ⟨fun t _ => hexp t, hjp, ?_⟩
  intro D u hu t ht
  have hint := reachOp_integrable A B ht (hu t)
  have hint' := reachOp_integrable A₁₁ B₁ ht (hu t)
  simp only [forcedOutput, finalState, mulVec_zero, zero_add]
  congr 1
  have e1 : ∫ τ in (0)..t, NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ) =
      ∫ τ in (0)..t, (NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ := by simp only
          [mulVec_mulVec]
  have e2 : ∫ τ in (0)..t, NormedSpace.exp (((t - τ) : ℝ) • A₁₁) *ᵥ (B₁ *ᵥ u τ) =
      ∫ τ in (0)..t, (NormedSpace.exp (((t - τ) : ℝ) • A₁₁) * B₁) *ᵥ u τ := by simp only
          [mulVec_mulVec]
  rw [e1, e2]
  let LC : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) := LinearMap.toContinuousLinearMap C.mulVecLin
  let LC₁ : (Fin (I 0).card → ℝ) →L[ℝ] (Fin p → ℝ) :=
    LinearMap.toContinuousLinearMap C₁.mulVecLin
  have k1 := LC.intervalIntegral_comp_comm hint
  have k2 := LC₁.intervalIntegral_comp_comm hint'
  change LC (∫ τ in (0)..t, (NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) =
    LC₁ (∫ τ in (0)..t, (NormedSpace.exp (((t - τ) : ℝ) • A₁₁) * B₁) *ᵥ u τ)
  rw [← k1, ← k2]
  congr 1
  funext τ
  change C *ᵥ ((NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) = C₁ *ᵥ ((NormedSpace.exp (((t -
      τ) : ℝ) • A₁₁) * B₁) *ᵥ u τ)
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hexp]

/-- `l15:thm:dt` (part: i) The decompositions hold verbatim in discrete time: `z = P⁻¹x` turns
`x(t+1) = Ax(t) + Bu(t)` into `z(t+1) = Âz(t) + B̂u(t)`, and the controllable/observable
sub-pairs of `l15:thm:ctrb`, `l15:thm:obsv`, `l15:thm:kalman` are controllable/observable in
the discrete-time sense. The purely algebraic content (block zero patterns, ranks, the mode
corollaries, `l15:pro:feedback`) is the same statement as in continuous time and is covered by
those declarations.
DECISION: discrete-time "controllable" is `ControllableIn` in some number of steps (Ch. 13),
"observable" is `ObservableIn` in some number of steps. -/
private theorem dt_verbatim (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det →
      ∀ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ),
        P⁻¹ *ᵥ dtState A B x₀ u t = dtState (P⁻¹ * A * P) (P⁻¹ * B) (P⁻¹ *ᵥ x₀) u t) ∧
    (∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
        ∃ N : ℕ, ControllableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
          (rowsOf (idxSet 0 k) (P⁻¹ * B)) N) ∧
    (∀ k : ℕ, (observabilityMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
        ∃ N : ℕ, ObservableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
          (colsOf (idxSet 0 k) (C * P)) N) ∧
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsKalmanBasis A B C P →
      let I := kalIdx A B C
      (∃ N : ℕ, ControllableIn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) (P⁻¹ * A * P))
        (rowsOf (I 0 ∪ I 1) (P⁻¹ * B)) N) ∧
      (∃ N : ℕ, ControllableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (rowsOf (I 0) (P⁻¹ * B)) N) ∧
      (∃ N : ℕ, ObservableIn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) (P⁻¹ * A * P))
        (colsOf (I 0 ∪ I 2) (C * P)) N) ∧
      (∃ N : ℕ, ObservableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (colsOf (I 0) (C * P)) N)) := by
  refine ⟨fun P hP x₀ u t => ?_, fun k hk hk0 hkn P hP => ?_, fun k hk hk0 hkn P hP => ?_,
    fun P hP => ?_⟩
  · induction t with
    | zero => rfl
    | succ t ih =>
      simp only [dtState]
      rw [← ih, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc (P⁻¹ * A), Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  · exact exists_controllableIn_of_controllableOn _ _
      ((ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.2.2.2 1 one_pos)
  · exact exists_observableIn_of_observableOn _ _
      ((obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.2.2.2 1 one_pos)
  · obtain ⟨h1, h2, h3, h4⟩ := kalman_pairs A B C P hP
    exact ⟨exists_controllableIn_of_controllableOn _ _ (h1 1 one_pos),
      exists_controllableIn_of_controllableOn _ _ (h2 1 one_pos),
      exists_observableIn_of_observableOn _ _ (h3 1 one_pos), exists_observableIn_of_observableOn _
          _ (h4 1 one_pos)⟩

/-- `l15:thm:dt` (part: ii) The discrete-time zero-state response
`y(t) = ∑_{j<t} CA^{t-1-j}Bu(j)` depends only on `(A₁₁, B₁, C₁)`, since `CAʲB = C₁A₁₁ʲB₁`. -/
private theorem dt_io (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    (∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁) ∧
    ∀ (u : ℕ → Fin m → ℝ) (t : ℕ),
      C *ᵥ dtState A B 0 u t = ∑ j ∈ Finset.range t, C *ᵥ (A ^ (t - 1 - j) *ᵥ (B *ᵥ u j)) ∧
      C *ᵥ dtState A B 0 u t = C₁ *ᵥ dtState A₁₁ B₁ 0 u t := by
  intro I A₁₁ B₁ C₁
  obtain ⟨-, -, -, Z01, -, Z20, Z21, -, Z30, Z31, hB3, hB4, hC2, -⟩ := kalman_form A B C P hP
  obtain ⟨-, -, -, hd⟩ := kalman_dims A B C
  simp only at hd
  have hcov : ∀ i : Fin n, i ∈ I 0 ∨ i ∈ I 1 ∨ i ∈ I 2 ∨ i ∈ I 3 :=
    mem_kalIdx_of_finrank_sum A B C (by omega)
  have hS : ∀ i : Fin n, ¬ (i ∈ I 0 ∨ i ∈ I 1) → i ∈ I 2 ∨ i ∈ I 3 := by
    intro i hi
    rcases hcov i with h | h | h | h
    · exact absurd (Or.inl h) hi
    · exact absurd (Or.inr h) hi
    · exact Or.inl h
    · exact Or.inr h
  have ha : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      ∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → ((P⁻¹ * A * P) *ᵥ w) i = 0 := by
    intro w hw i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I 0 ∨ j ∈ I 1
    · rcases hS i hi with h2 | h3 <;> rcases hj with h0 | h1
      · rw [Z20 i h2 j h0, zero_mul]
      · rw [Z21 i h2 j h1, zero_mul]
      · rw [Z30 i h3 j h0, zero_mul]
      · rw [Z31 i h3 j h1, zero_mul]
    · rw [hw j hj, mul_zero]
  have hb : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      (fun a => ((P⁻¹ * A * P) *ᵥ w) ((I 0).orderEmbOfFin rfl a)) =
        A₁₁ *ᵥ (fun a => w ((I 0).orderEmbOfFin rfl a)) := by
    intro w hw
    ext a
    change ∑ j, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j =
      ∑ b, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) ((I 0).orderEmbOfFin rfl b) *
        w ((I 0).orderEmbOfFin rfl b)
    calc ∑ j, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j
        = ∑ j ∈ I 0, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          by_cases h1 : j ∈ I 1
          · rw [Z01 _ (Finset.orderEmbOfFin_mem _ _ a) j h1, zero_mul]
          · rw [hw j (by tauto), mul_zero]
      _ = _ := (sum_orderEmbOfFin_eq_sum_finset (I 0) _).symm
  have hc : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      (C * P) *ᵥ w = C₁ *ᵥ (fun a => w ((I 0).orderEmbOfFin rfl a)) := by
    intro w hw
    ext l
    change ∑ j, (C * P) l j * w j =
      ∑ b, (C * P) l ((I 0).orderEmbOfFin rfl b) * w ((I 0).orderEmbOfFin rfl b)
    calc ∑ j, (C * P) l j * w j = ∑ j ∈ I 0, (C * P) l j * w j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          by_cases h1 : j ∈ I 1
          · rw [hC2 j h1 l, zero_mul]
          · rw [hw j (by tauto), mul_zero]
      _ = _ := (sum_orderEmbOfFin_eq_sum_finset (I 0) _).symm
  have hpow : ∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ := by
    intro j
    ext l q
    have hw₀ : ∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → (fun i => (P⁻¹ * B) i q) i = 0 := by
      intro i hi
      rcases hS i hi with h | h
      · exact hB3 i h q
      · exact hB4 i h q
    have key : ∀ j : ℕ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) →
        ((P⁻¹ * A * P) ^ j *ᵥ fun i => (P⁻¹ * B) i q) i = 0) ∧
        (fun a => ((P⁻¹ * A * P) ^ j *ᵥ fun i => (P⁻¹ * B) i q) ((I 0).orderEmbOfFin rfl a)) =
          A₁₁ ^ j *ᵥ (fun a => (P⁻¹ * B) ((I 0).orderEmbOfFin rfl a) q) := by
      intro j
      induction j with
      | zero => simpa using hw₀
      | succ j ih =>
        rw [pow_succ', pow_succ', ← mulVec_mulVec _ (P⁻¹ * A * P), ← mulVec_mulVec _ A₁₁]
        exact ⟨ha _ ih.1, by rw [hb _ ih.1, ih.2]⟩
    have hconj : C * A ^ j * B = C * P * (P⁻¹ * A * P) ^ j * (P⁻¹ * B) := by
      rw [inv_mul_mul_pow A P hP.1 j]
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP.1]
    rw [hconj, mul_mul_apply_eq_mulVec_mulVec_col, mul_mul_apply_eq_mulVec_mulVec_col, hc _ (key
        j).1, (key j).2]
    rfl
  refine ⟨hpow, fun u t => ⟨?_, ?_⟩⟩
  · rw [dtState_eq]
    simp only [mulVec_zero, zero_add, mulVec_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => C *ᵥ ((A ^ (t - 1 - k) * B) *ᵥ u k)) t]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec]
  · rw [dtState_eq, dtState_eq]
    simp only [mulVec_zero, zero_add, mulVec_sum, mulVec_mulVec, ← Matrix.mul_assoc, hpow]

end S17

/-! ## From `Stability/BIBO.lean` -/

section S18

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l12:cor:hurwitz` If `A` is Hurwitz, that is, if the origin of `ẋ = Ax` is asymptotically
stable, then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable for every `B`, `C` and `D`.
DECISION: both readings of the hypothesis are stated (`IsHurwitz A`, and asymptotic stability of
the origin of `ẋ = Ax`, approved Ch. 9 notion); every `B`, `C`, `D` of any sizes. -/
private theorem isBIBOStable_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) ∧
    (IsAsymptoticallyStable (fun x => A *ᵥ x) Set.univ → ∀ (m' p' : ℕ)
      (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨fun hA _ _ B C D => IsHurwitz.isBIBOStable hA B C D,
    fun hA _ _ B C D => isBIBOStable_of_isAsymptoticallyStable A hA B C D⟩

/-- Helper (l15:cor:bibo): a function integrable on `(0, ∞)` stays integrable there after a
shift `t ↦ t + s` with `s ≥ 0`. -/
theorem integrableOn_Ioi_comp_add {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {s : ℝ}
    (hs : 0 ≤ s) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun t => g (t + s)) (Set.Ioi 0) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s) (f := g) (s := Set.Ioi s)
  rw [Set.preimage_add_const_Ioi, sub_self] at h
  exact h.2 (hg.mono_set (Set.Ioi_subset_Ioi hs))

/-- Helper (l15:cor:bibo): if `(A, B)` is controllable and `‖Ce^{At}B‖_∞` is integrable on
`(0, ∞)`, then `t ↦ Ce^{At}x` is integrable on `(0, ∞)` for every `x`. -/
theorem integrableOn_mulVec_expm_of_controllableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hc : ControllableOn A B 1)
    (h : IntegrableOn (fun t => matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) (Set.Ioi 0)) (x
        : Fin n → ℝ) :
    IntegrableOn (fun t => C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) (Set.Ioi 0) := by
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | IntegrableOn (fun t => C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) (Set.Ioi 0)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mulVec_add] at ha hb ⊢
        exact ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, mulVec_smul] at ha ⊢
        exact ha.smul c }
  have hmem : ∀ s : ℝ, 0 ≤ s → ∀ v : Fin m → ℝ, (NormedSpace.exp ((s : ℝ) • A) * B) *ᵥ v ∈ V := by
    intro s hs v
    change IntegrableOn (fun t => C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ ((NormedSpace.exp ((s : ℝ)
        • A) * B) *ᵥ v))) (Set.Ioi 0)
    have heq : ∀ t, C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ ((NormedSpace.exp ((s : ℝ) • A) * B) *ᵥ
        v)) = (C * NormedSpace.exp (((t + s) : ℝ) • A) * B) *ᵥ v :=
      fun t => by simp only [mulVec_mulVec, expm_add, Matrix.mul_assoc]
    simp only [heq]
    have hb := (integrableOn_Ioi_comp_add hs h).mul_const ‖v‖
    refine hb.mono' ?_ (ae_of_all _ fun t => norm_mulVec_le_matNormInf _ _)
    exact (((continuous_impulse A B C).comp (continuous_id.add continuous_const)).matrix_mulVec
      continuous_const).aestronglyMeasurable
  by_contra hx
  have hV : V < ⊤ := lt_top_iff_ne_top.2 fun hV => hx (by
    have hxV : x ∈ V := hV ▸ Submodule.mem_top
    exact hxV)
  obtain ⟨f, hf0, hfV⟩ := V.exists_le_ker_of_lt_top hV
  set w : Fin n → ℝ := fun i => f (Pi.single i 1) with hw
  have hfx : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, hw, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, w ᵥ* (NormedSpace.exp ((s : ℝ) • A) * B) = 0 := by
    intro s hs
    funext j
    have := hfV (hmem s hs.1 (Pi.single j 1))
    rw [LinearMap.mem_ker, hfx] at this
    rw [Pi.zero_apply, ← this, mulVec_single_one]
    rfl
  have hw0 : w = 0 := by
    have hr := (controllableOn_iff_rank_ctrb A B one_pos).1 hc
    exact (rank_eq_iff_vecMul _).1 hr w
      ((vecMul_ctrbMatrix_eq_zero_iff A B w).2 (vecMul_pow_eq_zero A B w one_pos hz))
  exact hf0 (LinearMap.ext fun y => by rw [hfx, hw0, zero_dotProduct, LinearMap.zero_apply])

/-- Helper (l15:cor:bibo): a controllable and observable `(A, B, C)` whose impulse response
`‖Ce^{At}B‖_∞` is integrable on `(0, ∞)` has `A` Hurwitz. -/
theorem isHurwitz_of_integrableOn_impulse_minimal (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hc : ControllableOn A B 1)
    (ho : ObservableOn A C 1)
    (h : IntegrableOn (fun t => matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) (Set.Ioi 0)) :
        IsHurwitz A := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  by_contra hre
  replace hre := not_lt.1 hre
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (complexify A) μ).2 ((mem_spectrum_iff_det (complexify A) μ).1
        hμ)
  have hCw : complexify C *ᵥ w ≠ 0 := fun h0 =>
    (pbh_eigenvector_obs A C 1 one_pos).2 ⟨μ, w, hw0, hw, h0⟩ ho
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hCw
  have hexp : ∀ t : ℝ, complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w = Complex.exp (t * μ) • w :=
      by
    intro t
    rw [complexify_expm, exp_smul_mulVec_of_pow_mulVec_eq_zero (complexify A) μ 1 w
      (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
    simp
  set c := ‖(complexify C *ᵥ w) i‖
  have hpos : 0 < c := norm_pos_iff.2 hi
  have hint := integrable_finsetSum Finset.univ fun j _ =>
    ((integrableOn_mulVec_expm_of_controllableOn A B C hc h (Pi.single j 1)).norm.mul_const
      ‖w j‖)
  have hbound : ∀ t : ℝ, 0 ≤ t →
      c ≤ ∑ j, ‖C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ Pi.single j 1)‖ * ‖w j‖ := by
    intro t ht
    have h1 : 1 ≤ ‖Complex.exp (t * μ)‖ := by
      rw [Complex.norm_exp]
      exact Real.one_le_exp (by simp; nlinarith)
    have h2 : c ≤ ‖(complexify C *ᵥ (complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w)) i‖ := by
      rw [hexp, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
      nlinarith [norm_nonneg ((complexify C *ᵥ w) i)]
    have h3 : (complexify C *ᵥ (complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w)) i =
        ∑ j, (((C * NormedSpace.exp ((t : ℝ) • A)) i j : ℝ) : ℂ) * w j := by
      rw [mulVec_mulVec, ← complexify_mul]
      simp [mulVec, dotProduct, complexify]
    have hent : ∀ j, |(C * NormedSpace.exp ((t : ℝ) • A)) i j| ≤ ‖C *ᵥ (NormedSpace.exp ((t : ℝ) •
        A) *ᵥ Pi.single j 1)‖ := by
      intro j
      have : (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ Pi.single j 1)) i = (C * NormedSpace.exp ((t :
          ℝ) • A)) i j := by
        rw [mulVec_mulVec, mulVec_single_one]
        rfl
      rw [← this, ← Real.norm_eq_abs]
      exact norm_le_pi_norm _ i
    calc c ≤ _ := h2
      _ ≤ ∑ j, ‖(((C * NormedSpace.exp ((t : ℝ) • A)) i j : ℝ) : ℂ) * w j‖ := by
          rw [h3]; exact norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hent j) (norm_nonneg _)
  have hcI : IntegrableOn (fun _ : ℝ => c) (Set.Ioi 0) := by
    refine hint.mono' continuous_const.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg hpos.le]
    simpa using hbound t (le_of_lt ht)
  rw [integrableOn_const_iff] at hcI
  rcases hcI with hcI | hcI
  · exact hpos.ne' (by simpa using hcI)
  · simp at hcI

/-- `l15:cor:bibo` BIBO stability and hidden modes. `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable
iff `A₁₁` (of a Kalman basis) is Hurwitz; in particular, if `(A, B)` is controllable and
`(A, C)` observable, it is BIBO stable iff `A` is Hurwitz. Library form of
`LinearSystemsBook.Ch15.bibo_iff_hurwitz` (same statement), placed here so that
`l12:pro:converse` (ii) can use it. -/
private theorem isBIBOStable_iff_isHurwitz_kalman (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsKalmanBasis A B C P →
      (IsBIBOStable A B C D ↔
        IsHurwitz (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P)))) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → (∀ T : ℝ, 0 < T → ObservableOn A C T) →
      (IsBIBOStable A B C D ↔ IsHurwitz A)) := by
  refine ⟨fun P hP => ?_, fun hc ho => ?_⟩
  · have hio := io_map A B C P hP
    have hK := kalman_pairs A B C P hP
    dsimp only at hio hK
    rw [isBIBOStable_iff_integrableOn_matNormInf,
      integrableOn_congr_fun (fun t ht => by rw [hio.1 t (le_of_lt ht)]) measurableSet_Ioi,
      ← isBIBOStable_iff_integrableOn_matNormInf _ _ _ D]
    refine ⟨fun hs => isHurwitz_of_integrableOn_impulse_minimal _ _ _ (hK.2.1 1 one_pos)
      (hK.2.2.2 1 one_pos) ((isBIBOStable_iff_integrableOn_matNormInf _ _ _ D).1 hs),
      fun hA => (isBIBOStable_of_isHurwitz _).1 hA _ _ _ _ D⟩
  · exact ⟨fun hs => isHurwitz_of_integrableOn_impulse_minimal A B C (hc 1 one_pos)
      (ho 1 one_pos) ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs),
      fun hA => (isBIBOStable_of_isHurwitz A).1 hA _ _ B C D⟩

end S18

/-! ## From `Structure/Stabilizability.lean` -/

section S19

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsStabilizable A B`: the pair `(A, B)` is stabilizable, that is, every uncontrollable mode
has negative real part. With `k = dim ℛ(𝒞)`, for every controllability basis `P`
(`IsCtrbBasis`: `P` invertible, its first `k` columns in `ℛ(𝒞)`), every eigenvalue `λ ∈ ℂ` of
the uncontrollable block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`) has `Re λ < 0`. It
is stated for every such `P`; the choice does not matter (Corollary 15.1). For `k = n` the
block is empty and the condition holds; for `k = 0` (`B = 0`) the block is all of `P⁻¹AP`.
The Hurwitz form is `isStabilizable_iff_forall_isHurwitz_blk`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.2. -/
@[blueprint "def:isStabilizable"
  (title := "Stabilizability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and
    let $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}). The pair $(A, B)$ is
    \emph{stabilizable} if for every invertible $P \in \mathbb{R}^{n\times n}$ whose first $k$
    columns lie in $\mathcal{R}(\mathcal{C})$ (\cref{def:isCtrbBasis}), every eigenvalue
    $\lambda \in \mathbb{C}$ of the block $A_{22}$ of $P^{-1}AP$ in rows and columns
    $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}) has $\operatorname{Re}\lambda < 0$:
    every uncontrollable mode is stable. For $k = n$ the block $A_{22}$ is empty; for $k = 0$ it
    is $P^{-1}AP$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.2.
  -/)]
def IsStabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
    ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
      (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P))), μ.re < 0

/-- `IsDetectable A C`: the pair `(A, C)` is detectable, that is, every unobservable mode has
negative real part. With `k = rank 𝒪`, for every observability basis `P` (`IsObsvBasis`: `P`
invertible, its last `n - k` columns in `𝒩(𝒪)`), every eigenvalue `λ ∈ ℂ` of the unobservable
block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`) has `Re λ < 0`. It is stated for every
such `P`; the choice does not matter (Corollary 15.2). For `k = n` the block is empty and the
condition holds; for `k = 0` (`C = 0`) the block is all of `P⁻¹AP`. The Hurwitz form is
`isDetectable_iff_forall_isHurwitz_blk`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.3. -/
@[blueprint "def:isDetectable"
  (title := "Detectability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and
    let $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}). The pair
    $(A, C)$ is \emph{detectable} if for every invertible $P \in \mathbb{R}^{n\times n}$ whose
    last $n - k$ columns lie in the unobservable subspace $\mathcal{N}(\mathcal{O})$
    (\cref{def:isObsvBasis}, \cref{def:unobsSub}), every eigenvalue $\lambda \in \mathbb{C}$ of
    the block $A_{22}$ of $P^{-1}AP$ in rows and columns $k + 1, \dots, n$ (\cref{def:blk},
    \cref{def:idxSet}) has $\operatorname{Re}\lambda < 0$: every unobservable mode is stable.
    For $k = n$ the block $A_{22}$ is empty; for $k = 0$ it is $P^{-1}AP$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.3.
  -/)]
def IsDetectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
    ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n) (idxSet
        (observabilityMatrix A C).rank n)
      (P⁻¹ * A * P))), μ.re < 0

/-- `IsStabilizableDT A B`: the pair `(A, B)` is stabilizable in discrete time, that is, every
uncontrollable mode `λ` has `|λ| < 1`: for every controllability basis `P` (`IsCtrbBasis`),
every eigenvalue of the uncontrollable block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`,
`k = dim ℛ(𝒞)`) lies in the open unit disc. As `IsStabilizable`, it is stated for every such
`P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "def:isStabilizableDT"
  (title := "Stabilizability in discrete time")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and
    let $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}). The pair $(A, B)$ is
    \emph{stabilizable in discrete time} if for every invertible
    $P \in \mathbb{R}^{n\times n}$ whose first $k$ columns lie in $\mathcal{R}(\mathcal{C})$
    (\cref{def:isCtrbBasis}), every eigenvalue $\lambda \in \mathbb{C}$ of the block $A_{22}$
    of $P^{-1}AP$ in rows and columns $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}) has
    $\lvert\lambda\rvert < 1$: every uncontrollable mode of $x(t+1) = Ax(t) + Bu(t)$ is
    stable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)]
def IsStabilizableDT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
    ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
      (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P))), ‖μ‖ < 1

/-- `IsDetectableDT A C`: the pair `(A, C)` is detectable in discrete time, that is, every
unobservable mode `λ` has `|λ| < 1`: for every observability basis `P` (`IsObsvBasis`), every
eigenvalue of the unobservable block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`,
`k = rank 𝒪`) lies in the open unit disc. As `IsDetectable`, it is stated for every such `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "def:isDetectableDT"
  (title := "Detectability in discrete time")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and
    let $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}). The pair
    $(A, C)$ is \emph{detectable in discrete time} if for every invertible
    $P \in \mathbb{R}^{n\times n}$ whose last $n - k$ columns lie in the unobservable subspace
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}, \cref{def:unobsSub}), every eigenvalue
    $\lambda \in \mathbb{C}$ of the block $A_{22}$ of $P^{-1}AP$ in rows and columns
    $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}) has $\lvert\lambda\rvert < 1$: every
    unobservable mode of $x(t+1) = Ax(t)$, $y(t) = Cx(t)$ is stable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)]
def IsDetectableDT (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
    ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n) (idxSet
        (observabilityMatrix A C).rank n)
      (P⁻¹ * A * P))), ‖μ‖ < 1

/-- Helper (no book label, l15:def:stabilizable): when `ℛ(𝒞) = 0`, a property of every
uncontrollable block `A₂₂` is that property of the spectrum of `A`. -/
lemma uncontrollable_block_spectrum_of_reachSub_trivial (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix
    (Fin n) (Fin m) ℝ)
    (h : Module.finrank ℝ (reachableSubspace A B) = 0) (Q : ℂ → Prop) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
        (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ μ ∈ spectrum ℂ (complexify A), Q μ := by
  have h1 : IsCtrbBasis A B 1 := ⟨by simp, fun j hj => by rw [h] at hj; omega⟩
  rw [h]
  constructor
  · intro H μ hμ
    apply H 1 h1
    rw [spectrum_complexify_blk_univ]
    simpa using hμ
  · intro H P hP μ hμ
    have hs := spectrum_complexify_conj A P⁻¹ (Matrix.isUnit_nonsing_inv_det P hP.1)
    rw [Matrix.nonsing_inv_nonsing_inv P hP.1] at hs
    rw [spectrum_complexify_blk_univ, hs] at hμ
    exact H μ hμ

/-- Helper (no book label, l15:def:detectable): if `rank 𝒪 = 0` then `C = 0`. -/
lemma eq_zero_of_rank_obsMatrix_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ)
    (h : (observabilityMatrix A C).rank = 0) : C = 0 := by
  ext l j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hmem : observabilityMatrix A C *ᵥ Pi.single j 1 ∈ LinearMap.range (observabilityMatrix A
      C).mulVecLin :=
    ⟨Pi.single j 1, rfl⟩
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h
  rw [h] at hmem
  have := congrFun ((Submodule.mem_bot ℝ).mp hmem) (⟨0, hn⟩, l)
  simpa [observabilityMatrix, Function.swap] using this

/-- Helper (no book label, l15:def:detectable): when `rank 𝒪 = 0`, a property of every
unobservable block `A₂₂` is that property of the spectrum of `A`. -/
lemma unobservable_block_spectrum_of_obsMatrix_rank_zero (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix
    (Fin p) (Fin n) ℝ)
    (h : (observabilityMatrix A C).rank = 0) (Q : ℂ → Prop) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n)
        (idxSet (observabilityMatrix A C).rank n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ μ ∈ spectrum ℂ (complexify A), Q μ := by
  have hO : observabilityMatrix A C = 0 := by
    rw [eq_zero_of_rank_obsMatrix_eq_zero A C h]
    ext q j
    simp [observabilityMatrix]
  have h1 : IsObsvBasis A C 1 := ⟨by simp, fun j _ => by
    rw [unobsSub, LinearMap.mem_ker, mulVecLin_apply, hO, zero_mulVec]⟩
  rw [h]
  constructor
  · intro H μ hμ
    apply H 1 h1
    rw [spectrum_complexify_blk_univ]
    simpa using hμ
  · intro H P hP μ hμ
    have hs := spectrum_complexify_conj A P⁻¹ (Matrix.isUnit_nonsing_inv_det P hP.1)
    rw [Matrix.nonsing_inv_nonsing_inv P hP.1] at hs
    rw [spectrum_complexify_blk_univ, hs] at hμ
    exact H μ hμ

/-- Helper (no book label, l15:thm:ctrb): every subspace `W` of `ℝⁿ` has a basis of `ℝⁿ` whose
first `dim W` vectors lie in `W` (a basis of `W` completed by a basis of a complement). -/
lemma exists_isUnit_det_first_cols_mem (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧
      ∀ j : Fin n, (j : ℕ) < Module.finrank ℝ W → (fun i => P i j) ∈ W := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hd : Module.finrank ℝ W + Module.finrank ℝ W' = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hW', Module.finrank_fin_fun]
  let b := ((Module.finBasis ℝ W).prod (Module.finBasis ℝ W')).map
    (Submodule.prodEquivOfIsCompl W W' hW')
  let e : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ W') ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hd)
  let b' := b.reindex e
  refine ⟨(Pi.basisFun ℝ (Fin n)).toMatrix b', ?_, ?_⟩
  · have := (Pi.basisFun ℝ (Fin n)).invertibleToMatrix b'
    exact isUnit_det_of_invertible _
  · intro j hj
    have hj' : e.symm j = Sum.inl ⟨j, hj⟩ := by
      apply e.injective
      ext
      simp [e]
    have : (fun i => (Pi.basisFun ℝ (Fin n)).toMatrix b' i j) = b' j := by
      ext i
      simp [Module.Basis.toMatrix_apply]
    rw [this]
    simp [b', hj', b]

/-- Helper (no book label, l15:thm:ctrb): a basis as in the controllability decomposition
exists. -/
lemma exists_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ P, IsCtrbBasis A B P :=
  exists_isUnit_det_first_cols_mem (reachableSubspace A B)

/-- Helper (no book label, l15:def:stabilizable): if `ℛ(𝒞) = 0` then `B = 0`. -/
lemma eq_zero_of_finrank_reachSub_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (h : Module.finrank ℝ (reachableSubspace A B) = 0) : B = 0 := by
  ext i j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hmem : (fun i => B i j) ∈ reachableSubspace A B :=
    ⟨Pi.single (⟨0, hn⟩, j) 1, by ext i; simp [controllabilityMatrix, Function.swap]⟩
  rw [Submodule.finrank_eq_zero.mp h] at hmem
  exact congrFun ((Submodule.mem_bot ℝ).mp hmem) i

/-- Helper (no book label, l15:thm:pbhstab): a complex eigenvalue has a left eigenvector. -/
lemma exists_left_eigenvector_of_mem_spectrum {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ M) : ∃ η : Fin n → ℂ, η ≠ 0 ∧ η ᵥ* M = μ • η := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_vecMul_eq_zero_iff] at h
  obtain ⟨η, hη, h0⟩ := h
  refine ⟨η, hη, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h0
  exact h0.symm

/-- Helper (no book label, l15:thm:pbhstab): with `B = 0` the PBH rank is full iff `s` is not
an eigenvalue. -/
lemma rank_fromCols_zero_eq_iff_not_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
      (complexify (0 : Matrix (Fin n) (Fin m) ℝ))).rank = n ↔ s ∉ spectrum ℂ (complexify A) := by
  rw [rank_pbh_iff]
  constructor
  · intro H hs
    obtain ⟨η, hη, hηA⟩ := exists_left_eigenvector_of_mem_spectrum hs
    exact hη (H η hηA (by simp [complexify]))
  · intro hs η hηA _
    by_contra hη
    exact hs (mem_spectrum_of_left_eigvec hη hηA)

/-- Helper (no book label, l15:thm:pbhstab): the uncontrollable modes lie in a region iff the
PBH rank is full outside it. The hypothesis `hmodes` is `l15:cor:ctrbmodes` (ii). -/
lemma uncontrollable_modes_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : ℂ → Prop)
    (hmodes : ∀ k : ℕ, Module.finrank ℝ (reachableSubspace A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)))) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
        (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ s : ℂ, ¬ Q s →
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n := by
  have hle : Module.finrank ℝ (reachableSubspace A B) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hrk : ∀ s : ℂ,
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank ≤ n :=
    fun s => (rank_le_card_height _).trans_eq (Fintype.card_fin n)
  rcases eq_or_lt_of_le hle with hn | hlt
  · have hc : ControllableOn A B 1 := (controllableOn_iff_rank_ctrb A B one_pos).2 hn
    constructor
    · intro _ s _
      exact (pbh_rank_all A B 1 one_pos).1 hc s
    · intro _ P _ μ hμ
      rw [spectrum_complexify_blk_eq_empty _ _ hn.ge] at hμ
      exact absurd hμ (Set.notMem_empty μ)
  · rcases Nat.eq_zero_or_pos (Module.finrank ℝ (reachableSubspace A B)) with h0 | hpos
    · rw [uncontrollable_block_spectrum_of_reachSub_trivial A B h0 Q,
        eq_zero_of_finrank_reachSub_eq_zero A B h0]
      simp only [rank_fromCols_zero_eq_iff_not_mem_spectrum]
      constructor
      · intro H s hQ hs
        exact hQ (H s hs)
      · intro H μ hμ
        by_contra hQ
        exact H μ hQ hμ
    · obtain ⟨P0, hP0⟩ := exists_isCtrbBasis A B
      have hm := hmodes _ rfl hpos hlt
      constructor
      · intro H s hQ
        by_contra hne
        exact hQ (H P0 hP0 s ((hm P0 hP0 s).1 (lt_of_le_of_ne (hrk s) hne)))
      · intro H P hP μ hμ
        by_contra hQ
        have h1 := H μ hQ
        have h2 := (hm P hP μ).2 hμ
        omega

/-- Helper (no book label, l15:thm:obsv): every subspace `W` of `ℝⁿ` has a basis of `ℝⁿ` whose
last `dim W` vectors lie in `W`. -/
lemma exists_isUnit_det_last_cols_mem (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧
      ∀ j : Fin n, n - Module.finrank ℝ W ≤ (j : ℕ) → (fun i => P i j) ∈ W := by
  obtain ⟨P, hP, hcol⟩ := exists_isUnit_det_first_cols_mem W
  have hle : Module.finrank ℝ W ≤ n :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℝ)
  refine ⟨P.submatrix id Fin.revPerm, ?_, fun j hj => ?_⟩
  · rw [Matrix.det_permute']
    refine IsUnit.mul ?_ hP
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
      simp [h]
  · have := hcol (Fin.rev j) (by rw [Fin.val_rev]; have := j.2; omega)
    simpa using this

/-- Helper (no book label, l15:thm:obsv): `dim 𝓝(𝒪) = n - rank 𝒪`. -/
lemma finrank_unobsSub_add_rank_obsMatrix (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ) :
    Module.finrank ℝ (unobsSub A C) + (observabilityMatrix A C).rank = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (observabilityMatrix A C).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [unobsSub, Matrix.rank]
  omega

/-- Helper (no book label, l15:thm:obsv): a basis as in the observability decomposition
exists. -/
lemma exists_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∃ P, IsObsvBasis A C P := by
  obtain ⟨P, hP, h⟩ := exists_isUnit_det_last_cols_mem (unobsSub A C)
  have := finrank_unobsSub_add_rank_obsMatrix A C
  exact ⟨P, hP, fun j hj => h j (by omega)⟩

/-- Helper (no book label, l15:thm:pbhstab): with `C = 0` the PBH rank is full iff `s` is not
an eigenvalue. -/
lemma rank_fromRows_zero_eq_iff_not_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A)
      (complexify (0 : Matrix (Fin p) (Fin n) ℝ))).rank = n ↔ s ∉ spectrum ℂ (complexify A) := by
  rw [rank_fromRows_eq, transpose_zero, rank_fromCols_zero_eq_iff_not_mem_spectrum,
      spectrum_complexify_transpose]

/-- Helper (no book label, l15:thm:pbhstab): the unobservable modes lie in a region iff the
PBH rank is full outside it. The hypothesis `hmodes` is `l15:cor:obsvmodes` (ii). -/
lemma unobservable_modes_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : ℂ → Prop)
    (hmodes : ∀ k : ℕ, (observabilityMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n ↔
          s ∈ spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)))) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      ∀ μ ∈ spectrum ℂ (complexify (blk (idxSet (observabilityMatrix A C).rank n)
        (idxSet (observabilityMatrix A C).rank n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ s : ℂ, ¬ Q s →
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n := by
  have hle : (observabilityMatrix A C).rank ≤ n :=
    (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  have hrk : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank ≤ n :=
    fun s => (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  rcases eq_or_lt_of_le hle with hn | hlt
  · have hc : ObservableOn A C 1 := (observableOn_iff_rank A C one_pos).2 hn
    constructor
    · intro _ s _
      exact (pbh_rank_obs A C 1 one_pos).1.1 hc s
    · intro _ P _ μ hμ
      rw [spectrum_complexify_blk_eq_empty _ _ hn.ge] at hμ
      exact absurd hμ (Set.notMem_empty μ)
  · rcases Nat.eq_zero_or_pos (observabilityMatrix A C).rank with h0 | hpos
    · rw [unobservable_block_spectrum_of_obsMatrix_rank_zero A C h0 Q,
        eq_zero_of_rank_obsMatrix_eq_zero A C h0]
      simp only [rank_fromRows_zero_eq_iff_not_mem_spectrum]
      constructor
      · intro H s hQ hs
        exact hQ (H s hs)
      · intro H μ hμ
        by_contra hQ
        exact H μ hQ hμ
    · obtain ⟨P0, hP0⟩ := exists_isObsvBasis A C
      have hm := hmodes _ rfl hpos hlt
      constructor
      · intro H s hQ
        by_contra hne
        exact hQ (H P0 hP0 s ((hm P0 hP0 s).1 (lt_of_le_of_ne (hrk s) hne)))
      · intro H P hP μ hμ
        by_contra hQ
        have h1 := H μ hQ
        have h2 := (hm P hP μ).2 hμ
        omega

/-- `l15:def:stabilizable` `(A, B)` is stabilizable iff, in every controllability
decomposition, `A₂₂` is Hurwitz (`IsStabilizable`, unfolded); when `B = 0` this says
`A` is Hurwitz; a controllable pair is stabilizable. -/
private theorem stabilizable_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      IsHurwitz (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
        (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P))) ∧
    (B = 0 → (IsStabilizable A B ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → IsStabilizable A B) := by
  refine ⟨by simp only [IsStabilizable, isHurwitz_iff_forall_mem_spectrum], fun hB => ?_, fun hc =>
      ?_⟩
  · subst hB
    have h0 : Module.finrank ℝ (reachableSubspace A (0 : Matrix (Fin n) (Fin m) ℝ)) = 0 := by
      have : controllabilityMatrix A (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
        ext i q
        simp [controllabilityMatrix]
      rw [reachableSubspace, this]
      simp
    rw [isHurwitz_iff_forall_mem_spectrum]
    exact uncontrollable_block_spectrum_of_reachSub_trivial A 0 h0 (fun μ => μ.re < 0)
  · intro P _ μ hμ
    have hn : Module.finrank ℝ (reachableSubspace A B) = n :=
      (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
    rw [spectrum_complexify_blk_eq_empty _ _ hn.ge] at hμ
    exact absurd hμ (Set.notMem_empty μ)

/-- `l15:def:detectable` `(A, C)` is detectable iff, in every observability decomposition,
`A₂₂` is Hurwitz (`IsDetectable`, unfolded); when `C = 0` this says `A` is Hurwitz; an
observable pair is detectable. -/
private theorem detectable_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      IsHurwitz (blk (idxSet (observabilityMatrix A C).rank n) (idxSet (observabilityMatrix A
          C).rank n)
        (P⁻¹ * A * P))) ∧
    (C = 0 → (IsDetectable A C ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) → IsDetectable A C) := by
  refine ⟨by simp only [IsDetectable, isHurwitz_iff_forall_mem_spectrum], fun hC => ?_, fun hc =>
      ?_⟩
  · subst hC
    have h0 : (observabilityMatrix A (0 : Matrix (Fin p) (Fin n) ℝ)).rank = 0 := by
      have : observabilityMatrix A (0 : Matrix (Fin p) (Fin n) ℝ) = 0 := by
        ext q j
        simp [observabilityMatrix]
      rw [this, Matrix.rank_zero]
    rw [isHurwitz_iff_forall_mem_spectrum]
    exact unobservable_block_spectrum_of_obsMatrix_rank_zero A 0 h0 (fun μ => μ.re < 0)
  · intro P _ μ hμ
    have hn : (observabilityMatrix A C).rank = n := (observableOn_iff_rank A C one_pos).1 (hc 1
        one_pos)
    rw [spectrum_complexify_blk_eq_empty _ _ hn.ge] at hμ
    exact absurd hμ (Set.notMem_empty μ)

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

/-- `(A, C)` is detectable iff `(Aᵀ, Cᵀ)` is stabilizable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.5. -/
@[blueprint "thm:detectable-iff-stabilizable-transpose"
  (title := "Detectability is stabilizability of the transpose")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    $(A, C)$ is detectable (\cref{def:isDetectable}) if and only if
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is stabilizable (\cref{def:isStabilizable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.5.
  -/)
  (proof := /-- By the PBH rank tests (\cref{thm:isDetectable-iff-rank-fromRows},
    \cref{thm:isStabilizable-iff-rank-fromCols}) the two conditions are
    $\operatorname{rank}\left[\begin{smallmatrix} sI - A \\ C \end{smallmatrix}\right] = n$
    and $\operatorname{rank}\begin{bmatrix} sI - A^{\mathsf{T}} & C^{\mathsf{T}} \end{bmatrix}
    = n$ for every $s$ with $\operatorname{Re}s \ge 0$. The second matrix is the transpose of
    the first, and a matrix and its transpose have the same rank. -/)]
theorem detectable_iff_stabilizable_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ IsStabilizable Aᵀ Cᵀ := by
  rw [(pbh_detectable A C).1, (pbh_stabilizable Aᵀ Cᵀ).1]
  simp only [rank_fromRows_eq]

/-- `l15:pro:feedback` (part: i) For every `K ∈ ℝ^{m×n}`, in the coordinates of
`l15:thm:ctrb`, `P⁻¹(A + BK)P` is block upper triangular with the same lower block `A₂₂`; the
uncontrollable modes are eigenvalues of `A + BK`. -/
private theorem feedback_keeps_uncontrollable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    let F := P⁻¹ * (A + B * K) * P
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → F i j = 0) ∧
    blk (idxSet k n) (idxSet k n) F = blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) ∧
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (complexify (A + B * K)) := by
  intro F
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition A B k hk hk0 hkn P hP
  have hsplit : F = P⁻¹ * A * P + (P⁻¹ * B) * (K * P) := by
    simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hF : ∀ i j : Fin n, k ≤ (i : ℕ) → F i j = (P⁻¹ * A * P) i j := by
    intro i j hi
    rw [hsplit, Matrix.add_apply, Matrix.mul_apply (M := P⁻¹ * B),
      Finset.sum_eq_zero (fun l _ => by rw [hB2 i l hi, zero_mul]), add_zero]
  refine ⟨fun i j hi hj => by rw [hF i j hi]; exact hA21 i j hi hj, ?_, ?_⟩
  · ext a b
    simp only [blk, submatrix_apply]
    apply hF
    have := Finset.orderEmbOfFin_mem (idxSet k n : Finset (Fin n)) rfl a
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · intro μ hμ
    have hlt := ((ctrb_modes A B k hk hk0 hkn P hP).2.1 μ).2 hμ
    have hr : (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank ≠
        n := by
      omega
    rw [Ne, rank_pbh_iff] at hr
    simp only [not_forall] at hr
    obtain ⟨η, hA, hB, hη⟩ := hr
    have hsum : complexify (A + B * K) = complexify A + complexify B * complexify K := by
      rw [← complexify_mul]
      ext i j
      simp [complexify]
    apply mem_spectrum_of_left_eigvec hη
    rw [hsum, vecMul_add, ← vecMul_vecMul, hB, zero_vecMul, add_zero, hA]

/-- `l15:pro:feedback` (part: ii) For every `L ∈ ℝ^{n×p}`, in the coordinates of
`l15:thm:obsv`, `P⁻¹(A - LC)P` is block lower triangular with the same block `A₂₂`; the
unobservable modes are eigenvalues of `A - LC`. -/
private theorem injection_keeps_unobservable (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (observabilityMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let F := P⁻¹ * (A - L * C) * P
    (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → F i j = 0) ∧
    blk (idxSet k n) (idxSet k n) F = blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) ∧
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (complexify (A - L * C)) := by
  intro F
  obtain ⟨-, -, -, -, hA12, hC2, -, -⟩ := obsv_decomposition A C k hk hk0 hkn P hP
  have hsplit : F = P⁻¹ * A * P - (P⁻¹ * L) * (C * P) := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hF : ∀ i j : Fin n, k ≤ (j : ℕ) → F i j = (P⁻¹ * A * P) i j := by
    intro i j hj
    rw [hsplit, Matrix.sub_apply, Matrix.mul_apply (M := P⁻¹ * L),
      Finset.sum_eq_zero (fun l _ => by rw [hC2 l j hj, mul_zero]), sub_zero]
  refine ⟨fun i j hi hj => by rw [hF i j hj]; exact hA12 i j hi hj, ?_, ?_⟩
  · ext a b
    simp only [blk, submatrix_apply]
    apply hF
    have := Finset.orderEmbOfFin_mem (idxSet k n : Finset (Fin n)) rfl b
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · intro μ hμ
    have hlt := ((obsv_modes A C k hk hk0 hkn P hP).2.1 μ).2 hμ
    have hr : (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank ≠
        n := by
      omega
    rw [rank_fromRows_eq, Ne, rank_pbh_iff] at hr
    simp only [not_forall] at hr
    obtain ⟨η, hA, hC, hη⟩ := hr
    have hsum : complexify (A - L * C)ᵀ = complexify Aᵀ - complexify Cᵀ * complexify Lᵀ := by
      rw [transpose_sub, transpose_mul, ← complexify_mul]
      ext i j
      simp [complexify]
    rw [← spectrum_complexify_transpose]
    apply mem_spectrum_of_left_eigvec hη
    rw [hsum, vecMul_sub, ← vecMul_vecMul, hC, zero_vecMul, sub_zero, hA]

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

end S19

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 15 results, one theorem per part (the decompositions)

Each theorem below is one part of one of George's results above (the extremal invariant
subspaces, Proposition 15.1; the controllability and observability decompositions, Theorems 15.1
and 15.2, with their uncontrollable and unobservable modes, Corollaries 15.1 and 15.2; invariance
of `ℛ(𝒞) ∩ 𝓝(𝒪)` and `ℛ(𝒞) + 𝓝(𝒪)`, Lemma 15.1; the Kalman decomposition, Theorem 15.3;
genericity, Proposition 15.2; the input–output map, Theorem 15.4), stated as he states it and
proved from it. Parts that are the unfolding of a definition, and parts that ControlLib or
Mathlib already states (`reachableSubspace_invariant`, `range_B_le_reachableSubspace`,
`mulVec_mem_ker_observabilityMatrix`, `finalState_similarity`, `expm_similarity`, the index
count `card_idxSet`), get no theorem here.

Block conventions: indices are counted from `0`. In Theorems 15.1 and 15.2 the book's `z₁ ∈ ℝᵏ`
occupies `idxSet 0 k` and `z₂` occupies `idxSet k n`. In the Kalman decomposition the book's
blocks `z₁, …, z₄` occupy `kalIdx A B C 0, …, kalIdx A B C 3`, and `Z₁, …, Z₄` are
`kalZ A B C 0, …, kalZ A B C 3`. -/

/-! ### Extremal invariant subspaces (Proposition 15.1) -/

-- The reachable subspace is the smallest invariant subspace containing ℛ(B)
/-- `ℛ(A, B)` lies in every `A`-invariant subspace `V` of `ℝⁿ` that contains the range `ℛ(B)`.
That `ℛ(A, B)` is itself `A`-invariant and contains `ℛ(B)` is `reachableSubspace_invariant`
and `range_B_le_reachableSubspace`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.1. -/
@[blueprint "thm:reachableSubspace-le-of-range-le"
  (title := "The reachable subspace is the smallest invariant subspace containing the range of B")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and
    let $V \subseteq \mathbb{R}^n$ be a subspace with $Av \in V$ for every $v \in V$ and
    $\mathcal R(B) \subseteq V$. Then $\mathcal R(A, B) \subseteq V$
    (\cref{def:reachableSubspace}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.1.
  -/)
  (proof := /-- The columns of $B$ lie in $V$; applying $A$, the columns of $AB$ lie in $V$; by
    induction the columns of $A^kB$ lie in $V$ for every $k$. So every column of
    $\mathcal C(A, B) = [B\ AB\ \cdots\ A^{n-1}B]$ lies in $V$, and so does its range
    $\mathcal R(A, B)$. -/)]
theorem reachableSubspace_le_of_range_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (V : Submodule ℝ (Fin n → ℝ))
    (hV : ∀ x ∈ V, A *ᵥ x ∈ V) (hB : LinearMap.range B.mulVecLin ≤ V) :
    reachableSubspace A B ≤ V :=
  (reachSub_extremal A B).2.2 V hV hB

-- C vanishes on the unobservable subspace
/-- `C` vanishes on the unobservable subspace: `Cx = 0` for every `x ∈ 𝓝(A, C)`. That
`𝓝(A, C)` is `A`-invariant is `mulVec_mem_ker_observabilityMatrix`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.1. -/
@[blueprint "thm:mulVec-eq-zero-of-mem-unobsSub"
  (title := "C vanishes on the unobservable subspace")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. For
    every $x \in \mathcal N(A, C)$ (\cref{def:unobsSub}), $Cx = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.1.
  -/)
  (proof := /-- $C$ is the first block row of $\mathcal O(A, C)$
    (\cref{def:observabilityMatrix}), so $\mathcal O(A, C)x = 0$ gives $Cx = 0$. -/)]
theorem mulVec_eq_zero_of_mem_unobsSub (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x : Fin n → ℝ) (hx : x ∈ unobsSub A C) :
    C *ᵥ x = 0 :=
  (unobsSub_extremal A C).2.1 x hx

-- The unobservable subspace is the largest invariant subspace in 𝓝(C)
/-- Every `A`-invariant subspace `V` of `ℝⁿ` on which `C` vanishes lies in the unobservable
subspace `𝓝(A, C)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.1. -/
@[blueprint "thm:le-unobsSub-of-invariant"
  (title := "The unobservable subspace is the largest invariant subspace in the kernel of C")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and
    let $V \subseteq \mathbb{R}^n$ be a subspace with $Av \in V$ and $Cv = 0$ for every
    $v \in V$. Then $V \subseteq \mathcal N(A, C)$ (\cref{def:unobsSub}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.1.
  -/)
  (proof := /-- Let $x \in V$. By invariance $A^kx \in V$ for every $k$, so $CA^kx = 0$ for every
    $k$; in particular $\mathcal O(A, C)x = 0$. -/)]
theorem le_unobsSub_of_invariant (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ))
    (hV : ∀ x ∈ V, A *ᵥ x ∈ V) (hC : ∀ x ∈ V, C *ᵥ x = 0) :
    V ≤ unobsSub A C :=
  (unobsSub_extremal A C).2.2 V hV hC

/-! ### The controllability decomposition (Theorem 15.1, Corollary 15.1) -/

-- Controllability decomposition: the lower-left block vanishes
/-- Let `k = dim ℛ(A, B)`, `0 < k < n`, and let `P` be invertible with its first `k` columns in
`ℛ(A, B)` (`IsCtrbBasis`). Then `Â = P⁻¹AP` is block upper triangular: `A₂₁ = 0`, that is,
`Âᵢⱼ = 0` for `i ≥ k`, `j < k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "thm:A21-eq-zero-of-isCtrbBasis"
  (title := "Controllability decomposition: the lower-left block vanishes")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). Then $\hat A = P^{-1}AP$ is block upper
    triangular,
    \[
    \hat A = \begin{bmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{bmatrix} ,
    \qquad A_{11} \in \mathbb{R}^{k\times k} ,
    \]
    that is, $\hat A_{ij} = 0$ whenever $i \ge k$ and $j < k$ (indices counted from $0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)
  (proof := /-- The first $k$ columns $p_0, \dots, p_{k-1}$ of $P$ are independent, lie in
    $\mathcal R(A, B)$ and number $\dim\mathcal R(A, B)$, so they span it; hence a vector lies in
    $\mathcal R(A, B)$ only if its coordinates $P^{-1}x$ vanish from index $k$ on. Column $j$ of
    $\hat A$ is $P^{-1}Ap_j$, and for $j < k$ the vector $Ap_j$ lies in $\mathcal R(A, B)$, which
    is $A$-invariant (\cref{lem:reachableSubspace-invariant}). -/)]
theorem A₂₁_eq_zero_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (P⁻¹ * A * P) i j = 0 :=
  (ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.1

-- Controllability decomposition: the lower input block vanishes
/-- In the setting of `A₂₁_eq_zero_of_isCtrbBasis`, `B̂ = P⁻¹B` has `B₂ = 0`: `B̂ᵢₗ = 0` for
`i ≥ k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "thm:B2-eq-zero-of-isCtrbBasis"
  (title := "Controllability decomposition: the lower input block vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). Then
    \[
    \hat B = P^{-1}B = \begin{bmatrix} B_1 \\ 0 \end{bmatrix} ,
    \qquad B_1 \in \mathbb{R}^{k\times m} ,
    \]
    that is, $\hat B_{il} = 0$ whenever $i \ge k$ (indices counted from $0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)
  (proof := /-- Column $l$ of $\hat B$ is the coordinate vector $P^{-1}b_l$ of the column $b_l$
    of $B$. Since $b_l \in \mathcal R(B) \subseteq \mathcal R(A, B)$, which the first $k$ columns
    of $P$ span, its coordinates vanish from index $k$ on. -/)]
theorem B₂_eq_zero_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    ∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → (P⁻¹ * B) i l = 0 :=
  (ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.2.1

-- Controllability decomposition: the controllable part has a full-rank controllability matrix
/-- In the setting of `A₂₁_eq_zero_of_isCtrbBasis`, with `A₁₁` the leading `k × k` block of
`P⁻¹AP` and `B₁` the first `k` rows of `P⁻¹B`:
`rank [B₁  A₁₁B₁  ⋯  A₁₁^{k-1}B₁] = k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "thm:rank-controllabilityMatrix-blk-of-isCtrbBasis"
  (title := "Controllability decomposition: the rank of the controllable part")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, k-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $B_1 = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}). Then
    \[
    \operatorname{rank}\mathcal C(A_{11}, B_1)
    = \operatorname{rank}\begin{bmatrix} B_1 & A_{11}B_1 & \cdots & A_{11}^{k-1}B_1
    \end{bmatrix} = k
    \]
    (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)
  (proof := /-- By \cref{thm:A21-eq-zero-of-isCtrbBasis} and \cref{thm:B2-eq-zero-of-isCtrbBasis},
    induction on $j$ gives $\hat A^j\hat B = \left[\begin{smallmatrix} A_{11}^jB_1 \\ 0
    \end{smallmatrix}\right]$, so $\mathcal C(\hat A, \hat B)$ has the blocks $A_{11}^jB_1$ on
    top and zeros below. By \cref{thm:ctrbMatrix-similarity},
    $\mathcal C(\hat A, \hat B) = P^{-1}\mathcal C(A, B)$ has rank $k$, all of it in the top $k$
    rows, so $[B_1\ A_{11}B_1\ \cdots\ A_{11}^{n-1}B_1]$ has rank $k$. The blocks with
    $j \ge k$ add nothing, by the Cayley--Hamilton theorem for the $k \times k$ matrix
    $A_{11}$. -/)]
theorem rank_controllabilityMatrix_blk_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let B₁ := rowsOf (idxSet 0 k) (P⁻¹ * B)
    (controllabilityMatrix A₁₁ B₁).rank = k :=
  (ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.2.2.1

-- Controllability decomposition: the controllable part is controllable
/-- In the setting of `rank_controllabilityMatrix_blk_of_isCtrbBasis`, the pair `(A₁₁, B₁)` is
controllable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.1. -/
@[blueprint "thm:controllableOn-blk-of-isCtrbBasis"
  (title := "Controllability decomposition: the controllable part")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, k-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $B_1 = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}). Then for every $T > 0$ the system
    $\dot z_1 = A_{11}z_1 + B_1u$ is controllable on $[0, T]$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.1.
  -/)
  (proof := /-- $A_{11}$ is $k \times k$ and
    $\operatorname{rank}\mathcal C(A_{11}, B_1) = k$
    (\cref{thm:rank-controllabilityMatrix-blk-of-isCtrbBasis}); conclude with the Kalman rank
    condition (\cref{thm:controllableOn-iff-rank-ctrb}). -/)]
theorem controllableOn_blk_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) {T : ℝ} (hT : 0 < T) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let B₁ := rowsOf (idxSet 0 k) (P⁻¹ * B)
    ControllableOn A₁₁ B₁ T :=
  (ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.2.2.2 T hT

-- Uncontrollable modes: the PBH rank splits
/-- In the setting of Theorem 15.1, with `A₂₂` the trailing `(n - k) × (n - k)` block of
`P⁻¹AP`: for every `s ∈ ℂ`, `rank [sI - A, B] = k + rank (sI - A₂₂)`, the ranks taken over `ℂ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.1. -/
@[blueprint "thm:rank-fromCols-eq-add-rank-of-isCtrbBasis"
  (title := "Uncontrollable modes: the PBH rank splits")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{k, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Reading the real
    matrices as complex ones (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    \operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix}
    = k + \operatorname{rank}(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.1.
  -/)
  (proof := /-- Multiplying by invertible matrices preserves rank, so
    $\operatorname{rank}[sI - A\ \ B] = \operatorname{rank}[sI - \hat A\ \ \hat B]$ with
    $\hat A = P^{-1}AP$, $\hat B = P^{-1}B$. By \cref{thm:A21-eq-zero-of-isCtrbBasis} and
    \cref{thm:B2-eq-zero-of-isCtrbBasis} this matrix is
    $\left[\begin{smallmatrix} sI - A_{11} & -A_{12} & B_1 \\ 0 & sI - A_{22} & 0
    \end{smallmatrix}\right]$. Its first block row has full row rank $k$ already in its first and
    third blocks, by the PBH test (\cref{thm:controllableOn-iff-pbh-rank}) for the controllable
    pair $(A_{11}, B_1)$ (\cref{thm:controllableOn-blk-of-isCtrbBasis}). A vanishing combination of
    the rows is therefore trivial on the top rows and a vanishing combination of the rows of
    $sI - A_{22}$, so the rank is $k + \operatorname{rank}(sI - A_{22})$. -/)]
theorem rank_fromCols_eq_add_rank_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
      k + (s • 1 - complexify A₂₂).rank :=
  (ctrb_modes A B k hk hk0 hkn P hP).1 s

-- Uncontrollable modes: the PBH test fails exactly at the eigenvalues of A₂₂
/-- In the setting of Theorem 15.1: for every `s ∈ ℂ`, `rank [sI - A, B] < n` iff `s ∈ σ(A₂₂)`.
The uncontrollable modes are the eigenvalues of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.1. -/
@[blueprint "thm:rank-fromCols-lt-iff-mem-spectrum-of-isCtrbBasis"
  (title := "Uncontrollable modes are the eigenvalues of A22")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{k, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Reading the real
    matrices as complex ones (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    \operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix} < n
    \iff s \in \sigma(A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.1.
  -/)
  (proof := /-- By \cref{thm:rank-fromCols-eq-add-rank-of-isCtrbBasis} the rank is below $n$
    exactly when $\operatorname{rank}(sI - A_{22}) < n - k$, that is, when the square matrix
    $sI - A_{22}$ is singular, which is $s \in \sigma(A_{22})$. -/)]
theorem rank_fromCols_lt_iff_mem_spectrum_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank < n ↔
      s ∈ spectrum ℂ (complexify A₂₂) :=
  (ctrb_modes A B k hk hk0 hkn P hP).2.1 s

-- Uncontrollable modes: the rank deficiency is the geometric multiplicity
/-- In the setting of Theorem 15.1: for every `s ∈ ℂ`, the rank deficiency
`n - rank [sI - A, B]` is `dim 𝓝(sI - A₂₂)`, the geometric multiplicity of `s` as an eigenvalue
of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.1. -/
@[blueprint "thm:sub-rank-fromCols-eq-finrank-ker-of-isCtrbBasis"
  (title := "Uncontrollable modes: the rank deficiency")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{k, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Reading the real
    matrices as complex ones (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    n - \operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix}
    = \dim_{\mathbb{C}} \mathcal N(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.1.
  -/)
  (proof := /-- By \cref{thm:rank-fromCols-eq-add-rank-of-isCtrbBasis} the deficiency is
    $(n - k) - \operatorname{rank}(sI - A_{22})$, which is
    $\dim\mathcal N(sI - A_{22})$ by rank--nullity for the $(n-k) \times (n-k)$ matrix
    $sI - A_{22}$. -/)]
theorem sub_rank_fromCols_eq_finrank_ker_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    n - (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin) :=
  (ctrb_modes A B k hk hk0 hkn P hP).2.2.1 s

-- Uncontrollable modes do not depend on the basis
/-- In the setting of Theorem 15.1: for a second basis matrix `P'` of the same kind, the
trailing block `A'₂₂` of `P'⁻¹AP'` has the same eigenvalues as `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.1. -/
@[blueprint "thm:spectrum-blk-eq-of-isCtrbBasis"
  (title := "Uncontrollable modes do not depend on the basis")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P, P' \in \mathbb{R}^{n\times n}$ both be invertible with their first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $J = \{k, \dots, n-1\}$
    (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ and $A'_{22} = (P'^{-1}AP')_{JJ}$
    (\cref{def:blk}). Then, over $\mathbb{C}$ (\cref{def:matrix-complexify}),
    $\sigma(A'_{22}) = \sigma(A_{22})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.1.
  -/)
  (proof := /-- By \cref{thm:rank-fromCols-lt-iff-mem-spectrum-of-isCtrbBasis}, applied to $P$ and
    to $P'$, both sets are $\{s \in \mathbb{C} : \operatorname{rank}[sI - A\ \ B] < n\}$, which
    does not involve the basis. -/)]
theorem spectrum_blk_eq_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsCtrbBasis A B P') :
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
  (ctrb_modes A B k hk hk0 hkn P hP).2.2.2.1 P' hP'

-- Uncontrollable modes: the characteristic polynomial factors
/-- In the setting of Theorem 15.1: `χ_A = χ_{A₁₁} χ_{A₂₂}`, that is,
`det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.1. -/
@[blueprint "thm:charpoly-eq-mul-of-isCtrbBasis"
  (title := "Controllability decomposition: the characteristic polynomial factors")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal R(A, B)$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal R(A, B)$ (\cref{def:isCtrbBasis}). With $I = \{0, \dots, k-1\}$ and
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ and
    $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Then the characteristic polynomials satisfy
    \[
    \chi_A = \chi_{A_{11}}\,\chi_{A_{22}}, \qquad\text{that is,}\qquad
    \det(sI - A) = \det(sI - A_{11})\det(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.1.
  -/)
  (proof := /-- $A$ and $\hat A = P^{-1}AP$ have the same characteristic polynomial, and
    $\hat A$ is block upper triangular (\cref{thm:A21-eq-zero-of-isCtrbBasis}), so its
    characteristic polynomial is the product of those of its diagonal blocks. -/)]
theorem charpoly_eq_mul_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly :=
  (ctrb_modes A B k hk hk0 hkn P hP).2.2.2.2

/-! ### The observability decomposition (Theorem 15.2, Corollary 15.2) -/

-- Observability decomposition: the upper-right block vanishes
/-- Let `k = rank 𝒪`, `0 < k < n`, and let `P` be invertible with its columns `pⱼ`, `j ≥ k`, in
`𝓝(A, C)` (`IsObsvBasis`). Then `Â = P⁻¹AP` is block lower triangular: `A₁₂ = 0`, that is,
`Âᵢⱼ = 0` for `i < k`, `j ≥ k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "thm:A12-eq-zero-of-isObsvBasis"
  (title := "Observability decomposition: the upper-right block vanishes")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}, \cref{def:unobsSub}). Then
    $\hat A = P^{-1}AP$ is block lower triangular,
    \[
    \hat A = \begin{bmatrix} A_{11} & 0 \\ A_{21} & A_{22} \end{bmatrix} ,
    \qquad A_{11} \in \mathbb{R}^{k\times k} ,
    \]
    that is, $\hat A_{ij} = 0$ whenever $i < k$ and $j \ge k$ (indices counted from $0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)
  (proof := /-- The last $n - k$ columns of $P$ are independent, lie in $\mathcal N(A, C)$ and
    number $\dim\mathcal N(A, C) = n - k$, so they span it. Column $j$ of $\hat A$ is
    $P^{-1}Ap_j$, and for $j \ge k$ the vector $Ap_j$ lies in the $A$-invariant subspace
    $\mathcal N(A, C)$ (\cref{thm:mulVec-mem-ker-observabilityMatrix}), so its first $k$
    coordinates vanish. Equivalently, apply \cref{thm:A21-eq-zero-of-isCtrbBasis} to the dual pair
    $(A^{\mathsf T}, C^{\mathsf T})$ and the basis matrix $(P^{-1})^{\mathsf T}$. -/)]
theorem A₁₂_eq_zero_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → (P⁻¹ * A * P) i j = 0 :=
  (obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.1

-- Observability decomposition: the right output block vanishes
/-- In the setting of `A₁₂_eq_zero_of_isObsvBasis`, `Ĉ = CP` has `C₂ = 0`: `Ĉₗⱼ = 0` for
`j ≥ k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "thm:C2-eq-zero-of-isObsvBasis"
  (title := "Observability decomposition: the right output block vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}, \cref{def:unobsSub}). Then
    \[
    \hat C = CP = \begin{bmatrix} C_1 & 0 \end{bmatrix} ,
    \qquad C_1 \in \mathbb{R}^{p\times k} ,
    \]
    that is, $\hat C_{lj} = 0$ whenever $j \ge k$ (indices counted from $0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)
  (proof := /-- Column $j$ of $\hat C$ is $Cp_j$, which vanishes for $j \ge k$ because
    $p_j \in \mathcal N(A, C)$ (\cref{thm:mulVec-eq-zero-of-mem-unobsSub}). -/)]
theorem C₂_eq_zero_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    ∀ (l : Fin p) (j : Fin n), k ≤ (j : ℕ) → (C * P) l j = 0 :=
  (obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.2.1

-- Observability decomposition: the observable part has a full-rank observability matrix
/-- In the setting of `A₁₂_eq_zero_of_isObsvBasis`, with `A₁₁` the leading `k × k` block of
`P⁻¹AP` and `C₁` the first `k` columns of `CP`: `rank [C₁; C₁A₁₁; …; C₁A₁₁^{k-1}] = k`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "thm:rank-observabilityMatrix-blk-of-isObsvBasis"
  (title := "Observability decomposition: the rank of the observable part")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With $I = \{0, \dots, k-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $C_1 = (CP)_{:,I}$ (\cref{def:colsOf}). Then
    \[
    \operatorname{rank}\mathcal O(A_{11}, C_1)
    = \operatorname{rank}\begin{bmatrix} C_1 \\ C_1A_{11} \\ \vdots \\ C_1A_{11}^{k-1}
    \end{bmatrix} = k .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)
  (proof := /-- $(A_{11}, C_1)$ is observable on $[0, 1]$
    (\cref{thm:observableOn-blk-of-isObsvBasis}) and $A_{11}$ is $k \times k$, so the rank
    condition (\cref{thm:observableOn-iff-rank}) gives
    $\operatorname{rank}\mathcal O(A_{11}, C_1) = k$. -/)]
theorem rank_observabilityMatrix_blk_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let C₁ := colsOf (idxSet 0 k) (C * P)
    (observabilityMatrix A₁₁ C₁).rank = k :=
  (obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.2.2.1

-- Observability decomposition: the observable part is observable
/-- In the setting of `rank_observabilityMatrix_blk_of_isObsvBasis`, the pair `(A₁₁, C₁)` is
observable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.2. -/
@[blueprint "thm:observableOn-blk-of-isObsvBasis"
  (title := "Observability decomposition: the observable part")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With $I = \{0, \dots, k-1\}$
    (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $C_1 = (CP)_{:,I}$ (\cref{def:colsOf}). Then for every $T > 0$ the system
    $\dot z_1 = A_{11}z_1$, $y = C_1z_1$ is observable on $[0, T]$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.2.
  -/)
  (proof := /-- The matrix $Q = (P^{-1})^{\mathsf T}$ is invertible with its first $k$ columns
    in $\mathcal R(A^{\mathsf T}, C^{\mathsf T})$, and
    $\dim\mathcal R(A^{\mathsf T}, C^{\mathsf T}) = \operatorname{rank}\mathcal O(A, C)^{\mathsf T}
    = k$. Moreover $Q^{-1}A^{\mathsf T}Q = (P^{-1}AP)^{\mathsf T}$ and
    $Q^{-1}C^{\mathsf T} = (CP)^{\mathsf T}$, so the controllable part of
    $(A^{\mathsf T}, C^{\mathsf T})$ in the basis $Q$ is $(A_{11}^{\mathsf T}, C_1^{\mathsf T})$,
    controllable by \cref{thm:controllableOn-blk-of-isCtrbBasis}. Conclude by duality
    (\cref{thm:observableOn-iff-controllableOn}). -/)]
theorem observableOn_blk_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) {T : ℝ} (hT : 0 < T) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let C₁ := colsOf (idxSet 0 k) (C * P)
    ObservableOn A₁₁ C₁ T :=
  (obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.2.2.2 T hT

-- Unobservable modes: the PBH rank splits
/-- In the setting of Theorem 15.2, with `A₂₂` the trailing `(n - k) × (n - k)` block of
`P⁻¹AP`: for every `s ∈ ℂ`, `rank [sI - A; C] = k + rank (sI - A₂₂)`, the ranks taken over `ℂ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.2. -/
@[blueprint "thm:rank-fromRows-eq-add-rank-of-isObsvBasis"
  (title := "Unobservable modes: the PBH rank splits")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$
    (\cref{def:blk}). Reading the real matrices as complex ones
    (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix}
    = k + \operatorname{rank}(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.2.
  -/)
  (proof := /-- Transposing, $\operatorname{rank}\left[\begin{smallmatrix} sI - A \\ C
    \end{smallmatrix}\right] = \operatorname{rank}[sI - A^{\mathsf T}\ \ C^{\mathsf T}]$. Apply
    \cref{thm:rank-fromCols-eq-add-rank-of-isCtrbBasis} to $(A^{\mathsf T}, C^{\mathsf T})$ with
    the basis matrix $(P^{-1})^{\mathsf T}$, whose trailing block is $A_{22}^{\mathsf T}$, and
    use $\operatorname{rank}(sI - A_{22}^{\mathsf T}) = \operatorname{rank}(sI - A_{22})$. -/)]
theorem rank_fromRows_eq_add_rank_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
      k + (s • 1 - complexify A₂₂).rank :=
  (obsv_modes A C k hk hk0 hkn P hP).1 s

-- Unobservable modes: the PBH test fails exactly at the eigenvalues of A₂₂
/-- In the setting of Theorem 15.2: for every `s ∈ ℂ`, `rank [sI - A; C] < n` iff `s ∈ σ(A₂₂)`.
The unobservable modes are the eigenvalues of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.2. -/
@[blueprint "thm:rank-fromRows-lt-iff-mem-spectrum-of-isObsvBasis"
  (title := "Unobservable modes are the eigenvalues of A22")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$
    (\cref{def:blk}). Reading the real matrices as complex ones
    (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix} < n
    \iff s \in \sigma(A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.2.
  -/)
  (proof := /-- By \cref{thm:rank-fromRows-eq-add-rank-of-isObsvBasis} the rank is below $n$
    exactly when the square matrix $sI - A_{22}$ is singular, which is
    $s \in \sigma(A_{22})$. -/)]
theorem rank_fromRows_lt_iff_mem_spectrum_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank < n ↔
      s ∈ spectrum ℂ (complexify A₂₂) :=
  (obsv_modes A C k hk hk0 hkn P hP).2.1 s

-- Unobservable modes: the rank deficiency is the geometric multiplicity
/-- In the setting of Theorem 15.2: for every `s ∈ ℂ`, the rank deficiency
`n - rank [sI - A; C]` is `dim 𝓝(sI - A₂₂)`, the geometric multiplicity of `s` as an eigenvalue
of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.2. -/
@[blueprint "thm:sub-rank-fromRows-eq-finrank-ker-of-isObsvBasis"
  (title := "Unobservable modes: the rank deficiency")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$
    (\cref{def:blk}). Reading the real matrices as complex ones
    (\cref{def:matrix-complexify}), for every $s \in \mathbb{C}$
    \[
    n - \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix}
    = \dim_{\mathbb{C}} \mathcal N(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.2.
  -/)
  (proof := /-- By \cref{thm:rank-fromRows-eq-add-rank-of-isObsvBasis} the deficiency is
    $(n - k) - \operatorname{rank}(sI - A_{22})$, which is $\dim\mathcal N(sI - A_{22})$ by
    rank--nullity. -/)]
theorem sub_rank_fromRows_eq_finrank_ker_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) (s : ℂ) :
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    n - (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - complexify A₂₂).mulVecLin) :=
  (obsv_modes A C k hk hk0 hkn P hP).2.2.1 s

-- Unobservable modes do not depend on the basis
/-- In the setting of Theorem 15.2: for a second basis matrix `P'` of the same kind, the
trailing block `A'₂₂` of `P'⁻¹AP'` has the same eigenvalues as `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.2. -/
@[blueprint "thm:spectrum-blk-eq-of-isObsvBasis"
  (title := "Unobservable modes do not depend on the basis")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P, P' \in \mathbb{R}^{n\times n}$ both be invertible with their columns
    $p_j$, $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{22} = (P^{-1}AP)_{JJ}$ and
    $A'_{22} = (P'^{-1}AP')_{JJ}$ (\cref{def:blk}). Then, over $\mathbb{C}$
    (\cref{def:matrix-complexify}), $\sigma(A'_{22}) = \sigma(A_{22})$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.2.
  -/)
  (proof := /-- By \cref{thm:rank-fromRows-lt-iff-mem-spectrum-of-isObsvBasis}, applied to $P$ and
    to $P'$, both sets are $\{s \in \mathbb{C} : \operatorname{rank}\left[\begin{smallmatrix}
    sI - A \\ C \end{smallmatrix}\right] < n\}$, which does not involve the basis. -/)]
theorem spectrum_blk_eq_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (P' : Matrix (Fin n) (Fin n) ℝ) (hP' : IsObsvBasis A C P') :
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
      spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
  (obsv_modes A C k hk hk0 hkn P hP).2.2.2.1 P' hP'

-- Unobservable modes: the characteristic polynomial factors
/-- In the setting of Theorem 15.2: `χ_A = χ_{A₁₁} χ_{A₂₂}`, that is,
`det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.2. -/
@[blueprint "thm:charpoly-eq-mul-of-isObsvBasis"
  (title := "Observability decomposition: the characteristic polynomial factors")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal O(A, C)$ (\cref{def:observabilityMatrix}) with
    $0 < k < n$, and let $P \in \mathbb{R}^{n\times n}$ be invertible with its columns $p_j$,
    $j \ge k$, in $\mathcal N(A, C)$ (\cref{def:isObsvBasis}). With $I = \{0, \dots, k-1\}$ and
    $J = \{k, \dots, n-1\}$ (\cref{def:idxSet}), let $A_{11} = (P^{-1}AP)_{II}$ and
    $A_{22} = (P^{-1}AP)_{JJ}$ (\cref{def:blk}). Then
    \[
    \chi_A = \chi_{A_{11}}\,\chi_{A_{22}}, \qquad\text{that is,}\qquad
    \det(sI - A) = \det(sI - A_{11})\det(sI - A_{22}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.2.
  -/)
  (proof := /-- $A$ and $\hat A = P^{-1}AP$ have the same characteristic polynomial, and
    $\hat A$ is block lower triangular (\cref{thm:A12-eq-zero-of-isObsvBasis}), so its
    characteristic polynomial is the product of those of its diagonal blocks. -/)]
theorem charpoly_eq_mul_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (observabilityMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P)
    let A₂₂ := blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly :=
  (obsv_modes A C k hk hk0 hkn P hP).2.2.2.2

/-! ### Intersections and sums of invariant subspaces (Lemma 15.1) -/

-- ℛ(𝒞) ∩ 𝓝(𝒪) is A-invariant
/-- `ℛ(A, B) ∩ 𝓝(A, C)` is `A`-invariant. The general fact, that intersections of invariant
subspaces are invariant, is Mathlib's `Module.End.invtSubmodule.inf_mem`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 15.1. -/
@[blueprint "thm:mulVec-mem-reachableSubspace-inf-unobsSub"
  (title := "The reachable unobservable subspace is invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. For every $x \in \mathcal R(A, B) \cap \mathcal N(A, C)$
    (\cref{def:reachableSubspace}, \cref{def:unobsSub}),
    $Ax \in \mathcal R(A, B) \cap \mathcal N(A, C)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~15.1.
  -/)
  (proof := /-- Both subspaces are $A$-invariant (\cref{lem:reachableSubspace-invariant},
    \cref{thm:mulVec-mem-ker-observabilityMatrix}); if $x$ lies in both, so does $Ax$. -/)]
theorem mulVec_mem_reachableSubspace_inf_unobsSub (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∀ x ∈ reachableSubspace A B ⊓ unobsSub A C,
      A *ᵥ x ∈ reachableSubspace A B ⊓ unobsSub A C :=
  (reach_unobs_invariant A B C).1

-- ℛ(𝒞) + 𝓝(𝒪) is A-invariant
/-- `ℛ(A, B) + 𝓝(A, C)` is `A`-invariant. The general fact, that sums of invariant subspaces are
invariant, is Mathlib's `Module.End.invtSubmodule.sup_mem`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 15.1. -/
@[blueprint "thm:mulVec-mem-reachableSubspace-sup-unobsSub"
  (title := "The sum of the reachable and unobservable subspaces is invariant")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. For every $x \in \mathcal R(A, B) + \mathcal N(A, C)$
    (\cref{def:reachableSubspace}, \cref{def:unobsSub}),
    $Ax \in \mathcal R(A, B) + \mathcal N(A, C)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~15.1.
  -/)
  (proof := /-- Write $x = x_1 + x_2$ with $x_1 \in \mathcal R(A, B)$ and
    $x_2 \in \mathcal N(A, C)$. Then $Ax = Ax_1 + Ax_2$ with $Ax_1 \in \mathcal R(A, B)$ and
    $Ax_2 \in \mathcal N(A, C)$ by invariance (\cref{lem:reachableSubspace-invariant},
    \cref{thm:mulVec-mem-ker-observabilityMatrix}). -/)]
theorem mulVec_mem_reachableSubspace_sup_unobsSub (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∀ x ∈ reachableSubspace A B ⊔ unobsSub A C,
      A *ᵥ x ∈ reachableSubspace A B ⊔ unobsSub A C :=
  (reach_unobs_invariant A B C).2

/-! ### The Kalman decomposition (Theorem 15.3) -/

-- Kalman decomposition: the reachable subspace is Z₁ + Z₂
/-- The reachable subspace is the sum of the first two Kalman subspaces: `ℛ(A, B) = Z₁ + Z₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:reachableSubspace-eq-kalZ-sup"
  (title := "Kalman decomposition: the reachable subspace")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}). Then $\mathcal R(A, B) = Z_1 + Z_2$ (\cref{def:reachableSubspace}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $Z_2 = \mathcal R(A, B) \cap \mathcal N(A, C)$ is a subspace of
    $\mathcal R(A, B)$, and $Z_1 = \mathcal R(A, B) \cap Z_2^\perp$ is its orthogonal complement
    inside $\mathcal R(A, B)$ (\cref{def:dotPerp}). Every $x \in \mathcal R(A, B)$ splits as its
    orthogonal projection onto $Z_2$ plus a remainder in $\mathcal R(A, B) \cap Z_2^\perp$
    (Proposition~3.3). -/)]
theorem reachableSubspace_eq_kalZ_sup (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    reachableSubspace A B = kalZ A B C 0 ⊔ kalZ A B C 1 :=
  (kalman_subspaces A B C).1

-- Kalman decomposition: Z₁ and Z₂ are independent
/-- The first two Kalman subspaces meet only in `0`: `Z₁ ∩ Z₂ = {0}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:disjoint-kalZ-zero-one"
  (title := "Kalman decomposition: the reachable subspace is a direct sum")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}). Then $Z_1 \cap Z_2 = \{0\}$; with
    \cref{thm:reachableSubspace-eq-kalZ-sup}, $\mathcal R(A, B) = Z_1 \oplus Z_2$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $Z_1 \subseteq Z_2^\perp$, and a vector of $Z_2$ orthogonal to $Z_2$ is
    orthogonal to itself, hence zero. -/)]
theorem disjoint_kalZ_zero_one (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Disjoint (kalZ A B C 0) (kalZ A B C 1) :=
  (kalman_subspaces A B C).2.1

-- Kalman decomposition: the unobservable subspace is Z₂ + Z₄
/-- The unobservable subspace is the sum of the second and fourth Kalman subspaces:
`𝓝(A, C) = Z₂ + Z₄`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:unobsSub-eq-kalZ-sup"
  (title := "Kalman decomposition: the unobservable subspace")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}). Then $\mathcal N(A, C) = Z_2 + Z_4$ (\cref{def:unobsSub}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $Z_2 = \mathcal R(A, B) \cap \mathcal N(A, C)$ is a subspace of
    $\mathcal N(A, C)$, and $Z_4 = \mathcal N(A, C) \cap Z_2^\perp$ is its orthogonal complement
    inside $\mathcal N(A, C)$ (\cref{def:dotPerp}); conclude as in
    \cref{thm:reachableSubspace-eq-kalZ-sup}. -/)]
theorem unobsSub_eq_kalZ_sup (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    unobsSub A C = kalZ A B C 1 ⊔ kalZ A B C 3 :=
  (kalman_subspaces A B C).2.2.1

-- Kalman decomposition: Z₂ and Z₄ are independent
/-- The second and fourth Kalman subspaces meet only in `0`: `Z₂ ∩ Z₄ = {0}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:disjoint-kalZ-one-three"
  (title := "Kalman decomposition: the unobservable subspace is a direct sum")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}). Then $Z_2 \cap Z_4 = \{0\}$; with \cref{thm:unobsSub-eq-kalZ-sup},
    $\mathcal N(A, C) = Z_2 \oplus Z_4$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $Z_4 \subseteq Z_2^\perp$, and a vector of $Z_2$ orthogonal to $Z_2$ is
    orthogonal to itself, hence zero. -/)]
theorem disjoint_kalZ_one_three (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    Disjoint (kalZ A B C 1) (kalZ A B C 3) :=
  (kalman_subspaces A B C).2.2.2.1

-- Kalman decomposition: ℝⁿ = Z₁ ⊕ Z₂ ⊕ Z₃ ⊕ Z₄
/-- The four Kalman subspaces form an internal direct sum: `ℝⁿ = Z₁ ⊕ Z₂ ⊕ Z₃ ⊕ Z₄`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:isInternal-kalZ"
  (title := "Kalman decomposition of the state space")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}). Then
    \[
    \mathbb{R}^n = Z_1 \oplus Z_2 \oplus Z_3 \oplus Z_4 :
    \]
    every $x \in \mathbb{R}^n$ is $z_1 + z_2 + z_3 + z_4$ with $z_r \in Z_r$, in exactly one way.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $Z_3 = (\mathcal R(A, B) + \mathcal N(A, C))^\perp$ is the orthogonal complement
    of $\mathcal R(A, B) + \mathcal N(A, C)$ in $\mathbb{R}^n$ (\cref{def:dotPerp}), and
    $\mathcal R(A, B) + \mathcal N(A, C) = Z_1 + Z_2 + Z_4$ by
    \cref{thm:reachableSubspace-eq-kalZ-sup} and \cref{thm:unobsSub-eq-kalZ-sup}. With
    $n_i = \dim Z_i$, \cref{thm:disjoint-kalZ-zero-one}, \cref{thm:disjoint-kalZ-one-three} and
    the dimension formula give
    $\dim(\mathcal R(A, B) + \mathcal N(A, C)) = (n_1 + n_2) + (n_2 + n_4) - n_2
    = n_1 + n_2 + n_4$, so the sum $Z_1 + Z_2 + Z_4$ is direct. Adding the complement $Z_3$
    gives the direct sum. -/)]
theorem isInternal_kalZ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    DirectSum.IsInternal (kalZ A B C) :=
  (kalman_subspaces A B C).2.2.2.2

-- Kalman decomposition: the size of each block
/-- The index block of `zᵣ` has `nᵣ = dim Zᵣ` elements.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:card-kalIdx"
  (title := "Kalman decomposition: the block sizes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $I_1, \dots, I_4$ their index blocks (\cref{def:kalIdx}). Then
    $|I_r| = \dim Z_r$ for $r = 1, \dots, 4$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $I_r$ is the range $n_1 + \dots + n_{r-1} \le i < n_1 + \dots + n_r$, with
    $n_i = \dim Z_i$, of length $n_r$; it lies in $\{0, \dots, n-1\}$ because
    $n_1 + n_2 + n_3 + n_4 = n$ (\cref{thm:isInternal-kalZ}). -/)]
theorem card_kalIdx (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (r : Fin 4) :
    (kalIdx A B C r).card = Module.finrank ℝ (kalZ A B C r) :=
  (kalIdx_partition A B C).1 r

-- Kalman form: A₁₂ = 0
/-- In a Kalman basis `P` (`IsKalmanBasis`), the block `A₁₂` of `Â = P⁻¹AP` vanishes:
`Âᵢⱼ = 0` for `i` in the block of `z₁` and `j` in the block of `z₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A12-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A12 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_1$ and $j \in I_2$: the block
    $A_{12}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- Column $j$ of $\hat A$ is the coordinate vector $P^{-1}Ap_j$ of $Ap_j$. For
    $j \in I_2$, $p_j \in Z_2 = \mathcal R(A, B) \cap \mathcal N(A, C)$, which is $A$-invariant
    (\cref{thm:mulVec-mem-reachableSubspace-inf-unobsSub}); the columns $p_i$, $i \in I_2$, are a
    basis of $Z_2$ (\cref{thm:card-kalIdx}), so the coordinates of $Ap_j$ outside $I_2$
    vanish. -/)]
theorem A₁₂_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 0, ∀ j ∈ kalIdx A B C 1, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.1

-- Kalman form: A₁₄ = 0
/-- In a Kalman basis `P`, the block `A₁₄` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A14-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A14 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_1$ and $j \in I_4$: the block
    $A_{14}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_4$, $p_j \in Z_4 \subseteq \mathcal N(A, C) = Z_2 \oplus Z_4$
    (\cref{thm:unobsSub-eq-kalZ-sup}), which is $A$-invariant
    (\cref{thm:mulVec-mem-ker-observabilityMatrix}). So $Ap_j \in Z_2 \oplus Z_4$, whose
    coordinates in the basis $P$ vanish outside $I_2 \cup I_4$ (\cref{thm:card-kalIdx}). -/)]
theorem A₁₄_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 0, ∀ j ∈ kalIdx A B C 3, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.1

-- Kalman form: A₃₁ = 0
/-- In a Kalman basis `P`, the block `A₃₁` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A31-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A31 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_3$ and $j \in I_1$: the block
    $A_{31}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_1$, $p_j \in Z_1 \subseteq \mathcal R(A, B) = Z_1 \oplus Z_2$
    (\cref{thm:reachableSubspace-eq-kalZ-sup}), which is $A$-invariant
    (\cref{lem:reachableSubspace-invariant}). So $Ap_j \in Z_1 \oplus Z_2$, whose coordinates in
    the basis $P$ vanish outside $I_1 \cup I_2$ (\cref{thm:card-kalIdx}). -/)]
theorem A₃₁_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 2, ∀ j ∈ kalIdx A B C 0, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.1

-- Kalman form: A₃₂ = 0
/-- In a Kalman basis `P`, the block `A₃₂` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A32-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A32 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_3$ and $j \in I_2$: the block
    $A_{32}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_2$, $p_j \in Z_2$, which is $A$-invariant
    (\cref{thm:mulVec-mem-reachableSubspace-inf-unobsSub}), so the coordinates of $Ap_j$ in the
    basis $P$ vanish outside $I_2$ (\cref{thm:card-kalIdx}). -/)]
theorem A₃₂_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 2, ∀ j ∈ kalIdx A B C 1, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.1

-- Kalman form: A₃₄ = 0
/-- In a Kalman basis `P`, the block `A₃₄` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A34-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A34 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_3$ and $j \in I_4$: the block
    $A_{34}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_4$, $p_j \in \mathcal N(A, C) = Z_2 \oplus Z_4$
    (\cref{thm:unobsSub-eq-kalZ-sup}), which is $A$-invariant
    (\cref{thm:mulVec-mem-ker-observabilityMatrix}), so the coordinates of $Ap_j$ in the basis
    $P$ vanish outside $I_2 \cup I_4$ (\cref{thm:card-kalIdx}). -/)]
theorem A₃₄_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 2, ∀ j ∈ kalIdx A B C 3, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.1

-- Kalman form: A₄₁ = 0
/-- In a Kalman basis `P`, the block `A₄₁` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A41-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A41 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_4$ and $j \in I_1$: the block
    $A_{41}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_1$, $p_j \in \mathcal R(A, B) = Z_1 \oplus Z_2$
    (\cref{thm:reachableSubspace-eq-kalZ-sup}), which is $A$-invariant
    (\cref{lem:reachableSubspace-invariant}), so the coordinates of $Ap_j$ in the basis $P$
    vanish outside $I_1 \cup I_2$ (\cref{thm:card-kalIdx}). -/)]
theorem A₄₁_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 3, ∀ j ∈ kalIdx A B C 0, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.1

-- Kalman form: A₄₂ = 0
/-- In a Kalman basis `P`, the block `A₄₂` of `Â = P⁻¹AP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:A42-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block A42 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat A = P^{-1}AP$ has $\hat A_{ij} = 0$ for every $i \in I_4$ and $j \in I_2$: the block
    $A_{42}$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- For $j \in I_2$, $p_j \in Z_2$, which is $A$-invariant
    (\cref{thm:mulVec-mem-reachableSubspace-inf-unobsSub}), so the coordinates of $Ap_j$ in the
    basis $P$ vanish outside $I_2$ (\cref{thm:card-kalIdx}). -/)]
theorem A₄₂_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 3, ∀ j ∈ kalIdx A B C 1, (P⁻¹ * A * P) i j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.2.1

-- Kalman form: B₃ = 0
/-- In a Kalman basis `P`, the block `B₃` of `B̂ = P⁻¹B` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:B3-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block B3 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat B = P^{-1}B$ has $\hat B_{il} = 0$ for every $i \in I_3$ and every $l$: the block
    $B_3$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- Column $l$ of $\hat B$ is the coordinate vector of the column $b_l$ of $B$, and
    $b_l \in \mathcal R(B) \subseteq \mathcal R(A, B) = Z_1 \oplus Z_2$
    (\cref{thm:reachableSubspace-eq-kalZ-sup}), whose coordinates vanish outside
    $I_1 \cup I_2$ (\cref{thm:card-kalIdx}). -/)]
theorem B₃_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 2, ∀ l : Fin m, (P⁻¹ * B) i l = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.2.2.1

-- Kalman form: B₄ = 0
/-- In a Kalman basis `P`, the block `B₄` of `B̂ = P⁻¹B` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:B4-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block B4 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat B = P^{-1}B$ has $\hat B_{il} = 0$ for every $i \in I_4$ and every $l$: the block
    $B_4$ vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- As in \cref{thm:B3-eq-zero-of-isKalmanBasis}: the columns of $B$ lie in
    $Z_1 \oplus Z_2$, whose coordinates vanish outside $I_1 \cup I_2$. -/)]
theorem B₄_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ i ∈ kalIdx A B C 3, ∀ l : Fin m, (P⁻¹ * B) i l = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.2.2.2.1

-- Kalman form: C₂ = 0
/-- In a Kalman basis `P`, the block `C₂` of `Ĉ = CP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:C2-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block C2 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat C = CP$ has $\hat C_{lj} = 0$ for every $j \in I_2$ and every $l$: the block $C_2$
    vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- Column $j$ of $\hat C$ is $Cp_j$, and for $j \in I_2$,
    $p_j \in Z_2 \subseteq \mathcal N(A, C)$, on which $C$ vanishes
    (\cref{thm:mulVec-eq-zero-of-mem-unobsSub}). -/)]
theorem C₂_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ j ∈ kalIdx A B C 1, ∀ l : Fin p, (C * P) l j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.2.2.2.2.1

-- Kalman form: C₄ = 0
/-- In a Kalman basis `P`, the block `C₄` of `Ĉ = CP` vanishes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:C4-eq-zero-of-isKalmanBasis"
  (title := "Kalman form: the block C4 vanishes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), and let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}). Then
    $\hat C = CP$ has $\hat C_{lj} = 0$ for every $j \in I_4$ and every $l$: the block $C_4$
    vanishes.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- Column $j$ of $\hat C$ is $Cp_j$, and for $j \in I_4$,
    $p_j \in Z_4 \subseteq \mathcal N(A, C)$, on which $C$ vanishes
    (\cref{thm:mulVec-eq-zero-of-mem-unobsSub}). -/)]
theorem C₄_eq_zero_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    ∀ j ∈ kalIdx A B C 3, ∀ l : Fin p, (C * P) l j = 0 :=
  (kalman_form A B C P hP).2.2.2.2.2.2.2.2.2.2.2.2.2

-- Kalman decomposition: the reachable part is controllable
/-- In a Kalman basis `P`, the pair `([A₁₁, 0; A₂₁, A₂₂], [B₁; B₂])`, the block of
`(P⁻¹AP, P⁻¹B)` on the indices of `z₁` and `z₂`, is controllable on `[0, T]` for every
`T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:controllableOn-blk-kalIdx-union-of-isKalmanBasis"
  (title := "Kalman decomposition: the reachable part is controllable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $T > 0$. With $I = I_1 \cup I_2$, let $A_{\mathrm r} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $B_{\mathrm r} = (P^{-1}B)_{I,:}$ (\cref{def:rowsOf}), that is,
    \[
    A_{\mathrm r} = \begin{bmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{bmatrix} ,
    \qquad
    B_{\mathrm r} = \begin{bmatrix} B_1 \\ B_2 \end{bmatrix} .
    \]
    Then $\dot z = A_{\mathrm r}z + B_{\mathrm r}u$ is controllable on $[0, T]$
    (\cref{def:controllableOn}). (By \cref{thm:A12-eq-zero-of-isKalmanBasis}, $A_{12} = 0$.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- The zero pattern (\cref{thm:A31-eq-zero-of-isKalmanBasis} to
    \cref{thm:B4-eq-zero-of-isKalmanBasis}) gives, by induction on $j$,
    $\hat A^j\hat B = \left[\begin{smallmatrix} A_{\mathrm r}^jB_{\mathrm r} \\ 0
    \end{smallmatrix}\right]$, so $\mathcal C(\hat A, \hat B)$ is
    $\mathcal C(A_{\mathrm r}, B_{\mathrm r})$ (with powers up to $n - 1$) on top of zeros. By
    \cref{thm:ctrbMatrix-similarity} its rank is
    $\operatorname{rank}\mathcal C(A, B) = \dim\mathcal R(A, B) = n_1 + n_2$, the size of
    $A_{\mathrm r}$; the powers beyond $n_1 + n_2 - 1$ add nothing by Cayley--Hamilton. Conclude
    with \cref{thm:controllableOn-iff-rank-ctrb}. -/)]
theorem controllableOn_blk_kalIdx_union_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) {T : ℝ} (hT : 0 < T) :
    let I := kalIdx A B C
    ControllableOn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) (P⁻¹ * A * P)) (rowsOf (I 0 ∪ I 1) (P⁻¹ * B))
      T :=
  (kalman_pairs A B C P hP).1 T hT

-- Kalman decomposition: the controllable and observable part is controllable
/-- In a Kalman basis `P`, the pair `(A₁₁, B₁)` of blocks of `(P⁻¹AP, P⁻¹B)` on the indices of
`z₁` is controllable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:controllableOn-blk-kalIdx-of-isKalmanBasis"
  (title := "Kalman decomposition: the pair (A11, B1) is controllable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $T > 0$. With $A_{11} = (P^{-1}AP)_{I_1I_1}$ (\cref{def:blk}) and
    $B_1 = (P^{-1}B)_{I_1,:}$ (\cref{def:rowsOf}), the system $\dot z_1 = A_{11}z_1 + B_1u$ is
    controllable on $[0, T]$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- The pair $(A_{\mathrm r}, B_{\mathrm r})$ of
    \cref{thm:controllableOn-blk-kalIdx-union-of-isKalmanBasis} is controllable and block lower
    triangular
    ($A_{12} = 0$, \cref{thm:A12-eq-zero-of-isKalmanBasis}), so
    $A_{\mathrm r}^jB_{\mathrm r} = \left[\begin{smallmatrix} A_{11}^jB_1 \\ \ast
    \end{smallmatrix}\right]$. The top $n_1$ rows of the full-row-rank matrix
    $\mathcal C(A_{\mathrm r}, B_{\mathrm r})$ are independent, so
    $[B_1\ A_{11}B_1\ \cdots]$ has rank $n_1$, and by Cayley--Hamilton for $A_{11}$ so does
    $\mathcal C(A_{11}, B_1)$. Conclude with \cref{thm:controllableOn-iff-rank-ctrb}. -/)]
theorem controllableOn_blk_kalIdx_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) {T : ℝ} (hT : 0 < T) :
    let I := kalIdx A B C
    ControllableOn (blk (I 0) (I 0) (P⁻¹ * A * P)) (rowsOf (I 0) (P⁻¹ * B)) T :=
  (kalman_pairs A B C P hP).2.1 T hT

-- Kalman decomposition: the observable part is observable
/-- In a Kalman basis `P`, the pair `([A₁₁, A₁₃; 0, A₃₃], [C₁, C₃])`, the block of
`(P⁻¹AP, CP)` on the indices of `z₁` and `z₃`, is observable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:observableOn-blk-kalIdx-union-of-isKalmanBasis"
  (title := "Kalman decomposition: the observable part is observable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $T > 0$. With $I = I_1 \cup I_3$, let $A_{\mathcal O} = (P^{-1}AP)_{II}$ (\cref{def:blk}) and
    $C_{\mathcal O} = (CP)_{:,I}$ (\cref{def:colsOf}), that is,
    \[
    A_{\mathcal O} = \begin{bmatrix} A_{11} & A_{13} \\ A_{31} & A_{33} \end{bmatrix} ,
    \qquad
    C_{\mathcal O} = \begin{bmatrix} C_1 & C_3 \end{bmatrix} .
    \]
    Then $\dot z = A_{\mathcal O}z$, $y = C_{\mathcal O}z$ is observable on $[0, T]$
    (\cref{def:observableOn}). (By \cref{thm:A31-eq-zero-of-isKalmanBasis}, $A_{31} = 0$.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- By induction on $j$, using the zero pattern of $\hat A$ and $\hat C$
    (\cref{thm:A12-eq-zero-of-isKalmanBasis} to \cref{thm:C4-eq-zero-of-isKalmanBasis}),
    $\hat C\hat A^j$ vanishes on the columns $I_2 \cup I_4$ and equals
    $C_{\mathcal O}A_{\mathcal O}^j$ on the columns $I_1 \cup I_3$. So
    $\mathcal O(\hat A, \hat C)$ is $\mathcal O(A_{\mathcal O}, C_{\mathcal O})$ (with powers up
    to $n - 1$) next to zeros, and by \cref{thm:observabilityMatrix-similarity} its rank is
    $\operatorname{rank}\mathcal O(A, C) = n - \dim\mathcal N(A, C) = n_1 + n_3$, the size of
    $A_{\mathcal O}$; the powers beyond $n_1 + n_3 - 1$ add nothing by Cayley--Hamilton. Conclude
    with \cref{thm:observableOn-iff-rank}. -/)]
theorem observableOn_blk_kalIdx_union_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) {T : ℝ} (hT : 0 < T) :
    let I := kalIdx A B C
    ObservableOn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) (P⁻¹ * A * P)) (colsOf (I 0 ∪ I 2) (C * P)) T :=
  (kalman_pairs A B C P hP).2.2.1 T hT

-- Kalman decomposition: the controllable and observable part is observable
/-- In a Kalman basis `P`, the pair `(A₁₁, C₁)` of blocks of `(P⁻¹AP, CP)` on the indices of
`z₁` is observable on `[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:observableOn-blk-kalIdx-of-isKalmanBasis"
  (title := "Kalman decomposition: the pair (A11, C1) is observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}), let $P$ be a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $T > 0$. With $A_{11} = (P^{-1}AP)_{I_1I_1}$ (\cref{def:blk}) and
    $C_1 = (CP)_{:,I_1}$ (\cref{def:colsOf}), the system $\dot z_1 = A_{11}z_1$,
    $y = C_1z_1$ is observable on $[0, T]$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- The pair $(A_{\mathcal O}, C_{\mathcal O})$ of
    \cref{thm:observableOn-blk-kalIdx-union-of-isKalmanBasis} is observable and block upper
    triangular
    ($A_{31} = 0$, \cref{thm:A31-eq-zero-of-isKalmanBasis}), so
    $C_{\mathcal O}A_{\mathcal O}^j = [C_1A_{11}^j\ \ \ast]$. The first $n_1$ columns of the
    full-column-rank matrix $\mathcal O(A_{\mathcal O}, C_{\mathcal O})$ are independent, so
    $\mathcal O(A_{11}, C_1)$ has rank $n_1$ (Cayley--Hamilton for $A_{11}$). Conclude with
    \cref{thm:observableOn-iff-rank}. -/)]
theorem observableOn_blk_kalIdx_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) {T : ℝ} (hT : 0 < T) :
    let I := kalIdx A B C
    ObservableOn (blk (I 0) (I 0) (P⁻¹ * A * P)) (colsOf (I 0) (C * P)) T :=
  (kalman_pairs A B C P hP).2.2.2 T hT

-- Kalman decomposition: the dimension of Z₁
/-- `n₁ = rank 𝒞 - n₂`, with `nᵢ = dim Zᵢ`, the difference taken in `ℤ`. (`n₂ = dim(ℛ ∩ 𝓝)` is
the definition of `Z₂`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:finrank-kalZ-zero"
  (title := "Kalman decomposition: the dimension of Z1")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $n_i = \dim Z_i$. Then, in $\mathbb{Z}$,
    \[
    n_1 = \operatorname{rank}\mathcal C(A, B) - n_2
    \]
    (\cref{def:controllabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $\operatorname{rank}\mathcal C(A, B) = \dim\mathcal R(A, B) = n_1 + n_2$ by
    \cref{thm:reachableSubspace-eq-kalZ-sup} and \cref{thm:disjoint-kalZ-zero-one}. -/)]
theorem finrank_kalZ_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (Module.finrank ℝ (kalZ A B C 0) : ℤ) =
      (controllabilityMatrix A B).rank - Module.finrank ℝ (kalZ A B C 1) :=
  (kalman_dims A B C).2.1

-- Kalman decomposition: the dimension of Z₄
/-- `n₄ = (n - rank 𝒪) - n₂`, with `nᵢ = dim Zᵢ`, the differences taken in `ℤ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:finrank-kalZ-three"
  (title := "Kalman decomposition: the dimension of Z4")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $n_i = \dim Z_i$. Then, in $\mathbb{Z}$,
    \[
    n_4 = \bigl(n - \operatorname{rank}\mathcal O(A, C)\bigr) - n_2
    \]
    (\cref{def:observabilityMatrix}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- By rank--nullity $\dim\mathcal N(A, C) = n - \operatorname{rank}\mathcal O(A, C)$
    (\cref{def:unobsSub}), and $\dim\mathcal N(A, C) = n_2 + n_4$ by
    \cref{thm:unobsSub-eq-kalZ-sup} and \cref{thm:disjoint-kalZ-one-three}. -/)]
theorem finrank_kalZ_three (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (Module.finrank ℝ (kalZ A B C 3) : ℤ) =
      ((n : ℤ) - (observabilityMatrix A C).rank) - Module.finrank ℝ (kalZ A B C 1) :=
  (kalman_dims A B C).2.2.1

-- Kalman decomposition: the dimension of Z₃
/-- `n₃ = n - n₁ - n₂ - n₄`, with `nᵢ = dim Zᵢ`, the differences taken in `ℤ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.3. -/
@[blueprint "thm:finrank-kalZ-two"
  (title := "Kalman decomposition: the dimension of Z3")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $Z_1, \dots, Z_4$ be the Kalman subspaces
    (\cref{def:kalZ}) and $n_i = \dim Z_i$. Then, in $\mathbb{Z}$,
    $n_3 = n - n_1 - n_2 - n_4$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.3.
  -/)
  (proof := /-- $\mathbb{R}^n = Z_1 \oplus Z_2 \oplus Z_3 \oplus Z_4$
    (\cref{thm:isInternal-kalZ}), so $n_1 + n_2 + n_3 + n_4 = n$. -/)]
theorem finrank_kalZ_two (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (Module.finrank ℝ (kalZ A B C 2) : ℤ) =
      n - Module.finrank ℝ (kalZ A B C 0) - Module.finrank ℝ (kalZ A B C 1) -
        Module.finrank ℝ (kalZ A B C 3) :=
  (kalman_dims A B C).2.2.2

/-! ### Genericity (Proposition 15.2) -/

-- Controllability is an open condition
/-- With at least one input, the set of pairs `(A, B)` that are controllable on `[0, T]` for
every `T > 0` is open in `ℝ^{n×n} × ℝ^{n×m}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.2. -/
@[blueprint "thm:isOpen-setOf-controllableOn"
  (title := "Controllability is an open condition")
  (latexEnv := "lemma")
  (statement := /-- Let $m \ge 1$. The set of pairs
    $(A, B) \in \mathbb{R}^{n\times n} \times \mathbb{R}^{n\times m}$ such that
    $\dot x = Ax + Bu$ is controllable on $[0, T]$ for every $T > 0$
    (\cref{def:controllableOn}) is open.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.2.
  -/)
  (proof := /-- By the Kalman rank condition (\cref{thm:controllableOn-iff-rank-ctrb}) the pair
    is controllable if and only if $\operatorname{rank}\mathcal C(A, B) = n$, that is, if and
    only if $f(A, B) = \det(\mathcal C\,\mathcal C^{\mathsf T}) \ne 0$. The function $f$ is a
    polynomial in the entries of $A$ and $B$, hence continuous, and the set where it is nonzero
    is open. -/)]
theorem isOpen_setOf_controllableOn (hm : 0 < m) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} :=
  (controllable_generic (n := n) hm).1

-- Controllability is a dense condition
/-- With at least one input, the set of pairs `(A, B)` that are controllable on `[0, T]` for
every `T > 0` is dense in `ℝ^{n×n} × ℝ^{n×m}`: every pair is a limit of controllable ones.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.2. -/
@[blueprint "thm:dense-setOf-controllableOn"
  (title := "Controllability is generic")
  (latexEnv := "lemma")
  (statement := /-- Let $m \ge 1$. The set of pairs
    $(A, B) \in \mathbb{R}^{n\times n} \times \mathbb{R}^{n\times m}$ such that
    $\dot x = Ax + Bu$ is controllable on $[0, T]$ for every $T > 0$
    (\cref{def:controllableOn}) is dense.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.2.
  -/)
  (proof := /-- The pair is controllable exactly where the polynomial
    $f(A, B) = \det(\mathcal C\,\mathcal C^{\mathsf T})$ is nonzero (see
    \cref{thm:isOpen-setOf-controllableOn}). It is not identically zero: the companion pair of
    \cref{thm:controllableOn-companion}, with $m - 1$ zero columns appended to its input matrix,
    is controllable. A polynomial that vanishes on an open set vanishes identically, so the zero
    set of $f$ has empty interior and its complement is dense. -/)]
theorem dense_setOf_controllableOn (hm : 0 < m) :
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} :=
  (controllable_generic (n := n) hm).2

-- Observability is an open condition
/-- With at least one output, the set of pairs `(A, C)` that are observable on `[0, T]` for every
`T > 0` is open in `ℝ^{n×n} × ℝ^{p×n}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.2. -/
@[blueprint "thm:isOpen-setOf-observableOn"
  (title := "Observability is an open condition")
  (latexEnv := "lemma")
  (statement := /-- Let $p \ge 1$. The set of pairs
    $(A, C) \in \mathbb{R}^{n\times n} \times \mathbb{R}^{p\times n}$ such that
    $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ for every $T > 0$
    (\cref{def:observableOn}) is open.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.2.
  -/)
  (proof := /-- By duality (\cref{thm:observableOn-iff-controllableOn}) the set is the preimage
    of the set of controllable pairs in $\mathbb{R}^{n\times n} \times \mathbb{R}^{n\times p}$
    under the continuous map $(A, C) \mapsto (A^{\mathsf T}, C^{\mathsf T})$; conclude with
    \cref{thm:isOpen-setOf-controllableOn}. -/)]
theorem isOpen_setOf_observableOn (hp : 0 < p) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} :=
  (observable_generic (n := n) hp).1

-- Observability is a dense condition
/-- With at least one output, the set of pairs `(A, C)` that are observable on `[0, T]` for every
`T > 0` is dense in `ℝ^{n×n} × ℝ^{p×n}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.2. -/
@[blueprint "thm:dense-setOf-observableOn"
  (title := "Observability is generic")
  (latexEnv := "lemma")
  (statement := /-- Let $p \ge 1$. The set of pairs
    $(A, C) \in \mathbb{R}^{n\times n} \times \mathbb{R}^{p\times n}$ such that
    $\dot x = Ax$, $y = Cx$ is observable on $[0, T]$ for every $T > 0$
    (\cref{def:observableOn}) is dense.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.2.
  -/)
  (proof := /-- By duality (\cref{thm:observableOn-iff-controllableOn}) the set is the preimage
    of the set of controllable pairs under the homeomorphism
    $(A, C) \mapsto (A^{\mathsf T}, C^{\mathsf T})$, which preserves density; conclude with
    \cref{thm:dense-setOf-controllableOn}. -/)]
theorem dense_setOf_observableOn (hp : 0 < p) :
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} :=
  (observable_generic (n := n) hp).2

/-! ### The input–output map (Theorem 15.4) -/

-- The impulse response sees only the controllable and observable part
/-- In a Kalman basis `P`, for every `t ≥ 0`, `Ce^{At}B = C₁e^{A₁₁t}B₁`, with `A₁₁`, `B₁`, `C₁`
the blocks of `P⁻¹AP`, `P⁻¹B`, `CP` on the indices of `z₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.4. -/
@[blueprint "thm:mul-exp-smul-mul-eq-of-isKalmanBasis"
  (title := "The impulse response sees only the controllable and observable part")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}) and $P$ a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $A_{11} = (P^{-1}AP)_{I_1I_1}$ (\cref{def:blk}), $B_1 = (P^{-1}B)_{I_1,:}$
    (\cref{def:rowsOf}) and $C_1 = (CP)_{:,I_1}$ (\cref{def:colsOf}). Then for every $t \ge 0$
    \[
    Ce^{At}B = C_1e^{A_{11}t}B_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.4.
  -/)
  (proof := /-- With $\hat A = P^{-1}AP$, $\hat B = P^{-1}B$, $\hat C = CP$,
    $Ce^{At}B = \hat Ce^{\hat At}\hat B$ (\cref{thm:mul-exp-smul-conj-mul}). The columns of
    $e^{\hat At}\hat B$ solve $\dot z = \hat Az$ from initial states $(b_1, b_2, 0, 0)$
    (\cref{thm:B3-eq-zero-of-isKalmanBasis}, \cref{thm:B4-eq-zero-of-isKalmanBasis}). By the zero
    pattern of $\hat A$, $(z_3, z_4)$ solves a closed linear system from $0$, so
    $z_3 = z_4 = 0$; then $\dot z_1 = A_{11}z_1$, so $z_1(t) = e^{A_{11}t}b_1$, and
    $\hat Cz(t) = C_1z_1(t) + C_3z_3(t) = C_1e^{A_{11}t}b_1$
    (\cref{thm:C2-eq-zero-of-isKalmanBasis}, \cref{thm:C4-eq-zero-of-isKalmanBasis}). -/)]
theorem mul_exp_smul_mul_eq_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) (t : ℝ) (ht : 0 ≤ t) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    C * NormedSpace.exp (t • A) * B = C₁ * NormedSpace.exp (t • A₁₁) * B₁ :=
  (io_map A B C P hP).1 t ht

-- The Markov parameters see only the controllable and observable part
/-- In a Kalman basis `P`, for every `j ≥ 0`, `CAʲB = C₁A₁₁ʲB₁`, with `A₁₁`, `B₁`, `C₁` the
blocks of `P⁻¹AP`, `P⁻¹B`, `CP` on the indices of `z₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.4. -/
@[blueprint "thm:mul-pow-mul-eq-of-isKalmanBasis"
  (title := "The Markov parameters see only the controllable and observable part")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}) and $P$ a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $A_{11} = (P^{-1}AP)_{I_1I_1}$ (\cref{def:blk}), $B_1 = (P^{-1}B)_{I_1,:}$
    (\cref{def:rowsOf}) and $C_1 = (CP)_{:,I_1}$ (\cref{def:colsOf}). Then for every
    $j \in \mathbb{N}$
    \[
    CA^jB = C_1A_{11}^jB_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.4.
  -/)
  (proof := /-- Differentiate the identity of \cref{thm:mul-exp-smul-mul-eq-of-isKalmanBasis}
    $j$ times at $t = 0$. -/)]
theorem mul_pow_mul_eq_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) (j : ℕ) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ :=
  (io_map A B C P hP).2.1 j

-- The zero-state response sees only the controllable and observable part
/-- In a Kalman basis `P`, for every `D`, every input `u` admissible on every `[0, T]` and every
`t ≥ 0`, the zero-state output of `ẋ = Ax + Bu`, `y = Cx + Du` at `t` is that of
`ż₁ = A₁₁z₁ + B₁u`, `y = C₁z₁ + Du`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.4. -/
@[blueprint "thm:forcedOutput-eq-of-isKalmanBasis"
  (title := "The zero-state response sees only the controllable and observable part")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $I_1, \dots, I_4$ be the Kalman index blocks
    (\cref{def:kalIdx}) and $P$ a Kalman basis matrix (\cref{def:isKalmanBasis}), and let
    $A_{11} = (P^{-1}AP)_{I_1I_1}$ (\cref{def:blk}), $B_1 = (P^{-1}B)_{I_1,:}$
    (\cref{def:rowsOf}) and $C_1 = (CP)_{:,I_1}$ (\cref{def:colsOf}). Let
    $D \in \mathbb{R}^{p\times m}$ and let $u$ be admissible on $[0, T]$ for every $T$
    (\cref{def:admissible}). Then for every $t \ge 0$ the output at time $t$ of
    $\dot x = Ax + Bu$, $y = Cx + Du$ from $x(0) = 0$ equals the output at time $t$ of
    $\dot z_1 = A_{11}z_1 + B_1u$, $y = C_1z_1 + Du$ from $z_1(0) = 0$
    (\cref{def:forcedOutput}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.4.
  -/)
  (proof := /-- From the zero initial state the output is
    $\int_0^t Ce^{A(t-\tau)}Bu(\tau)\,d\tau + Du(t)$ (\cref{def:finalState}). For
    $\tau \in [0, t]$, $t - \tau \ge 0$ and
    $Ce^{A(t-\tau)}B = C_1e^{A_{11}(t-\tau)}B_1$
    (\cref{thm:mul-exp-smul-mul-eq-of-isKalmanBasis}), so the two integrands agree. -/)]
theorem forcedOutput_eq_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P)
    (D : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) (hu : ∀ T : ℝ, Admissible T u)
    (t : ℝ) (ht : 0 ≤ t) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    forcedOutput A B C D 0 u t = forcedOutput A₁₁ B₁ C₁ D 0 u t :=
  (io_map A B C P hP).2.2 D u hu t ht

end PartsA

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 15 results, one theorem per part

Each theorem below is one part of one of George's results above (BIBO stability and hidden
modes, Corollary 15.3; stabilizability and detectability, Definitions 15.2 and 15.3; the PBH
tests in half-plane form, Theorem 15.5; feedback and output injection keep the hidden block,
Proposition 15.3; and the decompositions in discrete time, Theorem 15.6), stated as he states
it and proved from it. -/

-- BIBO stability is stability of the controllable and observable block
/-- In a Kalman basis `P` (`IsKalmanBasis`), the system `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO
stable iff the controllable and observable block `A₁₁` of `P⁻¹AP` is Hurwitz: only the modes
that are both controllable and observable matter.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.3. -/
@[blueprint "thm:isBIBOStable-iff-isHurwitz-blk-of-isKalmanBasis"
  (title := "BIBO stability and hidden modes")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$, and let $P$ be the matrix
    of a Kalman basis (\cref{def:isKalmanBasis}). Let $A_{11}$ be the block of $P^{-1}AP$ in the
    rows and columns of $z_1$ (\cref{def:kalIdx}, \cref{def:blk}). Then the system
    $\dot x = Ax + Bu$, $y = Cx + Du$ is BIBO stable (\cref{def:isBIBOStable}) if and only if
    $A_{11}$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.3.
  -/)
  (proof := /-- By Theorem~15.4, $Ce^{At}B = C_1e^{A_{11}t}B_1$ for $t \ge 0$, with $B_1$ and
    $C_1$ the $z_1$-rows of $P^{-1}B$ and the $z_1$-columns of $CP$. By the impulse-response
    criterion (\cref{thm:isBIBOStable-iff-integrableOn-norm-impulse}) the system is therefore
    BIBO stable if and only if $(A_{11}, B_1, C_1, D)$ is. If $A_{11}$ is Hurwitz, the latter
    holds by \cref{thm:isHurwitz-isBIBOStable}. Conversely, $(A_{11}, B_1)$ is controllable and
    $(A_{11}, C_1)$ observable (Theorem~15.3), so the argument of
    \cref{thm:isHurwitz-of-isBIBOStable-of-controllableOn-of-observableOn} applied to
    $(A_{11}, B_1, C_1)$ shows that $A_{11}$ is Hurwitz. -/)]
theorem isBIBOStable_iff_isHurwitz_blk_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    IsBIBOStable A B C D ↔ IsHurwitz (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P)) :=
  (isBIBOStable_iff_isHurwitz_kalman A B C D).1 P hP

-- A minimal BIBO stable system is Hurwitz
/-- If `(A, B)` is controllable and `(A, C)` is observable (on every `[0, T]`, `T > 0`), and
`ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable, then `A` is Hurwitz. The converse, Hurwitz implies
BIBO stable, needs neither hypothesis: it is `IsHurwitz.isBIBOStable`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 15.3. -/
@[blueprint "thm:isHurwitz-of-isBIBOStable-of-controllableOn-of-observableOn"
  (title := "A controllable and observable BIBO stable system is Hurwitz")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$. If $(A, B)$ is
    controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}), $(A, C)$ is
    observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}), and the system
    $\dot x = Ax + Bu$, $y = Cx + Du$ is BIBO stable (\cref{def:isBIBOStable}), then $A$ is
    Hurwitz (\cref{def:stability-isHurwitz}). The converse holds without the two hypotheses
    (\cref{thm:isHurwitz-isBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~15.3.
  -/)
  (proof := /-- By \cref{thm:isBIBOStable-iff-integrableOn-norm-impulse},
    $t \mapsto \lVert Ce^{At}B\rVert$ is integrable on $(0, \infty)$. For $s \ge 0$ and
    $v \in \mathbb{R}^m$, $t \mapsto Ce^{At}e^{As}Bv = Ce^{A(t+s)}Bv$ is then integrable too,
    and the vectors $e^{As}Bv$, $s \in [0, 1]$, span $\mathbb{R}^n$ because $(A, B)$ is
    controllable on $[0, 1]$; so $t \mapsto Ce^{At}x$ is integrable on $(0, \infty)$ for every
    $x \in \mathbb{R}^n$. Let $\lambda$ be an eigenvalue of $A$ with eigenvector
    $\eta \in \mathbb{C}^n$ and suppose $\operatorname{Re}\lambda \ge 0$. Then $C\eta \ne 0$
    (\cref{thm:not-observableOn-iff-exists-eigenvector}) and
    $\lvert(Ce^{At}\eta)_i\rvert = e^{(\operatorname{Re}\lambda)t}\lvert(C\eta)_i\rvert
    \ge \lvert(C\eta)_i\rvert > 0$ for some $i$ and all $t \ge 0$, which contradicts the
    integrability (taking real and imaginary parts of $\eta$). So every eigenvalue of $A$ has
    negative real part, and $A$ is Hurwitz (\cref{thm:isHurwitz-iff-forall-mem-spectrum}). -/)]
theorem isHurwitz_of_isBIBOStable_of_controllableOn_of_observableOn
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (hc : ∀ T : ℝ, 0 < T → ControllableOn A B T)
    (ho : ∀ T : ℝ, 0 < T → ObservableOn A C T) (h : IsBIBOStable A B C D) : IsHurwitz A :=
  ((isBIBOStable_iff_isHurwitz_kalman A B C D).2 hc ho).1 h

-- Stabilizability: the uncontrollable block is Hurwitz
/-- `(A, B)` is stabilizable iff, for every controllability basis `P` (`IsCtrbBasis`), the
uncontrollable block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`, `k = dim ℛ(𝒞)`) is
Hurwitz. `IsStabilizable` states it with the eigenvalues of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.2. -/
@[blueprint "thm:isStabilizable-iff-forall-isHurwitz-blk"
  (title := "Stabilizability: the uncontrollable block is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, and
    let $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}). Then $(A, B)$ is
    stabilizable (\cref{def:isStabilizable}) if and only if for every invertible
    $P \in \mathbb{R}^{n\times n}$ whose first $k$ columns lie in $\mathcal{R}(\mathcal{C})$
    (\cref{def:isCtrbBasis}), the block $A_{22}$ of $P^{-1}AP$ in rows and columns
    $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}) is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.2.
  -/)
  (proof := /-- A real matrix is Hurwitz if and only if every eigenvalue has negative real
    part (\cref{thm:isHurwitz-iff-forall-mem-spectrum}); with this, the condition is the
    definition. -/)]
theorem isStabilizable_iff_forall_isHurwitz_blk (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsStabilizable A B ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      IsHurwitz (blk (idxSet (Module.finrank ℝ (reachableSubspace A B)) n)
        (idxSet (Module.finrank ℝ (reachableSubspace A B)) n) (P⁻¹ * A * P)) :=
  (stabilizable_spec A B).1

-- With no input, stabilizable means Hurwitz
/-- When `B = 0`, `(A, B)` is stabilizable iff `A` is Hurwitz: the uncontrollable block is all
of `P⁻¹AP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.2. -/
@[blueprint "thm:isStabilizable-iff-isHurwitz-of-eq-zero"
  (title := "With no input, stabilizable means Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$ with
    $B = 0$. Then $(A, B)$ is stabilizable (\cref{def:isStabilizable}) if and only if $A$ is
    Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.2.
  -/)
  (proof := /-- With $B = 0$ the controllability matrix is zero, so $k = 0$: every invertible
    $P$ is a controllability basis and $A_{22} = P^{-1}AP$, whose eigenvalues are those of $A$.
    So $(A, B)$ is stabilizable if and only if every eigenvalue of $A$ has negative real part,
    that is (\cref{thm:isHurwitz-iff-forall-mem-spectrum}), $A$ is Hurwitz. -/)]
theorem isStabilizable_iff_isHurwitz_of_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hB : B = 0) : IsStabilizable A B ↔ IsHurwitz A :=
  (stabilizable_spec A B).2.1 hB

-- A controllable pair is stabilizable
/-- If `(A, B)` is controllable (on every `[0, T]`, `T > 0`), it is stabilizable: it has no
uncontrollable modes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.2. -/
@[blueprint "thm:isStabilizable-of-controllableOn"
  (title := "A controllable pair is stabilizable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. If
    $(A, B)$ is controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}), then
    $(A, B)$ is stabilizable (\cref{def:isStabilizable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.2.
  -/)
  (proof := /-- By the Kalman rank test (\cref{thm:controllableOn-iff-rank-ctrb}),
    $\dim\mathcal{R}(\mathcal{C}) = \operatorname{rank}\mathcal{C} = n$, so the block $A_{22}$
    has no rows and no eigenvalues, and the condition of \cref{def:isStabilizable} holds
    vacuously. -/)]
theorem isStabilizable_of_controllableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hc : ∀ T : ℝ, 0 < T → ControllableOn A B T) :
    IsStabilizable A B :=
  (stabilizable_spec A B).2.2 hc

-- Detectability: the unobservable block is Hurwitz
/-- `(A, C)` is detectable iff, for every observability basis `P` (`IsObsvBasis`), the
unobservable block `A₂₂` of `P⁻¹AP` (rows and columns `k + 1, …, n`, `k = rank 𝒪`) is Hurwitz.
`IsDetectable` states it with the eigenvalues of `A₂₂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.3. -/
@[blueprint "thm:isDetectable-iff-forall-isHurwitz-blk"
  (title := "Detectability: the unobservable block is Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, and
    let $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}). Then $(A, C)$ is
    detectable (\cref{def:isDetectable}) if and only if for every invertible
    $P \in \mathbb{R}^{n\times n}$ whose last $n - k$ columns lie in $\mathcal{N}(\mathcal{O})$
    (\cref{def:isObsvBasis}), the block $A_{22}$ of $P^{-1}AP$ in rows and columns
    $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}) is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.3.
  -/)
  (proof := /-- A real matrix is Hurwitz if and only if every eigenvalue has negative real
    part (\cref{thm:isHurwitz-iff-forall-mem-spectrum}); with this, the condition is the
    definition. -/)]
theorem isDetectable_iff_forall_isHurwitz_blk (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      IsHurwitz (blk (idxSet (observabilityMatrix A C).rank n)
        (idxSet (observabilityMatrix A C).rank n) (P⁻¹ * A * P)) :=
  (detectable_spec A C).1

-- With no output, detectable means Hurwitz
/-- When `C = 0`, `(A, C)` is detectable iff `A` is Hurwitz: the unobservable block is all of
`P⁻¹AP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.3. -/
@[blueprint "thm:isDetectable-iff-isHurwitz-of-eq-zero"
  (title := "With no output, detectable means Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$ with
    $C = 0$. Then $(A, C)$ is detectable (\cref{def:isDetectable}) if and only if $A$ is
    Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.3.
  -/)
  (proof := /-- With $C = 0$ the observability matrix is zero, so $k = 0$: every invertible
    $P$ is an observability basis and $A_{22} = P^{-1}AP$, whose eigenvalues are those of $A$.
    So $(A, C)$ is detectable if and only if every eigenvalue of $A$ has negative real part,
    that is (\cref{thm:isHurwitz-iff-forall-mem-spectrum}), $A$ is Hurwitz. -/)]
theorem isDetectable_iff_isHurwitz_of_eq_zero (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hC : C = 0) : IsDetectable A C ↔ IsHurwitz A :=
  (detectable_spec A C).2.1 hC

-- An observable pair is detectable
/-- If `(A, C)` is observable (on every `[0, T]`, `T > 0`), it is detectable: it has no
unobservable modes.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 15.3. -/
@[blueprint "thm:isDetectable-of-observableOn"
  (title := "An observable pair is detectable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. If
    $(A, C)$ is observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}), then
    $(A, C)$ is detectable (\cref{def:isDetectable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~15.3.
  -/)
  (proof := /-- By the Kalman rank test (\cref{thm:observableOn-iff-rank}),
    $\operatorname{rank}\mathcal{O} = n$, so the block $A_{22}$ has no rows and no
    eigenvalues, and the condition of \cref{def:isDetectable} holds vacuously. -/)]
theorem isDetectable_of_observableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (ho : ∀ T : ℝ, 0 < T → ObservableOn A C T) :
    IsDetectable A C :=
  (detectable_spec A C).2.2 ho

-- PBH rank test for stabilizability
/-- `(A, B)` is stabilizable iff `rank [sI - A, B] = n` for every `s ∈ ℂ` with `Re s ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.5. -/
@[blueprint "thm:isStabilizable-iff-rank-fromCols"
  (title := "PBH rank test for stabilizability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $(A, B)$ is stabilizable (\cref{def:isStabilizable}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix} = n
    \quad\text{for every } s \in \mathbb{C} \text{ with } \operatorname{Re}s \ge 0 ,
    \]
    the rank taken over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.5.
  -/)
  (proof := /-- Let $k = \dim\mathcal{R}(\mathcal{C})$. If $0 < k < n$, by Corollary~15.1
    $\operatorname{rank}\begin{bmatrix} sI - A & B \end{bmatrix} < n$ exactly when $s$ is an
    eigenvalue of the block $A_{22}$ of any controllability basis. If $k = n$, the pair is
    controllable, the rank is $n$ for every $s$ (\cref{thm:pbh-rank-all}) and $A_{22}$ is
    empty. If $k = 0$, then $B = 0$, the rank drops exactly at the eigenvalues of $A$, and
    $A_{22} = P^{-1}AP$. In every case the rank is $n$ on $\operatorname{Re}s \ge 0$ if and
    only if no eigenvalue of $A_{22}$ lies there, which is stabilizability. -/)]
theorem isStabilizable_iff_rank_fromCols (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n :=
  (pbh_stabilizable A B).1

-- PBH eigenvector test for stabilizability
/-- `(A, B)` is stabilizable iff every left eigenvector `ηᵀA = ληᵀ` with `Re λ ≥ 0` has
`ηᵀB ≠ 0`, that is, no such eigenvector has `ηᵀB = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.5. -/
@[blueprint "thm:isStabilizable-iff-forall-left-eigenvector"
  (title := "PBH eigenvector test for stabilizability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $(A, B)$ is stabilizable (\cref{def:isStabilizable}) if and only if for every nonzero
    $\eta \in \mathbb{C}^n$ and every $\lambda \in \mathbb{C}$ with
    $\operatorname{Re}\lambda \ge 0$,
    \[
    \eta^{\mathsf{T}} A = \lambda\eta^{\mathsf{T}} \implies \eta^{\mathsf{T}} B \ne 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.5.
  -/)
  (proof := /-- By \cref{thm:isStabilizable-iff-rank-fromCols} it suffices to compare with the
    rank condition. The $n \times (n + m)$ matrix
    $\begin{bmatrix} \lambda I - A & B \end{bmatrix}$ has rank below $n$ if and only if some
    nonzero $\eta \in \mathbb{C}^n$ satisfies
    $\eta^{\mathsf{T}}\begin{bmatrix} \lambda I - A & B \end{bmatrix} = 0$, that is,
    $\eta^{\mathsf{T}} A = \lambda\eta^{\mathsf{T}}$ and $\eta^{\mathsf{T}} B = 0$. -/)]
theorem isStabilizable_iff_forall_left_eigenvector (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsStabilizable A B ↔ ∀ η : Fin n → ℂ, η ≠ 0 → ∀ μ : ℂ, 0 ≤ μ.re →
      η ᵥ* complexify A = μ • η → η ᵥ* complexify B ≠ 0 :=
  (pbh_stabilizable A B).2.trans
    ⟨fun h η hη μ hre hA hB => h ⟨η, μ, hη, hA, hre, hB⟩,
      fun h ⟨η, μ, hη, hA, hre, hB⟩ => h η hη μ hre hA hB⟩

-- PBH rank test for detectability
/-- `(A, C)` is detectable iff `rank [sI - A; C] = n` for every `s ∈ ℂ` with `Re s ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.5. -/
@[blueprint "thm:isDetectable-iff-rank-fromRows"
  (title := "PBH rank test for detectability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    $(A, C)$ is detectable (\cref{def:isDetectable}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix} sI - A \\ C \end{bmatrix} = n
    \quad\text{for every } s \in \mathbb{C} \text{ with } \operatorname{Re}s \ge 0 ,
    \]
    the rank taken over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.5.
  -/)
  (proof := /-- Let $k = \operatorname{rank}\mathcal{O}$. If $0 < k < n$, by Corollary~15.2
    $\operatorname{rank}\left[\begin{smallmatrix} sI - A \\ C \end{smallmatrix}\right] < n$
    exactly when $s$ is an eigenvalue of the block $A_{22}$ of any observability basis. If
    $k = n$, the pair is observable, the rank is $n$ for every $s$
    (\cref{thm:observableOn-iff-pbh-rank-all}) and $A_{22}$ is empty. If $k = 0$, then $C = 0$,
    the rank drops exactly at the eigenvalues of $A$, and $A_{22} = P^{-1}AP$. In every case the
    rank is $n$ on $\operatorname{Re}s \ge 0$ if and only if no eigenvalue of $A_{22}$ lies
    there, which is detectability. -/)]
theorem isDetectable_iff_rank_fromRows (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n :=
  (pbh_detectable A C).1

-- PBH eigenvector test for detectability
/-- `(A, C)` is detectable iff every eigenvector `Aη = λη` with `Re λ ≥ 0` has `Cη ≠ 0`, that
is, no such eigenvector has `Cη = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.5. -/
@[blueprint "thm:isDetectable-iff-forall-eigenvector"
  (title := "PBH eigenvector test for detectability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    $(A, C)$ is detectable (\cref{def:isDetectable}) if and only if for every nonzero
    $\eta \in \mathbb{C}^n$ and every $\lambda \in \mathbb{C}$ with
    $\operatorname{Re}\lambda \ge 0$,
    \[
    A\eta = \lambda\eta \implies C\eta \ne 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.5.
  -/)
  (proof := /-- By \cref{thm:isDetectable-iff-rank-fromRows} it suffices to compare with the
    rank condition. The $(n + p) \times n$ matrix
    $\left[\begin{smallmatrix} \lambda I - A \\ C \end{smallmatrix}\right]$ has rank below $n$
    if and only if some nonzero $\eta \in \mathbb{C}^n$ satisfies
    $\left[\begin{smallmatrix} \lambda I - A \\ C \end{smallmatrix}\right]\eta = 0$, that is,
    $A\eta = \lambda\eta$ and $C\eta = 0$. -/)]
theorem isDetectable_iff_forall_eigenvector (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ ∀ η : Fin n → ℂ, η ≠ 0 → ∀ μ : ℂ, 0 ≤ μ.re →
      complexify A *ᵥ η = μ • η → complexify C *ᵥ η ≠ 0 :=
  (pbh_detectable A C).2.trans
    ⟨fun h η hη μ hre hA hC => h ⟨η, μ, hη, hA, hre, hC⟩,
      fun h ⟨η, μ, hη, hA, hre, hC⟩ => h η hη μ hre hA hC⟩

-- State feedback keeps the controllability decomposition block upper triangular
/-- For every `K`, in the coordinates of a controllability basis `P` (`IsCtrbBasis`, with
`k = dim ℛ(𝒞)`, `0 < k < n`), the lower-left block of `P⁻¹(A + BK)P` is zero: rows
`k + 1, …, n`, columns `1, …, k` (counted from `1`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:feedback-conj-apply-eq-zero-of-isCtrbBasis"
  (title := "Feedback keeps the controllability form block triangular")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal{R}(\mathcal{C})$ (\cref{def:isCtrbBasis}), and let
    $K \in \mathbb{R}^{m\times n}$. Then
    \[
    \bigl(P^{-1}(A + BK)P\bigr)_{ij} = 0 \qquad \text{for all } i > k,\ j \le k ,
    \]
    so $P^{-1}(A + BK)P$ is block upper triangular.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- $P^{-1}(A + BK)P = P^{-1}AP + (P^{-1}B)(KP)$. By Theorem~15.1 the rows
    $i > k$ of $P^{-1}B$ vanish, so in those rows $P^{-1}(A + BK)P$ agrees with $P^{-1}AP$,
    whose entries in rows $i > k$ and columns $j \le k$ vanish, again by Theorem~15.1. -/)]
theorem feedback_conj_apply_eq_zero_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (P⁻¹ * (A + B * K) * P) i j = 0 :=
  (feedback_keeps_uncontrollable A B k hk hk0 hkn P hP K).1

-- State feedback does not change the uncontrollable block
/-- For every `K`, in the coordinates of a controllability basis `P` (`IsCtrbBasis`, with
`k = dim ℛ(𝒞)`, `0 < k < n`), the block of `P⁻¹(A + BK)P` in rows and columns `k + 1, …, n` is
the uncontrollable block `A₂₂` of `P⁻¹AP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:blk-feedback-conj-eq-of-isCtrbBasis"
  (title := "Feedback keeps the uncontrollable block")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal{R}(\mathcal{C})$ (\cref{def:isCtrbBasis}), and let
    $K \in \mathbb{R}^{m\times n}$. Then the blocks in rows and columns $k + 1, \dots, n$
    (\cref{def:blk}, \cref{def:idxSet}) of $P^{-1}(A + BK)P$ and of $P^{-1}AP$ are equal: both
    are $A_{22}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- $P^{-1}(A + BK)P = P^{-1}AP + (P^{-1}B)(KP)$, and the rows $i > k$ of
    $P^{-1}B$ vanish (Theorem~15.1), so the two matrices agree in every row $i > k$. -/)]
theorem blk_feedback_conj_eq_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    blk (idxSet k n) (idxSet k n) (P⁻¹ * (A + B * K) * P) =
      blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) :=
  (feedback_keeps_uncontrollable A B k hk hk0 hkn P hP K).2.1

-- The uncontrollable modes are eigenvalues of A + BK
/-- For every `K`, the uncontrollable modes, the eigenvalues of the block `A₂₂` of a
controllability decomposition (`IsCtrbBasis`, `k = dim ℛ(𝒞)`, `0 < k < n`), are eigenvalues
of `A + BK`: `σ(A₂₂) ⊆ σ(A + BK)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:spectrum-blk-subset-spectrum-feedback"
  (title := "Feedback cannot move the uncontrollable modes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal{R}(\mathcal{C})$ (\cref{def:isCtrbBasis}), let $A_{22}$ be the block of
    $P^{-1}AP$ in rows and columns $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}), and
    let $K \in \mathbb{R}^{m\times n}$. Then, the spectra taken over $\mathbb{C}$,
    \[
    \sigma(A_{22}) \subseteq \sigma(A + BK) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- Let $\lambda \in \sigma(A_{22})$. By Corollary~15.1,
    $\operatorname{rank}\begin{bmatrix} \lambda I - A & B \end{bmatrix} < n$, so some nonzero
    $\eta \in \mathbb{C}^n$ has $\eta^{\mathsf{T}} A = \lambda\eta^{\mathsf{T}}$ and
    $\eta^{\mathsf{T}} B = 0$. Then
    $\eta^{\mathsf{T}}(A + BK) = \lambda\eta^{\mathsf{T}}$: $\eta$ is a left eigenvector of
    $A + BK$ and $\lambda \in \sigma(A + BK)$. -/)]
theorem spectrum_blk_subset_spectrum_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (complexify (A + B * K)) :=
  (feedback_keeps_uncontrollable A B k hk hk0 hkn P hP K).2.2

-- Output injection keeps the observability decomposition block lower triangular
/-- For every `L`, in the coordinates of an observability basis `P` (`IsObsvBasis`, with
`k = rank 𝒪`, `0 < k < n`), the upper-right block of `P⁻¹(A - LC)P` is zero: rows `1, …, k`,
columns `k + 1, …, n` (counted from `1`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:injection-conj-apply-eq-zero-of-isObsvBasis"
  (title := "Output injection keeps the observability form block triangular")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - k$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}), and let
    $L \in \mathbb{R}^{n\times p}$. Then
    \[
    \bigl(P^{-1}(A - LC)P\bigr)_{ij} = 0 \qquad \text{for all } i \le k,\ j > k ,
    \]
    so $P^{-1}(A - LC)P$ is block lower triangular.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- $P^{-1}(A - LC)P = P^{-1}AP - (P^{-1}L)(CP)$. By Theorem~15.2 the columns
    $j > k$ of $CP$ vanish, so in those columns $P^{-1}(A - LC)P$ agrees with $P^{-1}AP$, whose
    entries in rows $i \le k$ and columns $j > k$ vanish, again by Theorem~15.2. -/)]
theorem injection_conj_apply_eq_zero_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (observabilityMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → (P⁻¹ * (A - L * C) * P) i j = 0 :=
  (injection_keeps_unobservable A C k hk hk0 hkn P hP L).1

-- Output injection does not change the unobservable block
/-- For every `L`, in the coordinates of an observability basis `P` (`IsObsvBasis`, with
`k = rank 𝒪`, `0 < k < n`), the block of `P⁻¹(A - LC)P` in rows and columns `k + 1, …, n` is
the unobservable block `A₂₂` of `P⁻¹AP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:blk-injection-conj-eq-of-isObsvBasis"
  (title := "Output injection keeps the unobservable block")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - k$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}), and let
    $L \in \mathbb{R}^{n\times p}$. Then the blocks in rows and columns $k + 1, \dots, n$
    (\cref{def:blk}, \cref{def:idxSet}) of $P^{-1}(A - LC)P$ and of $P^{-1}AP$ are equal: both
    are $A_{22}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- $P^{-1}(A - LC)P = P^{-1}AP - (P^{-1}L)(CP)$, and the columns $j > k$ of $CP$
    vanish (Theorem~15.2), so the two matrices agree in every column $j > k$. -/)]
theorem blk_injection_conj_eq_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (observabilityMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    blk (idxSet k n) (idxSet k n) (P⁻¹ * (A - L * C) * P) =
      blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) :=
  (injection_keeps_unobservable A C k hk hk0 hkn P hP L).2.1

-- The unobservable modes are eigenvalues of A - LC
/-- For every `L`, the unobservable modes, the eigenvalues of the block `A₂₂` of an
observability decomposition (`IsObsvBasis`, `k = rank 𝒪`, `0 < k < n`), are eigenvalues of
`A - LC`: `σ(A₂₂) ⊆ σ(A - LC)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 15.3. -/
@[blueprint "thm:spectrum-blk-subset-spectrum-injection"
  (title := "Output injection cannot move the unobservable modes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}) with $0 < k < n$, let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - k$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}), let $A_{22}$ be the block of
    $P^{-1}AP$ in rows and columns $k + 1, \dots, n$ (\cref{def:blk}, \cref{def:idxSet}), and
    let $L \in \mathbb{R}^{n\times p}$. Then, the spectra taken over $\mathbb{C}$,
    \[
    \sigma(A_{22}) \subseteq \sigma(A - LC) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~15.3.
  -/)
  (proof := /-- Let $\lambda \in \sigma(A_{22})$. By Corollary~15.2,
    $\operatorname{rank}\left[\begin{smallmatrix} \lambda I - A \\ C \end{smallmatrix}\right]
    < n$, so some nonzero $\eta \in \mathbb{C}^n$ has $A\eta = \lambda\eta$ and $C\eta = 0$.
    Then $(A - LC)\eta = \lambda\eta$, and $\lambda \in \sigma(A - LC)$. -/)]
theorem spectrum_blk_subset_spectrum_injection (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (observabilityMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    spectrum ℂ (complexify (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (complexify (A - L * C)) :=
  (injection_keeps_unobservable A C k hk hk0 hkn P hP L).2.2

-- A change of coordinates in discrete time
/-- In discrete time, the coordinates `z = P⁻¹x` turn `x(t+1) = Ax(t) + Bu(t)` into
`z(t+1) = P⁻¹APz(t) + P⁻¹Bu(t)`: for every invertible `P`, initial state `x₀`, input `u` and
step `t`, `P⁻¹x(t)` is the state at `t` of the transformed system started at `P⁻¹x₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:dtState-similarity"
  (title := "A change of coordinates in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $P \in \mathbb{R}^{n\times n}$ invertible, let $x_0 \in \mathbb{R}^n$, let
    $u(0), u(1), \dots \in \mathbb{R}^m$, and let $x$ be the state of
    $x(t+1) = Ax(t) + Bu(t)$, $x(0) = x_0$, and $z$ that of
    $z(t+1) = P^{-1}APz(t) + P^{-1}Bu(t)$, $z(0) = P^{-1}x_0$. Then for every $t \ge 0$,
    \[
    P^{-1}x(t) = z(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- Induction on $t$; the case $t = 0$ is $z(0) = P^{-1}x_0$. If
    $P^{-1}x(t) = z(t)$, then
    $P^{-1}x(t+1) = P^{-1}AP\,P^{-1}x(t) + P^{-1}Bu(t) = P^{-1}APz(t) + P^{-1}Bu(t) = z(t+1)$.
    -/)]
theorem dtState_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (t : ℕ) :
    P⁻¹ *ᵥ dtState A B x₀ u t = dtState (P⁻¹ * A * P) (P⁻¹ * B) (P⁻¹ *ᵥ x₀) u t :=
  (dt_verbatim A B (0 : Matrix (Fin 0) (Fin n) ℝ)).1 P hP x₀ u t

-- The controllable subsystem is controllable in discrete time
/-- In a controllability basis `P` (`IsCtrbBasis`, `k = dim ℛ(𝒞)`, `0 < k < n`), the
controllable subsystem `z₁(t+1) = A₁₁z₁(t) + B₁u(t)` is controllable in some number of
steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-controllableIn-blk-of-isCtrbBasis"
  (title := "The controllable subsystem in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$, let
    $k = \dim\mathcal{R}(\mathcal{C})$ (\cref{def:reachableSubspace}) with $0 < k < n$, and let
    $P \in \mathbb{R}^{n\times n}$ be invertible with its first $k$ columns in
    $\mathcal{R}(\mathcal{C})$ (\cref{def:isCtrbBasis}). Let $A_{11}$ be the block of
    $P^{-1}AP$ in rows and columns $1, \dots, k$ and $B_1$ the first $k$ rows of $P^{-1}B$
    (\cref{def:blk}, \cref{def:rowsOf}, \cref{def:idxSet}). Then there is an
    $N \in \mathbb{N}$ such that $z_1(t+1) = A_{11}z_1(t) + B_1u(t)$ is controllable in $N$
    steps: every $z_1(0) \in \mathbb{R}^k$ can be steered to every target in
    $\mathbb{R}^k$ at step $N$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.1, $(A_{11}, B_1)$ is controllable on $[0, T]$ for every
    $T > 0$, so $\operatorname{rank}\mathcal{C}(A_{11}, B_1) = k$
    (\cref{thm:controllableOn-iff-rank-ctrb}), and a pair whose controllability matrix has
    full rank is controllable in discrete time in some number of steps
    (\cref{thm:dt-controllable-exists-iff-rank-controllabilityMatrix}). -/)]
theorem exists_controllableIn_blk_of_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachableSubspace A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    ∃ N : ℕ, ControllableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
      (rowsOf (idxSet 0 k) (P⁻¹ * B)) N :=
  (dt_verbatim A B (0 : Matrix (Fin 0) (Fin n) ℝ)).2.1 k hk hk0 hkn P hP

-- The observable subsystem is observable in discrete time
/-- In an observability basis `P` (`IsObsvBasis`, `k = rank 𝒪`, `0 < k < n`), the observable
subsystem `z₁(t+1) = A₁₁z₁(t)`, `y(t) = C₁z₁(t)` is observable in some number of steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-observableIn-blk-of-isObsvBasis"
  (title := "The observable subsystem in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$, let
    $k = \operatorname{rank}\mathcal{O}$ (\cref{def:observabilityMatrix}) with $0 < k < n$, and
    let $P \in \mathbb{R}^{n\times n}$ be invertible with its last $n - k$ columns in
    $\mathcal{N}(\mathcal{O})$ (\cref{def:isObsvBasis}). Let $A_{11}$ be the block of
    $P^{-1}AP$ in rows and columns $1, \dots, k$ and $C_1$ the first $k$ columns of $CP$
    (\cref{def:blk}, \cref{def:colsOf}, \cref{def:idxSet}). Then there is an
    $N \in \mathbb{N}$ such that $z_1(t+1) = A_{11}z_1(t)$, $y(t) = C_1z_1(t)$ is observable in
    $N$ steps (\cref{def:observableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.2, $(A_{11}, C_1)$ is observable on $[0, T]$ for every $T > 0$,
    so $\operatorname{rank}\mathcal{O}(A_{11}, C_1) = k$ (\cref{thm:observableOn-iff-rank}),
    and then the pair is observable in some number of steps
    (\cref{thm:exists-observableIn-iff-rank-observabilityMatrix}). -/)]
theorem exists_observableIn_blk_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (observabilityMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    ∃ N : ℕ, ObservableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
      (colsOf (idxSet 0 k) (C * P)) N :=
  (dt_verbatim A (0 : Matrix (Fin n) (Fin 0) ℝ) C).2.2.1 k hk hk0 hkn P hP

-- The reachable part of the Kalman form is controllable in discrete time
/-- In a Kalman basis `P` (`IsKalmanBasis`), the subsystem on `(z₁, z₂)`, with the leading
block of `P⁻¹AP` on the indices of `z₁` and `z₂` and the corresponding rows of `P⁻¹B`, is
controllable in some number of steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-controllableIn-blk-kalIdx-union-of-isKalmanBasis"
  (title := "The reachable part of the Kalman form in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $P$ be the matrix of a Kalman basis
    (\cref{def:isKalmanBasis}), with blocks $z_1, \dots, z_4$ (\cref{def:kalIdx}). Let
    $\left[\begin{smallmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{smallmatrix}\right]$ be
    the block of $P^{-1}AP$ in the rows and columns of $z_1$ and $z_2$, and
    $\left[\begin{smallmatrix} B_1 \\ B_2 \end{smallmatrix}\right]$ the rows of $P^{-1}B$ of
    $z_1$ and $z_2$ (\cref{def:blk}, \cref{def:rowsOf}). Then there is an $N \in \mathbb{N}$
    such that this pair is controllable in $N$ steps in discrete time: every initial state can
    be steered to every target at step $N$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.3(i) the pair is controllable on $[0, T]$ for every $T > 0$, so
    its controllability matrix has full rank (\cref{thm:controllableOn-iff-rank-ctrb}), and it
    is controllable in discrete time in some number of steps
    (\cref{thm:dt-controllable-exists-iff-rank-controllabilityMatrix}). -/)]
theorem exists_controllableIn_blk_kalIdx_union_of_isKalmanBasis
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    ∃ N : ℕ, ControllableIn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) (P⁻¹ * A * P))
      (rowsOf (I 0 ∪ I 1) (P⁻¹ * B)) N :=
  ((dt_verbatim A B C).2.2.2 P hP).1

-- The controllable and observable subsystem is controllable in discrete time
/-- In a Kalman basis `P` (`IsKalmanBasis`), the controllable and observable subsystem
`z₁(t+1) = A₁₁z₁(t) + B₁u(t)` is controllable in some number of steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-controllableIn-blk-kalIdx-of-isKalmanBasis"
  (title := "The controllable and observable subsystem is controllable in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $P$ be the matrix of a Kalman basis
    (\cref{def:isKalmanBasis}). Let $A_{11}$ be the block of $P^{-1}AP$ in the rows and columns
    of $z_1$ and $B_1$ the rows of $P^{-1}B$ of $z_1$ (\cref{def:kalIdx}, \cref{def:blk},
    \cref{def:rowsOf}). Then there is an $N \in \mathbb{N}$ such that
    $z_1(t+1) = A_{11}z_1(t) + B_1u(t)$ is controllable in $N$ steps: every initial state can
    be steered to every target at step $N$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.3(i), $(A_{11}, B_1)$ is controllable on $[0, T]$ for every
    $T > 0$, so its controllability matrix has full rank
    (\cref{thm:controllableOn-iff-rank-ctrb}), and it is controllable in discrete time in some
    number of steps (\cref{thm:dt-controllable-exists-iff-rank-controllabilityMatrix}). -/)]
theorem exists_controllableIn_blk_kalIdx_of_isKalmanBasis
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    ∃ N : ℕ, ControllableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (rowsOf (I 0) (P⁻¹ * B)) N :=
  ((dt_verbatim A B C).2.2.2 P hP).2.1

-- The observable part of the Kalman form is observable in discrete time
/-- In a Kalman basis `P` (`IsKalmanBasis`), the subsystem on `(z₁, z₃)`, with the block of
`P⁻¹AP` on the indices of `z₁` and `z₃` and the corresponding columns of `CP`, is observable in
some number of steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-observableIn-blk-kalIdx-union-of-isKalmanBasis"
  (title := "The observable part of the Kalman form in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $P$ be the matrix of a Kalman basis
    (\cref{def:isKalmanBasis}), with blocks $z_1, \dots, z_4$ (\cref{def:kalIdx}). Let
    $\left[\begin{smallmatrix} A_{11} & A_{13} \\ A_{31} & A_{33} \end{smallmatrix}\right]$ be
    the block of $P^{-1}AP$ in the rows and columns of $z_1$ and $z_3$, and
    $\begin{bmatrix} C_1 & C_3 \end{bmatrix}$ the columns of $CP$ of $z_1$ and $z_3$
    (\cref{def:blk}, \cref{def:colsOf}). Then there is an $N \in \mathbb{N}$ such that this
    pair is observable in $N$ steps (\cref{def:observableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.3(ii) the pair is observable on $[0, T]$ for every $T > 0$, so
    its observability matrix has full rank (\cref{thm:observableOn-iff-rank}), and it is
    observable in some number of steps
    (\cref{thm:exists-observableIn-iff-rank-observabilityMatrix}). -/)]
theorem exists_observableIn_blk_kalIdx_union_of_isKalmanBasis
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    ∃ N : ℕ, ObservableIn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) (P⁻¹ * A * P))
      (colsOf (I 0 ∪ I 2) (C * P)) N :=
  ((dt_verbatim A B C).2.2.2 P hP).2.2.1

-- The controllable and observable subsystem is observable in discrete time
/-- In a Kalman basis `P` (`IsKalmanBasis`), the controllable and observable subsystem
`z₁(t+1) = A₁₁z₁(t)`, `y(t) = C₁z₁(t)` is observable in some number of steps.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:exists-observableIn-blk-kalIdx-of-isKalmanBasis"
  (title := "The controllable and observable subsystem is observable in discrete time")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $P$ be the matrix of a Kalman basis
    (\cref{def:isKalmanBasis}). Let $A_{11}$ be the block of $P^{-1}AP$ in the rows and columns
    of $z_1$ and $C_1$ the columns of $CP$ of $z_1$ (\cref{def:kalIdx}, \cref{def:blk},
    \cref{def:colsOf}). Then there is an $N \in \mathbb{N}$ such that
    $z_1(t+1) = A_{11}z_1(t)$, $y(t) = C_1z_1(t)$ is observable in $N$ steps
    (\cref{def:observableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Theorem~15.3(ii), $(A_{11}, C_1)$ is observable on $[0, T]$ for every
    $T > 0$, so its observability matrix has full rank (\cref{thm:observableOn-iff-rank}), and
    it is observable in some number of steps
    (\cref{thm:exists-observableIn-iff-rank-observabilityMatrix}). -/)]
theorem exists_observableIn_blk_kalIdx_of_isKalmanBasis
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    ∃ N : ℕ, ObservableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (colsOf (I 0) (C * P)) N :=
  ((dt_verbatim A B C).2.2.2 P hP).2.2.2

-- The discrete-time zero-state output sees only z₁
/-- In a Kalman basis `P` (`IsKalmanBasis`), the zero-state output `Cx(t)` of
`x(t+1) = Ax(t) + Bu(t)` equals the zero-state output `C₁z₁(t)` of the controllable and
observable subsystem `z₁(t+1) = A₁₁z₁(t) + B₁u(t)`, for every input `u` and every step `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:mulVec-dtState-zero-eq-of-isKalmanBasis"
  (title := "The discrete-time zero-state output sees only the controllable and observable part")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $P$ be the matrix of a Kalman basis
    (\cref{def:isKalmanBasis}). Let $A_{11}$ be the block of $P^{-1}AP$ in the rows and columns
    of $z_1$, $B_1$ the rows of $P^{-1}B$ of $z_1$ and $C_1$ the columns of $CP$ of $z_1$
    (\cref{def:kalIdx}, \cref{def:blk}, \cref{def:rowsOf}, \cref{def:colsOf}). Let
    $u(0), u(1), \dots \in \mathbb{R}^m$, let $x$ be the state of $x(t+1) = Ax(t) + Bu(t)$,
    $x(0) = 0$, and $z_1$ that of $z_1(t+1) = A_{11}z_1(t) + B_1u(t)$, $z_1(0) = 0$. Then for
    every $t \ge 0$,
    \[
    Cx(t) = C_1z_1(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- By Proposition~6.1, $Cx(t) = \sum_{j=0}^{t-1} CA^{t-1-j}Bu(j)$ and
    $C_1z_1(t) = \sum_{j=0}^{t-1} C_1A_{11}^{t-1-j}B_1u(j)$. The terms agree because
    $CA^jB = C_1A_{11}^jB_1$ for every $j \ge 0$: in the coordinates $z = P^{-1}x$,
    $CA^jB = \hat C\hat A^j\hat B$, and the zero pattern of $\hat A$, $\hat B$, $\hat C$ in the
    Kalman form (Theorem~15.3) leaves only the $z_1$ blocks in the product. -/)]
theorem mulVec_dtState_zero_eq_of_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    C *ᵥ dtState A B 0 u t = C₁ *ᵥ dtState A₁₁ B₁ 0 u t :=
  ((dt_io A B C P hP).2 u t).2

-- Discrete-time PBH rank test for stabilizability
/-- In discrete time, `(A, B)` is stabilizable (every uncontrollable mode has `|λ| < 1`,
`IsStabilizableDT`) iff `rank [λI - A, B] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:isStabilizableDT-iff-rank-fromCols"
  (title := "Discrete-time PBH rank test for stabilizability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $(A, B)$ is stabilizable in discrete time (\cref{def:isStabilizableDT}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix} \lambda I - A & B \end{bmatrix} = n
    \quad\text{for every } \lambda \in \mathbb{C} \text{ with } \lvert\lambda\rvert \ge 1 ,
    \]
    the rank taken over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- As for \cref{thm:isStabilizable-iff-rank-fromCols}: by Corollary~15.1 (and the
    cases $k = 0$, $k = n$ directly) the rank drops exactly at the eigenvalues of the
    uncontrollable block $A_{22}$, so the rank condition on $\lvert\lambda\rvert \ge 1$ says
    that every eigenvalue of $A_{22}$ has $\lvert\lambda\rvert < 1$. -/)]
theorem isStabilizableDT_iff_rank_fromCols (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsStabilizableDT A B ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify B)).rank = n :=
  (dt_pbh A B (0 : Matrix (Fin 0) (Fin n) ℝ)).1

-- Discrete-time PBH rank test for detectability
/-- In discrete time, `(A, C)` is detectable (every unobservable mode has `|λ| < 1`,
`IsDetectableDT`) iff `rank [λI - A; C] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 15.6. -/
@[blueprint "thm:isDetectableDT-iff-rank-fromRows"
  (title := "Discrete-time PBH rank test for detectability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $C \in \mathbb{R}^{p\times n}$. Then
    $(A, C)$ is detectable in discrete time (\cref{def:isDetectableDT}) if and only if
    \[
    \operatorname{rank}\begin{bmatrix} \lambda I - A \\ C \end{bmatrix} = n
    \quad\text{for every } \lambda \in \mathbb{C} \text{ with } \lvert\lambda\rvert \ge 1 ,
    \]
    the rank taken over $\mathbb{C}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~15.6.
  -/)
  (proof := /-- As for \cref{thm:isDetectable-iff-rank-fromRows}: by Corollary~15.2 (and the
    cases $k = 0$, $k = n$ directly) the rank drops exactly at the eigenvalues of the
    unobservable block $A_{22}$, so the rank condition on $\lvert\lambda\rvert \ge 1$ says that
    every eigenvalue of $A_{22}$ has $\lvert\lambda\rvert < 1$. -/)]
theorem isDetectableDT_iff_rank_fromRows (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectableDT A C ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - complexify A) (complexify C)).rank = n :=
  (dt_pbh A (0 : Matrix (Fin n) (Fin 0) ℝ) C).2

end PartsB

end PartsB

end LinearSystems
