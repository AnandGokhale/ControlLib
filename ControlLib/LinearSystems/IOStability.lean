/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LTVStability
public import ControlLib.LinearSystems.Controllability.Gramian
public import ControlLib.Contraction.Norms.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Architect

/-!
# Input–output stability

Chapter 12 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
bounded-input bounded-output (BIBO) stability of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` through
the impulse response `H(t, τ) = C(t)Φ(t, τ)B(τ)` and of linear time-invariant systems through
`Ce^{At}B`; gains and the SISO gain; BIBO stability of Hurwitz systems and its converse;
discrete-time BIBO stability; input-to-state stability (ISS) with exponential bounds and linear
gains, its Lyapunov characterization; L₂ gains and the bounded-real inequality; causality and
the small-gain theorem.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib has no BIBO, impulse
response or L₂-gain theory; its input-to-state stability (`ContinuousSystem.InputToStateStable`,
`ExponentiallyIncrementallyInputToStateStableWith`) needs continuous or `C¹` coefficients where
George's needs only piecewise continuity, so his results are ported. Norms on signals are
ControlLib's `VectorNorm`; `‖M‖_∞` is George's `matNormInf` (the maximum absolute row sum). See
the book-port technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Integrals.lean` -/

section S1

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

end S1

/-! ## From `Foundations/MatrixExp.lean` -/

section S3

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l06:thm:diag` (part: e^{At}) In particular `e^{At} = M diag(e^{λᵢt}) M⁻¹` for every `t`. -/
theorem exp_diag {𝕂 : Type*} [RCLike 𝕂] (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂)
    (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • A) =
      M * diagonal (fun i => NormedSpace.exp ((t : 𝕂) * d i)) * M⁻¹ := by
  rw [hA, show (t : 𝕂) • (M * diagonal d * M⁻¹) = M * diagonal (fun i => (t : 𝕂) * d i) * M⁻¹ by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl,
    Matrix.exp_conj M _ ((Matrix.isUnit_iff_isUnit_det M).mpr hM), Matrix.exp_diagonal,
    Pi.exp_def]

end S3

/-! ## From `Foundations/OperatorNorm.lean` -/

section S4

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix ENNReal
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `isNorm` (book l01:def:norm): the axioms (N1)–(N4) for a function
`N : X → ℝ`.
The match with Mathlib (a `Seminorm ℝ X` that vanishes only at `0`) is
Mathlib's `NormedSpace.Core` (see `book-port/ch01.md`). It lives in the library because library
results of Ch. 12
quantify over norms. -/
private def IsNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧ (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  ∀ x y, N (x + y) ≤ N x + N y

/-- A ControlLib `VectorNorm` is a norm in George's sense (`IsNorm`): the book's (N1)–(N4). -/
private theorem isNorm_vectorNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (N : VectorNorm ℝ X) :
    IsNorm (N : X → ℝ) :=
  ⟨fun x => apply_nonneg N x, fun _ => map_eq_zero_iff_eq_zero N, fun a x => by
    rw [map_smul_eq_mul, Real.norm_eq_abs], fun x y => map_add_le_add N x y⟩

/-- A norm in George's sense (`IsNorm`) as a ControlLib `VectorNorm`. -/
private noncomputable def IsNorm.toVectorNorm {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ}
    (hN : IsNorm N) : VectorNorm ℝ X where
  toFun := N
  map_zero' := (hN.2.1 0).2 rfl
  add_le' := hN.2.2.2
  neg' x := by rw [← neg_one_smul ℝ x, hN.2.2.1]; simp
  smul' a x := by rw [hN.2.2.1, Real.norm_eq_abs]
  eq_zero_of_map_eq_zero' x h := (hN.2.1 x).1 h

@[simp] private theorem IsNorm.coe_toVectorNorm {X : Type*} [AddCommGroup X] [Module ℝ X] {N : X →
    ℝ}
    (hN : IsNorm N) : ((IsNorm.toVectorNorm hN) : X → ℝ) = N := rfl

/-- The matrix `∞`-norm `‖M‖_∞ = max_i ∑_j |M i j|` (largest absolute row sum) of a real matrix
with finitely many rows and columns, written out; `0` for a matrix with no rows. It is the norm
induced by the sup norm on vectors, and has the same value as Mathlib's `linfty` operator norm
`Matrix.linfty_opNorm_def` (a known duplicate, recorded in the tech-debt list).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 2.7 and Section 12.2. -/
@[blueprint "def:matNormInf"
  (title := "The matrix ∞-norm (maximum absolute row sum)")
  (statement := /-- Let $\kappa$ and $\iota$ be finite index sets and
    $M \in \mathbb{R}^{\kappa\times\iota}$. Its \emph{$\infty$-norm} is the maximum absolute row
    sum
    \[
    \lVert M\rVert_\infty = \max_{i \in \kappa}\sum_{j \in \iota}\lvert M_{ij}\rvert ,
    \]
    taken to be $0$ when $M$ has no rows. It is the norm induced by the maximum norm
    $\lVert v\rVert_\infty = \max_j\lvert v_j\rvert$ on $\mathbb{R}^\iota$ and
    $\mathbb{R}^\kappa$, and has the same value as Mathlib's $\ell^\infty$ operator norm on
    matrices.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~2.7 and Section~12.2.
  -/)]
noncomputable def matNormInf (M : Matrix κ ι ℝ) : ℝ :=
  ⨆ i, ∑ j, |M i j|

end S4

/-! ## From `Foundations/SVD.lean` -/

section S6

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Library lemma (bridge, l04:def:matnorm): the ratios `‖Ax‖₂/‖x‖₂` defining `matNorm2` are
bounded above. -/
theorem bddAbove_matNorm2_ratio {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    BddAbove (Set.range fun x : {x : Fin k → ℝ // x ≠ 0} =>
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) := by
  refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), Set.forall_mem_range.2 fun x => ?_⟩
  have hx : 0 < x.1 ⬝ᵥ x.1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 x.2
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun j => x.1 j * x.1 j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ j))
  rw [div_le_iff₀ (Real.sqrt_pos.2 hx), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (mulVec_dotProduct_self_le A x.1)

end S6

/-! ## From `Model/LTV.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open Set
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l08:thm:forced` The unique solution of `ẋ = A(t)x + B(t)u`, `x(t₀) = x₀`, is
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ`, `t ≥ t₀`.
DECISION: `A`, `B`, `u` piecewise continuous on an interval `I ∋ t₀` (§8.5 standing assumption,
so the integrand is integrable); solutions are `IsLTVForcedSolutionOn` on `I ∩ [t₀, ∞)`; "unique"
is: the formula is a solution with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`
in `I`. -/
private theorem ltv_variation_of_constants (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
    (IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x → x t₀ = x₀ →
      ∀ t ∈ I, t₀ ≤ t → x t = xf t := by
  intro xf
  have hsub : ∀ {t}, t ∈ I → Set.uIcc t₀ t ⊆ I := fun ht => hI.uIcc_subset ht₀ ht
  -- integrands
  have hFc : ∀ {t}, t ∈ I → ContinuousOn (fun τ => stm A t τ) I := fun ht => (stm_snd hI hA ht).1
  have hFi : ∀ {t}, t ∈ I → ∀ i, IntervalIntegrable (fun τ => (stm A t τ *ᵥ (B τ *ᵥ u τ)) i)
      volume t₀ t := fun ht i => (pwc_mulVec_mulVec (hFc ht) hB hu i).intervalIntegrable (hsub ht)
  set h : ℝ → Fin n → ℝ := fun τ => stm A t₀ τ *ᵥ (B τ *ᵥ u τ) with hh
  have hhp : ∀ j, IsPiecewiseContinuousOn I (fun τ => h τ j) := fun j =>
    pwc_mulVec_mulVec (hFc ht₀) hB hu j
  -- representation on `I`
  have hrep : ∀ t ∈ I, ∀ i, xf t i = ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j) := by
    intro t ht i
    simp only [xf, Pi.add_apply]
    rw [intervalIntegral_eval (f := fun τ => stm A t τ *ᵥ (B τ *ᵥ u τ)) (hFi ht)]
    rw [intervalIntegral.integral_congr (g := fun τ => ∑ j, stm A t t₀ i j * h τ j)
        (fun τ hτ => ?_),
      intervalIntegral.integral_finsetSum fun j _ =>
        ((hhp j).intervalIntegrable (hsub ht)).const_mul _]
    · simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, mul_add,
        Finset.sum_add_distrib]
    · simp only [hh]
      rw [← stm_mul_stm hI hA ht ht₀ (hsub ht hτ), ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
  -- exceptional set
  set S : Set ℝ := {t | t ∈ I ∧ ¬ContinuousWithinAt A I t} ∪
    {t | t ∈ I ∧ ¬ContinuousWithinAt B I t} ∪ {t | t ∈ I ∧ ¬ContinuousWithinAt u I t} with hS
  have hSf : ∀ a b, (S ∩ Set.Icc a b).Finite := fun a b => by
    simp only [hS, Set.union_inter_distrib_right]
    exact ((hA.discont_finite a b).union (hB.discont_finite a b)).union (hu.discont_finite a b)
  obtain ⟨-, hΦc, hΦd⟩ := stm_global hI hA ht₀
  have hW := fun j => integral_pwc_local hI (hhp j) ht₀
  -- `xf` solves on `I`
  have hcont : ContinuousOn xf I := by
    refine ContinuousOn.congr (f := fun t i => ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j))
      (continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
        (hΦc i j).mul (continuousOn_const.add (hW j).1)) fun t ht => funext (hrep t ht)
  have hderiv : ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt xf (A t *ᵥ xf t + B t *ᵥ u t) I t := by
    intro t ht htS
    simp only [hS, Set.mem_union, Set.mem_ofPred_eq, not_or] at htS
    have hAt : ContinuousWithinAt A I t := by by_contra hc; exact htS.1.1 ⟨ht, hc⟩
    have hBt : ContinuousWithinAt B I t := by by_contra hc; exact htS.1.2 ⟨ht, hc⟩
    have hut : ContinuousWithinAt u I t := by by_contra hc; exact htS.2 ⟨ht, hc⟩
    refine HasDerivWithinAt.congr_of_mem (f := fun t i => ∑ j, stm A t t₀ i j *
      (x₀ j + ∫ τ in t₀..t, h τ j)) (hasDerivWithinAt_pi.2 fun i => ?_)
      (fun s hs => funext (hrep s hs)) ht
    have := HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (hΦd t ht hAt i j).mul (((hW j).2 t ht (continuousWithinAt_mulVec_mulVec
        ((hFc ht₀) t ht) hBt hut j)).const_add (x₀ j))
    convert this using 1
    · funext s; simp
    · have hinv : stm A t t₀ * stm A t₀ t = 1 := by rw [stm_mul_stm hI hA ht ht₀ ht, stm_self]
      have e2 : ∑ j, stm A t t₀ i j * h t j = (B t *ᵥ u t) i := by
        simp only [hh]
        rw [show (∑ j, stm A t t₀ i j * (stm A t₀ t *ᵥ (B t *ᵥ u t)) j) =
          (stm A t t₀ *ᵥ (stm A t₀ t *ᵥ (B t *ᵥ u t))) i by simp [Matrix.mulVec, dotProduct],
          Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      simp only [Pi.add_apply, ← e2, mul_add, Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, hrep t ht, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * x₀ j)),
        Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * ∫ τ in t₀..t, h τ j))]
      have e3 : ∀ x : Fin n, ∑ k, A t i x * (stm A t t₀ x k * (x₀ k + ∫ τ in t₀..t, h τ k)) =
          ∑ k, A t i x * (stm A t t₀ x k * x₀ k) +
            ∑ k, A t i x * (stm A t t₀ x k * ∫ τ in t₀..t, h τ k) := fun x => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [e3]
      rw [Finset.sum_add_distrib]
  set J := I ∩ Set.Ici t₀ with hJ
  have hJI : J ⊆ I := Set.inter_subset_left
  have hsol : IsLTVForcedSolutionOn J A B u xf :=
    ⟨hcont.mono hJI, S, hSf, fun t ht htS => (hderiv t ht.1 htS).mono hJI⟩
  have hx0 : xf t₀ = x₀ := by simp [xf, stm_self]
  refine ⟨⟨hsol, hx0⟩, fun x hx hxt₀ t ht htt => ?_⟩
  -- uniqueness: `x - xf` solves the homogeneous equation on `J`
  have hJc : J.OrdConnected := hI.inter Set.ordConnected_Ici
  have ht₀J : t₀ ∈ J := ⟨ht₀, Set.mem_Ici.2 le_rfl⟩
  obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
  obtain ⟨hfc, Sf, hSf', hfd⟩ := hsol
  have he : IsLTVSolutionOn J A (fun s => x s - xf s) := by
    refine ⟨hxc.sub hfc, Sx ∪ Sf, fun a b => by
      rw [Set.union_inter_distrib_right]; exact (hSx a b).union (hSf' a b), fun s hs hsS => ?_⟩
    rw [Set.mem_union, not_or] at hsS
    have := (hxd s hs hsS.1).sub (hfd s hs hsS.2)
    convert this using 1
    rw [Matrix.mulVec_sub]; abel
  have := ltvSolution_eq_stm_mulVec hJc (hA.mono hJI) ht₀J he ⟨ht, htt⟩
  rw [hxt₀, hx0, sub_self, Matrix.mulVec_zero] at this
  exact sub_eq_zero.1 this

end S7

/-! ## From `Stability/Lyapunov.lean` -/

section S9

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

end S9

/-! ## From `Stability/LTI.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: if `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` with `M ≥ 1`, `μ > 0` for all `x₀` and `t ≥ 0`, the
origin of `ẋ = Ax` is globally exponentially stable. -/
lemma isGloballyExponentiallyStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hM1 : 1 ≤ M) (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
        (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ := by
  refine ⟨M, μ, hM1, hμ, fun x₀ => ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp⟩,
    fun x hx h0 t ht => ?_⟩⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
  exact hM x₀ t ht

/-- `l10:pro:exponential` (part: (ii)) The origin is asymptotically stable iff
`‖e^{At}‖₂ → 0`; in that case every trajectory converges to the origin, so asymptotic stability
is global.
DECISION: "global" is `IsGloballyAsymptoticallyStable` on `D = ℝⁿ`. -/
private theorem isAsymptoticallyStable_linear_iff_expm_tendsto (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔
      Tendsto (fun t => matNorm2 (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0)) ∧
    (IsAsymptoticallyStable f Set.univ →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        Tendsto x atTop (𝓝 0)) ∧
      IsGloballyAsymptoticallyStable f Set.univ) := by
  intro f
  have hback : Tendsto (fun t => matNorm2 (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0) →
      IsAsymptoticallyStable f Set.univ ∧ (∀ x : ℝ → Fin n → ℝ,
        IsODESolutionOn f Set.univ (Set.Ici 0) x → Tendsto x atTop (𝓝 0)) ∧
      IsGloballyAsymptoticallyStable f Set.univ := by
    intro h
    obtain ⟨M, μ, -, hμ, hb⟩ := matNorm2_expm_exp_bound_of_tendsto A h
    have hb := sqrt_mulVec_expm_le A _ hb
    have has := isAsymptoticallyStable_linear_of_bound A M μ hμ fun x₀ t ht => hb x₀ t ht
    have htend : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        Tendsto x atTop (𝓝 0) := fun x hx =>
      tendsto_zero_of_isODESolutionOn_of_bound A M μ hμ (fun x₀ t ht => hb x₀ t ht) hx
    exact ⟨has, htend, has, Set.eq_univ_of_forall fun x₀ =>
      ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp⟩, fun x hx _ => htend x hx⟩⟩
  exact ⟨⟨tendsto_matNorm2_expm_of_isAsymptoticallyStable A, fun h => (hback h).1⟩,
    fun h => (hback (tendsto_matNorm2_expm_of_isAsymptoticallyStable A h)).2⟩

/-- `l10:pro:exponential` (part: (iii)) If the origin is asymptotically stable it is globally
exponentially stable: there are `M ≥ 1`, `μ > 0` with `‖e^{At}‖₂ ≤ Me^{-μt}` for all `t ≥ 0`. -/
theorem isGloballyExponentiallyStable_linear_of_asymptotic (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp
        (-μ * t) := by
  obtain ⟨M, μ, hM, hμ, hb⟩ :=
    matNorm2_expm_exp_bound_of_tendsto A (tendsto_matNorm2_expm_of_isAsymptoticallyStable A h)
  exact ⟨isGloballyExponentiallyStable_linear_of_bound A M μ hM hμ
    fun x₀ t ht => sqrt_mulVec_expm_le A _ hb x₀ t ht, M, μ, hM, hμ, hb⟩

end S10

/-! ## From `Structure/Observability.lean` -/

section S13

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The output `y(t) = Cx(t) + Du(t)` of `ẋ = Ax + Bu`, `y = Cx + Du` from `x(0) = x₀`, with the
state `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ` given by the variation-of-constants formula
`finalState`. Defined by the formula, not as the output of an ODE solution.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 7.3 and Proposition 14.1. -/
@[blueprint "def:forcedOutput"
  (title := "Forced output of an LTI system")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times\iota}$,
    $C \in \mathbb{R}^{\kappa\times n}$ and $D \in \mathbb{R}^{\kappa\times\iota}$ (the index
    sets $\iota$, $\kappa$ finite), $x_0 \in \mathbb{R}^n$ and
    $u : \mathbb{R} \to \mathbb{R}^\iota$. The \emph{output} of $\dot x = Ax + Bu$, $y = Cx + Du$
    from $x(0) = x_0$ at time $t \in \mathbb{R}$ is
    \[
    y(t) = Cx(t) + Du(t), \qquad
    x(t) = e^{At}x_0 + \int_0^t e^{A(t - \tau)}Bu(\tau)\,d\tau ,
    \]
    where $x(t)$ is the final state of \cref{def:finalState}. For $x_0 = 0$ it is the
    \emph{zero-state response}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~7.3 and Proposition~14.1.
  -/)]
noncomputable def forcedOutput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → ι → ℝ) (t : ℝ) : κ → ℝ :=
  C *ᵥ finalState A B t x₀ u + D *ᵥ u t

end S13

/-! ## From `Stability/BIBO.lean` -/

section S14

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable: there is `η` such that every input `u` that is
square-integrable on every `[0, T]` (`Admissible`) and has `‖u(t)‖ ≤ M` for `t ≥ 0` gives a
zero-state response with `‖y(t)‖ ≤ ηM` for `t ≥ 0`, in the sup norm on vectors. This is the
time-invariant case of the book's definition, from `t₀ = 0`; `uniformlyBIBOStable_const_iff`
shows it agrees with `IsUniformlyBIBOStable` for constant coefficients.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3. -/
@[blueprint "def:isBIBOStable"
  (title := "BIBO stability of an LTI system")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times\iota}$,
    $C \in \mathbb{R}^{\kappa\times n}$ and $D \in \mathbb{R}^{\kappa\times\iota}$ (the index
    sets finite). The system $\dot x = Ax + Bu$, $y = Cx + Du$ is \emph{bounded-input,
    bounded-output (BIBO) stable} if there is $\eta \in \mathbb{R}$ such that for every input
    $u : \mathbb{R} \to \mathbb{R}^\iota$ admissible on $[0, T]$ for every $T$
    (\cref{def:admissible}) and every $M$ with $\lVert u(t)\rVert_\infty \le M$ for all
    $t \ge 0$, the zero-state response $y$ (\cref{def:forcedOutput} with $x_0 = 0$) satisfies
    \[
    \lVert y(t)\rVert_\infty \le \eta M \qquad\text{for all } t \ge 0 ,
    \]
    where $\lVert v\rVert_\infty = \max_i\lvert v_i\rvert$. Equivalently, the system has a BIBO
    gain bound (\cref{def:isBIBOGainBound}). This is the time-invariant case of uniform BIBO
    stability (\cref{def:isUniformlyBIBOStable}), from $t_0 = 0$ and with square-integrable
    inputs; the two agree for constant coefficients
    (\cref{thm:uniformlyBIBOStable-const-iff}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3.
  -/)]
def IsBIBOStable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, ∀ u : ℝ → ι → ℝ, (∀ T, Admissible T u) → ∀ M : ℝ, (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
    ∀ t, 0 ≤ t → ‖forcedOutput A B C D 0 u t‖ ≤ η * M

/-- The impulse response matrix `H(t, τ) = C(t)Φ(t, τ)B(τ)` of `ẋ = A(t)x + B(t)u`,
`y = C(t)x + D(t)u`, with `Φ` the state transition matrix `stm`. The book defines it for
`t ≥ τ`; every statement uses it there.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.2. -/
@[blueprint "def:ltvImpulseResponse"
  (title := "Impulse response matrix")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times\iota}$ and
    $C : \mathbb{R} \to \mathbb{R}^{\kappa\times n}$ (the index sets finite), and let $\Phi$ be
    the state transition matrix of $\dot x = A(t)x$ (\cref{def:stm}). The \emph{impulse response
    matrix} of $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ is
    \[
    H(t, \tau) = C(t)\,\Phi(t, \tau)\,B(\tau) \qquad (t, \tau \in \mathbb{R}) .
    \]
    The book defines it for $t \ge \tau$, where every result uses it.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.2.
  -/)]
noncomputable def ltvImpulseResponse (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (t τ : ℝ) : Matrix κ ι ℝ :=
  C t * stm A t τ * B τ

/-- The zero-state response `y(t) = ∫_{t₀}^t H(t, τ)u(τ) dτ + D(t)u(t)` from `x(t₀) = 0`, with
`H` the `ltvImpulseResponse`, defined by the formula. For piecewise continuous coefficients and
input it is `C(t)x(t) + D(t)u(t)` for the solution with `x(t₀) = 0`
(`output_eq_of_isLTVForcedSolutionOn`); the integral is `0` only for a non-integrable integrand.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.2. -/
@[blueprint "def:ltvZeroStateOutput"
  (title := "Zero-state response of a time-varying system")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times\iota}$, $C : \mathbb{R} \to \mathbb{R}^{\kappa\times n}$
    and $D : \mathbb{R} \to \mathbb{R}^{\kappa\times\iota}$ (the index sets finite), $t_0 \in
    \mathbb{R}$ and $u : \mathbb{R} \to \mathbb{R}^\iota$, and let $H$ be the impulse response
    matrix (\cref{def:ltvImpulseResponse}). The \emph{zero-state response} from $t_0$ is
    \[
    y(t) = \int_{t_0}^t H(t, \tau)u(\tau)\,d\tau + D(t)u(t) \qquad (t \in \mathbb{R}) ,
    \]
    the integral being oriented and taken to be $0$ when the integrand is not integrable. For
    $A$, $B$, $C$, $D$ and $u$ piecewise continuous on $[t_0, \infty)$ and $t \ge t_0$ it is
    $C(t)x(t) + D(t)u(t)$ for the solution $x$ of $\dot x = A(t)x + B(t)u$ with $x(t_0) = 0$
    (\cref{thm:output-eq-of-isLTVForcedSolutionOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.2.
  -/)]
noncomputable def ltvZeroStateOutput (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (t₀ : ℝ) (u : ℝ → ι → ℝ) (t : ℝ) :
    κ → ℝ :=
  (∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t

/-- `η` is a uniform BIBO gain bound of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` for the vector
norms `Nu` (on inputs) and `Ny` (on outputs): for every `t₀ ≥ 0` and every input `u` piecewise
continuous on `[t₀, ∞)` with `Nu(u(t)) ≤ M` for `t ≥ t₀`, the zero-state response
`ltvZeroStateOutput` has `Ny(y(t)) ≤ ηM` for `t ≥ t₀`. The gain is the least such `η`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3. -/
@[blueprint "def:isUniformBIBOGainBound"
  (title := "Uniform BIBO gain bound")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times\iota}$, $C : \mathbb{R} \to \mathbb{R}^{\kappa\times n}$
    and $D : \mathbb{R} \to \mathbb{R}^{\kappa\times\iota}$ (the index sets finite), let
    $N_u : \mathbb{R}^\iota \to \mathbb{R}$ and $N_y : \mathbb{R}^\kappa \to \mathbb{R}$ (norms in
    every use), and let $\eta \in \mathbb{R}$. Then $\eta$ is a \emph{uniform BIBO gain bound} of
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ for $N_u$, $N_y$ if for every $t_0 \ge 0$,
    every input $u$ piecewise continuous on $[t_0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}) and every $M$ with $N_u(u(t)) \le M$ for all
    $t \ge t_0$, the zero-state response $y$ from $t_0$ (\cref{def:ltvZeroStateOutput}) satisfies
    \[
    N_y\bigl(y(t)\bigr) \le \eta M \qquad\text{for all } t \ge t_0 .
    \]
    The least such $\eta$, when it exists, is the \emph{gain} of the system.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3.
  -/)]
def IsUniformBIBOGainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (Nu : (ι → ℝ) → ℝ) (Ny : (κ → ℝ) → ℝ)
    (η : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ M : ℝ, (∀ t, t₀ ≤ t → Nu (u t) ≤ M) →
      ∀ t, t₀ ≤ t → Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * M

/-- `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is uniformly bounded-input, bounded-output stable:
it has a uniform BIBO gain bound (`IsUniformBIBOGainBound`) for the sup norm on inputs and on
outputs. For constant coefficients it agrees with `IsBIBOStable` (`uniformlyBIBOStable_const_iff`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3. -/
@[blueprint "def:isUniformlyBIBOStable"
  (title := "Uniform BIBO stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times\iota}$, $C : \mathbb{R} \to \mathbb{R}^{\kappa\times n}$
    and $D : \mathbb{R} \to \mathbb{R}^{\kappa\times\iota}$ (the index sets finite). The system
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ is \emph{uniformly bounded-input,
    bounded-output (BIBO) stable} if there is $\eta \in \mathbb{R}$ such that for every
    $t_0 \ge 0$ and every input $u$ piecewise continuous on $[t_0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}) with $\lVert u(t)\rVert_\infty \le M$ for all
    $t \ge t_0$, the zero-state response $y$ from $t_0$ (\cref{def:ltvZeroStateOutput})
    satisfies
    \[
    \lVert y(t)\rVert_\infty \le \eta M \qquad\text{for all } t \ge t_0 ,
    \]
    where $\lVert v\rVert_\infty = \max_i\lvert v_i\rvert$; that is, it has a uniform BIBO gain
    bound for the maximum norm on inputs and outputs (\cref{def:isUniformBIBOGainBound}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3.
  -/)]
def IsUniformlyBIBOStable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η

/-- `η` is a BIBO gain bound of `ẋ = Ax + Bu`, `y = Cx + Du`: every input `u` that is
square-integrable on every `[0, T]` (`Admissible`) with `‖u(t)‖ ≤ M` for `t ≥ 0` gives a
zero-state response with `‖y(t)‖ ≤ ηM` for `t ≥ 0`. `IsBIBOStable` is the existence of one, and
the gain is the least one.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3. -/
@[blueprint "def:isBIBOGainBound"
  (title := "BIBO gain bound of an LTI system")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times\iota}$,
    $C \in \mathbb{R}^{\kappa\times n}$ and $D \in \mathbb{R}^{\kappa\times\iota}$ (the index
    sets finite), and $\eta \in \mathbb{R}$. Then $\eta$ is a \emph{BIBO gain bound} of
    $\dot x = Ax + Bu$, $y = Cx + Du$ if for every input $u : \mathbb{R} \to \mathbb{R}^\iota$
    admissible on $[0, T]$ for every $T$ (\cref{def:admissible}) and every $M$ with
    $\lVert u(t)\rVert_\infty \le M$ for all $t \ge 0$, the zero-state response $y$
    (\cref{def:forcedOutput} with $x_0 = 0$) satisfies
    \[
    \lVert y(t)\rVert_\infty \le \eta M \qquad\text{for all } t \ge 0 .
    \]
    The system is BIBO stable (\cref{def:isBIBOStable}) if and only if it has a BIBO gain bound;
    the least one, when it exists, is the \emph{gain} of the system.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3.
  -/)]
def IsBIBOGainBound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) (η : ℝ) : Prop :=
  ∀ u : ℝ → ι → ℝ, (∀ T, Admissible T u) → ∀ M : ℝ, (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
    ∀ t, 0 ≤ t → ‖forcedOutput A B C D 0 u t‖ ≤ η * M

/-- `dtImpulseResponse A B C t τ = C(t)Φ(t, τ + 1)B(τ)`, the impulse response matrix `H(t, τ)` of
the discrete-time system `x(t + 1) = A(t)x(t) + B(t)u(t)`, `y(t) = C(t)x(t) + D(t)u(t)`, with `Φ`
the discrete-time state transition matrix `dtSTM`. The book uses it for `t > τ`; it is defined for
all integers. ControlLib writes this formula only inline (`output_eq_dtSTM_mulVec_add_sum`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 12.4. -/
@[blueprint "def:dtImpulseResponse"
  (title := "Discrete-time impulse response matrix")
  (statement := /-- Let $A(t) \in \mathbb{R}^{n\times n}$, $B(t) \in \mathbb{R}^{n\times m}$ and
    $C(t) \in \mathbb{R}^{p\times n}$ for $t \in \mathbb{Z}$ (the input and output coordinates
    indexed by finite sets). The \emph{impulse response matrix} of
    $x(t + 1) = A(t)x(t) + B(t)u(t)$, $y(t) = C(t)x(t) + D(t)u(t)$ is
    \[
    H(t, \tau) = C(t)\,\Phi_d(t, \tau + 1)\,B(\tau), \qquad t > \tau ,
    \]
    with $\Phi_d$ the discrete-time state transition matrix (\cref{def:dtSTM}). (The formula is
    taken for all integers $t$, $\tau$; only $t > \tau$ is used.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~12.4.
  -/)]
def dtImpulseResponse (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (t τ : ℤ) : Matrix κ ι ℝ :=
  C t * dtSTM A t (τ + 1) * B τ

/-- `dtZeroStateOutput A B C D t₀ u t = ∑_{τ=t₀}^{t-1} H(t, τ)u(τ) + D(t)u(t)`, the zero-state
response at time `t` of the discrete-time system to the input `u` from `x(t₀) = 0`, with `H` the
impulse response `dtImpulseResponse`. The sum is over `t₀ ≤ τ < t` and is empty for `t ≤ t₀`. It
is defined by the formula, which is the zero-state part of the discrete-time response formula.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 12.4 and Theorem 8.8. -/
@[blueprint "def:dtZeroStateOutput"
  (title := "Discrete-time zero-state response")
  (statement := /-- Let $A(t), B(t), C(t), D(t)$, $t \in \mathbb{Z}$, be the coefficients of
    $x(t + 1) = A(t)x(t) + B(t)u(t)$, $y(t) = C(t)x(t) + D(t)u(t)$, let $t_0 \in \mathbb{Z}$ and
    let $u : \mathbb{Z} \to \mathbb{R}^m$. The \emph{zero-state response} from $t_0$ is
    \[
    y(t) = \sum_{\tau = t_0}^{t - 1}H(t, \tau)u(\tau) + D(t)u(t) ,
    \]
    with $H$ the impulse response matrix (\cref{def:dtImpulseResponse}); the sum is empty for
    $t \le t_0$. By the response formula (Theorem~8.8) it is the output of the solution with
    $x(t_0) = 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~12.4 and Theorem~8.8.
  -/)]
def dtZeroStateOutput (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) (t₀ : ℤ) (u : ℤ → ι → ℝ) (t : ℤ) :
    κ → ℝ :=
  (∑ τ ∈ Finset.Ico t₀ t, dtImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t

/-- `IsUniformBIBOGainBoundDT A B C D η`: `η` is a uniform BIBO gain bound of the discrete-time
system `x(t + 1) = A(t)x(t) + B(t)u(t)`, `y(t) = C(t)x(t) + D(t)u(t)`. For every integer `t₀ ≥ 0`
and every input `u` with `‖u(t)‖ ≤ M` for `t ≥ t₀`, the zero-state response `dtZeroStateOutput`
has `‖y(t)‖ ≤ ηM` for `t ≥ t₀`. The norms are Mathlib's sup norms, the book's `‖·‖_∞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3 (with integer times, Section 12.4). -/
@[blueprint "def:isUniformBIBOGainBoundDT"
  (title := "Uniform BIBO gain bound, discrete time")
  (statement := /-- Let $A(t), B(t), C(t), D(t)$, $t \in \mathbb{Z}$, be the coefficients of
    $x(t + 1) = A(t)x(t) + B(t)u(t)$, $y(t) = C(t)x(t) + D(t)u(t)$ (the input and output
    coordinates indexed by finite sets). A number $\eta \in \mathbb{R}$ is a \emph{uniform BIBO
    gain bound} of the system if for every integer $t_0 \ge 0$, every input
    $u : \mathbb{Z} \to \mathbb{R}^m$ and every $M \in \mathbb{R}$ with
    $\lVert u(t)\rVert_\infty \le M$ for all $t \ge t_0$, the zero-state response $y$ from $t_0$
    (\cref{def:dtZeroStateOutput}) satisfies
    \[
    \lVert y(t)\rVert_\infty \le \eta M \qquad \text{for all } t \ge t_0 .
    \]
    Here $\lVert v\rVert_\infty = \max_i \lvert v_i\rvert$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3 (with integer times, Section~12.4).
  -/)]
def IsUniformBIBOGainBoundDT (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) (η : ℝ) : Prop :=
  ∀ t₀ : ℤ, 0 ≤ t₀ → ∀ u : ℤ → ι → ℝ, ∀ M : ℝ, (∀ t, t₀ ≤ t → ‖u t‖ ≤ M) →
    ∀ t, t₀ ≤ t → ‖dtZeroStateOutput A B C D t₀ u t‖ ≤ η * M

/-- `IsUniformlyBIBOStableDT A B C D`: the discrete-time system `x(t + 1) = A(t)x(t) + B(t)u(t)`,
`y(t) = C(t)x(t) + D(t)u(t)` is uniformly bounded-input, bounded-output stable. It has a uniform
BIBO gain bound (`IsUniformBIBOGainBoundDT`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3 (with integer times, Section 12.4). -/
@[blueprint "def:isUniformlyBIBOStableDT"
  (title := "Uniform BIBO stability, discrete time")
  (statement := /-- The discrete-time system $x(t + 1) = A(t)x(t) + B(t)u(t)$,
    $y(t) = C(t)x(t) + D(t)u(t)$, $t \in \mathbb{Z}$, is \emph{uniformly bounded-input,
    bounded-output (BIBO) stable} if it has a uniform BIBO gain bound $\eta$
    (\cref{def:isUniformBIBOGainBoundDT}): for every integer $t_0 \ge 0$ and every bounded input
    $u$ on $[t_0, \infty)$, the zero-state response satisfies
    $\lVert y\rVert_\infty \le \eta\lVert u\rVert_\infty$ on $[t_0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3 (with integer times, Section~12.4).
  -/)]
def IsUniformlyBIBOStableDT (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, IsUniformBIBOGainBoundDT A B C D η

/-- `ẋ = A(t)x + B(t)u` satisfies the input-to-state bound with constants `M`, `μ`, `γ` in the
functions `Nx` (on states) and `Nu` (on inputs), in use norms: for every `t₀ ≥ 0`, every input `u`
piecewise continuous on `[t₀, ∞)` with `Nu(u(t)) ≤ U` for `t ≥ t₀`, and every solution `x` on
`[t₀, ∞)` (`IsLTVForcedSolutionOn`, any `x(t₀)`),
`Nx(x(t)) ≤ Me^{-μ(t - t₀)}Nx(x(t₀)) + γU` for all `t ≥ t₀`. The book's `‖u‖_∞` is written as a
bound `U`; "ISS in the `2`-norm" is `Nx`, `Nu` the Euclidean norm `√(v ⬝ᵥ v)`. ControlLib's
closest notion is `ContinuousSystem.ExponentiallyIncrementallyInputToStateStableWith` (incremental,
for Carathéodory trajectories of nonlinear systems); relating it to this one for
piecewise continuous `A`, `B` needs bridges that do not exist yet.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.4. -/
@[blueprint "def:isISSWith"
  (title := "Input-to-state bound with given constants")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ (the columns indexed by a finite set), let
    $N_x$ and $N_u$ be real functions on $\mathbb{R}^n$ and on $\mathbb{R}^m$ (in use, norms),
    and let $M, \mu, \gamma \in \mathbb{R}$. The system $\dot x = A(t)x + B(t)u$
    \emph{satisfies the input-to-state bound with constants $M$, $\mu$, $\gamma$} in $N_x$,
    $N_u$ if for every $t_0 \ge 0$, every $u : \mathbb{R} \to \mathbb{R}^m$ piecewise continuous
    on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), every $U \in \mathbb{R}$ with
    $N_u(u(t)) \le U$ for all $t \ge t_0$, and every solution $x$ of $\dot x = A(t)x + B(t)u$ on
    $[t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn}),
    \[
    N_x(x(t)) \le Me^{-\mu(t - t_0)}N_x(x(t_0)) + \gamma U \qquad \text{for all } t \ge t_0 .
    \]
    In the Euclidean norms $\lVert v\rVert_2 = (v^{\mathsf T}v)^{1/2}$ on states and inputs, the
    system is \emph{input-to-state stable in the $2$-norm} and $\gamma$ is an \emph{ISS gain}.
    ControlLib's \cref{def:continuousSystem-exponentiallyIncrementallyInputToStateStableWith}
    is the incremental analogue for nonlinear systems.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.4.
  -/)]
def IsISSWith (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (Nx : (Fin n → ℝ) → ℝ) (Nu : (ι → ℝ) → ℝ) (M μ γ : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ U : ℝ, (∀ t, t₀ ≤ t → Nu (u t) ≤ U) →
      ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x →
        ∀ t, t₀ ≤ t → Nx (x t) ≤ M * Real.exp (-μ * (t - t₀)) * Nx (x t₀) + γ * U

/-- `ẋ = A(t)x + B(t)u` is input-to-state stable: there are `M ≥ 1`, `μ > 0` and `γ ≥ 0` such
that `IsISSWith` holds in the Euclidean norm `√(v ⬝ᵥ v)` on states and inputs, i.e.
`‖x(t)‖₂ ≤ Me^{-μ(t - t₀)}‖x(t₀)‖₂ + γ‖u‖_∞` for every solution under a piecewise continuous
bounded input, `t ≥ t₀ ≥ 0`. The book leaves the norm free; the notion does not depend on it.
ControlLib's `ContinuousSystem.InputToStateStable` is the class-KL / class-K∞ form, for
nonlinear systems; for linear systems with piecewise continuous `A` the two are not yet bridged.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.4. -/
@[blueprint "def:isISS"
  (title := "Input-to-state stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ (the columns indexed by a finite set). The
    system $\dot x = A(t)x + B(t)u$ is \emph{input-to-state stable} (ISS) if there are
    $M \ge 1$, $\mu > 0$ and $\gamma \ge 0$ such that it satisfies the input-to-state bound with
    constants $M$, $\mu$, $\gamma$ in the Euclidean norms on states and inputs
    (\cref{def:isISSWith}): for every $t_0 \ge 0$, every input $u$ piecewise continuous on
    $[t_0, \infty)$ with $\lVert u(t)\rVert_2 \le U$ for $t \ge t_0$, and every solution $x$ on
    $[t_0, \infty)$,
    \[
    \lVert x(t)\rVert_2 \le Me^{-\mu(t - t_0)}\lVert x(t_0)\rVert_2 + \gamma U
    \qquad \text{for all } t \ge t_0 .
    \]
    ControlLib's \cref{def:continuousSystem-inputToStateStable} is the form with comparison
    functions, for nonlinear systems.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.4.
  -/)]
def IsISS (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ) : Prop :=
  ∃ M μ γ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 ≤ γ ∧
    IsISSWith A B (fun v => Real.sqrt (v ⬝ᵥ v)) (fun v => Real.sqrt (v ⬝ᵥ v)) M μ γ

/-- `ẋ = A(t)x + B(t)u` is bounded-input, bounded-state: there is `γ` such that, for every
`t₀ ≥ 0` and every input `u` piecewise continuous on `[t₀, ∞)` with `‖u(t)‖₂ ≤ U` for `t ≥ t₀`,
every solution with `x(t₀) = 0` has `‖x(t)‖₂ ≤ γU` for `t ≥ t₀` (Euclidean norms, as `IsISS`).
ControlLib has no bounded-input, bounded-state notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.4. -/
@[blueprint "def:isBIBS"
  (title := "Bounded-input, bounded-state")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ (the columns indexed by a finite set). The
    system $\dot x = A(t)x + B(t)u$ is \emph{bounded-input, bounded-state} (BIBS) if there is
    $\gamma \in \mathbb{R}$ such that for every $t_0 \ge 0$, every
    $u : \mathbb{R} \to \mathbb{R}^m$ piecewise continuous on $[t_0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), every $U \in \mathbb{R}$ with
    $\lVert u(t)\rVert_2 \le U$ for all $t \ge t_0$, and every solution $x$ of
    $\dot x = A(t)x + B(t)u$ on $[t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn}) with
    $x(t_0) = 0$,
    \[
    \lVert x(t)\rVert_2 \le \gamma U \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.4.
  -/)]
def IsBIBS (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ) : Prop :=
  ∃ γ : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ U : ℝ, (∀ t, t₀ ≤ t → Real.sqrt (u t ⬝ᵥ u t) ≤ U) →
      ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = 0 →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ γ * U

/-- `γ` is an `L₂` gain bound of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`: for every `t₀ ≥ 0`
and every input `u` piecewise continuous on `[t₀, ∞)` and square-integrable on `(t₀, ∞)`
(`MemLp u 2`), the zero-state response `ltvZeroStateOutput` is square-integrable on `(t₀, ∞)` and
`‖y‖_{L₂} ≤ γ‖u‖_{L₂}`, with `‖v‖_{L₂} = (∫_{t₀}^∞ v ⬝ᵥ v)^{1/2}`. The output's `L₂` membership is
part of the claim (otherwise its integral would be the junk value `0`). The `L₂` gain is the least
nonnegative bound, `IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound …}`. ControlLib has no `L₂` gain; its
`ContinuousSystem.IsTrajectoryOn.eLpNorm_sub_le_input` is an incremental `L^q` gain for
contracting systems.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.5. -/
@[blueprint "def:isL2GainBound"
  (title := "L2 gain bound")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ (inputs and outputs indexed by finite sets), and
    $\gamma \in \mathbb{R}$. For a signal $v$ on $(t_0, \infty)$ put
    $\lVert v\rVert_{L_2} = \bigl(\int_{t_0}^\infty v(t)^{\mathsf T}v(t)\,dt\bigr)^{1/2}$. Then
    $\gamma$ is an \emph{$L_2$ gain bound} of $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ if
    for every $t_0 \ge 0$ and every $u : \mathbb{R} \to \mathbb{R}^m$ that is piecewise
    continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}) and square-integrable on
    $(t_0, \infty)$, the zero-state response $y$ from $t_0$ (\cref{def:ltvZeroStateOutput}) is
    square-integrable on $(t_0, \infty)$ and
    \[
    \lVert y\rVert_{L_2} \le \gamma\,\lVert u\rVert_{L_2} .
    \]
    The \emph{$L_2$ gain} is the least nonnegative $L_2$ gain bound.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.5.
  -/)]
def IsL2GainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (γ : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    MemLp u 2 (volume.restrict (Set.Ioi t₀)) →
      MemLp (ltvZeroStateOutput A B C D t₀ u) 2 (volume.restrict (Set.Ioi t₀)) ∧
      Real.sqrt (∫ t in Set.Ioi t₀,
          ltvZeroStateOutput A B C D t₀ u t ⬝ᵥ ltvZeroStateOutput A B C D t₀ u t) ≤
        γ * Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t)

/-- `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is finite-gain `L₂` stable: it has an `L₂` gain
bound (`IsL2GainBound`). ControlLib has no `L₂` gain notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.5. -/
@[blueprint "def:isFiniteGainL2Stable"
  (title := "Finite-gain L2 stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ (inputs and outputs indexed by finite sets). The
    system $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ is \emph{finite-gain $L_2$ stable} if
    it has an $L_2$ gain bound $\gamma \in \mathbb{R}$ (\cref{def:isL2GainBound}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.5.
  -/)]
def IsFiniteGainL2Stable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) : Prop :=
  ∃ γ : ℝ, IsL2GainBound A B C D γ

/-- Helper (l12:pro:uesbibo): `‖M‖_∞ ≥ 0`. -/
theorem matNormInf_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matNormInf M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Helper (l12:pro:uesbibo): `‖Mv‖_∞ ≤ ‖M‖_∞‖v‖_∞`. -/
theorem norm_mulVec_le_matNormInf {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    ‖M *ᵥ v‖ ≤ matNormInf M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matNormInf_nonneg M) (norm_nonneg v))).2
    fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j| * ‖v‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _))
    _ = (∑ j, |M i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ matNormInf M * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i) (norm_nonneg v)

/-- Helper (l12:pro:uesbibo): `‖MN‖_∞ ≤ ‖M‖_∞‖N‖_∞`. -/
theorem matNormInf_mul_le {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) : matNormInf (M * N) ≤ matNormInf M * matNormInf N := by
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (matNormInf_nonneg M) (matNormInf_nonneg N))
  calc ∑ k, |(M * N) i k| ≤ ∑ k, ∑ j, |M i j| * |N j k| :=
        Finset.sum_le_sum fun k _ => by
          rw [Matrix.mul_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ = ∑ j, |M i j| * ∑ k, |N j k| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ j, |M i j| * matNormInf N := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun j => ∑ k, |N j k|) (Set.finite_range _).bddAbove j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * matNormInf N := by rw [Finset.sum_mul]
    _ ≤ matNormInf M * matNormInf N :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
          (matNormInf_nonneg N)

/-- Helper (l12:thm:iss): `‖M‖₂ ≥ 0` for rectangular `M`. -/
theorem matNorm2_nonneg_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matNorm2 M :=
  Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Helper (l12:thm:iss): `‖Mv‖₂ ≤ ‖M‖₂‖v‖₂` for rectangular `M`. -/
theorem sqrt_mulVec_le_matNorm2_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ matNorm2 M * Real.sqrt (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have h := le_ciSup (bddAbove_matNorm2_ratio M) ⟨v, hv⟩
  rwa [div_le_iff₀ (sqrt_dotProduct_self_pos hv)] at h

/-- Helper (l12:pro:uesbibo, l12:thm:iss): `∫_{t₀}^t Ke^{-μ(t - τ)} dτ ≤ K/μ`. -/
theorem integral_exp_le {K μ t₀ t : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ) (ht : t₀ ≤ t) :
    (∫ τ in t₀..t, K * Real.exp (-μ * (t - τ))) ≤ K / μ := by
  have _ := ht
  have hF : ∀ τ, HasDerivAt (fun s => K / μ * Real.exp (-μ * (t - s)))
      (K * Real.exp (-μ * (t - τ))) τ := fun τ => by
    have h1 := (((hasDerivAt_id τ).const_sub t).const_mul (-μ)).exp.const_mul (K / μ)
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
    ((by fun_prop : Continuous fun τ => K * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have : 0 ≤ K / μ * Real.exp (-μ * (t - t₀)) := by positivity
  linarith

/-- `l12:def:kernel` The impulse response matrix `H(t, τ) = C(t)Φ(t, τ)B(τ)` (the
`ltvImpulseResponse`), so that the zero-state response is
`y(t) = ∫_{t₀}^t H(t, τ)u(τ) dτ + D(t)u(t)`:
for piecewise continuous coefficients and input on `[t₀, ∞)` and the solution with `x(t₀) = 0`,
`C(t)x(t) + D(t)u(t)` is that integral (the `ltvZeroStateOutput`) for every `t ≥ t₀`. -/
theorem ltvZeroStateOutput_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A) (hB : IsPiecewiseContinuousOn (Set.Ici t₀) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici t₀) C) (hD : IsPiecewiseContinuousOn (Set.Ici t₀) D)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (x : ℝ → Fin n → ℝ)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) A B u x) (hx₀ : x t₀ = 0) :
    (∀ t τ, ltvImpulseResponse A B C t τ = C t * stm A t τ * B τ) ∧
    ∀ t, t₀ ≤ t → C t *ᵥ x t + D t *ᵥ u t =
      (∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t := by
  have _ := hC
  have _ := hD
  refine ⟨fun t τ => rfl, fun t ht => ?_⟩
  have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u hA hB hu t₀
    Set.self_mem_Ici 0
  dsimp only at hvc
  rw [hvc.2 x (by rwa [Set.inter_self]) hx₀ t ht ht, mulVec_zero, zero_add]
  congr 1
  have hP : IsPiecewiseContinuousOn (Set.Icc t₀ t) (fun τ => (stm A t τ, B τ, u τ)) :=
    ((isPiecewiseContinuousOn_of_continuousOn
      (stm_snd Set.ordConnected_Ici hA (Set.mem_Ici.2 ht)).1).prodMk (hB.prodMk hu)).mono
      Set.Icc_subset_Ici_self
  have hint := hP.intervalIntegrable_vec ht
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) =>
      q.1 *ᵥ (q.2.1 *ᵥ q.2.2)) (by fun_prop)
  have h := ((Matrix.mulVecLin (C t)).toContinuousLinearMap).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp [ltvImpulseResponse, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l12:thm:smallgain): the triangle inequality for finite sums under a norm. -/
private theorem IsNorm.sum_le {X ι : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ} (hN : IsNorm
    N)
    (s : Finset ι) (f : ι → X) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(hN.2.1 0).2 rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hN.2.2.2 _ _).trans (add_le_add le_rfl ih)

/-- Helper (l12:thm:smallgain): a norm of a piecewise continuous signal is bounded on every
`[a, b] ⊆ I`. -/
private theorem IsNorm.exists_bound_of_pwc {k : ℕ} {N : (Fin k → ℝ) → ℝ} (hN : IsNorm N) {I : Set ℝ}
    {e : ℝ → Fin k → ℝ} (he : IsPiecewiseContinuousOn I e) {a b : ℝ} (hab : Set.Icc a b ⊆ I) :
    ∃ K, ∀ s ∈ Set.Icc a b, N (e s) ≤ K := by
  have hC : ∀ i, ∃ C, ∀ s ∈ Set.Icc a b, |e s i| ≤ C := fun i =>
    (he.comp (continuous_apply i)).exists_bound hab
  choose C hC using hC
  refine ⟨∑ i, C i * N (fun j => if i = j then 1 else 0), fun s hs => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ (e s)]
  refine ((IsNorm.sum_le hN) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hN.2.2.1]
  exact mul_le_mul_of_nonneg_right (hC i s hs) (hN.1 _)

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): `‖M‖_∞ ≤ b · maxᵢⱼ |mᵢⱼ|`. -/
theorem matNormInf_le_card_mul_norm {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ b * ‖(Matrix.of.symm M)‖ := by
  refine Real.iSup_le (fun i => ?_) (by positivity)
  calc ∑ j, |M i j| ≤ ∑ _j : Fin b, ‖(Matrix.of.symm M)‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm (Matrix.of.symm M) i)
    _ = b * ‖(Matrix.of.symm M)‖ := by simp

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): a norm on `p × m` matrices is bounded by a multiple of
`‖·‖_∞`. -/
private theorem IsNorm.exists_le_matNormInf {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN :
    IsNorm N) :
    ∃ c, 0 < c ∧ ∀ M, N M ≤ c * matNormInf M := by
  set K := ∑ i : Fin a, ∑ j : Fin b, N (Matrix.single i j 1) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hN.1 _
  refine ⟨K * a + 1, by positivity, fun M => ?_⟩
  have hM : M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry : ∀ i j, |M i j| ≤ matNormInf M := fun i j =>
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
  calc N M = N (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) := by rw [← hM]
    _ ≤ ∑ i, N (∑ j, M i j • Matrix.single i j (1 : ℝ)) := (IsNorm.sum_le hN) _ _
    _ ≤ ∑ i, ∑ j, |M i j| * N (Matrix.single i j 1) := Finset.sum_le_sum fun i _ =>
        ((IsNorm.sum_le hN) _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => hN.2.2.1 _ _))
    _ ≤ ∑ i, ∑ j, matNormInf M * N (Matrix.single i j 1) := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hentry i j) (hN.1 _)
    _ = matNormInf M * K := by simp [hK, Finset.mul_sum]
    _ ≤ (K * a + 1) * matNormInf M := by
        have := matNormInf_nonneg M
        have hK1 : K ≤ K * a + 1 := by
          rcases Nat.eq_zero_or_pos a with ha | ha
          · subst ha; simp [hK]
          · have : (1 : ℝ) ≤ a := by exact_mod_cast ha
            nlinarith
        nlinarith

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): `‖·‖_∞` is bounded by a multiple of any norm on `p × m`
matrices (equivalence of norms, by compactness of the unit sphere). -/
private theorem IsNorm.exists_matNormInf_le {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN :
    IsNorm N) :
    ∃ c, 0 < c ∧ ∀ M, matNormInf M ≤ c * N M := by
  obtain ⟨c₁, hc₁, hle⟩ := (IsNorm.exists_le_matNormInf hN)
  let F : (Fin a → Fin b → ℝ) → ℝ := fun x => N (Matrix.of x)
  have hsub : ∀ x y : Fin a → Fin b → ℝ, F x - F y ≤ c₁ * b * ‖x - y‖ := fun x y => by
    have h1 : F x ≤ F y + N (Matrix.of (x - y)) := by
      have := hN.2.2.2 (Matrix.of y) (Matrix.of (x - y))
      simpa [F] using this
    have h2 : N (Matrix.of (x - y)) ≤ c₁ * b * ‖x - y‖ := by
      have := hle (Matrix.of (x - y))
      have h3 := matNormInf_le_card_mul_norm (Matrix.of (x - y))
      calc _ ≤ c₁ * matNormInf (Matrix.of (x - y)) := this
        _ ≤ c₁ * (b * ‖x - y‖) := mul_le_mul_of_nonneg_left h3 hc₁.le
        _ = c₁ * b * ‖x - y‖ := by ring
    linarith
  have hF : Continuous F := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (c₁ * b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hxy := hsub x y
    have hyx := hsub y x
    rw [dist_eq_norm] at hy
    rw [norm_sub_rev] at hxy
    have hb : c₁ * b * ‖y - x‖ < ε := by
      have : c₁ * b * ‖y - x‖ ≤ (c₁ * b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : (c₁ * b + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  by_cases hS : (Metric.sphere (0 : Fin a → Fin b → ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin a → Fin b → ℝ) 1).exists_isMinOn hS
      hF.continuousOn
    have hx₀ne : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; exact zero_ne_one hx₀
    have hc₀ : 0 < F x₀ := lt_of_le_of_ne (hN.1 _) fun h => hx₀ne ((hN.2.1 _).1 h.symm)
    refine ⟨b / F x₀ + 1, by positivity, fun M => ?_⟩
    by_cases hM : (Matrix.of.symm M) = 0
    · have : M = 0 := by ext i j; exact congrFun (congrFun hM i) j
      subst this
      simp [matNormInf, (hN.2.1 0).2 rfl]
    · have hnM : 0 < ‖(Matrix.of.symm M)‖ := norm_pos_iff.2 hM
      have hu : ‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M) ∈
          Metric.sphere (0 : Fin a → Fin b → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnM.ne']
      have h1 := hmin hu
      have h2 : F (‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M)) =
          ‖(Matrix.of.symm M)‖⁻¹ * N M := by
        have := hN.2.2.1 ‖(Matrix.of.symm M)‖⁻¹ M
        rw [abs_of_pos (inv_pos.2 hnM)] at this
        exact this
      change F x₀ ≤ F _ at h1
      rw [h2, le_inv_mul_iff₀ hnM] at h1
      have h3 := matNormInf_le_card_mul_norm M
      have h4 : (b : ℝ) * ‖(Matrix.of.symm M)‖ ≤ b / F x₀ * N M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
      have h5 : 0 ≤ N M := hN.1 M
      nlinarith
  · refine ⟨1, one_pos, fun M => ?_⟩
    have hM : (Matrix.of.symm M) = 0 := by
      by_contra h
      exact hS ⟨‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_pos_iff.2 h).ne']⟩
    have : M = 0 := by ext i j; exact congrFun (congrFun hM i) j
    subst this
    simp [matNormInf, (hN.2.1 0).2 rfl]

/-- Helper (l12:thm:bibo): every norm on `p × m` matrices is continuous. -/
private theorem IsNorm.continuous_matrix {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN : IsNorm
    N) :
    Continuous N := by
  obtain ⟨c, hc, hle⟩ := (IsNorm.exists_le_matNormInf hN)
  have hL : ∀ M M' : Matrix (Fin a) (Fin b) ℝ,
      N M - N M' ≤ c * b * ‖Matrix.of.symm (M - M')‖ := fun M M' => by
    have h := hN.2.2.2 M' (M - M')
    rw [add_sub_cancel] at h
    have h1 := hle (M - M')
    have h2 := mul_le_mul_of_nonneg_left (matNormInf_le_card_mul_norm (M - M')) hc.le
    linarith
  have hcN : Continuous (fun x : Fin a → Fin b → ℝ => N (Matrix.of x)) := by
    refine Metric.continuous_iff.2 fun x ε hε =>
      ⟨ε / (c * b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt, dist_eq_norm] at *
    have h1 := hL (Matrix.of x) (Matrix.of y)
    have h2 := hL (Matrix.of y) (Matrix.of x)
    have e1 : ‖Matrix.of.symm (Matrix.of x - Matrix.of y)‖ = ‖y - x‖ := by
      rw [norm_sub_rev]; rfl
    have e2 : ‖Matrix.of.symm (Matrix.of y - Matrix.of x)‖ = ‖y - x‖ := rfl
    rw [e1] at h1; rw [e2] at h2
    have hb : c * b * ‖y - x‖ < ε := by
      have : c * b * ‖y - x‖ ≤ (c * b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : (c * b + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  exact hcN

/-- Helper (l12:lem:causal): truncating a piecewise continuous signal after `T` keeps it piecewise
continuous. -/
theorem IsPiecewiseContinuousOn.ite_le {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) (T : ℝ) (z : E) :
    IsPiecewiseContinuousOn I (fun t => if t ≤ T then f t else z) := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨insert T S, fun t ht htS => ?_, fun s hs hsI => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_insert, not_or] at htS
    rcases lt_or_gt_of_ne htS.1 with h | h
    · refine (hc t ht htS.2).congr_of_eventuallyEq ?_ (by simp [h.le])
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds h)] with s hs
      simp [show s ≤ T from hs]
    · refine (continuousWithinAt_const (b := z)).congr_of_eventuallyEq ?_
        (by simp [not_le.2 h])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs
      simp [not_le.2 (show T < s from hs)]
  · by_cases hsT : s ≤ T
    · have hfl : ∃ l, Tendsto f (𝓝[I ∩ Set.Iio s] s) (𝓝 l) := by
        by_cases hsS : s ∈ S
        · exact (hl s hsS hsI).1
        · exact ⟨f s, Tendsto.mono_left (hc s hsI hsS)
            (nhdsWithin_mono _ Set.inter_subset_left)⟩
      obtain ⟨l, hl'⟩ := hfl
      refine ⟨l, hl'.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [show t ≤ T from ht.2.le.trans hsT]
    · refine ⟨z, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge hsT))] with t ht
      simp [not_le.2 (show T < t from ht)]
  · by_cases hsT : s < T
    · have hfr : ∃ r, Tendsto f (𝓝[I ∩ Set.Ioi s] s) (𝓝 r) := by
        by_cases hsS : s ∈ S
        · exact (hl s hsS hsI).2
        · exact ⟨f s, Tendsto.mono_left (hc s hsI hsS)
            (nhdsWithin_mono _ Set.inter_subset_left)⟩
      obtain ⟨r, hr'⟩ := hfr
      refine ⟨r, hr'.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsT)] with t ht
      simp [show t ≤ T from (show t < T from ht).le]
    · refine ⟨z, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [not_le.2 (lt_of_le_of_lt (not_lt.1 hsT) ht.2)]

/-- Helper (l12:thm:smallgain): a gain bound is nonnegative. -/
private theorem IsUniformBIBOGainBound.nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) ι ℝ}
    {C : ℝ → Matrix κ (Fin n) ℝ} {D : ℝ → Matrix κ ι ℝ} {Nu : (ι → ℝ) → ℝ} {Ny : (κ → ℝ) → ℝ}
    (hNu : IsNorm Nu) (hNy : IsNorm Ny) {η : ℝ} (h : IsUniformBIBOGainBound A B C D Nu Ny η) :
    0 ≤ η := by
  have := h 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    1 (fun t _ => by rw [(hNu.2.1 0).2 rfl]; exact zero_le_one) 0 le_rfl
  simp only [ltvZeroStateOutput, mulVec_zero, intervalIntegral.integral_zero, add_zero] at this
  rw [(hNy.2.1 0).2 rfl] at this
  linarith

/-- `l12:def:bibo` Uniform BIBO stability (the `IsUniformlyBIBOStable`: some `η` has
`‖y‖_∞ ≤ η‖u‖_∞` for every `t₀ ≥ 0` and every bounded input, zero state); the smallest such `η`
(the gain) exists. -/
private theorem exists_isLeast_uniformBIBOGainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsUniformlyBIBOStable A B C D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ η : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ M : ℝ, (∀ t, t₀ ≤ t → ‖u t‖ ≤ M) →
        ∀ t, t₀ ≤ t → ‖ltvZeroStateOutput A B C D t₀ u t‖ ≤ η * M) ∧
    ∃ g : ℝ, IsLeast {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η} g := by
  refine ⟨Iff.rfl, ?_⟩
  set S := {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η}
  have hne : S.Nonempty := h
  have hlb : ∀ η ∈ S, 0 ≤ η := fun η hη => by
    have := hη 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      1 (fun t _ => by simp) 0 le_rfl
    simpa [ltvZeroStateOutput] using this
  refine ⟨sInf S, ?_, fun η hη => csInf_le ⟨0, hlb⟩ hη⟩
  intro t₀ ht₀ u hu M hM t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ le_rfl)
  obtain ⟨η, hη⟩ := hne
  rcases hM0.eq_or_lt with h0 | hpos
  · have := hη t₀ ht₀ u hu M hM t ht
    rw [← h0] at this ⊢
    simpa using this
  · rw [← div_le_iff₀ hpos]
    exact le_csInf ⟨η, hη⟩ fun η' hη' => (div_le_iff₀ hpos).2 (hη' t₀ ht₀ u hu M hM t ht)

/-- Helper (l12:thm:dtbibo): `‖M‖_∞ ≤ ∑ᵢ ∑ⱼ |mᵢⱼ|`. -/
theorem matNormInf_le_sum {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ ∑ i, ∑ j, |M i j| :=
  Real.iSup_le (fun i => Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Helper (l12:thm:dtbibo): the sign vector of row `i` of `M`, `vⱼ = sgn mᵢⱼ` (`+1` at `0`). -/
noncomputable def rowSign {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) : Fin b → ℝ :=
  fun j => if 0 ≤ M i j then 1 else -1

/-- Helper (l12:thm:dtbibo): `(M sgn(row i))ᵢ = ∑ⱼ |mᵢⱼ|`. -/
theorem mulVec_rowSign {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    (M *ᵥ rowSign M i) i = ∑ j, |M i j| := by
  simp only [mulVec, dotProduct, rowSign]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 ≤ M i j
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.mp h)]

/-- Helper (l12:thm:dtbibo): `‖sgn(row i)‖_∞ ≤ 1`. -/
theorem norm_rowSign_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    ‖rowSign M i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : 0 ≤ M i j <;> simp [rowSign, h]

/-- Helper (l12:thm:biboltv): `‖M + N‖_∞ ≤ ‖M‖_∞ + ‖N‖_∞`. -/
theorem matNormInf_add_le {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf (M + N) ≤ matNormInf M + matNormInf N :=
  Real.iSup_le (fun i => by
    calc ∑ j, |(M + N) i j| ≤ ∑ j, (|M i j| + |N i j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = ∑ j, |M i j| + ∑ j, |N i j| := Finset.sum_add_distrib
      _ ≤ matNormInf M + matNormInf N := add_le_add
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
          (le_ciSup (f := fun i => ∑ j, |N i j|) (Set.finite_range _).bddAbove i))
    (add_nonneg (matNormInf_nonneg M) (matNormInf_nonneg N))

/-- Helper (l12:thm:biboltv): `M ↦ ‖M‖_∞` is continuous. -/
theorem continuous_matNormInf {a b : ℕ} :
    Continuous (fun M : Matrix (Fin a) (Fin b) ℝ => matNormInf M) := by
  have hL : ∀ M N : Matrix (Fin a) (Fin b) ℝ,
      matNormInf M - matNormInf N ≤ b * ‖Matrix.of.symm (M - N)‖ := fun M N => by
    have h := matNormInf_add_le N (M - N)
    rw [add_sub_cancel] at h
    linarith [matNormInf_le_card_mul_norm (M - N)]
  have hc : Continuous (fun x : Fin a → Fin b → ℝ => matNormInf (Matrix.of x)) := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt, dist_eq_norm] at *
    have h1 := hL (Matrix.of x) (Matrix.of y)
    have h2 := hL (Matrix.of y) (Matrix.of x)
    have e1 : ‖Matrix.of.symm (Matrix.of x - Matrix.of y)‖ = ‖y - x‖ := by
      rw [norm_sub_rev]; rfl
    have e2 : ‖Matrix.of.symm (Matrix.of y - Matrix.of x)‖ = ‖y - x‖ := rfl
    rw [e1] at h1; rw [e2] at h2
    have hb : (b : ℝ) * ‖y - x‖ < ε := by
      have : (b : ℝ) * ‖y - x‖ ≤ (b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : ((b : ℝ) + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  exact hc

/-- Helper (l12:thm:biboltv): the clamp `max(-1, min(1, kx))` has `x·clamp(kx) ≥ |x| - 1/k`. -/
theorem abs_sub_inv_le_mul_clamp {k : ℝ} (hk : 0 < k) (x : ℝ) :
    |x| - 1 / k ≤ x * max (-1) (min 1 (k * x)) := by
  have hk' : 0 < 1 / k := by positivity
  by_cases h1 : 1 ≤ k * x
  · have hx : 1 / k ≤ x := by rw [div_le_iff₀ hk]; linarith
    rw [min_eq_left h1, max_eq_right (by norm_num), abs_of_pos (hk'.trans_le hx)]
    linarith
  · by_cases h2 : k * x ≤ -1
    · have hx : x ≤ -1 / k := by rw [le_div_iff₀ hk]; linarith
      rw [neg_div] at hx
      rw [min_eq_right (by linarith), max_eq_left h2, abs_of_neg (by linarith)]
      linarith
    · rw [not_le] at h1 h2
      rw [min_eq_right h1.le, max_eq_right h2.le]
      have : |x| ≤ 1 / k := by
        rw [abs_le]; constructor
        · rw [← neg_div, div_le_iff₀ hk]; linarith
        · rw [le_div_iff₀ hk]; linarith
      nlinarith [mul_self_nonneg x]

/-- Helper (l12:thm:biboltv): `|max(-1, min(1, y))| ≤ 1`. -/
theorem abs_clamp_le (y : ℝ) : |max (-1) (min 1 y)| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `l12:thm:biboltv` With piecewise continuous coefficients, the system is uniformly BIBO stable
iff there are `β`, `d` with `∫_{t₀}^t ‖H(t, τ)‖_∞ dτ ≤ β` for all `t ≥ t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d`
for all `t ≥ 0`; in that case the gain is at most `β + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; "in that case" is: for every such `β`,
`d`, `β + d` is a gain bound (`∞`-norms on inputs and outputs). -/
private theorem isUniformlyBIBOStable_iff_kernel_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) ∧
      ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) ∧
    ∀ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) →
      (∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) →
      IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) := by
  have _ := hC; have _ := hD
  -- `τ ↦ H(t, τ)` is piecewise continuous on `[t₀, ∞)`
  have hH : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IsPiecewiseContinuousOn (Set.Ici t₀) (fun τ => ltvImpulseResponse A B C t τ) := by
    intro t₀ t ht₀ ht
    have hsub : Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.2 ht₀
    have hΦ : ContinuousOn (fun τ => stm A t τ) (Set.Ici 0) :=
      (stm_snd Set.ordConnected_Ici hA (Set.mem_Ici.2 (ht₀.trans ht))).1
    exact ((isPiecewiseContinuousOn_of_continuousOn (hΦ.mono hsub)).prodMk (hB.mono hsub)).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => C t * q.1 * q.2)
      (by fun_prop)
  have hgain : ∀ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) →
      (∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) →
      IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) := by
    intro β d hβ hd t₀ ht₀ u hu U hU t ht
    have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU t₀ le_rfl)
    have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
    have hint : IntervalIntegrable (fun τ => matNormInf (ltvImpulseResponse A B C t τ) * U)
        volume t₀ t :=
      ((hH t₀ t ht₀ ht).mono Set.Icc_subset_Ici_self).intervalIntegrable_comp ht
        (g := fun M => matNormInf M * U) (continuous_matNormInf.mul continuous_const)
    simp only [ltvZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ β * U + d * U := add_le_add ?_ ?_
      _ = (β + d) * U := by ring
    · refine (intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
          (mul_le_mul_of_nonneg_left (hU τ hτ.1.le) (matNormInf_nonneg _))) hint).trans ?_
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hβ t₀ t ht₀ ht) hU0
    · exact (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul (hd t (ht₀.trans ht)) (hU t ht) (norm_nonneg _) hd0)
  refine ⟨⟨fun ⟨η, hη⟩ => ?_, fun ⟨β, d, hβ, hd⟩ => ⟨β + d, hgain β d hβ hd⟩⟩, hgain⟩
  -- necessity
  have hη0 : 0 ≤ η := by
    have := hη 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      1 (fun _ _ => by simp) 0 le_rfl
    simpa using (norm_nonneg _).trans this
  have hD : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ η := by
    intro t ht
    refine Real.iSup_le (fun i => ?_) hη0
    have hy := hη t ht (fun _ => rowSign (D t) i)
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1
      (fun _ _ => norm_rowSign_le _ _) t le_rfl
    have hyi : ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t i = ∑ j, |D t i j| := by
      simp [ltvZeroStateOutput, mulVec_rowSign]
    calc _ = ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t i := hyi.symm
      _ ≤ ‖ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t‖ :=
          (Real.le_norm_self _).trans (norm_le_pi_norm _ i)
      _ ≤ η := by simpa using hy
  refine ⟨p * (2 * η), η, fun t₀ t ht₀ ht => ?_, hD⟩
  set H : ℝ → Matrix (Fin p) (Fin m) ℝ := fun τ => ltvImpulseResponse A B C t τ with hHdef
  have hHI : IsPiecewiseContinuousOn (Set.Icc t₀ t) H :=
    (hH t₀ t ht₀ ht).mono Set.Icc_subset_Ici_self
  -- each row: `∫ ∑ⱼ |Hᵢⱼ| ≤ 2η`
  have hrow : ∀ i, (∫ τ in t₀..t, ∑ j, |H τ i j|) ≤ 2 * η := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set k : ℝ := (m * (t - t₀) + 1) / ε with hk
    have hk0 : 0 < k := by
      have : 0 ≤ (m : ℝ) * (t - t₀) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      positivity
    set g : Matrix (Fin p) (Fin m) ℝ → Fin m → ℝ := fun M j => max (-1) (min 1 (k * M i j))
      with hg
    have hgc : Continuous g := by fun_prop
    set u : ℝ → Fin m → ℝ := fun τ => g (H τ) with hu
    have hupwc : IsPiecewiseContinuousOn (Set.Ici t₀) u := (hH t₀ t ht₀ ht).comp hgc
    have hub : ∀ s, t₀ ≤ s → ‖u s‖ ≤ 1 := fun s _ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        rw [Real.norm_eq_abs]; exact abs_clamp_le _
    have hy := hη t₀ ht₀ u hupwc 1 hub t ht
    rw [mul_one] at hy
    -- the `i`-th output component
    have hvint : IntervalIntegrable (fun τ => H τ *ᵥ u τ) volume t₀ t :=
      hHI.intervalIntegrable_vec ht (g := fun M => M *ᵥ g M) (by fun_prop)
    have hcomp : (∫ τ in t₀..t, H τ *ᵥ u τ) i = ∫ τ in t₀..t, (H τ *ᵥ u τ) i := by
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i)
        ).intervalIntegral_comp_comm hvint
      simpa using this.symm
    have hsi : (∫ τ in t₀..t, (H τ *ᵥ u τ) i) ≤ 2 * η := by
      have hyD : |(D t *ᵥ u t) i| ≤ η :=
        (norm_le_pi_norm _ i).trans ((norm_mulVec_le_matNormInf _ _).trans
          ((mul_le_mul (hD t (ht₀.trans ht)) (hub t ht) (norm_nonneg _) hη0).trans
            (le_of_eq (mul_one η))))
      have hyi : |ltvZeroStateOutput A B C D t₀ u t i| ≤ η :=
        (norm_le_pi_norm _ i).trans hy
      simp only [ltvZeroStateOutput, Pi.add_apply] at hyi
      have h1 := (abs_le.1 hyi).2
      have h2 := (abs_le.1 hyD).1
      linarith
    have hpt : ∀ τ, ∑ j, |H τ i j| - m / k ≤ (H τ *ᵥ u τ) i := fun τ => by
      simp only [mulVec, dotProduct, hu, hg]
      calc ∑ j, |H τ i j| - m / k = ∑ j, (|H τ i j| - 1 / k) := by
            rw [Finset.sum_sub_distrib]; simp [div_eq_mul_inv]
        _ ≤ ∑ j, H τ i j * max (-1) (min 1 (k * H τ i j)) :=
            Finset.sum_le_sum fun j _ => abs_sub_inv_le_mul_clamp hk0 _
    have hint1 : IntervalIntegrable (fun τ => ∑ j, |H τ i j| - m / k) volume t₀ t :=
      hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j| - m / k) (by fun_prop)
    have hint2 : IntervalIntegrable (fun τ => (H τ *ᵥ u τ) i) volume t₀ t :=
      hHI.intervalIntegrable_comp ht (g := fun M => (M *ᵥ g M) i) (by fun_prop)
    have hmono := intervalIntegral.integral_mono_on ht hint1 hint2 fun τ _ => hpt τ
    rw [intervalIntegral.integral_sub
      (hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j|) (by fun_prop))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmk : (t - t₀) * (m / k) ≤ ε := by
      rw [hk, div_div_eq_mul_div, mul_div_assoc', div_le_iff₀ (by
        have : 0 ≤ (m : ℝ) * (t - t₀) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.2 ht)]
    linarith
  -- sum over rows
  have hintR : ∀ i, IntervalIntegrable (fun τ => ∑ j, |H τ i j|) volume t₀ t := fun i =>
    hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j|) (by fun_prop)
  calc (∫ τ in t₀..t, matNormInf (H τ)) ≤ ∫ τ in t₀..t, ∑ i, ∑ j, |H τ i j| :=
        intervalIntegral.integral_mono_on ht
          (hHI.intervalIntegrable_comp ht continuous_matNormInf)
          (hHI.intervalIntegrable_comp ht (g := fun M => ∑ i, ∑ j, |M i j|) (by fun_prop))
          fun τ _ => matNormInf_le_sum _
    _ = ∑ i, ∫ τ in t₀..t, ∑ j, |H τ i j| := intervalIntegral.integral_finsetSum fun i _ => hintR i
    _ ≤ ∑ _i : Fin p, 2 * η := Finset.sum_le_sum fun i _ => hrow i
    _ = p * (2 * η) := by simp

/-- Helper (l12:thm:bibo): the impulse response `t ↦ Ce^{At}B` is continuous. -/
theorem continuous_impulse (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Continuous fun t => C * NormedSpace.exp ((t : ℝ) • A) * B :=
  (continuous_const.matrix_mul (continuous_expm A)).matrix_mul continuous_const

/-- Helper (l12:thm:bibo): a continuous matrix function times a bounded admissible input is
interval integrable on `[0, t]`. -/
theorem intervalIntegrable_mulVec_of_admissible {k : ℕ} {F : ℝ → Matrix (Fin k) (Fin m) ℝ}
    (hF : Continuous F) {u : ℝ → Fin m → ℝ} (hu : ∀ T, Admissible T u) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → ‖u t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => F τ *ᵥ u τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp hF).continuousOn (s := Set.Icc 0 t))
  have hmeas : AEStronglyMeasurable (fun τ => F τ *ᵥ u τ) (volume.restrict (Set.Ioc 0 t)) := by
    have hF' : Continuous fun τ => Matrix.of.symm (F τ) := hF
    have hg : Continuous fun q : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => Matrix.of q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hg.comp_aestronglyMeasurable
      (hF'.aestronglyMeasurable.prodMk (hu t).aestronglyMeasurable)
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (K * M)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_)
  have h1 := hK τ (Set.Ioc_subset_Icc_self hτ)
  rw [Function.comp_apply, Real.norm_eq_abs] at h1
  calc ‖F τ *ᵥ u τ‖ ≤ matNormInf (F τ) * ‖u τ‖ := norm_mulVec_le_matNormInf _ _
    _ ≤ K * M := mul_le_mul ((le_abs_self _).trans h1) (hM τ hτ.1.le) (norm_nonneg _)
        ((abs_nonneg _).trans h1)

/-- Helper (l12:thm:bibo): the zero-state output as a convolution with the impulse response. -/
theorem forcedOutput_zero_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ)
    (hint : IntervalIntegrable (fun τ => (NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) volume 0
        t) :
    forcedOutput A B C D 0 u t =
      (∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) + D *ᵥ u t := by
  unfold forcedOutput finalState
  rw [mulVec_zero, zero_add]
  congr 1
  have hint' : IntervalIntegrable (fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ))
      volume 0 t := by
    simpa only [mulVec_mulVec] using hint
  have h := ((Matrix.mulVecLin C).toContinuousLinearMap).intervalIntegral_comp_comm hint'
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l12:thm:bibo): for a nonnegative `g` integrable on `(0, ∞)`,
`∫_0^t g ≤ ∫_0^∞ g` for `t ≥ 0`. -/
theorem intervalIntegral_le_integral_Ioi_of_nonneg {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) (hg0 : ∀ s, 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0)..t, g s) ≤ ∫ s in Set.Ioi 0, g s := by
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hg (ae_of_all _ fun s => hg0 s)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)

/-- Helper (l12:thm:bibo): a continuous nonnegative `g` with bounded integrals `∫_0^t g ≤ K`,
`t ≥ 0`, is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_of_intervalIntegral_le {g : ℝ → ℝ} (hgc : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) (K : ℝ) (hK : ∀ t, 0 ≤ t → (∫ s in (0)..t, g s) ≤ K) :
    IntegrableOn g (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded K 0 (b := id)
    (fun T => hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [id, Real.norm_eq_abs, abs_of_nonneg, hg0]
  exact hK T hT

/-- Helper (l12:thm:bibo): an integrable `‖Ce^{At}B‖_∞` gives the gain bound
`∫_0^∞ ‖Ce^{At}B‖_∞ dt + ‖D‖_∞`. -/
theorem isBIBOGainBound_of_integrableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hg : IntegrableOn (fun t => matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) (Set.Ioi 0)) :
    IsBIBOGainBound A B C D ((∫ t in Set.Ioi 0, matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B))
        + matNormInf D) := by
  intro u hu M hM t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hgc : Continuous fun s => matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hint := intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hu hM ht
  rw [forcedOutput_zero_eq A B C D u t hint]
  have h1 : ‖∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ‖ ≤
      ∫ τ in (0)..t, matNormInf (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) * M :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (ae_of_all _ fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul_of_nonneg_left (hM τ hτ.1.le) (matNormInf_nonneg _)))
      (((hgc.comp (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable
        _ _)
  have h2 : (∫ τ in (0)..t, matNormInf (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) * M) =
      (∫ s in (0)..t, matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B)) * M := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun s => matNormInf (C * NormedSpace.exp ((s : ℝ) •
          A) * B)) t,
      sub_self, sub_zero]
  have h3 := intervalIntegral_le_integral_Ioi_of_nonneg hg (fun s => matNormInf_nonneg _) ht
  have h4 : ‖D *ᵥ u t‖ ≤ matNormInf D * M := (norm_mulVec_le_matNormInf _ _).trans
    (mul_le_mul_of_nonneg_left (hM t ht) (matNormInf_nonneg _))
  have h5 := mul_le_mul_of_nonneg_right h3 hM0
  calc ‖(∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) + D *ᵥ u t‖
      ≤ ‖∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ‖ + ‖D *ᵥ u t‖ :=
          norm_add_le _ _
    _ ≤ ((∫ t in Set.Ioi 0, matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) + matNormInf D) * M
        := by
      rw [h2] at h1; linarith

/-- Helper (l12:thm:bibo, l12:pro:gain): a sign input shows that every gain bound `η` has
`∫_0^t ∑ⱼ |hᵢⱼ(s)| ds + ∑ⱼ |dᵢⱼ| ≤ η` for every row `i` and every `t ≥ 0`. -/
theorem integral_rowSum_add_le_of_isBIBOGainBound (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {η : ℝ} (hη : IsBIBOGainBound A B C D η) {t : ℝ} (ht : 0 ≤ t) (i : Fin p) :
    (∫ s in (0)..t, ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j|) + ∑ j, |D i j| ≤ η := by
  have hij : ∀ (a : ℝ) (k : Fin m), Continuous fun τ => (C * NormedSpace.exp (((a - τ) : ℝ) • A) *
      B) i k :=
    fun a k => (continuous_apply k).comp ((continuous_apply i).comp
      ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)))
  set u : ℝ → Fin m → ℝ := fun τ =>
    if τ = t then rowSign D i else rowSign (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) i
  have hmeas : Measurable u := by
    refine Measurable.ite (measurableSet_singleton t) measurable_const ?_
    refine Measurable.of_eval fun k => ?_
    simp only [rowSign]
    exact Measurable.ite (measurableSet_le measurable_const (hij t k).measurable)
      measurable_const measurable_const
  have hb : ∀ τ, ‖u τ‖ ≤ 1 := fun τ => by
    simp only [u]
    split_ifs
    · exact norm_rowSign_le _ _
    · exact norm_rowSign_le _ _
  have hadm : ∀ T, Admissible T u := fun T => by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hy := hη u hadm 1 (fun τ _ => hb τ) t ht
  have hint := intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hadm
    (fun τ _ => hb τ) ht
  have hint2 := intervalIntegrable_mulVec_of_admissible
    (F := fun τ => C * NormedSpace.exp (((t - τ) : ℝ) • A) * B)
    ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)) hadm
    (fun τ _ => hb τ) ht
  rw [forcedOutput_zero_eq A B C D u t hint, mul_one] at hy
  set y := (∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) + D *ᵥ u t with
      hy_def
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ t := by
    rw [ae_iff]; simp
  have hi : y i = (∫ s in (0)..t, ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j|) + ∑ j, |D i
      j| := by
    rw [hy_def, Pi.add_apply, intervalIntegral_eval
      (fun k => ⟨integrable_pi_iff.1 hint2.1 k, integrable_pi_iff.1 hint2.2 k⟩) i]
    congr 1
    · rw [intervalIntegral.integral_congr_ae
        (g := fun τ => ∑ j, |(C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) i j|) ?_]
      · rw [intervalIntegral.integral_comp_sub_left
          (fun s => ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j|) t, sub_self, sub_zero]
      · filter_upwards [hne] with τ hτ _
        simp only [u, hτ, ↓reduceIte]
        exact mulVec_rowSign _ _
    · simp only [u, ↓reduceIte]
      exact mulVec_rowSign _ _
  have h1 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self (y i)]

/-- Helper (l12:thm:bibo): BIBO stability iff `‖Ce^{At}B‖_∞` is integrable on `(0, ∞)`. -/
theorem isBIBOStable_iff_integrableOn_matNormInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsBIBOStable A B C D ↔
      IntegrableOn (fun t => matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) (Set.Ioi 0) := by
  refine ⟨fun ⟨η, hη⟩ => ?_, fun hg => ⟨_, isBIBOGainBound_of_integrableOn A B C D hg⟩⟩
  have hij : ∀ (i : Fin p) (k : Fin m), Continuous fun s => (C * NormedSpace.exp ((s : ℝ) • A) * B)
      i k :=
    fun i k => (continuous_apply k).comp ((continuous_apply i).comp (continuous_impulse A B C))
  have hrow : ∀ i, Continuous fun s => ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j| :=
    fun i => continuous_finsetSum _ fun j _ => (hij i j).abs
  refine integrableOn_Ioi_of_intervalIntegral_le
    (continuous_matNormInf.comp (continuous_impulse A B C)) (fun s => matNormInf_nonneg _)
    (p * η) fun t ht => ?_
  calc (∫ s in (0)..t, matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B))
      ≤ ∫ s in (0)..t, ∑ i, ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j| :=
        intervalIntegral.integral_mono_on ht
          ((continuous_matNormInf.comp (continuous_impulse A B C)).intervalIntegrable _ _)
          ((continuous_finsetSum _ fun i _ => hrow i).intervalIntegrable _ _)
          fun s _ => matNormInf_le_sum _
    _ = ∑ i, ∫ s in (0)..t, ∑ j, |(C * NormedSpace.exp ((s : ℝ) • A) * B) i j| :=
        intervalIntegral.integral_finsetSum fun i _ => (hrow i).intervalIntegrable _ _
    _ ≤ ∑ _i : Fin p, η := Finset.sum_le_sum fun i _ => by
        have h1 := integral_rowSum_add_le_of_isBIBOGainBound A B C D hη ht i
        have h2 : 0 ≤ ∑ j, |D i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    _ = p * η := by simp

/-- For constant coefficients the time-varying notion agrees with the time-invariant one:
`ẋ = Ax + Bu`, `y = Cx + Du` is uniformly BIBO stable (`IsUniformlyBIBOStable`: piecewise
continuous inputs, every `t₀ ≥ 0`) iff it is BIBO stable (`IsBIBOStable`: square-integrable
inputs, `t₀ = 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3 and Theorem 12.2. -/
@[blueprint "thm:uniformlyBIBOStable-const-iff"
  (title := "For LTI systems, uniform BIBO stability is BIBO stability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$. The system
    $\dot x = Ax + Bu$, $y = Cx + Du$, viewed as time-varying with constant coefficients, is
    uniformly BIBO stable (\cref{def:isUniformlyBIBOStable}: piecewise continuous inputs from
    every $t_0 \ge 0$) if and only if it is BIBO stable (\cref{def:isBIBOStable}:
    square-integrable inputs from $t_0 = 0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3 and Theorem~12.2.
  -/)
  (proof := /-- With constant coefficients $\Phi(t, \tau) = e^{A(t - \tau)}$, so the substitution
    $s = t - \tau$ gives
    \[
    \int_{t_0}^t\lVert H(t, \tau)\rVert_\infty\,d\tau
    = \int_0^{t - t_0}\bigl\lVert Ce^{As}B\bigr\rVert_\infty\,ds
    \]
    (\cref{def:ltvImpulseResponse}, \cref{def:matNormInf}). By
    \cref{thm:isUniformlyBIBOStable-iff-exists-kernel-bound}, uniform BIBO stability holds if
    and only if these integrals are bounded uniformly in $t \ge t_0 \ge 0$ (the bound on
    $\lVert D\rVert_\infty$ holds with $d = \lVert D\rVert_\infty$). As the integrand is
    continuous and nonnegative, this holds if and only if $s \mapsto \lVert Ce^{As}B\rVert_\infty$
    is integrable on $(0, \infty)$, which is BIBO stability by
    \cref{thm:isBIBOStable-iff-integrableOn-norm-impulse} for the norm
    $\lVert\cdot\rVert_\infty$. -/)]
theorem uniformlyBIBOStable_const_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStable (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      IsBIBOStable A B C D := by
  have hc : ∀ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => M) := fun M =>
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hgc : Continuous fun s => matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hint : ∀ t₀ t : ℝ, (∫ τ in t₀..t,
      matNormInf (ltvImpulseResponse (fun _ => A) (fun _ => B) (fun _ => C) t τ)) =
      ∫ s in (0)..(t - t₀), matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B) := by
    intro t₀ t
    simp only [ltvImpulseResponse, stm_const_eq_expm]
    rw [intervalIntegral.integral_comp_sub_left (fun s => matNormInf (C * NormedSpace.exp ((s : ℝ)
        • A) * B)) t,
      sub_self]
  rw [(isUniformlyBIBOStable_iff_kernel_bound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D)
    (hc A) (hc B) (hc C) (hc D)).1, isBIBOStable_iff_integrableOn_matNormInf]
  constructor
  · rintro ⟨β, d, hβ, -⟩
    refine integrableOn_Ioi_of_intervalIntegral_le hgc (fun s => matNormInf_nonneg _) β
      fun t ht => ?_
    have := hβ 0 t le_rfl ht
    rwa [hint, sub_zero] at this
  · intro hg
    refine ⟨∫ s in Set.Ioi 0, matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B), matNormInf D,
      fun t₀ t _ ht => ?_, fun _ _ => le_rfl⟩
    rw [hint]
    exact intervalIntegral_le_integral_Ioi_of_nonneg hg (fun s => matNormInf_nonneg _)
      (sub_nonneg.2 ht)

/-- `l12:pro:uesbibo` If `‖Φ(t, τ)‖_∞ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0` (uniform exponential
stability) and `‖B(t)‖_∞ ≤ b`, `‖C(t)‖_∞ ≤ c`, `‖D(t)‖_∞ ≤ d` for all `t`, the system is uniformly
BIBO stable with gain at most `cbM/μ + d`.
DECISION: UES as its transition-matrix bound with `μ > 0`; coefficients piecewise continuous on
`[0, ∞)`; the bounds on `B`, `C`, `D` for `t ≥ 0` (the only times that enter). -/
private theorem isUniformlyBIBOStable_of_stm_exp_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (M μ b c d : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNormInf (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hb : ∀ t : ℝ, 0 ≤ t → matNormInf (B t) ≤ b) (hc : ∀ t : ℝ, 0 ≤ t → matNormInf (C t) ≤ c)
    (hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) :
    IsUniformlyBIBOStable A B C D ∧
    IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (c * b * M / μ + d) := by
  have _ := hA; have _ := hB; have _ := hC; have _ := hD
  have hb0 : 0 ≤ b := (matNormInf_nonneg _).trans (hb 0 le_rfl)
  have hc0 : 0 ≤ c := (matNormInf_nonneg _).trans (hc 0 le_rfl)
  have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
  have hM0 : 0 ≤ M := by
    have := hΦ 0 0 le_rfl le_rfl
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    exact (matNormInf_nonneg _).trans this
  have hgain : IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖)
      (c * b * M / μ + d) := by
    intro t₀ ht₀ u hu U hU t ht
    have _ := hu
    have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU t₀ le_rfl)
    simp only [ltvZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ‖ ≤ c * b * M * U / μ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le ht
        (g := fun τ => c * b * M * U * Real.exp (-μ * (t - τ)))
        (Eventually.of_forall fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          c * b * M * U * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)).trans ?_
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1.le
        calc ‖ltvImpulseResponse A B C t τ *ᵥ u τ‖
            ≤ matNormInf (C t * stm A t τ * B τ) * ‖u τ‖ := norm_mulVec_le_matNormInf _ _
          _ ≤ matNormInf (C t) * matNormInf (stm A t τ) * matNormInf (B τ) * ‖u τ‖ := by
              gcongr
              exact (matNormInf_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) (matNormInf_nonneg _))
          _ ≤ c * (M * Real.exp (-μ * (t - τ))) * b * U := by
              have he := (Real.exp_pos (-μ * (t - τ))).le
              exact mul_le_mul (mul_le_mul (mul_le_mul (hc t (hτ0.trans hτ.2)) (hΦ t τ hτ0 hτ.2)
                (matNormInf_nonneg _) hc0) (hb τ hτ0) (matNormInf_nonneg _)
                (mul_nonneg hc0 (mul_nonneg hM0 he))) (hU τ hτ.1.le) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hc0 (mul_nonneg hM0 he)) hb0)
          _ = c * b * M * U * Real.exp (-μ * (t - τ)) := by ring
      · exact integral_exp_le (K := c * b * M * U)
          (mul_nonneg (mul_nonneg (mul_nonneg hc0 hb0) hM0) hU0) hμ ht
    have h2 : ‖D t *ᵥ u t‖ ≤ d * U :=
      (norm_mulVec_le_matNormInf _ _).trans (mul_le_mul (hd t (ht₀.trans ht)) (hU t ht)
        (norm_nonneg _) hd0)
    calc _ ≤ c * b * M * U / μ + d * U := add_le_add h1 h2
      _ = (c * b * M / μ + d) * U := by ring
  exact ⟨⟨_, hgain⟩, hgain⟩

/-- `l12:thm:bibo` `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable iff its impulse response is
absolutely integrable, `∫_0^∞ ‖Ce^{At}B‖ dt < ∞`, in any matrix norm; in that case
`‖y‖_∞ ≤ (∫_0^∞ ‖h(t)‖_∞ dt + ‖D‖_∞)‖u‖_∞` for every bounded input.
DECISION: "in any matrix norm" quantifies over every `N` with `IsNorm N`; "`< ∞`" is
integrability of `N(Ce^{At}B)` on `(0, ∞)`; the bound is the gain-bound form, for every input of
the approved `IsBIBOStable`. -/
private theorem isBIBOStable_iff_integrableOn_impulse (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsBIBOStable A B C D ↔ IntegrableOn (fun t => N (C * NormedSpace.exp ((t : ℝ) • A) * B))
          (Set.Ioi 0))) ∧
    (IsBIBOStable A B C D →
      IsBIBOGainBound A B C D
        ((∫ t in Set.Ioi 0, matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) + matNormInf D)) :=
            by
  refine ⟨fun N hN => ?_, fun hs => isBIBOGainBound_of_integrableOn A B C D
    ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs)⟩
  rw [isBIBOStable_iff_integrableOn_matNormInf]
  have hgc : Continuous fun t => matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hNc : Continuous fun t => N (C * NormedSpace.exp ((t : ℝ) • A) * B) :=
    (IsNorm.continuous_matrix hN).comp (continuous_impulse A B C)
  obtain ⟨c₁, -, h₁⟩ := (IsNorm.exists_le_matNormInf hN)
  obtain ⟨c₂, -, h₂⟩ := (IsNorm.exists_matNormInf_le hN)
  constructor
  · intro hg
    refine (hg.const_mul c₁).mono' hNc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hN.1 _)]
    exact h₁ _
  · intro hg
    refine (hg.const_mul c₂).mono' hgc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    exact h₂ _

/-- `l12:pro:gain` For `m = p = 1`, `h(t) = Ce^{At}B`, `d = D`, the gain of a BIBO stable LTI system
is `η = ∫_0^∞ |h(t)| dt + |d|`. If `h` does not change sign and `d = 0`, the gain is
`|∫_0^∞ h|`, the absolute value of the limit of the unit step response.
DECISION: "does not change sign" is `h ≥ 0` on `[0, ∞)` or `h ≤ 0` there; the unit step response is
the zero-state output for `u ≡ 1`, and its limit is `∫_0^∞ h`. -/
private theorem isLeast_bibo_gain_siso (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D) :
    let h : ℝ → ℝ := fun t => (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0
    IsLeast {η | IsBIBOGainBound A B C D η} ((∫ t in Set.Ioi 0, |h t|) + |D 0 0|) ∧
    (((∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∨ (∀ t : ℝ, 0 ≤ t → h t ≤ 0)) → D = 0 →
      IsLeast {η | IsBIBOGainBound A B C D η} |∫ t in Set.Ioi 0, h t| ∧
      Tendsto (fun t => forcedOutput A B C D 0 (fun _ => ![1]) t 0) atTop
        (𝓝 (∫ t in Set.Ioi 0, h t))) := by
  intro h
  have hmat : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, matNormInf M = |M 0 0| := fun M => by
    simp [matNormInf]
  have hhc : Continuous h :=
    (continuous_apply 0).comp ((continuous_apply 0).comp (continuous_impulse A B C))
  have hg : IntegrableOn (fun t => |h t|) (Set.Ioi 0) := by
    have := (isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs
    simpa only [hmat] using this
  have hgain := isBIBOGainBound_of_integrableOn A B C D
    ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs)
  simp only [hmat] at hgain
  have hleast : IsLeast {η | IsBIBOGainBound A B C D η} ((∫ t in Set.Ioi 0, |h t|) + |D 0 0|) := by
    refine ⟨hgain, fun η hη => ?_⟩
    refine le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id).add_const
      |D 0 0|) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := integral_rowSum_add_le_of_isBIBOGainBound A B C D hη ht 0
    simp only [Fin.sum_univ_one] at this
    exact this
  refine ⟨hleast, fun hsign hD => ?_⟩
  subst hD
  have hhi : IntegrableOn h (Set.Ioi 0) :=
    (integrable_norm_iff hhc.aestronglyMeasurable).1 (by simp only [Real.norm_eq_abs]; exact hg)
  have heq : (∫ t in Set.Ioi 0, |h t|) = |∫ t in Set.Ioi 0, h t| := by
    rcases hsign with h0 | h0
    · have e1 : Set.EqOn (fun t => |h t|) h (Set.Ioi 0) := fun t ht =>
        abs_of_nonneg (h0 t (le_of_lt ht))
      rw [setIntegral_congr_fun measurableSet_Ioi e1,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
          fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => h0 t (le_of_lt ht))]
    · have e1 : Set.EqOn (fun t => |h t|) (fun t => -h t) (Set.Ioi 0) := fun t ht =>
        abs_of_nonpos (h0 t (le_of_lt ht))
      rw [setIntegral_congr_fun measurableSet_Ioi e1,
        abs_of_nonpos (setIntegral_nonpos measurableSet_Ioi
          fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => h0 t (le_of_lt ht)),
        MeasureTheory.integral_neg]
  refine ⟨?_, ?_⟩
  · have e : (∫ t in Set.Ioi 0, |h t|) + |(0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0| =
        |∫ t in Set.Ioi 0, h t| := by
      rw [Matrix.zero_apply, abs_zero, add_zero, heq]
    rw [← e]
    exact hleast
  · refine (intervalIntegral_tendsto_integral_Ioi 0 hhi tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change (∫ x in (0)..t, h x) = _
    have hu : ∀ T, Admissible T (fun _ : ℝ => (![1] : Fin 1 → ℝ)) :=
      fun T => admissible_of_continuous continuous_const T
    have hM : ∀ s : ℝ, 0 ≤ s → ‖(fun _ : ℝ => (![1] : Fin 1 → ℝ)) s‖ ≤ ‖(![1] : Fin 1 → ℝ)‖ :=
      fun _ _ => le_rfl
    have hint2 := intervalIntegrable_mulVec_of_admissible
      (F := fun τ => C * NormedSpace.exp (((t - τ) : ℝ) • A) * B)
      ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)) hu hM ht
    rw [forcedOutput_zero_eq A B C 0 _ t
      (intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hu hM ht),
      Pi.add_apply, intervalIntegral_eval
      (fun k => ⟨integrable_pi_iff.1 hint2.1 k, integrable_pi_iff.1 hint2.2 k⟩) 0,
      zero_mulVec, Pi.zero_apply, add_zero]
    have e : (fun τ => ((C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ (![1] : Fin 1 → ℝ)) 0) =
        fun τ => h (t - τ) := by
      funext τ
      simp [h, mulVec, dotProduct]
    rw [e, intervalIntegral.integral_comp_sub_left h t, sub_self, sub_zero]

/-- Helper (l12:cor:hurwitz): `|mᵢⱼ| ≤ ‖M‖₂` for a rectangular `M`. -/
theorem abs_apply_le_matNorm2_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a)
    (j : Fin b) : |M i j| ≤ matNorm2 M := by
  have hcol : M *ᵥ Pi.single j 1 = fun k => M k j := by ext k; simp [mulVec_single]
  calc |M i j| = √(M i j * M i j) := (Real.sqrt_mul_self_eq_abs _).symm
    _ ≤ √((M *ᵥ Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hcol]
        exact Finset.single_le_sum (f := fun k => M k j * M k j)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    _ ≤ matNorm2 M * √((Pi.single j 1 : Fin b → ℝ) ⬝ᵥ Pi.single j 1) :=
        sqrt_mulVec_le_matNorm2_rect _ _
    _ = matNorm2 M := by simp

/-- Helper (l12:cor:hurwitz): `‖M‖_∞ ≤ ab‖M‖₂`. -/
theorem matNormInf_le_mul_matNorm2 {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ (a * b : ℝ) * matNorm2 M :=
  (matNormInf_le_sum M).trans <| by
    calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin a, ∑ _j : Fin b, matNorm2 M :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_apply_le_matNorm2_rect M i j
      _ = (a * b : ℝ) * matNorm2 M := by simp; ring

/-- Helper (l12:cor:hurwitz): a Hurwitz `A` has `‖e^{At}‖₂ ≤ Me^{-μt}`, `t ≥ 0`, with `M ≥ 1`,
`μ > 0`. -/
theorem exists_matNorm2_expm_le_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp
        (-μ * t) :=
  (isGloballyExponentiallyStable_linear_of_asymptotic A
    (isAsymptoticallyStable_linear_of_isHurwitz A hA)).2

set_option linter.flexible false in
/-- Helper (l12:pro:converse): if `‖e^{At}‖_∞` is integrable on `(0, ∞)`, `A` is Hurwitz. -/
theorem isHurwitz_of_integrableOn_matNormInf_expm (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IntegrableOn (fun t => matNormInf (NormedSpace.exp ((t : ℝ) • A))) (Set.Ioi 0)) :
        IsHurwitz A := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  by_contra hre
  replace hre := not_lt.1 hre
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (complexify A) μ).2 ((mem_spectrum_iff_det (complexify A) μ).1
        hμ)
  have hexp : ∀ t : ℝ, complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w = Complex.exp (t * μ) • w :=
      by
    intro t
    rw [complexify_expm, exp_smul_mulVec_of_pow_mulVec_eq_zero (complexify A) μ 1 w
      (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
    simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  set W := ∑ j, ‖w j‖ with hW
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hWpos : 0 < W := hpos.trans_le
    (Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖w i‖ ≤ matNormInf (NormedSpace.exp ((t : ℝ) • A)) * W := by
    intro t ht
    have h1 : 1 ≤ ‖Complex.exp (t * μ)‖ := by
      rw [Complex.norm_exp]
      exact Real.one_le_exp (by simp; nlinarith)
    have h2 : ‖w i‖ ≤ ‖(complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w) i‖ := by
      rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul]
      nlinarith [norm_nonneg (w i)]
    have h3 : (complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w) i = ∑ j, ((NormedSpace.exp ((t : ℝ)
        • A) i j : ℝ) : ℂ) * w j := by
      simp [mulVec, dotProduct, complexify]
    have hrow : ∀ j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ matNormInf (NormedSpace.exp ((t : ℝ) •
        A)) := fun j =>
      (Finset.single_le_sum (f := fun j => |NormedSpace.exp ((t : ℝ) • A) i j|) (fun _ _ =>
          abs_nonneg _)
        (Finset.mem_univ j)).trans
        (le_ciSup (f := fun i => ∑ j, |NormedSpace.exp ((t : ℝ) • A) i j|) (Set.finite_range
            _).bddAbove i)
    calc ‖w i‖ ≤ ‖(complexify (NormedSpace.exp ((t : ℝ) • A)) *ᵥ w) i‖ := h2
      _ ≤ ∑ j, ‖((NormedSpace.exp ((t : ℝ) • A) i j : ℝ) : ℂ) * w j‖ := by
          rw [h3]; exact norm_sum_le _ _
      _ ≤ ∑ j, matNormInf (NormedSpace.exp ((t : ℝ) • A)) * ‖w j‖ :=
          Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hrow j) (norm_nonneg _)
      _ = matNormInf (NormedSpace.exp ((t : ℝ) • A)) * W := by rw [hW, Finset.mul_sum]
  have hc : IntegrableOn (fun _ : ℝ => ‖w i‖ / W) (Set.Ioi 0) := by
    refine h.mono' (continuous_const.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg (div_nonneg hpos.le hWpos.le), div_le_iff₀ hWpos]
    exact hbound t (le_of_lt ht)
  rw [integrableOn_const_iff] at hc
  rcases hc with hc | hc
  · simp at hc
    rcases hc with hc | hc
    · exact hi hc
    · exact hWpos.ne' hc
  · simp at hc

/-- `l12:cor:hurwitz` If `A` is Hurwitz, that is, if the origin of `ẋ = Ax` is asymptotically
stable, then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable for every `B`, `C` and `D`.
DECISION: both readings of the hypothesis are stated (`IsHurwitz A`, and asymptotic stability of
the origin of `ẋ = Ax`, approved Ch. 9 notion); every `B`, `C`, `D` of any sizes. -/
private theorem isBIBOStable_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) ∧
    (IsAsymptoticallyStable (fun x => A *ᵥ x) Set.univ → ∀ (m' p' : ℕ)
      (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) := by
  have key : IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ)
      (C : Matrix (Fin p') (Fin n) ℝ) (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D := by
    intro hA m' p' B C D
    obtain ⟨M, μ, hM, hμ, hb⟩ := exists_matNorm2_expm_le_of_isHurwitz A hA
    rw [isBIBOStable_iff_integrableOn_matNormInf]
    have hC0 := matNormInf_nonneg C
    have hB0 := matNormInf_nonneg B
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0).const_mul
      (matNormInf C * ((n * n : ℝ) * M) * matNormInf B))
      (continuous_matNormInf.comp (continuous_impulse A B C)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    have he : matNormInf (NormedSpace.exp ((t : ℝ) • A)) ≤ (n * n : ℝ) * (M * Real.exp (-μ * t)) :=
      (matNormInf_le_mul_matNorm2 _).trans (mul_le_mul_of_nonneg_left (hb t ht0) (by positivity))
    calc matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B) ≤ matNormInf (C * NormedSpace.exp ((t :
        ℝ) • A)) * matNormInf B :=
          matNormInf_mul_le _ _
      _ ≤ matNormInf C * matNormInf (NormedSpace.exp ((t : ℝ) • A)) * matNormInf B :=
          mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) hB0
      _ ≤ matNormInf C * ((n * n : ℝ) * (M * Real.exp (-μ * t))) * matNormInf B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC0) hB0
      _ = matNormInf C * ((n * n : ℝ) * M) * matNormInf B * Real.exp (-μ * t) := by ring
  exact ⟨key, fun h => key (isHurwitz_of_isAsymptoticallyStable A h)⟩

/-- With `B = I`, `C = I` and `D = 0`, the system `ẋ = Ax + u`, `y = x` is BIBO stable
(`IsBIBOStable`) iff `A` is Hurwitz.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.3 (i). -/
@[blueprint "thm:isHurwitz-of-isBIBOStable-minimal"
  (title := "Full input and output: BIBO stable iff Hurwitz")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$. The system
    \[
    \dot x = Ax + u, \qquad y = x
    \]
    ($B = I$, $C = I$, $D = 0$) is BIBO stable (\cref{def:isBIBOStable}) if and only if $A$ is
    Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.3(i).
  -/)
  (proof := /-- ($\Leftarrow$) \cref{thm:isHurwitz-isBIBOStable}.

    ($\Rightarrow$) With $B = C = I$ the impulse response is $e^{At}$, so by the
    impulse-response criterion (Theorem~12.2) $t \mapsto \lVert e^{At}\rVert_\infty$
    (\cref{def:matNormInf}) is integrable on $(0, \infty)$. Suppose $A$ had an eigenvalue $\lambda$
    with $\operatorname{Re}\lambda \ge 0$ and eigenvector $w \in \mathbb{C}^n$, $w_i \ne 0$. Then
    $e^{At}w = e^{\lambda t}w$ and $\lvert e^{\lambda t}\rvert \ge 1$ for $t \ge 0$, so
    $\lvert w_i\rvert \le \lVert e^{At}\rVert_\infty \sum_j\lvert w_j\rvert$: the integrable
    function $\lVert e^{At}\rVert_\infty$ is bounded below on $(0, \infty)$ by a positive
    constant, which is impossible. -/)]
theorem isHurwitz_of_isBIBOStable_minimal (A : Matrix (Fin n) (Fin n) ℝ) :
    IsBIBOStable A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 ↔
      IsHurwitz A := by
  refine ⟨fun hs => isHurwitz_of_integrableOn_matNormInf_expm A ?_, fun hA =>
    (isBIBOStable_of_isHurwitz A).1 hA n n 1 1 0⟩
  have h := (isBIBOStable_iff_integrableOn_matNormInf A 1 1 0).1 hs
  simpa only [Matrix.one_mul, Matrix.mul_one] using h

/-- Helper (l12:pro:converse): integrability on `(0, ∞)` survives a shift `t ↦ t + s`, `s ≥ 0`. -/
lemma modal_integrableOn_shift {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t => f (t + s)) (Set.Ioi 0) := by
  have h := (measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s) (f := f) (s := Set.Ioi s)
  have hpre : (fun t : ℝ => t + s) ⁻¹' Set.Ioi s = Set.Ioi 0 := by
    ext t; simp
  rw [hpre] at h
  exact h.2 (hf.mono_set (Set.Ioi_subset_Ioi hs))

/-- Helper (l12:pro:converse): `‖e^{λt}‖ = e^{Re λ · t}`. -/
lemma modal_norm_cexp_mul (l : ℂ) (t : ℝ) : ‖Complex.exp (l * t)‖ = Real.exp (l.re * t) := by
  rw [Complex.norm_exp]; simp

set_option linter.flexible false in
/-- Helper (l12:pro:converse): for `λ ≠ μ` some `s > 0` has `e^{λs} ≠ e^{μs}`. -/
lemma modal_exists_exp_ne {l μ : ℂ} (h : l ≠ μ) :
    ∃ s : ℝ, 0 < s ∧ Complex.exp (l * s) ≠ Complex.exp (μ * s) := by
  set z := l - μ with hz
  have hz0 : z ≠ 0 := sub_ne_zero.2 h
  by_cases him : z.im = 0
  · refine ⟨1, one_pos, fun he => ?_⟩
    have h1 := congrArg (fun w => ‖w‖) he
    rw [modal_norm_cexp_mul, modal_norm_cexp_mul] at h1
    have hre := Real.exp_injective h1
    simp only [mul_one] at hre
    exact hz0 (Complex.ext (by simp [hz, hre]) him)
  · refine ⟨1 / (2 * Real.pi * (|z.im| + 1)), by positivity, fun he => ?_⟩
    set s : ℝ := 1 / (2 * Real.pi * (|z.im| + 1)) with hs
    have hs0 : 0 < s := by positivity
    have h1 : Complex.exp (z * s) = 1 := by
      rw [hz, sub_mul, Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
    have h2 := congrArg Complex.im hN
    simp at h2
    -- h2 : z.im * s = N * (2 * Real.pi)
    have h3 : |z.im * s| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hs0, hs]
      have hp : 0 < 2 * Real.pi * (|z.im| + 1) := by positivity
      rw [mul_one_div, div_lt_iff₀ hp]
      have h9 : 9 < Real.pi * Real.pi := by nlinarith [Real.pi_gt_three]
      nlinarith [abs_nonneg z.im, Real.pi_pos]
    have hN0 : N = 0 := by
      by_contra hN0
      have h4 : (1 : ℝ) ≤ |(N : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
      nlinarith [Real.pi_pos]
    rw [hN0] at h2
    simp at h2
    rcases h2 with h2 | h2
    · exact him h2
    · exact hs0.ne' h2

set_option linter.flexible false in
/-- Helper (l12:pro:converse): if `c_i e^{λ_i t} + ∑_{k ∈ S} c_k e^{λ_k t}` (distinct `λ`) is
integrable on `(0, ∞)` and `Re λ_i ≥ 0`, then `c_i = 0`. -/
lemma modal_coeff_eq_zero (lam : Fin n → ℂ) (hlam : Function.Injective lam) (i : Fin n)
    (hi : 0 ≤ (lam i).re) (S : Finset (Fin n)) :
    i ∉ S → ∀ c : Fin n → ℂ, IntegrableOn (fun t : ℝ => c i * Complex.exp (lam i * t) +
      ∑ k ∈ S, c k * Complex.exp (lam k * t)) (Set.Ioi 0) → c i = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ c h
    simp only [Finset.sum_empty, add_zero] at h
    by_contra hc
    have hconst : IntegrableOn (fun _ : ℝ => ‖c i‖) (Set.Ioi 0) := by
      refine Integrable.mono' h.norm aestronglyMeasurable_const
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, modal_norm_cexp_mul]
      have : 1 ≤ Real.exp ((lam i).re * t) :=
        Real.one_le_exp (mul_nonneg hi (le_of_lt ht))
      nlinarith [norm_nonneg (c i)]
    rw [integrableOn_const_iff] at hconst
    rcases hconst with h0 | h0
    · simp at h0; exact hc h0
    · simp at h0
  | insert j S hj ih =>
    intro hiS c h
    have hij : i ≠ j := fun e => hiS (e ▸ Finset.mem_insert_self _ _)
    have hiS' : i ∉ S := fun e => hiS (Finset.mem_insert_of_mem e)
    obtain ⟨s, hs, hne⟩ := modal_exists_exp_ne (hlam.ne hij)
    set c' : Fin n → ℂ := fun k => c k * (Complex.exp (lam k * s) - Complex.exp (lam j * s))
    have he : ∀ k (t : ℝ), Complex.exp (lam k * ((t + s : ℝ) : ℂ)) =
        Complex.exp (lam k * s) * Complex.exp (lam k * t) := fun k t => by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have hint : IntegrableOn (fun t : ℝ => c' i * Complex.exp (lam i * t) +
        ∑ k ∈ S, c' k * Complex.exp (lam k * t)) (Set.Ioi 0) := by
      refine ((modal_integrableOn_shift h hs.le).sub
        (h.const_mul (Complex.exp (lam j * s)))).congr_fun
        (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply, Finset.sum_insert hj, he]
      have hsum : ∑ k ∈ S, c' k * Complex.exp (lam k * t) =
          ∑ k ∈ S, c k * (Complex.exp (lam k * s) * Complex.exp (lam k * t)) -
            Complex.exp (lam j * s) * ∑ k ∈ S, c k * Complex.exp (lam k * t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [c']; ring
      rw [hsum]
      simp only [c']
      ring
    have h0 := ih hiS' c' hint
    simp only [c', mul_eq_zero, sub_eq_zero] at h0
    exact h0.resolve_right hne

set_option linter.flexible false in
/-- Helper (l12:pro:converse): entries of the complexified impulse response as a sum of modes. -/
lemma modal_impulse_entry (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (lam : Fin n → ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : IsUnit V.det) (hAV : complexify A * V = V * diagonal lam) (t : ℝ) (a : Fin p) (b : Fin m)
        :
    (((C * NormedSpace.exp ((t : ℝ) • A) * B) a b : ℝ) : ℂ) = ∑ i, Complex.exp (lam i * t) *
      (complexify C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * complexify B) a b := by
  have hA : complexify A = V * diagonal lam * V⁻¹ := by
    rw [← hAV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  have h1 : (((C * NormedSpace.exp ((t : ℝ) • A) * B) a b : ℝ) : ℂ) = (complexify (C *
      NormedSpace.exp ((t : ℝ) • A) * B)) a b := rfl
  rw [h1, complexify_mul, complexify_mul, complexify_expm, show NormedSpace.exp ((t : ℂ) •
      complexify A) =
    V * diagonal (fun i => NormedSpace.exp ((t : ℂ) * lam i)) * V⁻¹ from
    exp_diag (complexify A) V lam hV hA t]
  have h2 : V * diagonal (fun i => NormedSpace.exp ((t : ℂ) * lam i)) * V⁻¹ =
      ∑ i, Complex.exp (lam i * t) • vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
    simp [mul_comm, mul_left_comm]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- Let `A` have `n` distinct eigenvalues `λᵢ`, with `A V = V diag(λ)` for an invertible complex
`V` whose columns `vᵢ` are eigenvectors and whose inverse has rows `wᵢᵀ` (left eigenvectors). Then
`ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable (`IsBIBOStable`) iff `Re λᵢ < 0` for every `i` with
`Cvᵢwᵢᵀ B ≠ 0`. The book derives the "only if" half from Chapter 15; the Lean proof argues directly
from the modal expansion `Ce^{At}B = ∑ e^{λᵢt} Cvᵢwᵢᵀ B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.3 (ii). -/
@[blueprint "thm:isHurwitz-of-isBIBOStable-distinct"
  (title := "Distinct eigenvalues: BIBO stability through the modes")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, and write $M_{\mathbb{C}}$ for
    the complexification of a real matrix $M$ (\cref{def:matrix-complexify}). Let
    $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ be distinct and let $V \in \mathbb{C}^{n\times n}$
    be invertible with
    \[
    A_{\mathbb{C}}V = V\operatorname{diag}(\lambda_1, \dots, \lambda_n) ;
    \]
    let $v_i$ be the $i$-th column of $V$ and $w_i^{\mathsf{T}}$ the $i$-th row of $V^{-1}$. Then
    $\dot x = Ax + Bu$, $y = Cx + Du$ is BIBO stable (\cref{def:isBIBOStable}) if and only if
    \[
    \operatorname{Re}\lambda_i < 0 \qquad \text{for every } i \text{ with }
    C_{\mathbb{C}}v_iw_i^{\mathsf{T}} B_{\mathbb{C}} \ne 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.3(ii).
  -/)
  (proof := /-- From $A_{\mathbb{C}} = V\operatorname{diag}(\lambda)V^{-1}$,
    $Ce^{At}B = \sum_i e^{\lambda_it}\,C_{\mathbb{C}}v_iw_i^{\mathsf{T}} B_{\mathbb{C}}$
    (Proposition~7.1(ii)). By the impulse-response criterion (Theorem~12.2) BIBO stability is
    integrability of $\lVert Ce^{At}B\rVert_\infty$ (\cref{def:matNormInf}) on $(0, \infty)$.

    ($\Leftarrow$) Each entry of $Ce^{At}B$ is bounded by
    $\sum_i e^{\operatorname{Re}(\lambda_i)t}\lVert (C_{\mathbb{C}}v_iw_i^{\mathsf{T}}
    B_{\mathbb{C}})_{ab}\rVert$; the terms with nonzero coefficient have
    $\operatorname{Re}\lambda_i < 0$ and are integrable.

    ($\Rightarrow$) If $C_{\mathbb{C}}v_iw_i^{\mathsf{T}} B_{\mathbb{C}} \ne 0$ and
    $\operatorname{Re}\lambda_i \ge 0$, some entry $(a, b)$ of it is nonzero. The $(a, b)$ entry
    of $Ce^{At}B$ is integrable and equals $\sum_k c_ke^{\lambda_kt}$ with distinct exponents.
    A sum of distinct exponentials that is integrable on $(0, \infty)$ has zero coefficient on
    every $e^{\lambda_it}$ with $\operatorname{Re}\lambda_i \ge 0$ (by induction on the number
    of other terms, shifting and subtracting to eliminate one exponent at a time), so $c_i = 0$,
    a contradiction. -/)]
theorem isHurwitz_of_isBIBOStable_distinct (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V.det)
    (hAV : complexify A * V = V * diagonal lam) :
    IsBIBOStable A B C D ↔ ∀ i : Fin n,
      complexify C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * complexify B ≠ 0 → (lam i).re
          < 0 := by
  set G : Fin n → Matrix (Fin p) (Fin m) ℂ :=
    fun i => complexify C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * complexify B with hG
  have hent := modal_impulse_entry A B C lam V hV hAV
  have hc : Continuous fun t => C * NormedSpace.exp ((t : ℝ) • A) * B := continuous_impulse A B C
  have hcab : ∀ a b, Continuous fun t => (C * NormedSpace.exp ((t : ℝ) • A) * B) a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hc)
  rw [isBIBOStable_iff_integrableOn_matNormInf]
  constructor
  · intro hint i hGi
    by_contra hre
    push Not at hre
    apply hGi
    ext a b
    have hab : IntegrableOn (fun t => (C * NormedSpace.exp ((t : ℝ) • A) * B) a b) (Set.Ioi 0) := by
      refine Integrable.mono' hint (hcab a b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun j => |(C * NormedSpace.exp ((t : ℝ) • A) * B) a j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ b)).trans
        (le_ciSup (f := fun i => ∑ j, |(C * NormedSpace.exp ((t : ℝ) • A) * B) i j|)
            (Set.finite_range _).bddAbove a)
    have hcx : IntegrableOn (fun t : ℝ => G i a b * Complex.exp (lam i * t) +
        ∑ k ∈ Finset.univ.erase i, G k a b * Complex.exp (lam k * t)) (Set.Ioi 0) := by
      refine hab.ofReal.congr_fun (fun t _ => ?_) measurableSet_Ioi
      refine (hent t a b).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    simpa using
      modal_coeff_eq_zero lam hlam i hre _ (Finset.notMem_erase i _) (fun k => G k a b) hcx
  · intro h
    have hdom : IntegrableOn (fun t => ∑ a, ∑ b, ∑ i, Real.exp ((lam i).re * t) * ‖G i a b‖)
        (Set.Ioi 0) := by
      refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun i _ => ?_
      by_cases hGi : G i = 0
      · simp [hGi]
      · exact (integrableOn_exp_mul_Ioi (h i hGi) 0).mul_const _
    refine Integrable.mono' hdom
      (continuous_matNormInf.comp hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    refine (matNormInf_le_sum _).trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum
      fun b _ => ?_)
    have h1 : |(C * NormedSpace.exp ((t : ℝ) • A) * B) a b| = ‖(((C * NormedSpace.exp ((t : ℝ) • A)
        * B) a b : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hent]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, modal_norm_cexp_mul]

/-- The discrete-time system `x(t + 1) = A(t)x(t) + B(t)u(t)`, `y(t) = C(t)x(t) + D(t)u(t)` is
uniformly BIBO stable (`IsUniformlyBIBOStableDT`) iff there are `β`, `d` with
`∑_{τ=t₀}^{t-1} ‖H(t, τ)‖_∞ ≤ β` for all integers `t > t₀ ≥ 0` (`dtImpulseResponse`, `matNormInf`)
and `‖D(t)‖_∞ ≤ d` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.3. -/
@[blueprint "thm:isUniformlyBIBOStableDT-iff-kernel-bound"
  (title := "Discrete-time BIBO stability")
  (statement := /-- Let $A(t), B(t), C(t), D(t)$, $t \in \mathbb{Z}$, be real matrices of sizes
    $n\times n$, $n\times m$, $p\times n$, $p\times m$, with impulse response matrix $H(t, \tau)$
    (\cref{def:dtImpulseResponse}). The system $x(t + 1) = A(t)x(t) + B(t)u(t)$,
    $y(t) = C(t)x(t) + D(t)u(t)$ is uniformly BIBO stable (\cref{def:isUniformlyBIBOStableDT})
    if and only if there are $\beta, d \in \mathbb{R}$ with
    \[
    \sum_{\tau = t_0}^{t - 1}\lVert H(t, \tau)\rVert_\infty \le \beta
    \quad\text{for all integers } t > t_0 \ge 0
    \qquad\text{and}\qquad
    \lVert D(t)\rVert_\infty \le d \quad\text{for all } t \ge 0 ,
    \]
    where $\lVert\cdot\rVert_\infty$ is the largest absolute row sum (\cref{def:matNormInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.3.
  -/)
  (proof := /-- ($\Rightarrow$) Let $\eta$ be a gain bound; the zero input shows $\eta \ge 0$.
    Fix $t > t_0 \ge 0$ and a row $i$. The input $u(\tau)$ equal to the vector of signs of the
    $i$-th row of $H(t, \tau)$ for $\tau < t$, and $0$ otherwise, has $\lVert u\rVert_\infty \le
    1$, and the $i$-th entry of the response at $t$ is
    $\sum_{\tau = t_0}^{t - 1}\sum_j\lvert H_{ij}(t, \tau)\rvert \le \eta$. Summing over the $p$
    rows bounds $\sum_\tau\lVert H(t, \tau)\rVert_\infty$ by $\beta = p\eta$. For the
    feedthrough, start at $t_0 = t$ with the input equal to the signs of row $i$ of $D(t)$ at
    the instant $t$ and $0$ elsewhere; the response at $t$ is $D(t)u(t)$, whose $i$-th entry is
    the $i$-th absolute row sum of $D(t)$, so $\lVert D(t)\rVert_\infty \le d = \eta$.

    ($\Leftarrow$) If $\lVert u(t)\rVert_\infty \le M$ for $t \ge t_0$, then
    $\lVert y(t)\rVert_\infty \le \sum_\tau\lVert H(t, \tau)\rVert_\infty M + \lVert
    D(t)\rVert_\infty M \le (\beta + d)M$, so $\beta + d$ is a gain bound. -/)]
theorem isUniformlyBIBOStableDT_iff_kernel_bound (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStableDT A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ < t →
        ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) ≤ β) ∧
      ∀ t : ℤ, 0 ≤ t → matNormInf (D t) ≤ d := by
  constructor
  · rintro ⟨η, hη⟩
    have hη0 : 0 ≤ η := by
      have := hη 0 le_rfl (fun _ => 0) 1 (fun _ _ => by simp) 0 le_rfl
      simpa using (norm_nonneg _).trans this
    refine ⟨p * η, η, fun t₀ t ht₀ htt => ?_, fun t ht => ?_⟩
    · -- row-by-row sign inputs
      have hrow : ∀ i, ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| ≤ η := by
        intro i
        set u : ℤ → Fin m → ℝ := fun τ =>
          if τ < t then rowSign (dtImpulseResponse A B C t τ) i else 0 with hu
        have hub : ∀ s, t₀ ≤ s → ‖u s‖ ≤ 1 := fun s _ => by
          simp only [hu]
          split_ifs
          · exact norm_rowSign_le _ _
          · simp
        have hy := hη t₀ ht₀ u 1 hub t htt.le
        have hyi : dtZeroStateOutput A B C D t₀ u t i =
            ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| := by
          simp only [dtZeroStateOutput, Pi.add_apply, hu, lt_irrefl, ite_false, mulVec_zero,
            Pi.zero_apply, add_zero, Finset.sum_apply]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          simp only [(Finset.mem_Ico.1 hτ).2, ite_true, mulVec_rowSign]
        calc _ = dtZeroStateOutput A B C D t₀ u t i := hyi.symm
          _ ≤ ‖dtZeroStateOutput A B C D t₀ u t‖ := (Real.le_norm_self _).trans (norm_le_pi_norm _
              i)
          _ ≤ η := by simpa using hy
      calc ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ)
          ≤ ∑ τ ∈ Finset.Ico t₀ t, ∑ i, ∑ j, |dtImpulseResponse A B C t τ i j| :=
            Finset.sum_le_sum fun τ _ => matNormInf_le_sum _
        _ = ∑ i, ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| :=
            Finset.sum_comm
        _ ≤ ∑ _i : Fin p, η := Finset.sum_le_sum fun i _ => hrow i
        _ = p * η := by simp
    · refine Real.iSup_le (fun i => ?_) hη0
      set u : ℤ → Fin m → ℝ := fun τ => if τ = t then rowSign (D t) i else 0 with hu
      have hub : ∀ s, t ≤ s → ‖u s‖ ≤ 1 := fun s _ => by
        simp only [hu]
        split_ifs
        · exact norm_rowSign_le _ _
        · simp
      have hy := hη t ht u 1 hub t le_rfl
      have hyi : dtZeroStateOutput A B C D t u t i = ∑ j, |D t i j| := by
        simp [dtZeroStateOutput, hu, mulVec_rowSign]
      calc _ = dtZeroStateOutput A B C D t u t i := hyi.symm
        _ ≤ ‖dtZeroStateOutput A B C D t u t‖ := (Real.le_norm_self _).trans (norm_le_pi_norm _ i)
        _ ≤ η := by simpa using hy
  · rintro ⟨β, d, hβ, hd⟩
    have hβ0 : 0 ≤ β := (Finset.sum_nonneg fun τ _ => matNormInf_nonneg _).trans
      (hβ 0 1 le_rfl one_pos)
    have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
    refine ⟨β + d, fun t₀ ht₀ u M hM t ht => ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ le_rfl)
    have hsum : ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) ≤ β := by
      rcases ht.eq_or_lt with h | h
      · rw [h, Finset.Ico_self, Finset.sum_empty]; exact hβ0
      · exact hβ t₀ t ht₀ h
    simp only [dtZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ β * M + d * M := add_le_add ?_ ?_
      _ = (β + d) * M := by ring
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ τ ∈ Finset.Ico t₀ t, ‖dtImpulseResponse A B C t τ *ᵥ u τ‖
          ≤ ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) * M :=
            Finset.sum_le_sum fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
              (mul_le_mul_of_nonneg_left (hM τ (Finset.mem_Ico.1 hτ).1) (matNormInf_nonneg _))
        _ = (∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ)) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ β * M := mul_le_mul_of_nonneg_right hsum hM0
    · exact (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul (hd t (ht₀.trans ht)) (hM t ht) (norm_nonneg _) hd0)

/-- Helper (l12:thm:dtbibo): the transition matrix of a constant `A` is a power of `A`. -/
theorem dtSTM_const (A : Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) :
    dtSTM (fun _ => A) t τ = A ^ (t - τ).toNat := by
  simp [dtSTM_eq_map, List.map_const', List.prod_replicate]

/-- Helper (l12:thm:dtbibo): for constant coefficients the kernel sum over `[t₀, t)` is the
partial sum `∑_{k < t - t₀} ‖CA^kB‖_∞`. -/
theorem sum_matNormInf_dtImpulseResponse_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (t₀ t : ℤ) :
    ∑ τ ∈ Finset.Ico t₀ t,
        matNormInf (dtImpulseResponse (fun _ => A) (fun _ => B) (fun _ => C) t τ) =
      ∑ k ∈ Finset.range (t - t₀).toNat, matNormInf (C * A ^ k * B) := by
  simp only [dtImpulseResponse, dtSTM_const]
  refine Finset.sum_nbij' (fun τ => (t - (τ + 1)).toNat) (fun k : ℕ => t - 1 - k)
    (fun τ hτ => ?_) (fun k hk => ?_) (fun τ hτ => ?_) (fun k hk => ?_) (fun τ _ => rfl)
  · simp only [Finset.mem_Ico, Finset.mem_range] at hτ ⊢; omega
  · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_Ico] at hτ; omega
  · simp only [Finset.mem_range] at hk; omega

/-- Helper (l12:thm:dtbibo): the constant-coefficient discrete-time system is uniformly BIBO
stable iff `∑_k ‖CA^kB‖_∞` converges. -/
theorem isUniformlyBIBOStableDT_const_iff_summable_matNormInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      Summable (fun k : ℕ => matNormInf (C * A ^ k * B)) := by
  have hg0 : ∀ k : ℕ, 0 ≤ matNormInf (C * A ^ k * B) := fun k => matNormInf_nonneg _
  rw [isUniformlyBIBOStableDT_iff_kernel_bound]
  simp only [sum_matNormInf_dtImpulseResponse_const]
  constructor
  · rintro ⟨β, d, hβ, -⟩
    refine summable_of_sum_range_le (c := β) hg0 fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := hβ 0 1 le_rfl one_pos
      simp only [Finset.sum_range_zero]
      exact (Finset.sum_nonneg fun k _ => hg0 k).trans this
    · have := hβ 0 N le_rfl (by exact_mod_cast hN)
      simpa using this
  · intro hs
    exact ⟨∑' k, matNormInf (C * A ^ k * B), matNormInf D,
      fun t₀ t _ _ => hs.sum_le_tsum _ fun k _ => hg0 k, fun _ _ => le_rfl⟩

/-- `l12:thm:dtbibo` (part: LTI) For `x(t + 1) = Ax(t) + Bu(t)`, `y = Cx + Du` the criterion is
`∑_{k ≥ 0} ‖CA^kB‖ < ∞`, which holds in particular whenever every eigenvalue of `A` lies in
the open unit disk.
DECISION: `‖·‖` is any fixed norm on `p × m` matrices (`∀ N, IsNorm N`, as in `bibo_lti`). DECISION:
the LTI system is the time-varying one with constant
coefficients; "`< ∞`" is `Summable`; the unit-disk condition is `IsSchur A` (approved). -/
private theorem isUniformlyBIBOStableDT_const_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    ∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
        Summable (fun k : ℕ => N (C * A ^ k * B))) ∧
      (IsSchur A → Summable (fun k : ℕ => N (C * A ^ k * B))) := by
  intro N hN
  obtain ⟨c₁, hc₁, h₁⟩ := (IsNorm.exists_le_matNormInf hN)
  obtain ⟨c₂, hc₂, h₂⟩ := (IsNorm.exists_matNormInf_le hN)
  have hiff : Summable (fun k : ℕ => matNormInf (C * A ^ k * B)) ↔
      Summable (fun k : ℕ => N (C * A ^ k * B)) :=
    ⟨fun h => (h.mul_left c₁).of_nonneg_of_le (fun k => hN.1 _) fun k => h₁ _,
      fun h => (h.mul_left c₂).of_nonneg_of_le (fun k => matNormInf_nonneg _) fun k => h₂ _⟩
  refine ⟨(isUniformlyBIBOStableDT_const_iff_summable_matNormInf A B C D).trans hiff,
    fun hA => hiff.1 ?_⟩
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ :=
    matNorm2_pow_le_of_spectrum_lt_one A ((isSchur_iff_forall_mem_spectrum A).1 hA)
  refine (((summable_geometric_of_lt_one hρ0.le hρ1).mul_left
    (matNormInf C * ((n * n : ℝ) * M) * matNormInf B))).of_nonneg_of_le
    (fun k => matNormInf_nonneg _) fun k => ?_
  have hC0 := matNormInf_nonneg C
  have hB0 := matNormInf_nonneg B
  have he : matNormInf (A ^ k) ≤ (n * n : ℝ) * (M * ρ ^ k) :=
    (matNormInf_le_mul_matNorm2 _).trans (mul_le_mul_of_nonneg_left (hb k) (by positivity))
  calc matNormInf (C * A ^ k * B) ≤ matNormInf (C * A ^ k) * matNormInf B :=
        matNormInf_mul_le _ _
    _ ≤ matNormInf C * matNormInf (A ^ k) * matNormInf B :=
        mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) hB0
    _ ≤ matNormInf C * ((n * n : ℝ) * (M * ρ ^ k)) * matNormInf B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC0) hB0
    _ = matNormInf C * ((n * n : ℝ) * M) * matNormInf B * ρ ^ k := by ring

/-- `l12:thm:iss` (part: (i)–(iii)) For `ẋ = A(t)x + B(t)u` with `‖B(t)‖₂ ≤ b` for `t ≥ 0`:
(i) if `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES), the system is ISS in the `2`-norm with the same `M`, `μ`
and `γ = Mb/μ`; (ii) conversely, ISS implies UES; (iii) if it is ISS in the `2`-norm with gain `γ`
and `‖C(t)‖₂ ≤ c`, `‖D(t)‖₂ ≤ d`, then `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is uniformly BIBO
stable with gain at most `cγ + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; UES as its transition-matrix bound with
`μ > 0` (in (ii), in the `2`-norm); "ISS in the `2`-norm with gain `γ`" is `IsISSWith` with
Euclidean norms and some `M ≥ 1`, `μ > 0`; the gain in (iii) is measured in the `2`-norm. -/
private theorem isISSWith_of_stm_exp_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b) :
    (∀ M μ : ℝ, 0 < μ →
      (∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) →
      IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * b / μ)) ∧
    (IsISS A B → ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) ∧
    (∀ (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (M μ γ c d : ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) C → IsPiecewiseContinuousOn (Set.Ici 0) D →
      1 ≤ M → 0 < μ → IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (C t) ≤ c) → (∀ t : ℝ, 0 ≤ t → matNorm2 (D t) ≤ d) →
      IsUniformlyBIBOStable A B C D ∧
      IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) (c * γ + d)) := by
  have hb0 : 0 ≤ b := (matNorm2_nonneg_rect _).trans (hb 0 le_rfl)
  have hsub : ∀ {t₀ : ℝ}, 0 ≤ t₀ → Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := fun h => Set.Ici_subset_Ici.2 h
  refine ⟨fun M μ hμ hΦ => ?_, fun hiss => ?_, fun C D M μ γ c d hC hD hM hμ hiss hc hd => ?_⟩
  · have hM0 : 0 ≤ M := by
      have := hΦ 0 0 le_rfl le_rfl
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
      exact (matNorm2_nonneg _).trans this
    intro t₀ ht₀ u hu U hU x hx t ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u
      (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀)) hu t₀ Set.self_mem_Ici (x t₀)
    dsimp only at hvc
    rw [hvc.2 x (by rwa [Set.inter_self]) rfl t ht ht]
    refine (sqrt_dotProduct_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (sqrt_mulVec_le_matNorm2 _ _).trans
        (mul_le_mul_of_nonneg_right (hΦ t t₀ ht₀ ht) (Real.sqrt_nonneg _))
    · have hI := sqrt_intervalIntegral_le ht (g := fun τ => stm A t τ *ᵥ (B τ *ᵥ u τ))
        (h := fun τ => M * b * U * Real.exp (-μ * (t - τ))) (fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          M * b * U * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)
      · refine hI.trans ((integral_exp_le (mul_nonneg (mul_nonneg hM0 hb0) hU0) hμ ht).trans
          (le_of_eq ?_))
        ring
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1
        have he := (Real.exp_pos (-μ * (t - τ))).le
        calc Real.sqrt ((stm A t τ *ᵥ (B τ *ᵥ u τ)) ⬝ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ)))
            ≤ matNorm2 (stm A t τ) * Real.sqrt ((B τ *ᵥ u τ) ⬝ᵥ (B τ *ᵥ u τ)) :=
              sqrt_mulVec_le_matNorm2 _ _
          _ ≤ (M * Real.exp (-μ * (t - τ))) * (b * U) :=
              mul_le_mul (hΦ t τ hτ0 hτ.2) ((sqrt_mulVec_le_matNorm2_rect _ _).trans
                (mul_le_mul (hb τ hτ0) (hU τ hτ.1) (Real.sqrt_nonneg _) hb0))
                (Real.sqrt_nonneg _) (mul_nonneg hM0 he)
          _ = M * b * U * Real.exp (-μ * (t - τ)) := by ring
  · obtain ⟨M, μ, γ, hM, hμ, -, h⟩ := hiss
    refine ⟨M, μ, hμ, fun t τ hτ hτt =>
      matNorm2_le_of_bound _ _ (by positivity) fun v => ?_⟩
    have hsol : IsLTVForcedSolutionOn (Set.Ici τ) A B (fun _ => 0) (fun s => stm A s τ *ᵥ v) := by
      obtain ⟨hc, S, hS, hd⟩ := isLTVSolutionOn_stm_mulVec_Ici hA hτ v
      exact ⟨hc, S, hS, fun s hs hsS => by simpa using hd s hs hsS⟩
    have := h τ hτ (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 0
      (fun _ _ => by simp) _ hsol t hτt
    simpa [stm_self] using this
  · have hc0 : 0 ≤ c := (matNorm2_nonneg_rect _).trans (hc 0 le_rfl)
    have hd0 : 0 ≤ d := (matNorm2_nonneg_rect _).trans (hd 0 le_rfl)
    have hγ0 : 0 ≤ γ := by
      have := hiss 0 le_rfl (fun _ => 0)
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1 (fun _ _ => by simp)
        (fun _ => 0)
        ⟨continuousOn_const, ∅, by simp, fun s _ _ => by simpa using hasDerivWithinAt_const _ _ _⟩
        0 le_rfl
      simpa using this
    have hgain : IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
        (c * γ + d) := by
      intro t₀ ht₀ u hu U hU t ht
      have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u
        (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀)) hu t₀ Set.self_mem_Ici 0
      dsimp only at hvc
      obtain ⟨⟨hxf, hxf0⟩, -⟩ := hvc
      set xf : ℝ → Fin n → ℝ := fun t => stm A t t₀ *ᵥ 0 + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
      rw [Set.inter_self] at hxf
      have hxf0' : xf t₀ = 0 := hxf0
      have key := (ltvZeroStateOutput_eq A B C D t₀ (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀))
        (hC.mono (hsub ht₀)) (hD.mono (hsub ht₀)) u hu xf hxf hxf0').2 t ht
      have hx := hiss t₀ ht₀ u hu U hU xf hxf t ht
      simp only [hxf0', dotProduct_zero, Real.sqrt_zero, mul_zero, zero_add] at hx
      beta_reduce
      simp only [ltvZeroStateOutput]
      rw [← key]
      refine (sqrt_dotProduct_add_le _ _).trans ?_
      calc _ ≤ c * √(xf t ⬝ᵥ xf t) + d * √(u t ⬝ᵥ u t) :=
            add_le_add ((sqrt_mulVec_le_matNorm2_rect _ _).trans
              (mul_le_mul_of_nonneg_right (hc t (ht₀.trans ht)) (Real.sqrt_nonneg _)))
              ((sqrt_mulVec_le_matNorm2_rect _ _).trans
              (mul_le_mul_of_nonneg_right (hd t (ht₀.trans ht)) (Real.sqrt_nonneg _)))
        _ ≤ c * (γ * U) + d * U :=
            add_le_add (mul_le_mul_of_nonneg_left hx hc0) (mul_le_mul_of_nonneg_left (hU t ht) hd0)
        _ = (c * γ + d) * U := by ring
    refine ⟨⟨(c * γ + d) * Real.sqrt m, fun t₀ ht₀ u hu U hU t ht => ?_⟩, hgain⟩
    have hU' : ∀ s, t₀ ≤ s → √(u s ⬝ᵥ u s) ≤ Real.sqrt m * U := fun s hs =>
      (sqrt_dotProduct_self_le_sqrt_card_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (hU s hs) (Real.sqrt_nonneg _))
    calc ‖ltvZeroStateOutput A B C D t₀ u t‖
        ≤ √(ltvZeroStateOutput A B C D t₀ u t ⬝ᵥ ltvZeroStateOutput A B C D t₀ u t) :=
          norm_le_sqrt_dotProduct_self _
      _ ≤ (c * γ + d) * (Real.sqrt m * U) := hgain t₀ ht₀ u hu _ hU' t ht
      _ = (c * γ + d) * Real.sqrt m * U := by ring

/-- `l12:thm:iss` (part: LTI) In particular, for `ẋ = Ax + Bu`: `A` is Hurwitz iff the system is
input-to-state stable, and in that case it is bounded-input, bounded-state. -/
private theorem isISSWith_const_of_expm_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsHurwitz A → IsBIBS (fun _ => A) (fun _ => B)) := by
  have hcA : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hiss := isISSWith_of_stm_exp_bound (p := 0) (fun _ => A) (fun _ => B) hcA hcB (matNorm2 B)
    (fun _ _ => le_rfl)
  have hH : IsHurwitz A → ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ IsISSWith (fun _ => A) (fun _ => B)
      (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * matNorm2 B / μ) := by
    intro hA
    obtain ⟨M, μ, hM, hμ, hb⟩ := exists_matNorm2_expm_le_of_isHurwitz A hA
    exact ⟨M, μ, hM, hμ, hiss.1 M μ hμ fun t τ _ hτt => by
      rw [stm_const_eq_expm]; exact hb _ (sub_nonneg.2 hτt)⟩
  refine ⟨⟨fun hA => ?_, fun h => ?_⟩, fun hA => ?_⟩
  · obtain ⟨M, μ, hM, hμ, h⟩ := hH hA
    exact ⟨M, μ, _, hM, hμ,
      div_nonneg (mul_nonneg (by linarith) (matNorm2_nonneg_rect B)) hμ.le, h⟩
  · obtain ⟨M, μ, hμ, hb⟩ := hiss.2.1 h
    have hlim : Tendsto (fun t => M * Real.exp (-μ * t)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hμ)).const_mul M
      simpa [neg_mul] using this
    have ht : Tendsto (fun t => matNorm2 (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => matNorm2_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hb t 0 le_rfl ht
      rwa [stm_const_eq_expm, sub_zero] at this
    have he := isAsymptoticallyStable_linear_iff_expm_tendsto A
    dsimp only at he
    exact isHurwitz_of_isAsymptoticallyStable A (he.1.2 ht)
  · obtain ⟨M, μ, -, -, h⟩ := hH hA
    refine ⟨M * matNorm2 B / μ, fun t₀ ht₀ u hu U hU x hx hx0 t ht => ?_⟩
    have := h t₀ ht₀ u hu U hU x hx t ht
    rw [hx0] at this
    simpa using this

/-- `l12:cor:ltiiss` For `ẋ = Ax + Bu` the following are equivalent: `A` is Hurwitz; the system is
ISS; the system is ISS for every input matrix `B`. If `A` is Hurwitz with
`‖e^{At}‖₂ ≤ Me^{-μt}`, an ISS gain is `γ = M‖B‖₂/μ`.
DECISION: "every input matrix" ranges over every `B'` with any number of columns; `μ > 0`, the
bound for `t ≥ 0`; "an ISS gain" is: for some `M' ≥ 1`, `μ' > 0`, Euclidean norms. -/
private theorem isISS_const_iff_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsISS (fun _ => A) (fun _ => B) ↔
      ∀ (m' : ℕ) (B' : Matrix (Fin n) (Fin m') ℝ), IsISS (fun _ => A) (fun _ => B')) ∧
    ∀ M μ : ℝ, 0 < μ → IsHurwitz A →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp (-μ * t)) →
      ∃ M' μ' : ℝ, 1 ≤ M' ∧ 0 < μ' ∧ IsISSWith (fun _ => A) (fun _ => B)
        (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M' μ' (M * matNorm2 B / μ) := by
  have h3 := fun (B' : Matrix (Fin n) (Fin m) ℝ) => isISSWith_const_of_expm_bound A B'
  refine ⟨(h3 B).1, ⟨fun h m' B' => (isISSWith_const_of_expm_bound A B').1.1
    ((h3 B).1.2 h), fun h => h m B⟩, fun M μ hμ _ hb => ?_⟩
  have hcA : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have h := (isISSWith_of_stm_exp_bound (p := 0) (fun _ => A) (fun _ => B) hcA hcB (matNorm2 B)
    (fun _ _ => le_rfl)).1 M μ hμ fun t τ _ hτt => by
      rw [stm_const_eq_expm]; exact hb _ (sub_nonneg.2 hτt)
  refine ⟨max M 1, μ, le_max_right _ _, hμ, fun t₀ ht₀ u hu U hU x hx t ht => ?_⟩
  have h' := h t₀ ht₀ u hu U hU x hx t ht
  beta_reduce at h' ⊢
  calc √(x t ⬝ᵥ x t)
      ≤ M * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + M * matNorm2 B / μ * U := h'
    _ ≤ max M 1 * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + M * matNorm2 B / μ * U := by
      gcongr
      exact le_max_left _ _

/-- Helper (l12:thm:isslyap): the derivative within a set of the quadratic form `x(t)ᵀ P x(t)`
for a symmetric `P` is `2 x(t)ᵀ P x'(t)`. -/
theorem hasDerivWithinAt_dotProduct_mulVec_self {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (P : Matrix (Fin n) (Fin n) ℝ) (hPt : Pᵀ = P)
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun r => x r ⬝ᵥ (P *ᵥ x r)) (2 * (x t ⬝ᵥ (P *ᵥ x'))) s t := by
  have hPx : HasDerivWithinAt (fun r => P *ᵥ x r) (P *ᵥ x') s t := by
    refine hasDerivWithinAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact HasDerivWithinAt.fun_sum fun j _ => (hasDerivWithinAt_pi.1 hx j).const_mul (P i j)
  have h : HasDerivWithinAt (fun r => ∑ i, x r i * (P *ᵥ x r) i)
      (∑ i, (x' i * (P *ᵥ x t) i + x t i * (P *ᵥ x') i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_pi.1 hx i).mul (hasDerivWithinAt_pi.1 hPx i)
  have hsym : x' ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ x') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  have hd : x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x') = 2 * (x t ⬝ᵥ (P *ᵥ x')) := by
    rw [hsym]; ring
  rw [← hd]
  simpa only [dotProduct, Finset.sum_add_distrib] using h

/-- Helper (l12:thm:isslyap): the Cauchy–Schwarz inequality `v ⬝ w ≤ ‖v‖₂‖w‖₂`. -/
theorem dotProduct_le_sqrt_mul_sqrt {k : ℕ} (v w : Fin k → ℝ) :
    v ⬝ᵥ w ≤ √(v ⬝ᵥ v) * √(w ⬝ᵥ w) := by
  simpa only [dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w

/-- Helper (l12:thm:isslyap): along `ẋ = Ax + Bu`, with `AᵀP + PA = -Q` and `q‖x‖₂² ≤ xᵀQx`,
`2xᵀP(Ax + Bu) ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`. -/
theorem lyapunov_iss_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (hPs : Pᵀ = P) (hlyap : Aᵀ * P + P * A = -Q) (q : ℝ)
    (hq : ∀ x : Fin n → ℝ, q * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤
      -q * (x ⬝ᵥ x) + 2 * matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by
  have e1 : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) :=
    calc x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (A *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by rw [hPs]
      _ = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
          rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hQx : x ⬝ᵥ (Q *ᵥ x) = -(2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x)))) := by
    have h := congrArg (fun M => x ⬝ᵥ (M *ᵥ x)) hlyap
    simp only [add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec,
      e1] at h
    linarith
  have hcs : x ⬝ᵥ (P *ᵥ (B *ᵥ u)) ≤ matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by
    rw [mulVec_mulVec]
    calc x ⬝ᵥ ((P * B) *ᵥ u)
        ≤ √(x ⬝ᵥ x) * √(((P * B) *ᵥ u) ⬝ᵥ ((P * B) *ᵥ u)) := dotProduct_le_sqrt_mul_sqrt _ _
      _ ≤ √(x ⬝ᵥ x) * (matNorm2 (P * B) * √(u ⬝ᵥ u)) := by
          gcongr; exact sqrt_mulVec_le_matNorm2_rect _ _
      _ = matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by ring
  rw [mulVec_add, dotProduct_add]
  have := hq x
  linarith

/-- `l12:thm:isslyap` Let `A` be Hurwitz, `Q = Qᵀ > 0`, `P > 0` with `AᵀP + PA = -Q`,
`λ_min`, `λ_max` the extreme eigenvalues of `P`, `q = λ_min(Q)`. Along every solution of
`ẋ = Ax + Bu`, `V(x) = xᵀPx` has `V̇ ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`; with `‖u‖_∞` in the Euclidean
norm and `r = (4‖PB‖₂/q)‖u‖_∞`, `‖x(t)‖₂ ≤ √(λ_max/λ_min) max{e^{-(q/(4λ_max))(t - t₀)}‖x(t₀)‖₂, r}`
for all `t ≥ t₀`; in particular the system is ISS with `M = √(λ_max/λ_min)`, `μ = q/(4λ_max)`,
`γ = √(λ_max/λ_min)·4‖PB‖₂/q`.
DECISION: eigenvalue lists with repetition (approved `conv-lyapunov-equation`); `V̇` is the
derivative of `V(x(t))` within `[t₀, ∞)` at every `t` where `x` has derivative `Ax + Bu(t)`;
`‖u‖_∞` as a bound `U`. -/
private theorem isISSWith_of_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) :
    let lmin := ⨅ i, lamP i
    let lmax := ⨆ i, lamP i
    let q := ⨅ i, lamQ i
    (∀ (t₀ : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → ∀ t, t₀ ≤ t →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t →
      ∃ V' : ℝ, HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) V' (Set.Ici t₀) t ∧
        V' ≤ -q * (x t ⬝ᵥ x t) + 2 * matNorm2 (P * B) * √(x t ⬝ᵥ x t) * √(u t ⬝ᵥ u t)) ∧
    (∀ (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x →
      (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) → ∀ t, t₀ ≤ t →
        √(x t ⬝ᵥ x t) ≤ √(lmax / lmin) *
          max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
            (4 * matNorm2 (P * B) / q * U)) ∧
    IsISSWith (fun _ => A) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      √(lmax / lmin) (q / (4 * lmax)) (√(lmax / lmin) * (4 * matNorm2 (P * B) / q)) := by
  intro lmin lmax q
  have _ := hA
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ
  have hqi := (definite_eigenvalue_test Q hQs lamQ hlamQ).1.1 hQ
  have hq0 : 0 ≤ q := Real.iInf_nonneg fun i => (hqi i).le
  set c := matNorm2 (P * B)
  have hc0 : 0 ≤ c := matNorm2_nonneg_rect _
  have hpt : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ), 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤
      -q * (x ⬝ᵥ x) + 2 * c * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) :=
    lyapunov_iss_pointwise A B P Q hPs hlyap q fun x => (hbQ x).1
  have part2 : ∀ (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x →
      (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) → ∀ t, t₀ ≤ t →
        √(x t ⬝ᵥ x t) ≤ √(lmax / lmin) *
          max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) (4 * c / q * U) := by
    intro t₀ U u x hu hx hU t ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : IsEmpty (Fin n) := by rw [hn]; infer_instance
      have h0 : x t ⬝ᵥ x t = 0 := by simp [dotProduct]
      rw [h0, Real.sqrt_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left (by positivity))
    have hmin : 0 < lmin :=
      ciInf_pos_of_forall_pos hn lamP ((definite_eigenvalue_test P hPs lamP hlamP).1.1 hP)
    have hmax : 0 < lmax := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hqpos : 0 < q := ciInf_pos_of_forall_pos hn lamQ hqi
    obtain ⟨hxc, S, hSfin, hder⟩ := hx
    set r := 4 * c / q * U with hr
    have hr0 : 0 ≤ r := mul_nonneg (div_nonneg (by linarith) hqpos.le) hU0
    set L := lmax * r ^ 2 with hL
    set k := q / (2 * lmax) with hk
    have hk0 : 0 ≤ k := by positivity
    set V : ℝ → ℝ := fun s => x s ⬝ᵥ (P *ᵥ x s)
    have hVc : ContinuousOn V (Set.Ici t₀) :=
      (show Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P *ᵥ v) by fun_prop).comp_continuousOn hxc
    -- above the level `L`, `V` decreases at rate `k`
    have hneg : ∀ s, t₀ ≤ s → L < V s →
        k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))) ≤ 0 := by
      intro s hs hLs
      set w := √(x s ⬝ᵥ x s)
      have hw0 : 0 ≤ w := Real.sqrt_nonneg _
      have hww : w ^ 2 = x s ⬝ᵥ x s := Real.sq_sqrt (dotProduct_self_nonneg_real _)
      have h1 : 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))) ≤
          -q * w ^ 2 + 2 * c * w * √(u s ⬝ᵥ u s) := by
        rw [hww]; exact hpt (x s) (u s)
      have h2 : V s ≤ lmax * w ^ 2 := by rw [hww]; exact (hb (x s)).2
      have hrw : r < w := by
        by_contra h
        push Not at h
        have : w ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hw0 h 2
        have : lmax * w ^ 2 ≤ L := mul_le_mul_of_nonneg_left this hmax.le
        linarith
      have h3 : 2 * c * w * √(u s ⬝ᵥ u s) ≤ 2 * c * w * U :=
        mul_le_mul_of_nonneg_left (hU s hs) (by positivity)
      have h4 : 2 * c * w * U = q * r / 2 * w := by
        rw [hr]; field_simp; ring
      have h5 : k * V s ≤ q / 2 * w ^ 2 :=
        calc k * V s ≤ k * (lmax * w ^ 2) := mul_le_mul_of_nonneg_left h2 hk0
          _ = q / 2 * w ^ 2 := by rw [hk]; field_simp
      have h6 : q * r / 2 * w ≤ q / 2 * w ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hqpos.le (sub_nonneg.2 hrw.le)) hw0]
      linarith
    -- monotonicity of `e^{k(s - t₀)} V(s)` above the level `L`
    have hmono : ∀ a b, t₀ ≤ a → a ≤ b → (∀ s ∈ Set.Ioc a b, L < V s) →
        Real.exp (k * (b - t₀)) * V b ≤ Real.exp (k * (a - t₀)) * V a := by
      intro a b ha hab hLs
      have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun s hs => Set.mem_Ici.2 (ha.trans hs.1)
      have hpwc : IsPiecewiseContinuousOn (Set.Icc a b) (fun s => (s, x s, u s)) :=
        ((isPiecewiseContinuousOn_of_continuousOn continuousOn_id).prodMk
          ((isPiecewiseContinuousOn_of_continuousOn hxc).prodMk hu)).mono hsub
      have hfi : IntervalIntegrable (fun s => Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) volume a b :=
        hpwc.intervalIntegrable_comp hab
          (g := fun z : ℝ × (Fin n → ℝ) × (Fin m → ℝ) => Real.exp (k * (z.1 - t₀)) *
            (k * (z.2.1 ⬝ᵥ (P *ᵥ z.2.1)) + 2 * (z.2.1 ⬝ᵥ (P *ᵥ (A *ᵥ z.2.1 + B *ᵥ z.2.2)))))
          (by fun_prop)
      have hgc : ContinuousOn (fun s => Real.exp (k * (s - t₀)) * V s) (Set.Icc a b) :=
        (by fun_prop : Continuous fun s => Real.exp (k * (s - t₀))).continuousOn.mul
          (hVc.mono hsub)
      have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
        (fun s => Real.exp (k * (s - t₀)) * V s)
        (fun s => Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) hab
        (hSfin a b).countable hgc (fun s hs => by
          have hs0 : t₀ < s := ha.trans_lt hs.1.1
          have hxd := (hder s (Set.mem_Ici.2 hs0.le)
            (fun h => hs.2 ⟨h, Set.Ioo_subset_Icc_self hs.1⟩)).hasDerivAt (Ici_mem_nhds hs0)
          have hVd := (hasDerivWithinAt_dotProduct_mulVec_self P hPs
            hxd.hasDerivWithinAt (s := Set.univ)).hasDerivAt Filter.univ_mem
          have hE : HasDerivAt (fun s => Real.exp (k * (s - t₀)))
              (Real.exp (k * (s - t₀)) * (k * 1)) s :=
            (((hasDerivAt_id s).sub_const t₀).const_mul k).exp
          exact (hE.mul hVd).congr_deriv (by ring)) hfi
      have hle : (∫ s in a..b, Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_nonpos measurableSet_Ioc fun s hs =>
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (hneg s (ha.trans hs.1.le) (hLs s hs))
      linarith
    -- the level bound `V(t) ≤ max (e^{-k(t - t₀)} V(t₀)) L`
    have hclaim : V t ≤ max (Real.exp (-k * (t - t₀)) * V t₀) L := by
      by_contra hcon
      push Not at hcon
      have hLt : L < V t := (le_max_right _ _).trans_lt hcon
      have hEt : Real.exp (-k * (t - t₀)) * V t₀ < V t := (le_max_left _ _).trans_lt hcon
      set K := Set.Icc t₀ t ∩ V ⁻¹' Set.Iic L
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · have h := hmono t₀ t le_rfl ht fun s hs => by
          by_contra h
          push Not at h
          have hsK : s ∈ K := ⟨⟨hs.1.le, hs.2⟩, h⟩
          rw [hKe] at hsK
          exact hsK
        rw [sub_self, mul_zero, Real.exp_zero, one_mul] at h
        have h' : V t ≤ Real.exp (-k * (t - t₀)) * V t₀ := by
          rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
          exact h
        linarith
      · have hKc : IsClosed K :=
          (hVc.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Iic
        have hKb : BddAbove K := bddAbove_Icc.mono Set.inter_subset_left
        have hs₀ := hKc.csSup_mem hKne hKb
        have h := hmono (sSup K) t hs₀.1.1 hs₀.1.2 fun s hs => by
          by_contra h
          push Not at h
          have hsK : s ∈ K := ⟨⟨hs₀.1.1.trans hs.1.le, hs.2⟩, h⟩
          exact absurd (le_csSup hKb hsK) (not_le.2 hs.1)
        have hVs₀ : V (sSup K) ≤ L := hs₀.2
        have h2 : Real.exp (k * (t - t₀)) * V t ≤ Real.exp (k * (t - t₀)) * L :=
          calc Real.exp (k * (t - t₀)) * V t ≤ Real.exp (k * (sSup K - t₀)) * V (sSup K) := h
            _ ≤ Real.exp (k * (sSup K - t₀)) * L :=
                mul_le_mul_of_nonneg_left hVs₀ (Real.exp_pos _).le
            _ ≤ Real.exp (k * (t - t₀)) * L := by
                gcongr
                exact hs₀.1.2
        have := le_of_mul_le_mul_left h2 (Real.exp_pos _)
        linarith
    -- back to `‖x‖₂`
    set M := max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) r
    have hM0 : 0 ≤ M := le_max_of_le_left (by positivity)
    have hE : Real.exp (-k * (t - t₀)) = Real.exp (-(q / (4 * lmax)) * (t - t₀)) ^ 2 := by
      rw [sq, ← Real.exp_add, hk]
      congr 1
      field_simp
      ring
    have hx0 : x t₀ ⬝ᵥ x t₀ = √(x t₀ ⬝ᵥ x t₀) ^ 2 :=
      (Real.sq_sqrt (dotProduct_self_nonneg_real _)).symm
    have hA1 : Real.exp (-k * (t - t₀)) * V t₀ ≤ lmax * M ^ 2 := by
      have hV0 : V t₀ ≤ lmax * (x t₀ ⬝ᵥ x t₀) := (hb (x t₀)).2
      calc Real.exp (-k * (t - t₀)) * V t₀
          ≤ Real.exp (-k * (t - t₀)) * (lmax * (x t₀ ⬝ᵥ x t₀)) :=
            mul_le_mul_of_nonneg_left hV0 (Real.exp_pos _).le
        _ = lmax * (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) ^ 2 := by
            rw [hE, mul_pow, ← hx0]; ring
        _ ≤ lmax * M ^ 2 := by
            gcongr
            exact le_max_left _ _
    have hA2 : L ≤ lmax * M ^ 2 := by
      rw [hL]
      gcongr
      exact le_max_right _ _
    have hxx : x t ⬝ᵥ x t ≤ lmax / lmin * M ^ 2 := by
      have h1 : lmin * (x t ⬝ᵥ x t) ≤ V t := (hb (x t)).1
      have h2 := hclaim.trans (max_le hA1 hA2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hmin]
      linarith
    calc √(x t ⬝ᵥ x t) ≤ √(lmax / lmin * M ^ 2) := Real.sqrt_le_sqrt hxx
      _ = √(lmax / lmin) * M := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]
  refine ⟨fun t₀ u x _ _ t _ hxd =>
    ⟨_, hasDerivWithinAt_dotProduct_mulVec_self P hPs hxd, hpt _ _⟩, part2,
    fun t₀ _ u hu U hU x hx t ht => ?_⟩
  have h := part2 t₀ U u x hu hx hU t ht
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
  have hr0 : 0 ≤ 4 * c / q * U := mul_nonneg (div_nonneg (by linarith) hq0) hU0
  have ha0 : 0 ≤ Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) := by positivity
  beta_reduce
  calc √(x t ⬝ᵥ x t)
      ≤ √(lmax / lmin) * max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
          (4 * c / q * U) := h
    _ ≤ √(lmax / lmin) * (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) +
          4 * c / q * U) :=
        mul_le_mul_of_nonneg_left (max_le_add_of_nonneg ha0 hr0) (Real.sqrt_nonneg _)
    _ = √(lmax / lmin) * Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) +
          √(lmax / lmin) * (4 * c / q) * U := by ring

/-- A finite-gain `L₂` stable system (`IsFiniteGainL2Stable`) has an `L₂` gain: the set of
nonnegative `L₂` gain bounds (`IsL2GainBound`) has a least element. Nonnegative, because with no
inputs (`m = 0`) every real number, negative ones included, is a bound. ControlLib has no `L₂`
gain notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.5. -/
@[blueprint "thm:exists-isLeast-l2GainBound"
  (title := "The L2 gain exists")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$. If $\dot x = A(t)x + B(t)u$,
    $y = C(t)x + D(t)u$ is finite-gain $L_2$ stable (\cref{def:isFiniteGainL2Stable}), the set
    \[
    \{\gamma \in \mathbb{R} : \gamma \ge 0 \text{ and } \gamma \text{ is an } L_2 \text{ gain
    bound}\}
    \]
    (\cref{def:isL2GainBound}) has a least element, the $L_2$ gain.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.5.
  -/)
  (proof := /-- The set is nonempty: if $\gamma$ is a bound, so is $\max\{\gamma, 0\}$, since
    the bounds are upward closed. It is bounded below by $0$; let $g$ be its infimum, so
    $g \ge 0$. For an input $u$ with $\lVert u\rVert_{L_2} = 0$ every bound gives
    $\lVert y\rVert_{L_2} \le 0$. Otherwise $\lVert y\rVert_{L_2}/\lVert u\rVert_{L_2} \le \gamma$
    for every $\gamma$ in the set, hence $\le g$. So $g$ is itself a bound (the output's $L_2$
    membership comes from any one bound), and it is the least element. -/)]
theorem exists_isLeast_l2GainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsFiniteGainL2Stable A B C D) :
    ∃ g : ℝ, IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound A B C D γ} g := by
  set S := {γ | 0 ≤ γ ∧ IsL2GainBound A B C D γ}
  obtain ⟨γ, hγ⟩ := h
  have hmono : ∀ γ γ', γ ≤ γ' → IsL2GainBound A B C D γ → IsL2GainBound A B C D γ' :=
    fun γ γ' hle hb t₀ ht₀ u hu hu2 => ⟨(hb t₀ ht₀ u hu hu2).1,
      (hb t₀ ht₀ u hu hu2).2.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩
  have hne : S.Nonempty := ⟨max γ 0, le_max_right _ _, hmono _ _ (le_max_left _ _) hγ⟩
  refine ⟨sInf S, ⟨le_csInf hne fun _ h => h.1, ?_⟩, fun η hη => csInf_le ⟨0, fun _ h => h.1⟩ hη⟩
  intro t₀ ht₀ u hu hu2
  obtain ⟨γ₁, hγ₁⟩ := hne
  refine ⟨(hγ₁.2 t₀ ht₀ u hu hu2).1, ?_⟩
  set U := Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t)
  rcases (Real.sqrt_nonneg _ : 0 ≤ U).eq_or_lt with h0 | hpos
  · have := (hγ₁.2 t₀ ht₀ u hu hu2).2
    have hU : U = 0 := h0.symm
    rw [show Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) = U from rfl, hU, mul_zero] at this
    rw [hU, mul_zero]
    exact this
  · rw [← div_le_iff₀ hpos]
    exact le_csInf ⟨γ₁, hγ₁⟩ fun γ' hγ' => (div_le_iff₀ hpos).2 (hγ'.2 t₀ ht₀ u hu hu2).2

/-- Helper (l12:thm:boundedreal): the derivative of the quadratic form `x(t)ᵀ P x(t)` for a
symmetric `P` is `2 x(t)ᵀ P x'(t)`. -/
theorem hasDerivAt_dotProduct_mulVec_self {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hPt : Pᵀ = P) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (2 * (x t ⬝ᵥ (P *ᵥ x'))) t := by
  have hPx : HasDerivAt (fun s => P *ᵥ x s) (P *ᵥ x') t := by
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hx j).const_mul (P i j)
  have h : HasDerivAt (fun s => ∑ i, x s i * (P *ᵥ x s) i)
      (∑ i, (x' i * (P *ᵥ x t) i + x t i * (P *ᵥ x') i)) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hx i).mul (hasDerivAt_pi.1 hPx i)
  have hsym : x' ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ x') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  have hd : x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x') = 2 * (x t ⬝ᵥ (P *ᵥ x')) := by
    rw [hsym]; ring
  rw [← hd]
  simpa only [dotProduct, Finset.sum_add_distrib] using h

/-- Helper (l12:thm:boundedreal): the pointwise dissipation inequality
`2 xᵀP(Ax + Bu) ≤ -|Cx|² + γ²|u|²` implied by the bounded-real matrix inequality. -/
theorem boundedReal_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤ -((C *ᵥ x) ⬝ᵥ (C *ᵥ x)) + γ ^ 2 * (u ⬝ᵥ u) := by
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.1
  set v := Bᵀ *ᵥ (P *ᵥ x)
  have e1 : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) :=
    calc x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (A *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by rw [hPt]
      _ = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
          rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have e2 : x ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ x)) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have e3 : x ⬝ᵥ (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x)))) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hPt]
  have e4 : x ⬝ᵥ (P *ᵥ (B *ᵥ u)) = v ⬝ᵥ u := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hPt]
  have hM : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))) *ᵥ x =
      -(Aᵀ *ᵥ (P *ᵥ x) + P *ᵥ (A *ᵥ x) + Cᵀ *ᵥ (C *ᵥ x) +
        (γ ^ 2)⁻¹ • (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x))))) := by
    simp only [neg_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h0 := hineq.dotProduct_mulVec_nonneg x
  rw [star_trivial, hM, dotProduct_neg, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, e1, e2, e3] at h0
  have hvu : 2 * (v ⬝ᵥ u) ≤ (γ ^ 2)⁻¹ * (v ⬝ᵥ v) + γ ^ 2 * (u ⬝ᵥ u) := by
    have hg : 0 < γ ^ 2 := pow_pos hγ 2
    have hg1 : (γ ^ 2)⁻¹ * γ ^ 2 = 1 := inv_mul_cancel₀ hg.ne'
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have key : (γ ^ 2)⁻¹ * (v i - γ ^ 2 * u i) ^ 2 =
        (γ ^ 2)⁻¹ * (v i * v i) + γ ^ 2 * (u i * u i) - 2 * (v i * u i) := by
      linear_combination (-2 * u i * v i + γ ^ 2 * u i ^ 2) * hg1
    nlinarith [mul_nonneg (inv_nonneg.2 hg.le) (sq_nonneg (v i - γ ^ 2 * u i))]
  rw [mulVec_add, dotProduct_add, e4]
  linarith

/-- Helper (l12:thm:boundedreal): `v ⬝ v ≤ k ‖v‖²` in the sup norm. -/
theorem dotProduct_self_le_card_mul_sq {k : ℕ} (v : Fin k → ℝ) : v ⬝ᵥ v ≤ k * ‖v‖ ^ 2 := by
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin k, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm v i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
    _ = k * ‖v‖ ^ 2 := by simp

/-- Helper (l12:thm:boundedreal): `‖v‖² ≤ v ⬝ v` (sup norm below the Euclidean norm). -/
theorem sq_norm_le_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) (norm_le_sqrt_dotProduct_self v) 2
    _ = v ⬝ᵥ v := Real.sq_sqrt h0

/-- `l12:thm:boundedreal` For `ẋ = Ax + Bu`, `y = Cx`, `γ > 0`, and `P = Pᵀ ≥ 0` with
`AᵀP + PA + CᵀC + γ⁻²PBBᵀP ≤ 0`: for every `x(t₀) = x₀`, every input and every `T ≥ t₀`,
`∫_{t₀}^T ‖y‖₂² ≤ γ²∫_{t₀}^T ‖u‖₂² + x₀ᵀPx₀`; in particular the zero-state response has
`‖y‖_{L₂} ≤ γ‖u‖_{L₂}`: the `L₂` gain is at most `γ`.
DECISION: inputs piecewise continuous on `[t₀, ∞)`, `x` any solution on `[t₀, ∞)`; `≤ 0` is
`(-·).PosSemidef` (approved `conv-negdef`). -/
private theorem isL2GainBound_of_boundedReal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef) :
    (∀ (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → x t₀ = x₀ →
      ∀ T : ℝ, t₀ ≤ T →
        (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
          γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ := by
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.1
  have part1 : ∀ (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → x t₀ = x₀ →
      ∀ T : ℝ, t₀ ≤ T →
        (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
          γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀) := by
    intro t₀ x₀ u x hu hx hx0 T hT
    obtain ⟨hxc, S, hSfin, hder⟩ := hx
    have hpwc : IsPiecewiseContinuousOn (Set.Icc t₀ T) (fun t => (x t, u t)) :=
      ((isPiecewiseContinuousOn_of_continuousOn hxc).prodMk hu).mono Set.Icc_subset_Ici_self
    have hf'int : IntervalIntegrable
        (fun t => 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ u t)))) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => 2 * (q.1 ⬝ᵥ (P *ᵥ (A *ᵥ q.1 + B *ᵥ q.2))))
        (by fun_prop)
    have hyint : IntervalIntegrable (fun t => (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => (C *ᵥ q.1) ⬝ᵥ (C *ᵥ q.1)) (by fun_prop)
    have huint : IntervalIntegrable (fun t => u t ⬝ᵥ u t) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => q.2 ⬝ᵥ q.2) (by fun_prop)
    have hVc : ContinuousOn (fun t => x t ⬝ᵥ (P *ᵥ x t)) (Set.Icc t₀ T) :=
      (show Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P *ᵥ v) by fun_prop).comp_continuousOn
        (hxc.mono Set.Icc_subset_Ici_self)
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => x t ⬝ᵥ (P *ᵥ x t))
      (fun t => 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ u t)))) hT (hSfin t₀ T).countable hVc
      (fun t ht => hasDerivAt_dotProduct_mulVec_self P hPt
        ((hder t (Set.mem_Ici.2 ht.1.1.le)
          (fun h => ht.2 ⟨h, Set.Ioo_subset_Icc_self ht.1⟩)).hasDerivAt
          (Ici_mem_nhds ht.1.1))) hf'int
    have hmono := intervalIntegral.integral_mono_on hT hf'int
      ((huint.const_mul (γ ^ 2)).sub hyint)
      (fun t _ => boundedReal_pointwise A B C γ hγ P hP hineq (x t) (u t)
        |>.trans_eq (by ring))
    rw [intervalIntegral.integral_sub (huint.const_mul _) hyint, hFTC,
      intervalIntegral.integral_const_mul] at hmono
    have hVT := hP.dotProduct_mulVec_nonneg (x T)
    rw [star_trivial] at hVT
    simp only [hx0] at hmono
    linarith
  refine ⟨part1, fun t₀ _ u hu huL2 => ?_⟩
  have hcA : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcC : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => C) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcD : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => (0 : Matrix (Fin p) (Fin m) ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici (fun _ => A)
    (fun _ => B) u hcA hcB hu t₀ Set.self_mem_Ici 0
  dsimp only at hvc
  obtain ⟨x, hxs, hx0⟩ : ∃ x : ℝ → Fin n → ℝ,
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x ∧ x t₀ = 0 :=
    ⟨_, by simpa only [Set.inter_self] using hvc.1.1, hvc.1.2⟩
  set y := ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) t₀ u with hydef
  have hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t := by
    intro t ht
    have h := (ltvZeroStateOutput_eq (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) t₀
      hcA hcB hcC hcD u hu x hxs hx0).2 t ht
    simp only [zero_mulVec, add_zero] at h
    rw [hydef]
    unfold ltvZeroStateOutput
    simp only [zero_mulVec, add_zero]
    exact h.symm
  have hyc : ContinuousOn y (Set.Ici t₀) :=
    ((show Continuous fun v : Fin n → ℝ => C *ᵥ v by fun_prop).comp_continuousOn hxs.1).congr
      fun t ht => hy t ht
  have hyyc : ContinuousOn (fun t => y t ⬝ᵥ y t) (Set.Ici t₀) :=
    (show Continuous fun v : Fin p → ℝ => v ⬝ᵥ v by fun_prop).comp_continuousOn hyc
  -- `u ⬝ u` is integrable on `(t₀, ∞)`
  have huu : IntegrableOn (fun t => u t ⬝ᵥ u t) (Set.Ioi t₀) := by
    have h2 := (memLp_two_iff_integrable_sq_norm huL2.aestronglyMeasurable).1 huL2
    refine (h2.const_mul (m : ℝ)).mono'
      ((show Continuous fun v : Fin m → ℝ => v ⬝ᵥ v by fun_prop).comp_aestronglyMeasurable
        huL2.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    have h0 : 0 ≤ u t ⬝ᵥ u t := Finset.sum_nonneg fun i _ => mul_self_nonneg (u t i)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact dotProduct_self_le_card_mul_sq (u t)
  -- the partial bound
  have hpart : ∀ T, t₀ ≤ T → (∫ t in t₀..T, y t ⬝ᵥ y t) ≤
      γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t := by
    intro T hT
    have h1 := part1 t₀ 0 u x hu hxs hx0 T hT
    rw [mulVec_zero, dotProduct_zero, add_zero] at h1
    have hcongr : (∫ t in t₀..T, y t ⬝ᵥ y t) = ∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        rw [hy t ht.1]
    have h2 : (∫ t in t₀..T, u t ⬝ᵥ u t) ≤ ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set huu
        ((ae_restrict_mem measurableSet_Ioi).mono fun t _ =>
          Finset.sum_nonneg fun i _ => mul_self_nonneg (u t i))
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    rw [hcongr]
    exact h1.trans (by gcongr)
  have hyy : IntegrableOn (fun t => y t ⬝ᵥ y t) (Set.Ioi t₀) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) t₀ (b := id)
      (fun T => ((hyyc.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have hn : ∀ t ∈ Set.uIcc t₀ T, ‖y t ⬝ᵥ y t‖ = y t ⬝ᵥ y t := fun t _ =>
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (y t i))
    rw [id_eq, intervalIntegral.integral_congr hn]
    exact hpart T hT
  have hlim : (∫ t in Set.Ioi t₀, y t ⬝ᵥ y t) ≤ γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi t₀ hyy tendsto_id)
      (by filter_upwards [eventually_ge_atTop t₀] with T hT using hpart T hT)
  have hmeas : AEStronglyMeasurable y (volume.restrict (Set.Ioi t₀)) :=
    (hyc.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 (hyy.mono'
    ((show Continuous fun v : Fin p → ℝ => ‖v‖ ^ 2 by fun_prop).comp_aestronglyMeasurable hmeas)
    (Eventually.of_forall fun t => ?_)), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_norm_le_dotProduct_self (y t)
  calc Real.sqrt (∫ t in Set.Ioi t₀, y t ⬝ᵥ y t)
      ≤ Real.sqrt (γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) := Real.sqrt_le_sqrt hlim
    _ = γ * Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) := by
      rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]

/-- `l12:lem:causal` If a system is uniformly BIBO stable with gain `η`, then for any input `u` and
any `T ≥ t₀`, `sup_{t₀ ≤ t ≤ T} ‖y(t)‖ ≤ η sup_{t₀ ≤ t ≤ T} ‖u(t)‖` for the zero-state response.
DECISION: `η` is any gain bound in the norms `Nu`, `Ny` (the least one is one, and the claim is
monotone in `η`); `t₀ ≥ 0`, inputs piecewise continuous on `[t₀, ∞)`, coefficients on `[0, ∞)`; the
right-hand supremum as a bound `U`. -/
private theorem ltvZeroStateOutput_truncation (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (Nu : (Fin m → ℝ) → ℝ) (Ny : (Fin p → ℝ) → ℝ) (hNu : IsNorm Nu) (hNy : IsNorm Ny) (η : ℝ)
    (hη : IsUniformBIBOGainBound A B C D Nu Ny η) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (T : ℝ) (hT : t₀ ≤ T) (U : ℝ)
    (hU : ∀ t ∈ Set.Icc t₀ T, Nu (u t) ≤ U) :
    ∀ t ∈ Set.Icc t₀ T, Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * U := by
  have _ := hA; have _ := hB; have _ := hC; have _ := hD; have _ := hNy
  intro t ht
  set v : ℝ → Fin m → ℝ := fun s => if s ≤ T then u s else 0
  have hU0 : 0 ≤ U := (hNu.1 _).trans (hU t₀ ⟨le_rfl, hT⟩)
  have hbd : ∀ s, t₀ ≤ s → Nu (v s) ≤ U := fun s hs => by
    by_cases hsT : s ≤ T
    · simp only [v, hsT, ↓reduceIte]; exact hU s ⟨hs, hsT⟩
    · simp only [v, hsT, ↓reduceIte]; rw [(hNu.2.1 0).2 rfl]; exact hU0
  have h1 := hη t₀ ht₀ v (hu.ite_le T 0) U hbd t ht.1
  have heq : ltvZeroStateOutput A B C D t₀ v t = ltvZeroStateOutput A B C D t₀ u t := by
    unfold ltvZeroStateOutput
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      simp [v, hs.2.trans ht.2]
    · simp [v, ht.2]
  rwa [heq] at h1

/-- `l12:thm:smallgain` Let `𝒢₁` (`D₁ = 0`) and `𝒢₂` be uniformly BIBO stable with gains `η₁`,
`η₂` measured consistently (one norm `N₁` for `r₁`, `e₁`, `y₂`, one norm `N₂` for `r₂`, `e₂`, `y₁`),
connected in feedback, `e₁ = r₁ + y₂`, `e₂ = r₂ + y₁`. If `η₁η₂ < 1`, the interconnection is
uniformly BIBO stable from `(r₁, r₂)` to `(e₁, e₂)`, and hence to `(y₁, y₂)`, with
`‖e₁‖_∞ ≤ (‖r₁‖_∞ + η₂‖r₂‖_∞)/(1 - η₁η₂)` and `‖e₂‖_∞ ≤ (‖r₂‖_∞ + η₁‖r₁‖_∞)/(1 - η₁η₂)`.
DECISION: the loop is the pair of zero-state relations `e₁ = r₁ + 𝒢₂e₂`, `e₂ = r₂ + 𝒢₁e₁` on
`[t₀, ∞)`, `t₀ ≥ 0`, for piecewise continuous loop signals (well-posedness is prose, §12.7); gains
as gain bounds; `‖r_i‖_∞` as bounds `R_i`; "hence to `(y₁, y₂)`" is `‖y₁‖ ≤ η₁·(bound on e₁)`,
`‖y₂‖ ≤ η₂·(bound on e₂)`.
DECISION: the loop is the state-space interconnection with `D₁ = 0`; the closed-loop signals are
assumed to exist (the implicit reading of the book). -/
private theorem small_gain {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : (Fin m₁ → ℝ) → ℝ) (N₂ : (Fin m₂ → ℝ) → ℝ) (hN₁ : IsNorm N₁) (hN₂ : IsNorm N₂)
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) r₁ → IsPiecewiseContinuousOn (Set.Ici t₀) r₂ →
      IsPiecewiseContinuousOn (Set.Ici t₀) e₁ → IsPiecewiseContinuousOn (Set.Ici t₀) e₂ →
      (∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) →
      (∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) →
      ∀ R₁ R₂ : ℝ, (∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) → (∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) →
      ∀ t, t₀ ≤ t →
        N₁ (e₁ t) ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) ∧
        N₂ (e₂ t) ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) ∧
        N₂ (ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) ≤
          η₁ * ((R₁ + η₂ * R₂) / (1 - η₁ * η₂)) ∧
        N₁ (ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) ≤ η₂ * ((R₂ + η₁ * R₁) / (1 - η₁ * η₂)) := by
  intro t₀ ht₀ r₁ e₁ r₂ e₂ _ _ he₁ he₂ hl₁ hl₂ R₁ R₂ hR₁ hR₂ t ht
  have hη₁ := h₁.nonneg hN₁ hN₂
  have hη₂ := h₂.nonneg hN₂ hN₁
  have hsub : Set.Icc t₀ t ⊆ Set.Ici t₀ := fun s hs => hs.1
  obtain ⟨K₁, hK₁⟩ := (IsNorm.exists_bound_of_pwc hN₁) he₁ hsub
  obtain ⟨K₂, hK₂⟩ := (IsNorm.exists_bound_of_pwc hN₂) he₂ hsub
  have hne : (Set.Icc t₀ t).Nonempty := ⟨t₀, le_rfl, ht⟩
  set a := sSup ((fun s => N₁ (e₁ s)) '' Set.Icc t₀ t)
  set b := sSup ((fun s => N₂ (e₂ s)) '' Set.Icc t₀ t)
  have ha : ∀ s ∈ Set.Icc t₀ t, N₁ (e₁ s) ≤ a := fun s hs =>
    le_csSup ⟨K₁, by rintro _ ⟨s, hs, rfl⟩; exact hK₁ s hs⟩ ⟨s, hs, rfl⟩
  have hb : ∀ s ∈ Set.Icc t₀ t, N₂ (e₂ s) ≤ b := fun s hs =>
    le_csSup ⟨K₂, by rintro _ ⟨s, hs, rfl⟩; exact hK₂ s hs⟩ ⟨s, hs, rfl⟩
  have hy₂ := ltvZeroStateOutput_truncation A₂ B₂ C₂ D₂ hA₂ hB₂ hC₂ hD₂ N₂ N₁ hN₂ hN₁ η₂ h₂
    t₀ ht₀ e₂ he₂ t ht b hb
  have hy₁ := ltvZeroStateOutput_truncation A₁ B₁ C₁ (fun _ => 0) hA₁ hB₁ hC₁
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) N₁ N₂ hN₁ hN₂ η₁ h₁
    t₀ ht₀ e₁ he₁ t ht a ha
  have hab : a ≤ R₁ + η₂ * b := csSup_le (hne.image _) (by
    rintro _ ⟨s, hs, rfl⟩
    change N₁ (e₁ s) ≤ _
    rw [hl₁ s hs.1]
    exact (hN₁.2.2.2 _ _).trans (add_le_add (hR₁ s hs.1) (hy₂ s hs)))
  have hba : b ≤ R₂ + η₁ * a := csSup_le (hne.image _) (by
    rintro _ ⟨s, hs, rfl⟩
    change N₂ (e₂ s) ≤ _
    rw [hl₂ s hs.1]
    exact (hN₂.2.2.2 _ _).trans (add_le_add (hR₂ s hs.1) (hy₁ s hs)))
  have hpos : 0 < 1 - η₁ * η₂ := by linarith
  have ha' : a ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) := by
    rw [le_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hba hη₂]
  have hb' : b ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) := by
    rw [le_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hab hη₁]
  have htt : t ∈ Set.Icc t₀ t := ⟨ht, le_rfl⟩
  exact ⟨(ha t htt).trans ha', (hb t htt).trans hb',
    (hy₁ t htt).trans (mul_le_mul_of_nonneg_left ha' hη₁),
    (hy₂ t htt).trans (mul_le_mul_of_nonneg_left hb' hη₂)⟩

/-- `l12:cor:smallgainrobust` If `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES) and `‖F(t)‖₂ ≤ β` with
`β < μ/M`, then `ẋ = (A(t) + F(t))x + r` is uniformly BIBO stable from `r` to `x` with gain at most
`(M/μ)/(1 - βM/μ)`.
DECISION: UES as its transition-matrix bound, `μ > 0`; `A`, `F` piecewise continuous on `[0, ∞)`,
`‖F(t)‖₂ ≤ β` for `t ≥ 0`; the system from `r` to `x` is `B = C = I`, `D = 0`; the gain in the
`2`-norm. -/
private theorem isBIBOStable_feedback_of_small_gain (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ β : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hFβ : ∀ t : ℝ, 0 ≤ t → matNorm2 (F t) ≤ β) (hβ : β < μ / M) :
    IsUniformlyBIBOStable (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) ∧
    IsUniformBIBOGainBound (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) (fun v => √(v ⬝ᵥ v))
      (fun v => √(v ⬝ᵥ v)) ((M / μ) / (1 - β * M / μ)) := by
  have hM0 : 0 ≤ M := by
    have := hΦ 0 0 le_rfl le_rfl
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    exact (matNorm2_nonneg _).trans this
  have hβ0 : 0 ≤ β := (matNorm2_nonneg _).trans (hFβ 0 le_rfl)
  have hk : β * M / μ < 1 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_lt_one hμ]
      have := (lt_div_iff₀ h).1 hβ
      linarith
  have hk' : 0 < 1 - β * M / μ := by linarith
  set g := (M / μ) / (1 - β * M / μ) with hg
  have hg0 : 0 ≤ g := div_nonneg (div_nonneg hM0 hμ.le) hk'.le
  have hAF : IsPiecewiseContinuousOn (Set.Ici 0) (fun t => A t + F t) :=
    (hA.prodMk hF).comp (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      q.1 + q.2) (by fun_prop)
  have hI : IsPiecewiseContinuousOn (Set.Ici (0:ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hgain : IsUniformBIBOGainBound (fun t => A t + F t)
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => 0) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) g := by
    intro t₀ ht₀ r hr R hR t ht
    have hsub : Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.2 ht₀
    have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans (hR t₀ le_rfl)
    -- the closed-loop zero-state solution
    have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici (fun t => A t + F t)
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) r (hAF.mono hsub) (hI.mono hsub) hr t₀
      Set.self_mem_Ici 0
    dsimp only at hvc
    obtain ⟨⟨hxs, hx0⟩, -⟩ := hvc
    rw [Set.inter_self] at hxs
    set x : ℝ → Fin n → ℝ := fun t =>
      stm (fun t => A t + F t) t t₀ *ᵥ 0 +
        ∫ τ in t₀..t, stm (fun t => A t + F t) t τ *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ r τ)
      with hxdef
    have hy : ∀ s, ltvZeroStateOutput (fun t => A t + F t) (fun _ => 1) (fun _ => 1) (fun _ => 0)
        t₀ r s = x s := fun s => by
      simp only [ltvZeroStateOutput, ltvImpulseResponse, hxdef, mulVec_zero, zero_add,
        zero_mulVec, add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
    rw [hy]
    -- x solves ẋ = Ax + (Fx + r)
    set w : ℝ → Fin n → ℝ := fun τ => F τ *ᵥ x τ + r τ with hwdef
    have hw : IsPiecewiseContinuousOn (Set.Ici t₀) w :=
      ((hF.mono hsub).prodMk ((isPiecewiseContinuousOn_of_continuousOn hxs.1).prodMk hr)).comp
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
          q.1 *ᵥ q.2.1 + q.2.2) (by fun_prop)
    have hxA : IsLTVForcedSolutionOn (Set.Ici t₀ ∩ Set.Ici t₀) A
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) w x := by
      rw [Set.inter_self]
      obtain ⟨hc, S, hS, hd⟩ := hxs
      refine ⟨hc, S, hS, fun s hs hsS => (hd s hs hsS).congr_deriv ?_⟩
      simp only [hwdef, Matrix.add_mulVec, Matrix.one_mulVec]
      abel
    have hvcA := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) w (hA.mono hsub) (hI.mono hsub) hw t₀
      Set.self_mem_Ici 0
    dsimp only at hvcA
    have hxeq := fun s (hs : t₀ ≤ s) => hvcA.2 x hxA hx0 s hs hs
    -- maximum of ‖x‖ on [t₀, t]
    have hcont : ContinuousOn (fun s => √(x s ⬝ᵥ x s)) (Set.Icc t₀ t) :=
      (by fun_prop : Continuous fun v : Fin n → ℝ => √(v ⬝ᵥ v)).comp_continuousOn
        (hxs.1.mono Set.Icc_subset_Ici_self)
    obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 ht) hcont
    set S := √(x s ⬝ᵥ x s) with hSdef
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hbound : S ≤ M / μ * (β * S + R) := by
      nth_rewrite 1 [hSdef]
      rw [hxeq s hs.1, mulVec_zero, zero_add]
      have hK : 0 ≤ M * (β * S + R) := mul_nonneg hM0 (by positivity)
      refine (sqrt_intervalIntegral_le hs.1
        (h := fun τ => M * (β * S + R) * Real.exp (-μ * (s - τ))) (fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          M * (β * S + R) * Real.exp (-μ * (s - τ))).intervalIntegrable _ _)).trans ?_
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1
        have he := (Real.exp_pos (-μ * (s - τ))).le
        have hxτ : √(x τ ⬝ᵥ x τ) ≤ S := hsmax ⟨hτ.1, hτ.2.trans hs.2⟩
        rw [Matrix.one_mulVec]
        calc √((stm A s τ *ᵥ w τ) ⬝ᵥ (stm A s τ *ᵥ w τ))
            ≤ matNorm2 (stm A s τ) * √(w τ ⬝ᵥ w τ) := sqrt_mulVec_le_matNorm2 _ _
          _ ≤ (M * Real.exp (-μ * (s - τ))) * (β * S + R) := by
              refine mul_le_mul (hΦ s τ hτ0 hτ.2) ((sqrt_dotProduct_add_le _ _).trans
                (add_le_add ((sqrt_mulVec_le_matNorm2 _ _).trans
                  (mul_le_mul (hFβ τ hτ0) hxτ (Real.sqrt_nonneg _) hβ0))
                  (hR τ hτ.1))) (Real.sqrt_nonneg _) (mul_nonneg hM0 he)
          _ = M * (β * S + R) * Real.exp (-μ * (s - τ)) := by ring
      · exact (integral_exp_le hK hμ hs.1).trans (le_of_eq (by ring))
    have hSg : S ≤ g * R := by
      rw [hg, div_mul_eq_mul_div, le_div_iff₀ hk']
      have : M / μ * (β * S + R) = β * M / μ * S + M / μ * R := by ring
      nlinarith
    exact (hsmax ⟨ht, le_rfl⟩).trans hSg
  refine ⟨⟨g * Real.sqrt n, fun t₀ ht₀ r hr R hR t ht => ?_⟩, hgain⟩
  have hR' : ∀ s, t₀ ≤ s → √(r s ⬝ᵥ r s) ≤ Real.sqrt n * R := fun s hs =>
    (sqrt_dotProduct_self_le_sqrt_card_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hR s hs) (Real.sqrt_nonneg _))
  calc ‖ltvZeroStateOutput _ _ _ _ t₀ r t‖ ≤ √(ltvZeroStateOutput (fun t => A t + F t)
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ => 0) t₀ r t ⬝ᵥ ltvZeroStateOutput (fun t => A t + F t)
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ => 0) t₀ r t) := norm_le_sqrt_dotProduct_self _
    _ ≤ g * (Real.sqrt n * R) := hgain t₀ ht₀ r hr _ hR' t ht
    _ = g * Real.sqrt n * R := by ring

end S14

/-! ## The chapter 12 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- The gain of a uniformly BIBO stable system exists
/-- If `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is uniformly BIBO stable, its set of uniform BIBO
gain bounds (sup norms on inputs and outputs, `IsUniformBIBOGainBound`) has a least element: the
gain of the system exists.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 12.3. -/
@[blueprint "thm:exists-isLeast-isUniformBIBOGainBound"
  (title := "The gain of a uniformly BIBO stable system exists")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$. If the system $\dot x = A(t)x + B(t)u$,
    $y = C(t)x + D(t)u$ is uniformly BIBO stable (\cref{def:isUniformlyBIBOStable}), then the set
    of its uniform BIBO gain bounds for the maximum norm
    $\lVert v\rVert_\infty = \max_i \lvert v_i\rvert$ on inputs and on outputs
    (\cref{def:isUniformBIBOGainBound}) has a least element $g$: the \emph{gain} of the system
    exists.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~12.3.
  -/)
  (proof := /-- Let $S$ be the set of gain bounds; it is nonempty by assumption. Every
    $\eta \in S$ is nonnegative: the zero input from $t_0 = 0$, bounded by $M = 1$, has zero
    output, so $0 \le \eta$. Let $g = \inf S$. To see $g \in S$, take $t_0 \ge 0$, an input $u$
    piecewise continuous on $[t_0, \infty)$ with $\lVert u(t)\rVert_\infty \le M$ for $t \ge t_0$,
    and $t \ge t_0$. Then $M \ge \lVert u(t_0)\rVert_\infty \ge 0$. If $M = 0$, any $\eta \in S$
    gives $\lVert y(t)\rVert_\infty \le \eta \cdot 0 = g \cdot 0$. If $M > 0$, every $\eta \in S$
    satisfies $\lVert y(t)\rVert_\infty / M \le \eta$, so $\lVert y(t)\rVert_\infty / M \le g$,
    that is, $\lVert y(t)\rVert_\infty \le gM$. -/)]
theorem exists_isLeast_isUniformBIBOGainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsUniformlyBIBOStable A B C D) :
    ∃ g : ℝ, IsLeast {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η} g :=
  (exists_isLeast_uniformBIBOGainBound A B C D h).2

-- Uniform BIBO stability: the kernel criterion
/-- For `A`, `B`, `C`, `D` piecewise continuous on `[0, ∞)`, the system `ẋ = A(t)x + B(t)u`,
`y = C(t)x + D(t)u` is uniformly BIBO stable iff there are `β`, `d` with
`∫_{t₀}^t ‖H(t, τ)‖_∞ dτ ≤ β` for all `t ≥ t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d` for all `t ≥ 0`, where
`H` is the impulse response matrix `ltvImpulseResponse` and `‖·‖_∞` is `matNormInf`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.1. -/
@[blueprint "thm:isUniformlyBIBOStable-iff-exists-kernel-bound"
  (title := "BIBO stability criterion")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $H$ be the impulse response matrix of
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ (\cref{def:ltvImpulseResponse}). The system is
    uniformly BIBO stable (\cref{def:isUniformlyBIBOStable}) if and only if there are
    $\beta, d \in \mathbb{R}$ with
    \[
    \begin{aligned}
    &\int_{t_0}^t \lVert H(t, \tau)\rVert_\infty\,d\tau \le \beta
    \quad\text{for all } t \ge t_0 \ge 0 ,\\
    &\lVert D(t)\rVert_\infty \le d \quad\text{for all } t \ge 0 ,
    \end{aligned}
    \]
    where $\lVert\cdot\rVert_\infty$ is the maximum absolute row sum (\cref{def:matNormInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.1.
  -/)
  (proof := /-- ($\Leftarrow$) By \cref{thm:isUniformBIBOGainBound-of-kernel-bound}, $\beta + d$
    is a uniform BIBO gain bound.

    ($\Rightarrow$) Let $\eta$ be a uniform BIBO gain bound. \emph{The feedthrough.} For
    $t_0 \ge 0$ and $v$ with $\lVert v\rVert_\infty \le 1$, the constant input $u = v$ from $t_0$
    has $y(t_0) = D(t_0)v$, since the integral over $[t_0, t_0]$ vanishes; so
    $\lVert D(t_0)v\rVert_\infty \le \eta$, hence $\lVert D(t_0)\rVert_\infty \le \eta$, and
    $d = \eta$ works.

    \emph{The integral.} Fix $t_1 \ge t_0 \ge 0$ and a row $i$. For $\varepsilon > 0$ let
    $\varphi_\varepsilon(s) = \max\{-1, \min\{1, s/\varepsilon\}\}$ and apply the input
    $u_j(\tau) = \varphi_\varepsilon(h_{ij}(t_1, \tau))$ for $\tau \in [t_0, t_1)$, $u(\tau) = 0$
    for $\tau \ge t_1$. It is piecewise continuous, bounded by $1$, and vanishes at $t_1$. Since
    $s\,\varphi_\varepsilon(s) \ge \lvert s\rvert - \varepsilon/4$,
    \[
    \eta \ge y_i(t_1) \ge \int_{t_0}^{t_1}\sum_j \lvert h_{ij}(t_1, \tau)\rvert\,d\tau
    - \frac{m\varepsilon}{4}(t_1 - t_0) .
    \]
    Letting $\varepsilon \to 0$ and summing over the $p$ rows,
    $\int_{t_0}^{t_1}\lVert H(t_1, \tau)\rVert_\infty\,d\tau \le p\eta$, so $\beta = p\eta$
    works. -/)]
theorem isUniformlyBIBOStable_iff_exists_kernel_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D) :
    IsUniformlyBIBOStable A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) ∧
      ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d :=
  (isUniformlyBIBOStable_iff_kernel_bound A B C D hA hB hC hD).1

-- Uniform BIBO stability: the gain is at most β + d
/-- For `A`, `B`, `C`, `D` piecewise continuous on `[0, ∞)`, if `∫_{t₀}^t ‖H(t, τ)‖_∞ dτ ≤ β`
for all `t ≥ t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d` for all `t ≥ 0`, then `β + d` is a uniform BIBO gain
bound (sup norms on inputs and outputs): the gain is at most `β + d`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.1. -/
@[blueprint "thm:isUniformBIBOGainBound-of-kernel-bound"
  (title := "The BIBO gain is at most β + d")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $H$ be the impulse response matrix
    (\cref{def:ltvImpulseResponse}). Let $\beta, d \in \mathbb{R}$ with
    \[
    \int_{t_0}^t \lVert H(t, \tau)\rVert_\infty\,d\tau \le \beta
    \quad\text{for all } t \ge t_0 \ge 0 ,
    \qquad
    \lVert D(t)\rVert_\infty \le d \quad\text{for all } t \ge 0
    \]
    (\cref{def:matNormInf}). Then $\beta + d$ is a uniform BIBO gain bound of
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ for the maximum norm on inputs and outputs
    (\cref{def:isUniformBIBOGainBound}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.1.
  -/)
  (proof := /-- Let $t_0 \ge 0$ and let $u$ be piecewise continuous on $[t_0, \infty)$ with
    $\lVert u(t)\rVert_\infty \le M$ for $t \ge t_0$. For $t \ge t_0$ the zero-state output
    (\cref{def:ltvZeroStateOutput}) satisfies
    \[
    \lVert y(t)\rVert_\infty
    \le \int_{t_0}^t \lVert H(t, \tau)\rVert_\infty\,\lVert u(\tau)\rVert_\infty\,d\tau
    + \lVert D(t)\rVert_\infty\,\lVert u(t)\rVert_\infty
    \le (\beta + d)M ,
    \]
    since $\lVert Hv\rVert_\infty \le \lVert H\rVert_\infty\lVert v\rVert_\infty$. -/)]
theorem isUniformBIBOGainBound_of_kernel_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (β d : ℝ)
    (hβ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β)
    (hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) :
    IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) :=
  (isUniformlyBIBOStable_iff_kernel_bound A B C D hA hB hC hD).2 β d hβ hd

-- Uniform exponential stability implies uniform BIBO stability
/-- If `‖Φ(t, τ)‖_∞ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0` with `μ > 0` (uniform exponential
stability, in the form of `isUniformlyExponentiallyStableLTV_iff_exists_norm_stm_le`, whose
`‖stm A t τ‖` is the same number as `matNormInf (stm A t τ)`), and `‖B(t)‖_∞ ≤ b`,
`‖C(t)‖_∞ ≤ c`, `‖D(t)‖_∞ ≤ d` for `t ≥ 0`, then `cbM/μ + d` is a uniform BIBO gain bound; in
particular the system is uniformly BIBO stable. ControlLib's
`globallyExponentiallyStable_iff_decayingStateTransition` gives such a bound only for continuous
`A`, in the state norm.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.1. -/
@[blueprint "thm:isUniformBIBOGainBound-of-stm-exp-bound"
  (title := "Uniform exponential stability implies BIBO stability")
  (latexEnv := "lemma")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), let $\Phi$ be the state transition matrix of
    $\dot x = A(t)x$ (\cref{def:stm}), and let $M, \mu, b, c, d \in \mathbb{R}$ with $\mu > 0$.
    Suppose that, in the norm of \cref{def:matNormInf},
    \[
    \lVert\Phi(t, \tau)\rVert_\infty \le Me^{-\mu(t - \tau)} \quad (t \ge \tau \ge 0)
    \]
    (uniform exponential stability,
    \cref{thm:isUniformlyExponentiallyStableLTV-iff-exists-norm-stm-le}) and
    $\lVert B(t)\rVert_\infty \le b$, $\lVert C(t)\rVert_\infty \le c$,
    $\lVert D(t)\rVert_\infty \le d$ for all $t \ge 0$. Then $cbM/\mu + d$ is a uniform BIBO gain
    bound of $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ for the maximum norm on inputs and
    outputs (\cref{def:isUniformBIBOGainBound}); in particular the system is uniformly BIBO
    stable (\cref{def:isUniformlyBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.1.
  -/)
  (proof := /-- For $t \ge \tau \ge 0$,
    $\lVert H(t, \tau)\rVert_\infty \le \lVert C(t)\rVert_\infty\lVert\Phi(t,
    \tau)\rVert_\infty\lVert B(\tau)\rVert_\infty \le cbMe^{-\mu(t - \tau)}$
    (\cref{def:ltvImpulseResponse}). So for an input bounded by $U$ from $t_0 \ge 0$ and
    $t \ge t_0$,
    \[
    \lVert y(t)\rVert_\infty \le cbMU\int_{t_0}^t e^{-\mu(t - \tau)}\,d\tau + dU
    \le \Bigl(\frac{cbM}{\mu} + d\Bigr)U ,
    \]
    since $\int_{t_0}^t e^{-\mu(t - \tau)}\,d\tau = (1 - e^{-\mu(t - t_0)})/\mu \le 1/\mu$. -/)]
theorem isUniformBIBOGainBound_of_stm_exp_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (M μ b c d : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNormInf (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hb : ∀ t : ℝ, 0 ≤ t → matNormInf (B t) ≤ b) (hc : ∀ t : ℝ, 0 ≤ t → matNormInf (C t) ≤ c)
    (hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) :
    IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (c * b * M / μ + d) :=
  (isUniformlyBIBOStable_of_stm_exp_bound A B C D hA hB hC hD M μ b c d hμ hΦ hb hc hd).2

-- BIBO stability of LTI systems: absolute integrability of the impulse response
/-- `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable iff its impulse response is absolutely
integrable, `∫_0^∞ N(Ce^{At}B) dt < ∞`, for any norm `N` on `p × m` matrices.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.2. -/
@[blueprint "thm:isBIBOStable-iff-integrableOn-norm-impulse"
  (title := "BIBO stability of LTI systems")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, and let $N$ be any norm on
    $\mathbb{R}^{p\times m}$ (\cref{def:vectorNorm}). The system $\dot x = Ax + Bu$,
    $y = Cx + Du$ is BIBO stable (\cref{def:isBIBOStable}) if and only if its impulse response is
    absolutely integrable in $N$:
    \[
    t \mapsto N\bigl(Ce^{At}B\bigr) \text{ is integrable on } (0, \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.2.
  -/)
  (proof := /-- First for the norm $\lVert\cdot\rVert_\infty$ of \cref{def:matNormInf}. Write
    $h(t) = Ce^{At}B$. If $\lVert h\rVert_\infty$ is integrable on $(0, \infty)$, then for an
    input $u$ bounded by $M$ the zero-state output (\cref{def:forcedOutput}) is
    $y(t) = \int_0^t h(t - \tau)u(\tau)\,d\tau + Du(t)$, so
    $\lVert y(t)\rVert_\infty \le (\int_0^\infty\lVert h\rVert_\infty + \lVert D\rVert_\infty)M$
    and the system is BIBO stable. Conversely, let $\eta$ be a BIBO gain bound. For $t > 0$ and a
    row $i$, the saturated sign
    inputs of \cref{thm:isUniformlyBIBOStable-iff-exists-kernel-bound} (continuous, hence
    admissible, \cref{def:admissible}) give
    $\int_0^t\sum_j\lvert(Ce^{As}B)_{ij}\rvert\,ds \le \eta$; summing over the rows,
    $\int_0^t\lVert Ce^{As}B\rVert_\infty\,ds \le p\eta$ for every $t$. A continuous nonnegative
    function with bounded integrals over $[0, t]$ is integrable on $(0, \infty)$.

    For a general norm $N$: all norms on the finite-dimensional space $\mathbb{R}^{p\times m}$
    are equivalent, so $N \le c_1\lVert\cdot\rVert_\infty$ and $\lVert\cdot\rVert_\infty \le c_2N$
    for some constants, and both $t \mapsto N(Ce^{At}B)$ and
    $t \mapsto \lVert Ce^{At}B\rVert_\infty$ are continuous. Integrability of one therefore gives
    integrability of the other. -/)]
theorem isBIBOStable_iff_integrableOn_norm_impulse (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (N : VectorNorm ℝ (Matrix (Fin p) (Fin m) ℝ)) :
    IsBIBOStable A B C D ↔
      IntegrableOn (fun t => N (C * NormedSpace.exp ((t : ℝ) • A) * B)) (Set.Ioi 0) :=
  (isBIBOStable_iff_integrableOn_impulse A B C D).1 N (isNorm_vectorNorm N)

-- BIBO stability of LTI systems: the gain bound
/-- If `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable, then
`∫_0^∞ ‖Ce^{At}B‖_∞ dt + ‖D‖_∞` is a BIBO gain bound: `‖y‖_∞ ≤ (∫_0^∞ ‖h(t)‖_∞ dt + ‖D‖_∞)‖u‖_∞`
for every bounded input, with `‖·‖_∞` on matrices the `matNormInf`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.2. -/
@[blueprint "thm:isBIBOGainBound-of-isBIBOStable"
  (title := "The BIBO gain of an LTI system is at most ∫‖h‖ + ‖D‖")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$. If $\dot x = Ax + Bu$,
    $y = Cx + Du$ is BIBO stable (\cref{def:isBIBOStable}), then
    \[
    \int_0^\infty\bigl\lVert Ce^{At}B\bigr\rVert_\infty\,dt + \lVert D\rVert_\infty
    \]
    is a BIBO gain bound (\cref{def:isBIBOGainBound}), with $\lVert\cdot\rVert_\infty$ the
    maximum absolute row sum (\cref{def:matNormInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.2.
  -/)
  (proof := /-- By \cref{thm:isBIBOStable-iff-integrableOn-norm-impulse} (for the norm
    $\lVert\cdot\rVert_\infty$), $h(t) = Ce^{At}B$ has $\lVert h\rVert_\infty$ integrable on
    $(0, \infty)$. Let $u$ be admissible on every $[0, T]$ with $\lVert u(t)\rVert_\infty \le M$
    for $t \ge 0$. For $t \ge 0$ the zero-state output (\cref{def:forcedOutput}) is
    $y(t) = \int_0^t h(t - \tau)u(\tau)\,d\tau + Du(t)$, so
    \[
    \lVert y(t)\rVert_\infty \le M\int_0^t\lVert h(s)\rVert_\infty\,ds + \lVert D\rVert_\infty M
    \le \Bigl(\int_0^\infty\lVert h(s)\rVert_\infty\,ds + \lVert D\rVert_\infty\Bigr)M .
    \] -/)]
theorem isBIBOGainBound_of_isBIBOStable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hs : IsBIBOStable A B C D) :
    IsBIBOGainBound A B C D
      ((∫ t in Set.Ioi 0, matNormInf (C * NormedSpace.exp ((t : ℝ) • A) * B)) + matNormInf D) :=
  (isBIBOStable_iff_integrableOn_impulse A B C D).2 hs

-- The gain of a SISO system
/-- For `m = p = 1`, with scalar impulse response `h(t) = Ce^{At}B` and feedthrough `d = D`, the
gain of a BIBO stable LTI system (the least `IsBIBOGainBound`) is `∫_0^∞ |h(t)| dt + |d|`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.2. -/
@[blueprint "thm:isLeast-isBIBOGainBound-siso"
  (title := "The gain of a SISO system")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times 1}$,
    $C \in \mathbb{R}^{1\times n}$ and $D \in \mathbb{R}^{1\times 1}$, write
    $h(t) = Ce^{At}B$ and $d = D$ (as scalars), and suppose $\dot x = Ax + Bu$, $y = Cx + Du$ is
    BIBO stable (\cref{def:isBIBOStable}). Then the least BIBO gain bound
    (\cref{def:isBIBOGainBound}), the gain of the system, is
    \[
    \eta = \int_0^\infty\lvert h(t)\rvert\,dt + \lvert d\rvert .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.2.
  -/)
  (proof := /-- By \cref{thm:isBIBOGainBound-of-isBIBOStable}, $\eta$ is a gain bound, since for
    $1\times 1$ matrices $\lVert\cdot\rVert_\infty$ is the absolute value. For the reverse
    inequality let $\eta'$ be any gain bound and fix $t_1 > 0$. Inputs with $\lvert u\rvert \le 1$
    approximating $\operatorname{sign} h(t_1 - \tau)$ on $[0, t_1)$ and equal to
    $\operatorname{sign} d$ at $t_1$ give
    $\int_0^{t_1}\lvert h(s)\rvert\,ds + \lvert d\rvert \le \eta'$. Letting $t_1 \to \infty$,
    $\eta \le \eta'$. -/)]
theorem isLeast_isBIBOGainBound_siso (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D) :
    IsLeast {η | IsBIBOGainBound A B C D η}
      ((∫ t in Set.Ioi 0, |(C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0|) + |D 0 0|) :=
  (isLeast_bibo_gain_siso A B C D hs).1

-- The gain of a SISO system whose impulse response has one sign
/-- For `m = p = 1` and a BIBO stable LTI system whose impulse response `h(t) = Ce^{At}B` does not
change sign on `[0, ∞)` and whose feedthrough is `D = 0`, the gain (the least `IsBIBOGainBound`)
is `|∫_0^∞ h(t) dt|`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.2. -/
@[blueprint "thm:isLeast-isBIBOGainBound-siso-of-sign"
  (title := "The gain of a SISO system with a one-signed impulse response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times 1}$,
    $C \in \mathbb{R}^{1\times n}$ and $D \in \mathbb{R}^{1\times 1}$, write $h(t) = Ce^{At}B$
    (as a scalar), and suppose $\dot x = Ax + Bu$, $y = Cx + Du$ is BIBO stable
    (\cref{def:isBIBOStable}). If $h(t) \ge 0$ for all $t \ge 0$ or $h(t) \le 0$ for all
    $t \ge 0$, and $D = 0$, then the least BIBO gain bound (\cref{def:isBIBOGainBound}) is
    \[
    \eta = \Bigl\lvert\int_0^\infty h(t)\,dt\Bigr\rvert .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.2.
  -/)
  (proof := /-- By \cref{thm:isLeast-isBIBOGainBound-siso} the gain is
    $\int_0^\infty\lvert h\rvert + \lvert 0\rvert = \int_0^\infty\lvert h\rvert$. If $h \ge 0$ on
    $(0, \infty)$ this is $\int_0^\infty h = \lvert\int_0^\infty h\rvert$; if $h \le 0$ it is
    $-\int_0^\infty h = \lvert\int_0^\infty h\rvert$. -/)]
theorem isLeast_isBIBOGainBound_siso_of_sign (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D)
    (hsign : (∀ t : ℝ, 0 ≤ t → 0 ≤ (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0) ∨
      (∀ t : ℝ, 0 ≤ t → (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0 ≤ 0))
    (hD : D = 0) :
    IsLeast {η | IsBIBOGainBound A B C D η}
      |∫ t in Set.Ioi 0, (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0| :=
  ((isLeast_bibo_gain_siso A B C D hs).2 hsign hD).1

-- The unit step response of a SISO system tends to ∫ h
/-- For `m = p = 1` and a BIBO stable LTI system whose impulse response `h(t) = Ce^{At}B` does not
change sign on `[0, ∞)` and whose feedthrough is `D = 0`, the unit step response (the
`forcedOutput` from `x(0) = 0` for `u ≡ 1`) tends to `∫_0^∞ h(t) dt` as `t → ∞`. The sign
hypothesis is George's (the setting of the gain formula); the limit does not use it.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 12.2. -/
@[blueprint "thm:tendsto-forcedOutput-step-siso"
  (title := "The step response tends to the integral of the impulse response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times 1}$,
    $C \in \mathbb{R}^{1\times n}$ and $D \in \mathbb{R}^{1\times 1}$, write $h(t) = Ce^{At}B$
    (as a scalar), and suppose $\dot x = Ax + Bu$, $y = Cx + Du$ is BIBO stable
    (\cref{def:isBIBOStable}). If $h(t) \ge 0$ for all $t \ge 0$ or $h(t) \le 0$ for all
    $t \ge 0$, and $D = 0$, then the unit step response, the output $y(t)$ from $x(0) = 0$ under
    the input $u \equiv 1$ (\cref{def:forcedOutput}), satisfies
    \[
    \lim_{t \to \infty} y(t) = \int_0^\infty h(t)\,dt .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~12.2.
  -/)
  (proof := /-- By \cref{thm:isBIBOStable-iff-integrableOn-norm-impulse}, $\lvert h\rvert$ and
    hence $h$ is integrable on $(0, \infty)$. With $D = 0$ and $x(0) = 0$, for $t \ge 0$,
    $y(t) = \int_0^t h(t - \tau)\,d\tau = \int_0^t h(s)\,ds$, which tends to
    $\int_0^\infty h$ as $t \to \infty$. -/)]
theorem tendsto_forcedOutput_step_siso (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D)
    (hsign : (∀ t : ℝ, 0 ≤ t → 0 ≤ (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0) ∨
      (∀ t : ℝ, 0 ≤ t → (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0 ≤ 0))
    (hD : D = 0) :
    Tendsto (fun t => forcedOutput A B C D 0 (fun _ => ![1]) t 0) atTop
      (𝓝 (∫ t in Set.Ioi 0, (C * NormedSpace.exp ((t : ℝ) • A) * B) 0 0)) :=
  ((isLeast_bibo_gain_siso A B C D hs).2 hsign hD).2

end PartsA

/-! ## The chapter 12 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. Norms on inputs, outputs and loop signals are ControlLib's `VectorNorm` in place
of George's `IsNorm` hypotheses (discharged with `isNorm_vectorNorm`); for that reason Lemma 12.1
is restated here rather than tagged. The Schur part of Theorem 12.3 drops George's feedthrough
`D`, which it does not involve. -/

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- Hurwitz implies BIBO stable
/-- If `A` is Hurwitz, then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable (`IsBIBOStable`) for
every `B`, `C` and `D`. ControlLib has the ingredient `IsHurwitz.exists_norm_toEuclideanCLM_exp_le`
(the bound `‖e^{At}‖ ≤ Me^{-μt}`) but no BIBO notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.1. -/
@[blueprint "thm:isHurwitz-isBIBOStable"
  (title := "Hurwitz implies BIBO stable")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}). Then for every $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $D \in \mathbb{R}^{p\times m}$ the system
    \[
    \dot x = Ax + Bu, \qquad y = Cx + Du
    \]
    is BIBO stable (\cref{def:isBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.1.
  -/)
  (proof := /-- Since $A$ is Hurwitz, $\lVert e^{At}\rVert_2 \le Me^{-\mu t}$ for $t \ge 0$, with
    $M \ge 1$ and $\mu > 0$ (Proposition~10.1(iii)). As
    $\lVert N\rVert_\infty \le n^2\lVert N\rVert_2$ for $N \in \mathbb{R}^{n\times n}$
    (\cref{def:matNormInf}, \cref{def:matNorm2}) and the $\infty$-norm is submultiplicative,
    \[
    \lVert Ce^{At}B\rVert_\infty \le \lVert C\rVert_\infty\, n^2 M\, \lVert B\rVert_\infty\,
    e^{-\mu t} \qquad (t \ge 0) ,
    \]
    which is integrable on $(0, \infty)$. The system is then BIBO stable by the
    impulse-response criterion, Theorem~12.2. -/)]
theorem IsHurwitz.isBIBOStable {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsHurwitz A)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    IsBIBOStable A B C D :=
  (isBIBOStable_of_isHurwitz A).1 hA m p B C D

-- Asymptotic stability of ẋ = Ax implies BIBO stable
/-- If the origin of `ẋ = Ax` is asymptotically stable (`IsAsymptoticallyStable` on all of
`ℝⁿ`), then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable (`IsBIBOStable`) for every `B`, `C` and
`D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.1. -/
@[blueprint "thm:isBIBOStable-of-isAsymptoticallyStable"
  (title := "Asymptotic stability implies BIBO stable")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, and let the origin of $\dot x = Ax$ on
    $\mathbb{R}^n$ be asymptotically stable (\cref{def:isAsymptoticallyStable}). Then for every
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and
    $D \in \mathbb{R}^{p\times m}$ the system
    \[
    \dot x = Ax + Bu, \qquad y = Cx + Du
    \]
    is BIBO stable (\cref{def:isBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.1.
  -/)
  (proof := /-- Asymptotic stability of the origin of $\dot x = Ax$ makes $A$ Hurwitz
    (\cref{def:stability-isHurwitz}; Theorem~10.5), and
    \cref{thm:isHurwitz-isBIBOStable} applies. -/)]
theorem isBIBOStable_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsAsymptoticallyStable (fun x => A *ᵥ x) Set.univ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    IsBIBOStable A B C D :=
  (isBIBOStable_of_isHurwitz A).2 hA m p B C D

-- Discrete-time LTI BIBO stability: the summability criterion
/-- The constant-coefficient discrete-time system `x(t + 1) = Ax(t) + Bu(t)`,
`y(t) = Cx(t) + Du(t)` is uniformly BIBO stable (`IsUniformlyBIBOStableDT`) iff
`∑_{k ≥ 0} N(CA^kB)` converges, for any norm `N` on `p × m` matrices.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.3. -/
@[blueprint "thm:isUniformlyBIBOStableDT-const-iff-summable-vectorNorm"
  (title := "Discrete-time BIBO stability of LTI systems")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $D \in \mathbb{R}^{p\times m}$, and let $N$ be a norm on
    $\mathbb{R}^{p\times m}$ (\cref{def:vectorNorm}). The system
    \[
    x(t + 1) = Ax(t) + Bu(t), \qquad y(t) = Cx(t) + Du(t) \qquad (t \in \mathbb{Z})
    \]
    is uniformly BIBO stable (\cref{def:isUniformlyBIBOStableDT}) if and only if
    \[
    \sum_{k = 0}^\infty N(CA^kB) < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.3.
  -/)
  (proof := /-- For constant coefficients $\Phi_d(t, \tau + 1) = A^{t - \tau - 1}$
    (\cref{def:dtSTM}), so the impulse response is $H(t, \tau) = CA^{t - \tau - 1}B$
    (\cref{def:dtImpulseResponse}) and
    $\sum_{\tau = t_0}^{t - 1}\lVert H(t, \tau)\rVert_\infty
    = \sum_{k = 0}^{t - t_0 - 1}\lVert CA^kB\rVert_\infty$. By
    \cref{thm:isUniformlyBIBOStableDT-iff-kernel-bound} the system is uniformly BIBO stable
    exactly when these partial sums are bounded, that is, when
    $\sum_k\lVert CA^kB\rVert_\infty$ converges (the bound on $D$ holds with $d =
    \lVert D\rVert_\infty$). All norms on $\mathbb{R}^{p\times m}$ are equivalent,
    $c_1 N \le \lVert\cdot\rVert_\infty \le c_2 N$, so the series converges for $N$ exactly when
    it converges for $\lVert\cdot\rVert_\infty$. -/)]
theorem isUniformlyBIBOStableDT_const_iff_summable_vectorNorm (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) (N : VectorNorm ℝ (Matrix (Fin p) (Fin m) ℝ)) :
    IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      Summable (fun k : ℕ => N (C * A ^ k * B)) :=
  (isUniformlyBIBOStableDT_const_iff A B C D N (isNorm_vectorNorm N)).1

-- Schur implies a summable discrete-time impulse response
/-- If `A` is Schur (every eigenvalue in the open unit disk), then `∑_{k ≥ 0} N(CA^kB)` converges
for every `B`, `C` and every norm `N` on `p × m` matrices. ControlLib has the ingredient
`IsSchur.exists_norm_pow_le` (the bound `‖A^k‖ ≤ Mρ^k`, `ρ < 1`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.3. -/
@[blueprint "thm:isSchur-summable-vectorNorm-mul-pow-mul"
  (title := "Schur matrices give a summable impulse response")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur (\cref{def:stability-isSchur}),
    let $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $N$ be a norm on
    $\mathbb{R}^{p\times m}$ (\cref{def:vectorNorm}). Then
    \[
    \sum_{k = 0}^\infty N(CA^kB) < \infty .
    \]
    By \cref{thm:isUniformlyBIBOStableDT-const-iff-summable-vectorNorm}, the system
    $x(t + 1) = Ax(t) + Bu(t)$, $y(t) = Cx(t) + Du(t)$ is then uniformly BIBO stable for every
    $D$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.3.
  -/)
  (proof := /-- Every eigenvalue of $A$ lies in the open unit disk, so Theorem~10.7 gives
    $\lVert A^k\rVert_2 \le M\rho^k$ with $0 \le \rho < 1$. Then
    $\lVert CA^kB\rVert_\infty \le \lVert C\rVert_\infty\, n^2M\, \lVert B\rVert_\infty\,\rho^k$,
    a convergent geometric series, and the norm $N$ is bounded by a multiple of
    $\lVert\cdot\rVert_\infty$. -/)]
theorem IsSchur.summable_vectorNorm_mul_pow_mul {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : VectorNorm ℝ (Matrix (Fin p) (Fin m) ℝ)) :
    Summable (fun k : ℕ => N (C * A ^ k * B)) :=
  (isUniformlyBIBOStableDT_const_iff A B C 0 N (isNorm_vectorNorm N)).2 hA

-- Causality and truncation
/-- Let `η` be a uniform BIBO gain bound (`IsUniformBIBOGainBound`) of a piecewise continuous
time-varying system, for the norms `Nu` on inputs and `Ny` on outputs. If an input `u`, piecewise
continuous on `[t₀, ∞)`, has `Nu(u(t)) ≤ U` on `[t₀, T]`, the zero-state response
(`ltvZeroStateOutput`) has `Ny(y(t)) ≤ ηU` on `[t₀, T]`: only the input up to time `T` matters.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 12.1. -/
@[blueprint "thm:ltvZeroStateOutput-le-on-Icc"
  (title := "Causality and truncation")
  (latexEnv := "lemma")
  (statement := /-- Let $A, B, C, D$ be matrix functions of sizes $n\times n$, $n\times m$,
    $p\times n$, $p\times m$, piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), let $N_u$ be a norm on $\mathbb{R}^m$ and $N_y$ a norm
    on $\mathbb{R}^p$ (\cref{def:vectorNorm}), and let $\eta$ be a uniform BIBO gain bound of
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ for $N_u$ and $N_y$
    (\cref{def:isUniformBIBOGainBound}). Let $t_0 \ge 0$, let $u$ be piecewise continuous on
    $[t_0, \infty)$, let $T \ge t_0$, and let $U \in \mathbb{R}$ with $N_u(u(t)) \le U$ for all
    $t \in [t_0, T]$. Then the zero-state response $y$ from $t_0$
    (\cref{def:ltvZeroStateOutput}) satisfies
    \[
    N_y(y(t)) \le \eta\, U \qquad \text{for all } t \in [t_0, T] .
    \]
    Taking $U = \sup_{t_0 \le t \le T} N_u(u(t))$, this is
    $\sup_{t_0 \le t \le T} N_y(y(t)) \le \eta\sup_{t_0 \le t \le T} N_u(u(t))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~12.1.
  -/)
  (proof := /-- Let $u_T$ equal $u$ on $(-\infty, T]$ and $0$ afterward; it is piecewise
    continuous on $[t_0, \infty)$ and $N_u(u_T(t)) \le U$ for all $t \ge t_0$ (so $U \ge 0$). By
    the response formula $y(t) = \int_{t_0}^tH(t, \tau)u(\tau)\,d\tau + D(t)u(t)$, the responses
    to $u$ and to $u_T$ agree for $t \le T$. The gain bound applied to $u_T$ gives the claim. -/)]
theorem ltvZeroStateOutput_le_on_Icc (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (Nu : VectorNorm ℝ (Fin m → ℝ)) (Ny : VectorNorm ℝ (Fin p → ℝ)) (η : ℝ)
    (hη : IsUniformBIBOGainBound A B C D Nu Ny η) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (T : ℝ) (hT : t₀ ≤ T) (U : ℝ)
    (hU : ∀ t ∈ Set.Icc t₀ T, Nu (u t) ≤ U) :
    ∀ t ∈ Set.Icc t₀ T, Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * U :=
  ltvZeroStateOutput_truncation A B C D hA hB hC hD Nu Ny (isNorm_vectorNorm Nu)
    (isNorm_vectorNorm Ny) η hη t₀ ht₀ u hu T hT U hU

-- Small-gain theorem: the bound on e₁
/-- Small-gain theorem, bound on `e₁`. Let `𝒢₁` (no feedthrough) and `𝒢₂` be piecewise continuous
time-varying systems with uniform BIBO gain bounds `η₁` (from `N₁` to `N₂`) and `η₂` (from `N₂` to
`N₁`), `η₁η₂ < 1`, connected in feedback: `e₁ = r₁ + 𝒢₂e₂`, `e₂ = r₂ + 𝒢₁e₁` on `[t₀, ∞)`, the
loop signals piecewise continuous. If `N₁(r₁) ≤ R₁` and `N₂(r₂) ≤ R₂`, then
`N₁(e₁(t)) ≤ (R₁ + η₂R₂)/(1 - η₁η₂)`. ControlLib's `smallGain_internal_le` is the same
algebraic bound for Lipschitz maps on one space, without signals or causality.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.7. -/
@[blueprint "thm:small-gain-e1-le"
  (title := "Small-gain theorem: the bound on the first loop signal")
  (statement := /-- Let $\mathcal G_1$ be the system
    $\dot x_1 = A_1(t)x_1 + B_1(t)e_1$, $y_1 = C_1(t)x_1$, with $e_1(t) \in \mathbb{R}^{m_1}$,
    $y_1(t) \in \mathbb{R}^{m_2}$, and $\mathcal G_2$ the system
    $\dot x_2 = A_2(t)x_2 + B_2(t)e_2$, $y_2 = C_2(t)x_2 + D_2(t)e_2$, with
    $e_2(t) \in \mathbb{R}^{m_2}$, $y_2(t) \in \mathbb{R}^{m_1}$, all coefficients piecewise
    continuous on $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}). Let $N_1$ be a norm on
    $\mathbb{R}^{m_1}$ and $N_2$ a norm on $\mathbb{R}^{m_2}$ (\cref{def:vectorNorm}), let
    $\eta_1$ be a uniform BIBO gain bound of $\mathcal G_1$ for $N_1$ on inputs and $N_2$ on
    outputs, and $\eta_2$ one of $\mathcal G_2$ for $N_2$ on inputs and $N_1$ on outputs
    (\cref{def:isUniformBIBOGainBound}), with
    \[
    \eta_1\eta_2 < 1 .
    \]
    Let $t_0 \ge 0$, and let $r_1, e_1 : \mathbb{R} \to \mathbb{R}^{m_1}$ and
    $r_2, e_2 : \mathbb{R} \to \mathbb{R}^{m_2}$ be piecewise continuous on $[t_0, \infty)$ with
    \[
    e_1(t) = r_1(t) + y_2(t), \qquad e_2(t) = r_2(t) + y_1(t) \qquad (t \ge t_0),
    \]
    where $y_1$ is the zero-state response of $\mathcal G_1$ to $e_1$ and $y_2$ that of
    $\mathcal G_2$ to $e_2$, both from $t_0$ (\cref{def:ltvZeroStateOutput}). If
    $N_1(r_1(t)) \le R_1$ and $N_2(r_2(t)) \le R_2$ for all $t \ge t_0$, then
    \[
    N_1(e_1(t)) \le \frac{R_1 + \eta_2R_2}{1 - \eta_1\eta_2} \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.7.
  -/)
  (proof := /-- Gain bounds are nonnegative. Fix $t \ge t_0$ and let $a$ and $b$ be the suprema
    of $N_1(e_1)$ and $N_2(e_2)$ over $[t_0, t]$, finite because $e_1$, $e_2$ are piecewise
    continuous. On $[t_0, t]$, $e_1 = r_1 + y_2$ and \cref{thm:ltvZeroStateOutput-le-on-Icc}
    applied to $\mathcal G_2$ give $a \le R_1 + \eta_2 b$; likewise $b \le R_2 + \eta_1 a$.
    Substituting, $a \le R_1 + \eta_2R_2 + \eta_1\eta_2 a$, and since $\eta_1\eta_2 < 1$,
    $a \le (R_1 + \eta_2R_2)/(1 - \eta_1\eta_2)$. Finally $N_1(e_1(t)) \le a$. -/)]
theorem small_gain_e₁_le {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : VectorNorm ℝ (Fin m₁ → ℝ)) (N₂ : VectorNorm ℝ (Fin m₂ → ℝ))
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ)
    (hr₁ : IsPiecewiseContinuousOn (Set.Ici t₀) r₁) (hr₂ : IsPiecewiseContinuousOn (Set.Ici t₀) r₂)
    (he₁ : IsPiecewiseContinuousOn (Set.Ici t₀) e₁) (he₂ : IsPiecewiseContinuousOn (Set.Ici t₀) e₂)
    (hl₁ : ∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t)
    (hl₂ : ∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t)
    (R₁ R₂ : ℝ) (hR₁ : ∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) (hR₂ : ∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) :
    ∀ t, t₀ ≤ t → N₁ (e₁ t) ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) := fun t ht =>
  (small_gain A₁ B₁ C₁ A₂ B₂ C₂ D₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hD₂ N₁ N₂ (isNorm_vectorNorm N₁)
    (isNorm_vectorNorm N₂) η₁ η₂ h₁ h₂ hsmall t₀ ht₀ r₁ e₁ r₂ e₂ hr₁ hr₂ he₁ he₂ hl₁ hl₂ R₁ R₂
    hR₁ hR₂ t ht).1

-- Small-gain theorem: the bound on e₂
/-- Small-gain theorem, bound on `e₂`: under the hypotheses of `small_gain_e₁_le`,
`N₂(e₂(t)) ≤ (R₂ + η₁R₁)/(1 - η₁η₂)` for `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.7. -/
@[blueprint "thm:small-gain-e2-le"
  (title := "Small-gain theorem: the bound on the second loop signal")
  (statement := /-- Under the hypotheses of \cref{thm:small-gain-e1-le},
    \[
    N_2(e_2(t)) \le \frac{R_2 + \eta_1R_1}{1 - \eta_1\eta_2} \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.7.
  -/)
  (proof := /-- With $a$, $b$ the suprema of $N_1(e_1)$, $N_2(e_2)$ over $[t_0, t]$ as in
    \cref{thm:small-gain-e1-le}, $b \le R_2 + \eta_1 a \le R_2 + \eta_1R_1 + \eta_1\eta_2 b$, so
    $b \le (R_2 + \eta_1R_1)/(1 - \eta_1\eta_2)$, and $N_2(e_2(t)) \le b$. -/)]
theorem small_gain_e₂_le {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : VectorNorm ℝ (Fin m₁ → ℝ)) (N₂ : VectorNorm ℝ (Fin m₂ → ℝ))
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ)
    (hr₁ : IsPiecewiseContinuousOn (Set.Ici t₀) r₁) (hr₂ : IsPiecewiseContinuousOn (Set.Ici t₀) r₂)
    (he₁ : IsPiecewiseContinuousOn (Set.Ici t₀) e₁) (he₂ : IsPiecewiseContinuousOn (Set.Ici t₀) e₂)
    (hl₁ : ∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t)
    (hl₂ : ∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t)
    (R₁ R₂ : ℝ) (hR₁ : ∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) (hR₂ : ∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) :
    ∀ t, t₀ ≤ t → N₂ (e₂ t) ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) := fun t ht =>
  (small_gain A₁ B₁ C₁ A₂ B₂ C₂ D₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hD₂ N₁ N₂ (isNorm_vectorNorm N₁)
    (isNorm_vectorNorm N₂) η₁ η₂ h₁ h₂ hsmall t₀ ht₀ r₁ e₁ r₂ e₂ hr₁ hr₂ he₁ he₂ hl₁ hl₂ R₁ R₂
    hR₁ hR₂ t ht).2.1

-- Small-gain theorem: the bound on y₁
/-- Small-gain theorem, bound on the output `y₁ = 𝒢₁e₁`: under the hypotheses of
`small_gain_e₁_le`, `N₂(y₁(t)) ≤ η₁(R₁ + η₂R₂)/(1 - η₁η₂)` for `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.7. -/
@[blueprint "thm:small-gain-y1-le"
  (title := "Small-gain theorem: the bound on the first output")
  (statement := /-- Under the hypotheses of \cref{thm:small-gain-e1-le}, the zero-state
    response $y_1$ of $\mathcal G_1$ to $e_1$ from $t_0$ (\cref{def:ltvZeroStateOutput})
    satisfies
    \[
    N_2(y_1(t)) \le \eta_1\,\frac{R_1 + \eta_2R_2}{1 - \eta_1\eta_2}
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.7.
  -/)
  (proof := /-- With $a$ as in \cref{thm:small-gain-e1-le},
    \cref{thm:ltvZeroStateOutput-le-on-Icc} gives $N_2(y_1(t)) \le \eta_1 a$, and
    $a \le (R_1 + \eta_2R_2)/(1 - \eta_1\eta_2)$ with $\eta_1 \ge 0$. -/)]
theorem small_gain_y₁_le {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : VectorNorm ℝ (Fin m₁ → ℝ)) (N₂ : VectorNorm ℝ (Fin m₂ → ℝ))
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ)
    (hr₁ : IsPiecewiseContinuousOn (Set.Ici t₀) r₁) (hr₂ : IsPiecewiseContinuousOn (Set.Ici t₀) r₂)
    (he₁ : IsPiecewiseContinuousOn (Set.Ici t₀) e₁) (he₂ : IsPiecewiseContinuousOn (Set.Ici t₀) e₂)
    (hl₁ : ∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t)
    (hl₂ : ∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t)
    (R₁ R₂ : ℝ) (hR₁ : ∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) (hR₂ : ∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) :
    ∀ t, t₀ ≤ t → N₂ (ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) ≤
      η₁ * ((R₁ + η₂ * R₂) / (1 - η₁ * η₂)) := fun t ht =>
  (small_gain A₁ B₁ C₁ A₂ B₂ C₂ D₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hD₂ N₁ N₂ (isNorm_vectorNorm N₁)
    (isNorm_vectorNorm N₂) η₁ η₂ h₁ h₂ hsmall t₀ ht₀ r₁ e₁ r₂ e₂ hr₁ hr₂ he₁ he₂ hl₁ hl₂ R₁ R₂
    hR₁ hR₂ t ht).2.2.1

-- Small-gain theorem: the bound on y₂
/-- Small-gain theorem, bound on the output `y₂ = 𝒢₂e₂`: under the hypotheses of
`small_gain_e₁_le`, `N₁(y₂(t)) ≤ η₂(R₂ + η₁R₁)/(1 - η₁η₂)` for `t ≥ t₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.7. -/
@[blueprint "thm:small-gain-y2-le"
  (title := "Small-gain theorem: the bound on the second output")
  (statement := /-- Under the hypotheses of \cref{thm:small-gain-e1-le}, the zero-state
    response $y_2$ of $\mathcal G_2$ to $e_2$ from $t_0$ (\cref{def:ltvZeroStateOutput})
    satisfies
    \[
    N_1(y_2(t)) \le \eta_2\,\frac{R_2 + \eta_1R_1}{1 - \eta_1\eta_2}
    \qquad \text{for all } t \ge t_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.7.
  -/)
  (proof := /-- With $b$ as in \cref{thm:small-gain-e2-le},
    \cref{thm:ltvZeroStateOutput-le-on-Icc} gives $N_1(y_2(t)) \le \eta_2 b$, and
    $b \le (R_2 + \eta_1R_1)/(1 - \eta_1\eta_2)$ with $\eta_2 \ge 0$. -/)]
theorem small_gain_y₂_le {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : VectorNorm ℝ (Fin m₁ → ℝ)) (N₂ : VectorNorm ℝ (Fin m₂ → ℝ))
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ)
    (hr₁ : IsPiecewiseContinuousOn (Set.Ici t₀) r₁) (hr₂ : IsPiecewiseContinuousOn (Set.Ici t₀) r₂)
    (he₁ : IsPiecewiseContinuousOn (Set.Ici t₀) e₁) (he₂ : IsPiecewiseContinuousOn (Set.Ici t₀) e₂)
    (hl₁ : ∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t)
    (hl₂ : ∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t)
    (R₁ R₂ : ℝ) (hR₁ : ∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) (hR₂ : ∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) :
    ∀ t, t₀ ≤ t → N₁ (ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) ≤
      η₂ * ((R₂ + η₁ * R₁) / (1 - η₁ * η₂)) := fun t ht =>
  (small_gain A₁ B₁ C₁ A₂ B₂ C₂ D₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hD₂ N₁ N₂ (isNorm_vectorNorm N₁)
    (isNorm_vectorNorm N₂) η₁ η₂ h₁ h₂ hsmall t₀ ht₀ r₁ e₁ r₂ e₂ hr₁ hr₂ he₁ he₂ hl₁ hl₂ R₁ R₂
    hR₁ hR₂ t ht).2.2.2

-- Robustness by small gain: uniform BIBO stability
/-- If `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` for `0 ≤ τ ≤ t` (`stm`, `matNorm2`), `μ > 0`, and
`‖F(t)‖₂ ≤ β` for `t ≥ 0` with `β < μ/M`, then `ẋ = (A(t) + F(t))x + r`, `y = x` is uniformly BIBO
stable (`IsUniformlyBIBOStable`). ControlLib's
`ContinuousSystem.IsInfinitesimallyContractingOn.of_perturbation` covers only `M = 1`
(contraction in a log-norm).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.3. -/
@[blueprint "thm:isUniformlyBIBOStable-add-of-small-gain"
  (title := "Robustness by small gain: uniform BIBO stability")
  (latexEnv := "corollary")
  (statement := /-- Let $A, F : \mathbb{R} \to \mathbb{R}^{n\times n}$ be piecewise continuous on
    $[0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), let $\Phi$ be the state transition
    matrix of $\dot x = A(t)x$ (\cref{def:stm}), and let $M, \mu, \beta \in \mathbb{R}$ with
    $\mu > 0$,
    \[
    \lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)} \quad (0 \le \tau \le t),
    \qquad
    \lVert F(t)\rVert_2 \le \beta \quad (t \ge 0),
    \qquad
    \beta < \mu/M ,
    \]
    in the induced $2$-norm (\cref{def:matNorm2}). Then the system
    $\dot x = (A(t) + F(t))x + r$, $y = x$ is uniformly BIBO stable
    (\cref{def:isUniformlyBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.3.
  -/)
  (proof := /-- By \cref{thm:isUniformBIBOGainBound-add-of-small-gain}, $g = (M/\mu)/(1 - \beta
    M/\mu)$ is a gain bound in the Euclidean norm. Since
    $\lVert v\rVert_\infty \le \lVert v\rVert_2 \le \sqrt n\,\lVert v\rVert_\infty$, an input with
    $\lVert r(t)\rVert_\infty \le R$ has $\lVert r(t)\rVert_2 \le \sqrt n R$, so
    $\lVert x(t)\rVert_\infty \le g\sqrt n R$: the number $g\sqrt n$ is a uniform BIBO gain bound
    in the $\infty$-norm. -/)]
theorem isUniformlyBIBOStable_add_of_small_gain (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ β : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hFβ : ∀ t : ℝ, 0 ≤ t → matNorm2 (F t) ≤ β) (hβ : β < μ / M) :
    IsUniformlyBIBOStable (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) :=
  (isBIBOStable_feedback_of_small_gain A F hA hF M μ β hμ hΦ hFβ hβ).1

-- Robustness by small gain: the gain bound
/-- Under the hypotheses of `isUniformlyBIBOStable_add_of_small_gain`, `(M/μ)/(1 - βM/μ)` is a
uniform BIBO gain bound (`IsUniformBIBOGainBound`) of `ẋ = (A(t) + F(t))x + r`, `y = x` in the
Euclidean norm `√(vᵀv)` on inputs and outputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.3. -/
@[blueprint "thm:isUniformBIBOGainBound-add-of-small-gain"
  (title := "Robustness by small gain: the gain bound")
  (latexEnv := "corollary")
  (statement := /-- Under the hypotheses of \cref{thm:isUniformlyBIBOStable-add-of-small-gain},
    the number
    \[
    \frac{M/\mu}{1 - \beta M/\mu}
    \]
    is a uniform BIBO gain bound (\cref{def:isUniformBIBOGainBound}) of
    $\dot x = (A(t) + F(t))x + r$, $y = x$ for the Euclidean norm
    $\lVert v\rVert_2 = \sqrt{v^{\mathsf{T}} v}$ on inputs and on outputs.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.3.
  -/)
  (proof := /-- Taking $\tau = t = 0$ gives $M \ge 0$, and $\beta \ge 0$; so
    $k = \beta M/\mu < 1$. Fix $t_0 \ge 0$ and an input $r$, piecewise continuous on
    $[t_0, \infty)$, with $\lVert r(t)\rVert_2 \le R$ for $t \ge t_0$. The zero-state response is
    $x(t) = \int_{t_0}^t \Phi_{A + F}(t, \tau)r(\tau)\,d\tau$, the solution of
    $\dot x = (A + F)x + r$ with $x(t_0) = 0$; it also solves $\dot x = A(t)x + w$ with
    $w = Fx + r$, so by variation of constants
    $x(s) = \int_{t_0}^s\Phi(s, \tau)\bigl(F(\tau)x(\tau) + r(\tau)\bigr)d\tau$. Fix $t \ge t_0$
    and let $S$ be the maximum of $\lVert x\rVert_2$ on $[t_0, t]$, attained at $s$. Then
    \[
    S \le \int_{t_0}^s Me^{-\mu(s - \tau)}(\beta S + R)\,d\tau \le \frac M\mu(\beta S + R),
    \]
    so $(1 - k)S \le (M/\mu)R$ and $\lVert x(t)\rVert_2 \le S \le \frac{M/\mu}{1 - k}R$. -/)]
theorem isUniformBIBOGainBound_add_of_small_gain (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ β : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hFβ : ∀ t : ℝ, 0 ≤ t → matNorm2 (F t) ≤ β) (hβ : β < μ / M) :
    IsUniformBIBOGainBound (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) (fun v => √(v ⬝ᵥ v))
      (fun v => √(v ⬝ᵥ v)) ((M / μ) / (1 - β * M / μ)) :=
  (isBIBOStable_feedback_of_small_gain A F hA hF M μ β hμ hΦ hFβ hβ).2

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- ISS from uniform exponential stability
/-- For `ẋ = A(t)x + B(t)u` with `A`, `B` piecewise continuous on `[0, ∞)` and `‖B(t)‖₂ ≤ b` for
`t ≥ 0`: if the transition matrix decays as `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0`, with
`μ > 0`, then every solution satisfies the input-to-state bound `IsISSWith` in the Euclidean norm
with the same `M`, `μ` and the gain `γ = Mb/μ`. ControlLib's
`ContinuousSystem.inputToStateStable_of_globallyExponentiallyStable` needs the vector field `C¹`
(so `A` of class `C¹`) and gives no explicit constants; `ContinuousLTV.norm_forcedResponse_le` is
the log-norm (`M = 1`) bound for continuous `A`, `B`, `u`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:isISSWith-of-matNorm2-stm-le"
  (title := "ISS from uniform exponential stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $b \in \mathbb{R}$ with
    $\lVert B(t)\rVert_2 \le b$ for all $t \ge 0$ (\cref{def:matNorm2}). Let $M, \mu \in
    \mathbb{R}$ with $\mu > 0$, and suppose the state transition matrix $\Phi$ of
    $\dot x = A(t)x$ (\cref{def:stm}) satisfies
    \[
    \lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)} \qquad \text{for all } t \ge \tau \ge 0 .
    \]
    Then $\dot x = A(t)x + B(t)u$ satisfies the input-to-state bound with constants $M$, $\mu$
    and $\gamma = Mb/\mu$ in the Euclidean norms on states and inputs (\cref{def:isISSWith}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4(i).
  -/)
  (proof := /-- Let $t \ge t_0 \ge 0$, let $\lVert u(\tau)\rVert_2 \le U$ for $\tau \ge t_0$,
    and let $x$ solve the system on $[t_0, \infty)$. By variation of constants,
    $x(t) = \Phi(t, t_0)x(t_0) + \int_{t_0}^t\Phi(t, \tau)B(\tau)u(\tau)\,d\tau$, so
    \[
    \lVert x(t)\rVert_2
    \le Me^{-\mu(t - t_0)}\lVert x(t_0)\rVert_2 + MbU\int_{t_0}^te^{-\mu(t - \tau)}\,d\tau ,
    \]
    and the last integral is $(1 - e^{-\mu(t - t_0)})/\mu \le 1/\mu$. -/)]
theorem isISSWith_of_matNorm2_stm_le (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b) (M μ : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) :
    IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * b / μ) :=
  (isISSWith_of_stm_exp_bound (p := 0) A B hA hB b hb).1 M μ hμ hΦ

-- ISS implies uniform exponential stability
/-- For `ẋ = A(t)x + B(t)u` with `A`, `B` piecewise continuous on `[0, ∞)` and `‖B(t)‖₂ ≤ b` for
`t ≥ 0`: if the system is input-to-state stable (`IsISS`), the transition matrix decays
exponentially, `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0`, with `μ > 0`. ControlLib reaches
the same conclusion in two steps,
`ContinuousSystem.InputToStateStable.globallyUniformlyAsymptoticallyStable` then
`globallyUniformlyAsymptoticallyStable_iff_decayingStateTransition`, for continuous `A` only.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:exists-matNorm2-stm-le-exp-of-isISS"
  (title := "ISS implies uniform exponential stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$ and
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $b \in \mathbb{R}$ with
    $\lVert B(t)\rVert_2 \le b$ for all $t \ge 0$ (\cref{def:matNorm2}). If
    $\dot x = A(t)x + B(t)u$ is input-to-state stable (\cref{def:isISS}), there are
    $M, \mu \in \mathbb{R}$ with $\mu > 0$ such that the state transition matrix $\Phi$ of
    $\dot x = A(t)x$ (\cref{def:stm}) satisfies
    \[
    \lVert \Phi(t, \tau)\rVert_2 \le Me^{-\mu(t - \tau)} \qquad \text{for all } t \ge \tau \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4(ii).
  -/)
  (proof := /-- Take the input $u = 0$ (so $U = 0$) in the input-to-state bound with constants
    $M$, $\mu$, $\gamma$ (\cref{def:isISSWith}). For $\tau \ge 0$ and $v \in \mathbb{R}^n$,
    $x(t) = \Phi(t, \tau)v$ solves the system on $[\tau, \infty)$, so
    $\lVert \Phi(t, \tau)v\rVert_2 \le Me^{-\mu(t - \tau)}\lVert v\rVert_2$ for $t \ge \tau$,
    which bounds the induced norm. -/)]
theorem exists_matNorm2_stm_le_exp_of_isISS (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b) (h : IsISS A B) :
    ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)) :=
  (isISSWith_of_stm_exp_bound (p := 0) A B hA hB b hb).2.1 h

-- ISS with bounded output matrices implies uniform BIBO stability
/-- For `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` with `A`, `B`, `C`, `D` piecewise continuous on
`[0, ∞)` and `‖B(t)‖₂ ≤ b`: if the state equation satisfies the input-to-state bound
`IsISSWith` in the Euclidean norm with constants `M ≥ 1`, `μ > 0` and gain `γ`, and
`‖C(t)‖₂ ≤ c`, `‖D(t)‖₂ ≤ d` for `t ≥ 0`, the system is uniformly BIBO stable
(`IsUniformlyBIBOStable`, sup norms). ControlLib has no BIBO notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:isUniformlyBIBOStable-of-isISSWith"
  (title := "ISS implies uniform BIBO stability")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $b, M, \mu, \gamma, c, d \in \mathbb{R}$ with
    $M \ge 1$, $\mu > 0$, and, for all $t \ge 0$ (\cref{def:matNorm2}),
    \[
    \lVert B(t)\rVert_2 \le b , \qquad \lVert C(t)\rVert_2 \le c , \qquad
    \lVert D(t)\rVert_2 \le d .
    \]
    If $\dot x = A(t)x + B(t)u$ satisfies the input-to-state bound with constants $M$, $\mu$,
    $\gamma$ in the Euclidean norms on states and inputs (\cref{def:isISSWith}), then
    $\dot x = A(t)x + B(t)u$, $y = C(t)x + D(t)u$ is uniformly BIBO stable
    (\cref{def:isUniformlyBIBOStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4(iii).
  -/)
  (proof := /-- By \cref{thm:isUniformBIBOGainBound-of-isISSWith}, $c\gamma + d$ is a uniform
    BIBO gain bound in the Euclidean norms. For the sup norms,
    $\lVert y\rVert_\infty \le \lVert y\rVert_2$ and
    $\lVert u\rVert_2 \le \sqrt m\,\lVert u\rVert_\infty$, so $(c\gamma + d)\sqrt m$ is a uniform
    BIBO gain bound in the sup norms (\cref{def:isUniformBIBOGainBound}). -/)]
theorem isUniformlyBIBOStable_of_isISSWith (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (M μ γ c d : ℝ)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (hM : 1 ≤ M) (hμ : 0 < μ)
    (hiss : IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ)
    (hc : ∀ t : ℝ, 0 ≤ t → matNorm2 (C t) ≤ c) (hd : ∀ t : ℝ, 0 ≤ t → matNorm2 (D t) ≤ d) :
    IsUniformlyBIBOStable A B C D :=
  ((isISSWith_of_stm_exp_bound A B hA hB b hb).2.2 C D M μ γ c d hC hD hM hμ hiss hc hd).1

-- ISS with bounded output matrices: the BIBO gain
/-- For `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` with `A`, `B`, `C`, `D` piecewise continuous on
`[0, ∞)` and `‖B(t)‖₂ ≤ b`: if the state equation satisfies the input-to-state bound
`IsISSWith` in the Euclidean norm with constants `M ≥ 1`, `μ > 0` and gain `γ`, and
`‖C(t)‖₂ ≤ c`, `‖D(t)‖₂ ≤ d` for `t ≥ 0`, then `cγ + d` is a uniform BIBO gain bound
(`IsUniformBIBOGainBound`) in the Euclidean norms. ControlLib has no BIBO notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:isUniformBIBOGainBound-of-isISSWith"
  (title := "ISS implies uniform BIBO stability: the gain")
  (statement := /-- Let $A : \mathbb{R} \to \mathbb{R}^{n\times n}$,
    $B : \mathbb{R} \to \mathbb{R}^{n\times m}$, $C : \mathbb{R} \to \mathbb{R}^{p\times n}$ and
    $D : \mathbb{R} \to \mathbb{R}^{p\times m}$ be piecewise continuous on $[0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $b, M, \mu, \gamma, c, d \in \mathbb{R}$ with
    $M \ge 1$, $\mu > 0$, and, for all $t \ge 0$ (\cref{def:matNorm2}),
    \[
    \lVert B(t)\rVert_2 \le b , \qquad \lVert C(t)\rVert_2 \le c , \qquad
    \lVert D(t)\rVert_2 \le d .
    \]
    If $\dot x = A(t)x + B(t)u$ satisfies the input-to-state bound with constants $M$, $\mu$,
    $\gamma$ in the Euclidean norms on states and inputs (\cref{def:isISSWith}), then
    $c\gamma + d$ is a uniform BIBO gain bound of $\dot x = A(t)x + B(t)u$,
    $y = C(t)x + D(t)u$ in the Euclidean norms on inputs and outputs
    (\cref{def:isUniformBIBOGainBound}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4(iii).
  -/)
  (proof := /-- Let $t \ge t_0 \ge 0$ and $\lVert u(\tau)\rVert_2 \le U$ for $\tau \ge t_0$. The
    zero-state response (\cref{def:ltvZeroStateOutput}) is $y(t) = C(t)x(t) + D(t)u(t)$ for the
    solution $x$ with $x(t_0) = 0$, and the input-to-state bound gives
    $\lVert x(t)\rVert_2 \le \gamma U$. Hence
    \[
    \lVert y(t)\rVert_2 \le \lVert C(t)\rVert_2\lVert x(t)\rVert_2 + \lVert D(t)\rVert_2\lVert
    u(t)\rVert_2 \le c\gamma U + dU ,
    \]
    uniformly in $t$ and $t_0$. -/)]
theorem isUniformBIBOGainBound_of_isISSWith (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (M μ γ c d : ℝ)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (hM : 1 ≤ M) (hμ : 0 < μ)
    (hiss : IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ)
    (hc : ∀ t : ℝ, 0 ≤ t → matNorm2 (C t) ≤ c) (hd : ∀ t : ℝ, 0 ≤ t → matNorm2 (D t) ≤ d) :
    IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) (c * γ + d) :=
  ((isISSWith_of_stm_exp_bound A B hA hB b hb).2.2 C D M μ γ c d hC hD hM hμ hiss hc hd).2

-- LTI systems: Hurwitz iff ISS
/-- For `ẋ = Ax + Bu` with constant coefficients, `A` is Hurwitz iff the system is input-to-state
stable (`IsISS`). ControlLib has the ingredients for its own (KL-function) ISS notion,
`ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz` and
`ContinuousSystem.inputToStateStable_of_globallyExponentiallyStable`, but no single statement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:isHurwitz-iff-isISS-const"
  (title := "LTI systems: Hurwitz if and only if ISS")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $A$ is Hurwitz (\cref{def:stability-isHurwitz}) if and only if $\dot x = Ax + Bu$ is
    input-to-state stable (\cref{def:isISS}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4.
  -/)
  (proof := /-- If $A$ is Hurwitz, there are $M \ge 1$ and $\mu > 0$ with
    $\lVert e^{At}\rVert_2 \le Me^{-\mu t}$ for $t \ge 0$; since $\Phi(t, \tau) = e^{A(t - \tau)}$
    (\cref{def:stm}), \cref{thm:isISSWith-of-matNorm2-stm-le} gives the input-to-state bound with
    gain $M\lVert B\rVert_2/\mu \ge 0$. Conversely, \cref{thm:exists-matNorm2-stm-le-exp-of-isISS}
    gives $\lVert e^{At}\rVert_2 \le Me^{-\mu t} \to 0$, so the origin of $\dot x = Ax$ is
    asymptotically stable and $A$ is Hurwitz. -/)]
theorem isHurwitz_iff_isISS_const (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B) :=
  (isISSWith_const_of_expm_bound A B).1

-- LTI systems: Hurwitz implies BIBS
/-- For `ẋ = Ax + Bu` with `A` Hurwitz, the system is bounded-input, bounded-state (`IsBIBS`).
ControlLib has no bounded-input, bounded-state notion.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.4. -/
@[blueprint "thm:isBIBS-const-of-isHurwitz"
  (title := "LTI systems: Hurwitz implies BIBS")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. Then
    $\dot x = Ax + Bu$ is bounded-input, bounded-state (\cref{def:isBIBS}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.4.
  -/)
  (proof := /-- As in \cref{thm:isHurwitz-iff-isISS-const}, the system satisfies the
    input-to-state bound with some $M$, $\mu$ and $\gamma = M\lVert B\rVert_2/\mu$
    (\cref{def:isISSWith}); along a solution with $x(t_0) = 0$ the bound reads
    $\lVert x(t)\rVert_2 \le \gamma U$. -/)]
theorem isBIBS_const_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    IsBIBS (fun _ => A) (fun _ => B) :=
  (isISSWith_const_of_expm_bound A B).2 hA

-- LTI systems: ISS does not depend on the input matrix
/-- For `ẋ = Ax + Bu` with constant coefficients, the system is input-to-state stable (`IsISS`)
iff `ẋ = Ax + B'u` is input-to-state stable for every input matrix `B'`, with any number of
columns. ControlLib has no such statement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.2. -/
@[blueprint "thm:isISS-const-iff-forall-isISS-const"
  (title := "LTI systems: ISS does not depend on the input matrix")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $B \in \mathbb{R}^{n\times m}$. Then
    $\dot x = Ax + Bu$ is input-to-state stable (\cref{def:isISS}) if and only if, for every
    $m' \in \mathbb{N}$ and every $B' \in \mathbb{R}^{n\times m'}$, $\dot x = Ax + B'u$ is
    input-to-state stable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.2.
  -/)
  (proof := /-- If the system is ISS, $A$ is Hurwitz by \cref{thm:isHurwitz-iff-isISS-const},
    and then $\dot x = Ax + B'u$ is ISS for every $B'$ by the same theorem. The converse is the
    case $B' = B$. -/)]
theorem isISS_const_iff_forall_isISS_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsISS (fun _ => A) (fun _ => B) ↔
      ∀ (m' : ℕ) (B' : Matrix (Fin n) (Fin m') ℝ), IsISS (fun _ => A) (fun _ => B') :=
  (isISS_const_iff_isHurwitz A B).2.1

-- LTI systems: an explicit ISS gain
/-- For `ẋ = Ax + Bu` with `A` Hurwitz and `‖e^{At}‖₂ ≤ Me^{-μt}` for `t ≥ 0`, `μ > 0`, the gain
`γ = M‖B‖₂/μ` is an ISS gain: the input-to-state bound `IsISSWith` holds in the Euclidean norm
with that gain and some `M' ≥ 1`, `μ' > 0`. ControlLib's
`ContinuousLTV.norm_forcedResponse_le_of_const` is the log-norm special case (`M = 1`,
`μ = -μ(A)`) for continuous inputs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 12.2. -/
@[blueprint "thm:isISSWith-const-of-matNorm2-exp-le"
  (title := "LTI systems: an explicit ISS gain")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$, and $M, \mu \in \mathbb{R}$
    with $\mu > 0$ and (\cref{def:matNorm2})
    \[
    \lVert e^{At}\rVert_2 \le Me^{-\mu t} \qquad \text{for all } t \ge 0 .
    \]
    Then there are $M' \ge 1$ and $\mu' > 0$ such that $\dot x = Ax + Bu$ satisfies the
    input-to-state bound with constants $M'$, $\mu'$ and $\gamma = M\lVert B\rVert_2/\mu$ in the
    Euclidean norms on states and inputs (\cref{def:isISSWith}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~12.2.
  -/)
  (proof := /-- Since $\Phi(t, \tau) = e^{A(t - \tau)}$ (\cref{def:stm}),
    \cref{thm:isISSWith-of-matNorm2-stm-le} with $b = \lVert B\rVert_2$ gives the bound with
    constants $M$, $\mu$ and $\gamma = M\lVert B\rVert_2/\mu$; replacing $M$ by
    $M' = \max\{M, 1\}$ in the first term only weakens it. -/)]
theorem isISSWith_const_of_matNorm2_exp_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M μ : ℝ) (hμ : 0 < μ) (hA : IsHurwitz A)
    (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp (-μ * t)) :
    ∃ M' ≥ (1 : ℝ), ∃ μ' > (0 : ℝ), IsISSWith (fun _ => A) (fun _ => B)
      (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M' μ' (M * matNorm2 B / μ) := by
  obtain ⟨M', μ', hM', hμ', h⟩ := (isISS_const_iff_isHurwitz A B).2.2 M μ hμ hA hb
  exact ⟨M', hM', μ', hμ', h⟩

-- ISS from a quadratic Lyapunov function: the derivative of V
/-- Let `A` be Hurwitz, `Q`, `P` positive definite with `AᵀP + PA = -Q`, and `q = λ_min(Q)` (the
least entry of an eigenvalue list of `Q`). At every `t ≥ t₀` where a solution `x` of
`ẋ = Ax + Bu` on `[t₀, ∞)` has derivative `Ax(t) + Bu(t)`, `V(x) = xᵀPx` has a derivative `V̇`
along `x` with `V̇ ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`. ControlLib's
`fderiv_centeredQuadraticForm_linear_general` gives the derivative of `V` for the unforced system
only.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.5. -/
@[blueprint "thm:exists-hasDerivWithinAt-quadForm-le-of-lyapunov-eq"
  (title := "ISS from a quadratic Lyapunov function: the derivative of V")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$, and let
    $P, Q \in \mathbb{R}^{n\times n}$ be positive definite with
    $A^{\mathsf T}P + PA = -Q$. Let $\lambda_1, \dots, \lambda_n$ and $\nu_1, \dots, \nu_n$ be the
    eigenvalues of $P$ and of $Q$ listed with repetition, $\chi_P(s) = \prod_i (s - \lambda_i)$
    and $\chi_Q(s) = \prod_i (s - \nu_i)$, and put $q = \min_i \nu_i$. Let $t_0 \in \mathbb{R}$,
    let $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[t_0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}), and let $x$ be a solution of $\dot x = Ax + Bu$ on
    $[t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn}). If $t \ge t_0$ and $x$ has derivative
    $Ax(t) + Bu(t)$ within $[t_0, \infty)$ at $t$, then $V(s) = x(s)^{\mathsf T}Px(s)$ has a
    derivative $\dot V(t)$ within $[t_0, \infty)$ at $t$ with (\cref{def:matNorm2})
    \[
    \dot V(t) \le -q\lVert x(t)\rVert_2^2 + 2\lVert PB\rVert_2\lVert x(t)\rVert_2\lVert
    u(t)\rVert_2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.5.
  -/)
  (proof := /-- By the product rule and $\dot x = Ax + Bu$,
    \[
    \dot V = x^{\mathsf T}(A^{\mathsf T}P + PA)x + 2x^{\mathsf T}PBu
    = -x^{\mathsf T}Qx + 2x^{\mathsf T}PBu ,
    \]
    and $x^{\mathsf T}Qx \ge q\lVert x\rVert_2^2$ by the eigenvalue bound for the quadratic form
    of $Q$, while $2x^{\mathsf T}PBu \le 2\lVert x\rVert_2\lVert PB\rVert_2\lVert u\rVert_2$ by
    Cauchy--Schwarz. -/)]
theorem exists_hasDerivWithinAt_quadForm_le_of_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i)))
    (t₀ : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x) (t : ℝ) (ht : t₀ ≤ t)
    (hxt : HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t) :
    ∃ V' : ℝ, HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) V' (Set.Ici t₀) t ∧
      V' ≤ -(⨅ i, lamQ i) * (x t ⬝ᵥ x t) +
        2 * matNorm2 (P * B) * √(x t ⬝ᵥ x t) * √(u t ⬝ᵥ u t) :=
  (isISSWith_of_lyapunov_eq A B P Q hA hQ hP hlyap lamP lamQ hlamP hlamQ).1 t₀ u x hu hx t ht hxt

-- ISS from a quadratic Lyapunov function: the bound on solutions
/-- Let `A` be Hurwitz, `Q`, `P` positive definite with `AᵀP + PA = -Q`, `λ_min`, `λ_max` the
extreme eigenvalues of `P` and `q = λ_min(Q)`. If `‖u(t)‖₂ ≤ U` for `t ≥ t₀`, every solution of
`ẋ = Ax + Bu` on `[t₀, ∞)` satisfies
`‖x(t)‖₂ ≤ √(λ_max/λ_min) max{e^{-(q/(4λ_max))(t - t₀)}‖x(t₀)‖₂, (4‖PB‖₂/q)U}` for `t ≥ t₀`.
ControlLib's `ContinuousSystem.norm_le_of_isISSLyapunov` gives a sum bound with the same gain but
an inexplicit class-KL decay term.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.5. -/
@[blueprint "thm:sqrt-dotProduct-le-max-of-lyapunov-eq"
  (title := "ISS from a quadratic Lyapunov function: the bound on solutions")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$, and let
    $P, Q \in \mathbb{R}^{n\times n}$ be positive definite with
    $A^{\mathsf T}P + PA = -Q$. Let $\lambda_1, \dots, \lambda_n$ and $\nu_1, \dots, \nu_n$ be the
    eigenvalues of $P$ and of $Q$ listed with repetition, $\chi_P(s) = \prod_i (s - \lambda_i)$
    and $\chi_Q(s) = \prod_i (s - \nu_i)$, and put $\lambda_{\max} = \max_i \lambda_i$,
    $\lambda_{\min} = \min_i \lambda_i$ and $q = \min_i \nu_i$. Let $t_0, U \in \mathbb{R}$, let
    $u : \mathbb{R} \to \mathbb{R}^m$ be piecewise continuous on $[t_0, \infty)$
    (\cref{def:isPiecewiseContinuousOn}) with $\lVert u(t)\rVert_2 \le U$ for $t \ge t_0$, and
    let $x$ be a solution of $\dot x = Ax + Bu$ on $[t_0, \infty)$
    (\cref{def:isLTVForcedSolutionOn}). Then, for all $t \ge t_0$ (\cref{def:matNorm2}),
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}}{\lambda_{\min}}}\;
    \max\Bigl\{e^{-\frac{q}{4\lambda_{\max}}(t - t_0)}\lVert x(t_0)\rVert_2,\
    \frac{4\lVert PB\rVert_2}{q}\,U\Bigr\} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.5.
  -/)
  (proof := /-- Let $V = x^{\mathsf T}Px$ and $r = (4\lVert PB\rVert_2/q)U$. By
    \cref{thm:exists-hasDerivWithinAt-quadForm-le-of-lyapunov-eq}, wherever
    $\lVert x(t)\rVert_2 \ge r$ we have $\dot V \le -\tfrac q2\lVert x\rVert_2^2 \le
    -\frac{q}{2\lambda_{\max}}V$. The sublevel set $\{V \le \lambda_{\max}r^2\}$ is a trap: if
    $V$ left it, it would have to increase at a point where $\lVert x\rVert_2 > r$. Before $V$
    enters it, $V(t) \le e^{-\frac{q}{2\lambda_{\max}}(t - t_0)}V(t_0)$ (the comparison lemma,
    applied between the finitely many corners of $V$). Altogether
    $V(t) \le \max\{e^{-\frac{q}{2\lambda_{\max}}(t - t_0)}V(t_0), \lambda_{\max}r^2\}$, and
    $\lambda_{\min}\lVert x\rVert_2^2 \le V \le \lambda_{\max}\lVert x\rVert_2^2$ turns this into
    the stated bound on taking square roots. -/)]
theorem sqrt_dotProduct_le_max_of_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i)))
    (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x)
    (hU : ∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) (t : ℝ) (ht : t₀ ≤ t) :
    √(x t ⬝ᵥ x t) ≤ √((⨆ i, lamP i) / (⨅ i, lamP i)) *
      max (Real.exp (-((⨅ i, lamQ i) / (4 * ⨆ i, lamP i)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
        (4 * matNorm2 (P * B) / (⨅ i, lamQ i) * U) :=
  (isISSWith_of_lyapunov_eq A B P Q hA hQ hP hlyap lamP lamQ hlamP hlamQ).2.1 t₀ U u x hu hx hU
    t ht

-- ISS from a quadratic Lyapunov function: the ISS constants
/-- Let `A` be Hurwitz, `Q`, `P` positive definite with `AᵀP + PA = -Q`, `λ_min`, `λ_max` the
extreme eigenvalues of `P` and `q = λ_min(Q)`. Then `ẋ = Ax + Bu` satisfies the input-to-state
bound `IsISSWith` in the Euclidean norm with `M = √(λ_max/λ_min)`, `μ = q/(4λ_max)` and
`γ = √(λ_max/λ_min)·4‖PB‖₂/q`. ControlLib's `ContinuousSystem.norm_le_of_isISSLyapunov`, with
quadratic bounds, gives the same gain but an inexplicit class-KL decay term.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.5. -/
@[blueprint "thm:isISSWith-const-of-lyapunov-eq"
  (title := "ISS from a quadratic Lyapunov function: the ISS constants")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$, and let
    $P, Q \in \mathbb{R}^{n\times n}$ be positive definite with
    $A^{\mathsf T}P + PA = -Q$. Let $\lambda_1, \dots, \lambda_n$ and $\nu_1, \dots, \nu_n$ be the
    eigenvalues of $P$ and of $Q$ listed with repetition, $\chi_P(s) = \prod_i (s - \lambda_i)$
    and $\chi_Q(s) = \prod_i (s - \nu_i)$, and put $\lambda_{\max} = \max_i \lambda_i$,
    $\lambda_{\min} = \min_i \lambda_i$ and $q = \min_i \nu_i$. Then $\dot x = Ax + Bu$ satisfies
    the input-to-state bound in the Euclidean norms on states and inputs (\cref{def:isISSWith})
    with constants (\cref{def:matNorm2})
    \[
    M = \sqrt{\frac{\lambda_{\max}}{\lambda_{\min}}} , \qquad
    \mu = \frac{q}{4\lambda_{\max}} , \qquad
    \gamma = \sqrt{\frac{\lambda_{\max}}{\lambda_{\min}}}\cdot\frac{4\lVert PB\rVert_2}{q} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.5.
  -/)
  (proof := /-- By \cref{thm:sqrt-dotProduct-le-max-of-lyapunov-eq}, using that a maximum of two
    nonnegative numbers is at most their sum. -/)]
theorem isISSWith_const_of_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) :
    IsISSWith (fun _ => A) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      (√((⨆ i, lamP i) / (⨅ i, lamP i))) ((⨅ i, lamQ i) / (4 * ⨆ i, lamP i))
      (√((⨆ i, lamP i) / (⨅ i, lamP i)) * (4 * matNorm2 (P * B) / (⨅ i, lamQ i))) :=
  (isISSWith_of_lyapunov_eq A B P Q hA hQ hP hlyap lamP lamQ hlamP hlamQ).2.2

-- The bounded-real inequality: the dissipation bound
/-- For `ẋ = Ax + Bu`, `y = Cx`, `γ > 0` and `P = Pᵀ ⪰ 0` with
`AᵀP + PA + CᵀC + γ⁻²PBBᵀP ⪯ 0`: every solution from `x(t₀) = x₀` under a piecewise continuous
input satisfies `∫_{t₀}^T ‖y‖₂² ≤ γ²∫_{t₀}^T ‖u‖₂² + x₀ᵀPx₀` for every `T ≥ t₀`. ControlLib's
`Lure.isCTCertificate_iff_boundedReal` is only the pointwise LMI/dissipation equivalence, for
Lur'e systems, never integrated.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.6. -/
@[blueprint "thm:integral-output-sq-le-of-boundedReal"
  (title := "The bounded-real inequality: output energy")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $\gamma > 0$, and let $P \in \mathbb{R}^{n\times n}$ be
    positive semidefinite with
    \[
    -\bigl(A^{\mathsf T}P + PA + C^{\mathsf T}C + \gamma^{-2}PBB^{\mathsf T}P\bigr)
    \quad\text{positive semidefinite.}
    \]
    Let $t_0 \in \mathbb{R}$, $x_0 \in \mathbb{R}^n$, let $u : \mathbb{R} \to \mathbb{R}^m$ be
    piecewise continuous on $[t_0, \infty)$ (\cref{def:isPiecewiseContinuousOn}), and let $x$
    be a solution of $\dot x = Ax + Bu$ on $[t_0, \infty)$ (\cref{def:isLTVForcedSolutionOn})
    with $x(t_0) = x_0$. Then for every $T \ge t_0$
    \[
    \int_{t_0}^T\lVert Cx(t)\rVert_2^2\,dt \le
    \gamma^2\int_{t_0}^T\lVert u(t)\rVert_2^2\,dt + x_0^{\mathsf T}Px_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.6.
  -/)
  (proof := /-- Along the solution, with $V = x^{\mathsf T}Px$ and $y = Cx$, the matrix
    inequality gives
    $\dot V \le -\lVert y\rVert_2^2 - \gamma^{-2}\lVert B^{\mathsf T}Px\rVert_2^2 +
    2x^{\mathsf T}PBu$, and completing the square,
    \[
    2x^{\mathsf T}PBu - \gamma^{-2}\lVert B^{\mathsf T}Px\rVert_2^2
    = \gamma^2\lVert u\rVert_2^2 - \lVert \gamma u - \gamma^{-1}B^{\mathsf T}Px\rVert_2^2
    \le \gamma^2\lVert u\rVert_2^2 .
    \]
    Hence $\dot V \le -\lVert y\rVert_2^2 + \gamma^2\lVert u\rVert_2^2$ off the finitely many
    corners in $[t_0, T]$; integrating, and using $V(T) \ge 0$, gives the claim. -/)]
theorem integral_output_sq_le_of_boundedReal (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef)
    (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x) (hx₀ : x t₀ = x₀)
    (T : ℝ) (hT : t₀ ≤ T) :
    (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
      γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀) :=
  (isL2GainBound_of_boundedReal A B C γ hγ P hP hineq).1 t₀ x₀ u x hu hx hx₀ T hT

-- The bounded-real inequality: the L₂ gain
/-- For `ẋ = Ax + Bu`, `y = Cx`, `γ > 0` and `P = Pᵀ ⪰ 0` with
`AᵀP + PA + CᵀC + γ⁻²PBBᵀP ⪯ 0`, `γ` is an `L₂` gain bound (`IsL2GainBound`): the `L₂` gain is
at most `γ`. ControlLib has no `L₂` gain; `Lure.isCTCertificate_iff_boundedReal` is only the
pointwise LMI/dissipation step, for Lur'e systems.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 12.6. -/
@[blueprint "thm:isL2GainBound-const-of-boundedReal"
  (title := "The bounded-real inequality bounds the L2 gain")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $\gamma > 0$, and let $P \in \mathbb{R}^{n\times n}$ be
    positive semidefinite with
    \[
    -\bigl(A^{\mathsf T}P + PA + C^{\mathsf T}C + \gamma^{-2}PBB^{\mathsf T}P\bigr)
    \quad\text{positive semidefinite.}
    \]
    Then $\gamma$ is an $L_2$ gain bound (\cref{def:isL2GainBound}) of $\dot x = Ax + Bu$,
    $y = Cx$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~12.6.
  -/)
  (proof := /-- Let $t_0 \ge 0$ and $u$ an $L_2$ input. The zero-state output
    (\cref{def:ltvZeroStateOutput}) is $y = Cx$ for the solution with $x(t_0) = 0$, so
    \cref{thm:integral-output-sq-le-of-boundedReal} with $x_0 = 0$ gives
    $\int_{t_0}^T\lVert y\rVert_2^2 \le \gamma^2\int_{t_0}^T\lVert u\rVert_2^2 \le
    \gamma^2\lVert u\rVert_{L_2}^2$ for every $T \ge t_0$. Letting $T \to \infty$ shows that
    $y$ is an $L_2$ signal with $\lVert y\rVert_{L_2} \le \gamma\lVert u\rVert_{L_2}$. -/)]
theorem isL2GainBound_const_of_boundedReal (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef) :
    IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ :=
  (isL2GainBound_of_boundedReal A B C γ hγ P hP hineq).2

end PartsC

end LinearSystems
