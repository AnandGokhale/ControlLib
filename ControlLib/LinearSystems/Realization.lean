/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.KalmanDecomposition.Stabilizability
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Architect

/-!
# Realization and model reduction

Chapter 16 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
realizations of an impulse response, Markov parameters and the Hankel matrix, the Hankel rank,
minimal realizations (controllable and observable, unique up to similarity), the Ho–Kalman
algorithm, Hankel singular values and the Hankel operator, balanced realizations, and balanced
truncation with its Lyapunov, stability and minimality properties and its error bounds.

George Pappas's statements and proofs, copied from LinearSystems. ControlLib has no realization
theory; George's definitions (`IsRealization`, `markov`, `hankel`, `hankelRank`,
`IsMinimalRealization`, `IsHSV`, `IsBalanced`, …) are kept. See the book-port technical-debt
notes.
-/

@[expose] public section

namespace LinearSystems

/-- Helper: the spectrum is invariant under `A ↦ P⁻¹AP` (George's orientation of
`spectrum_complexify_conj`). -/
lemma spectrum_complexify_conj_inv {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    spectrum ℂ (P⁻¹ * A * P).complexify = spectrum ℂ A.complexify := by
  have hs := spectrum_complexify_conj A P⁻¹ (Matrix.isUnit_nonsing_inv_det P hP)
  rwa [Matrix.nonsing_inv_nonsing_inv P hP] at hs

/-! ## From `Foundations/Matrix.lean` -/

section S0

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label): `(v, w) ↦ v ⬝ᵥ w` is continuous (stated on pairs; composing
`Continuous.dotProduct` with `continuous_fst`/`continuous_snd` times out since Mathlib v4.36). -/
theorem continuous_dotProduct_fst_snd {ι : Type*} [Fintype ι] :
    Continuous fun q : (ι → ℝ) × (ι → ℝ) => q.1 ⬝ᵥ q.2 := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

end S0

/-! ## From `Feedback/OutputRegulation.lean` -/

section S8

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open Polynomial
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l19:thm:francis): `toℂ` is additive. -/
lemma complexify_add {k l : ℕ} (M N : Matrix (Fin k) (Fin l) ℝ) : complexify (M + N) = complexify M
    + complexify N := by
  ext i j; simp [complexify]

end S8

/-! ## From `Model/LTI.lean` -/

section S10

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l05:thm:thermalio): a constant matrix passes through a derivative. -/
theorem hasDerivAt_const_mulVec {κ ι : Type*} [Finite κ] [Fintype ι] (M : Matrix κ ι ℝ)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ} (h : HasDerivAt x x' t) :
    HasDerivAt (fun s => M *ᵥ x s) (M *ᵥ x') t := by
  cases nonempty_fintype κ
  rw [hasDerivAt_pi]
  intro i
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 h j).const_mul _

/-- Helper (no book label, l07:thm:forced): the variation-of-constants formula from `t₀` solves
`ẋ = Ax + Bu` on `[t₀, ∞)`. -/
private theorem isCTSolutionOn_expm_add_integral (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    IsCTSolutionOn A B t₀ u
      (fun t => NormedSpace.exp (((t - t₀) : ℝ) • A) *ᵥ x₀ + ∫ τ in t₀..t, NormedSpace.exp (((t -
          τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) := by
  set M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun τ => NormedSpace.exp (((t₀ - τ) : ℝ) • A) * B
  have hM : Continuous M := continuous_expm_shift_mul A B t₀
  set G : ℝ → Fin n → ℝ := fun s => ∫ τ in t₀..s, M τ *ᵥ u τ
  have hx : (fun t => NormedSpace.exp (((t - t₀) : ℝ) • A) *ᵥ x₀ + ∫ τ in t₀..t, NormedSpace.exp
      (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) =
      fun t => NormedSpace.exp (((t - t₀) : ℝ) • A) *ᵥ (x₀ + G t) := by
    funext t
    rw [mulVec_add, mulVec_intervalIntegral _ (isUnit_det_expm A _)]
    congr 2
    funext τ
    simp only [M, mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add]
    ring_nf
  have hG : ContinuousOn G (Set.Ici t₀) := by
    intro t ht
    have h1 := continuousOn_primitive_interval'
      (intervalIntegrable_mulVec_of_isPiecewiseContinuous hu hM le_rfl (le_trans ht
          (le_add_of_nonneg_right zero_le_one)))
      Set.left_mem_uIcc
    rw [Set.uIcc_of_le (le_trans ht (le_add_of_nonneg_right zero_le_one))] at h1
    refine (h1 t ⟨ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t))
  rw [hx]
  have hmv : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
    continuous_mulVec_fst_snd
  have hEc : Continuous fun s => NormedSpace.exp (((s - t₀) : ℝ) • A) :=
    (continuous_expm A).comp (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun t => NormedSpace.exp (((t - t₀) : ℝ) • A) *ᵥ (x₀ + G t)) (Set.Ici
      t₀) :=
    hmv.comp_continuousOn (f := fun t => (NormedSpace.exp (((t - t₀) : ℝ) • A), x₀ + G t))
      (hEc.continuousOn.prodMk (continuousOn_const.add hG))
  refine ⟨hcont, fun t ht hct => ?_⟩
  have hE : HasDerivWithinAt (fun s => NormedSpace.exp (((s - t₀) : ℝ) • A)) (NormedSpace.exp (((t
      - t₀) : ℝ) • A) * A) (Set.Ici t₀) t :=
    ((hasDerivAt_expm A (t - t₀)).comp_sub_const t t₀).hasDerivWithinAt
  have hV : HasDerivWithinAt (fun s => x₀ + G s) (M t *ᵥ u t) (Set.Ici t₀) t :=
    (hasDerivWithinAt_integral_mulVec_of_isPiecewiseContinuous hu hM ht hct).const_add x₀
  convert hasDerivWithinAt_matrix_mulVec hE hV using 1
  simp only [M]
  rw [← expm_commute, ← mulVec_mulVec]
  congr 1
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, show t - t₀ + (t₀ - t) = 0 by ring,
    expm_zero, Matrix.one_mul]

/-- `l07:thm:forced` Let `u : [0, ∞) → ℝᵐ` be piecewise continuous. `ẋ = Ax + Bu`, `x(0) = x₀`
has exactly one continuous solution on `[0, ∞)`, differentiable wherever `u` is continuous,
namely `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ`.
DECISION: solutions are `IsCTSolutionOn A B 0 u x` (continuous on `[0, ∞)`, derivative
`Ax + Bu` wherever `u` is continuous, one-sided at `0`); "exactly one" is: the formula
(`finalState A B t x₀ u`) is a solution with `x(0) = x₀`, and every solution equals it on
`[0, ∞)`. -/
private theorem variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    (IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) ∧ finalState A B 0 x₀ u = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 u x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t = finalState A B t x₀ u := by
  have hf : (fun t => finalState A B t x₀ u) =
      fun t => NormedSpace.exp (((t - 0) : ℝ) • A) *ᵥ x₀ + ∫ τ in (0)..t, NormedSpace.exp (((t - τ)
          : ℝ) • A) *ᵥ (B *ᵥ u τ) := by
    funext t
    simp only [finalState, sub_zero]
  have hsol : IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) := by
    rw [hf]
    exact isCTSolutionOn_expm_add_integral A B 0 x₀ u hu
  have h0 : finalState A B 0 x₀ u = x₀ := by
    simp [finalState]
  exact ⟨⟨hsol, h0⟩, fun x hx hx0 t ht =>
    eq_of_isCTSolutionOn_of_eq_at hu hx hsol (hx0.trans h0.symm) t ht⟩

end S10

/-! ## From `Structure/Controllability.lean` -/

section S15

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (gramianInf_unique). -/
private lemma gramianInf_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ) (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    W = gramianInf A B :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  eq_gramianInf_of_lyapunov A B hA W hW

/-- Helper (gramianInf_posDef_iff). -/
private lemma gramianInf_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  gramianInf_posDef_iff_controllableOn A B hA

/-- `l13:thm:infinite` — if `A` is Hurwitz, `W_{c,∞}` exists (the integrals
converge), is the unique solution of `AW + WAᵀ = −BBᵀ`, and is positive definite
iff the system is controllable. -/
private theorem gramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t :
        ℝ) • A))ᵀ) i j) (Set.Ioi 0)) ∧
    A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) ∧
    (∀ W, A * W + W * Aᵀ = -(B * Bᵀ) → W = gramianInf A B) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨fun i j => by simpa only [Matrix.mul_assoc] using integrableOn_conj A hA (B * Bᵀ) i j,
    lyap_gramianInf A B hA, eq_gramianInf_of_lyapunov A B hA,
    gramianInf_posDef_iff_controllableOn A B hA⟩

/-- `l13:thm:infinite` (part: positive definite iff some, equivalently every, `W_c(0,T)`)
— coverage addendum. Omitted clause, verbatim: "$W_{c,\infty}$ is
positive definite if and
only if $W_c(0, T)$ is positive definite for some (equivalently, every) $T > 0$".
The approved statement has `(gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T`,
which goes through controllability rather than `W_c(0, T)` and has no "for some". -/
private theorem gramianInf_posDef_iff_gramian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    ((gramianInf A B).PosDef ↔ ∃ T, 0 < T ∧ (gramian A B T).PosDef) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef) :=
  -- assembled from the public parts of an earlier chapter (the bundle is private there)
  ⟨gramianInf_posDef_iff_exists_gramian_posDef A B hA,
    gramianInf_posDef_iff_forall_gramian_posDef A B hA⟩

/-- `l13:thm:dt` (part: constant for N ≥ n) — coverage addendum. Clause, verbatim:
"[$\RR(\CC_N)$ is] constant for $N \ge n$", and from the next sentence
"$\rank\,\CC(A, B) = \rank\,\CC_n$". -/
private theorem range_ctrbMatrixN_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ N, n ≤ N →
      LinearMap.range (ctrbMatrixN A B N).mulVecLin =
        LinearMap.range (ctrbMatrixN A B n).mulVecLin) ∧
    (controllabilityMatrix A B).rank = (ctrbMatrixN A B n).rank := by
  refine ⟨fun N hN => le_antisymm ?_ (range_ctrbMatrixN_mono A B n N hN), rfl⟩
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (pow_mul_mulVec_mem_range_N A B (Finset.mem_range.mp hi) _)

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

end S15

/-! ## From `Structure/Observability.lean` -/

section S16

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:infinite` If `A` is Hurwitz: the integrals defining `W_{o,∞} = ∫₀^∞ e^{Aᵀt}CᵀCe^{At}dt`
(`obsGramianInf`) converge, `W_{o,∞} = lim_{T→∞} W_o(0, T)`, it is symmetric positive
semidefinite and the unique solution of `AᵀW + WA = -CᵀC`; `W_o(0, T) ≤ W_{o,∞}` for every `T`;
the total output energy from `x(0)` is `∫₀^∞ ‖y(t)‖₂² dt = x(0)ᵀW_{o,∞}x(0)`; and `W_{o,∞} > 0`
iff `W_o(0, T) > 0` for some, equivalently every, `T > 0`.
DECISION: the limit is entrywise (matrix topology); `≤` is the Loewner order; `PosSemidef`
includes symmetry. DECISION: the Loewner bound for every real `T` (as Ch. 13's
`gramian_le_gramianInf`). -/
private theorem obsGramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => ((NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C * NormedSpace.exp ((t
        : ℝ) • A)) i j) (Set.Ioi 0)) ∧
    Tendsto (fun T => obsGramian A C T) atTop (𝓝 (obsGramianInf A C)) ∧
    (obsGramianInf A C).PosSemidef ∧
    Aᵀ * obsGramianInf A C + obsGramianInf A C * A = -(Cᵀ * C) ∧
    (∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) → W = obsGramianInf A C) ∧
    (∀ T : ℝ, (obsGramianInf A C - obsGramian A C T).PosSemidef) ∧
    (∀ x : Fin n → ℝ,
      IntegrableOn (fun t => (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ (NormedSpace.exp
          ((t : ℝ) • A) *ᵥ x))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ (NormedSpace.exp ((t :
          ℝ) • A) *ᵥ x)) =
        x ⬝ᵥ (obsGramianInf A C *ᵥ x)) ∧
    ((obsGramianInf A C).PosDef ↔ ∃ T, 0 < T ∧ (obsGramian A C T).PosDef) ∧
    ((obsGramianInf A C).PosDef ↔ ∀ T, 0 < T → (obsGramian A C T).PosDef) := by
  have hH := isHurwitz_transpose A hA
  have hspec := gramianInf_spec Aᵀ Cᵀ hH
  rw [obsGramianInf_eq_gramianInf]
  refine ⟨fun i j => ?_, ?_, gramianInf_posSemidef _ _ hH, ?_, fun W hW => ?_, fun T => ?_,
    fun x => ?_, ?_, ?_⟩
  · simpa only [expm_transpose, transpose_transpose] using hspec.1 i j
  · simp only [obsGramian_eq_gramian]
    exact gramian_tendsto_gramianInf _ _ hH
  · simpa only [transpose_transpose] using lyap_gramianInf Aᵀ Cᵀ hH
  · exact gramianInf_unique _ _ hH W (by simpa only [transpose_transpose] using hW)
  · rw [obsGramian_eq_gramian]
    exact gramian_le_gramianInf _ _ hH T
  · obtain ⟨h1, h2⟩ := gramianInf_quad Aᵀ Cᵀ hH x
    simp only [vecMul_expm_transpose] at h1 h2
    exact ⟨h1, h2.symm⟩
  · simp only [obsGramian_eq_gramian]
    exact (gramianInf_posDef_iff_gramian _ _ hH).1
  · simp only [obsGramian_eq_gramian]
    exact (gramianInf_posDef_iff_gramian _ _ hH).2

/-- `l14:thm:kalman` Observable on `[0, T]`, for some and hence for every `T > 0`, iff
`rank 𝒪(A, C) = n`.
DECISION: stated at each `T > 0`, and for "some" and "every" `T > 0` separately. -/
private theorem kalman_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ (observabilityMatrix A C).rank = n)) ∧
    ((∃ T : ℝ, 0 < T ∧ ObservableOn A C T) ↔ (observabilityMatrix A C).rank = n) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ (observabilityMatrix A C).rank = n) := by
  refine ⟨fun T hT => observableOn_iff_rank A C hT,
    ⟨fun ⟨T, hT, h⟩ => (observableOn_iff_rank A C hT).1 h,
      fun h => ⟨1, one_pos, (observableOn_iff_rank A C one_pos).2 h⟩⟩,
    ⟨fun h => (observableOn_iff_rank A C one_pos).1 (h 1 one_pos),
      fun h T hT => (observableOn_iff_rank A C hT).2 h⟩⟩

/-- `l14:pro:invariance` With `P` invertible, `x = Pz`, `Â = P⁻¹AP`, `Ĉ = CP`:
`𝒪(Â, Ĉ) = 𝒪(A, C)P`, `Ŵ_o(0, T) = PᵀW_o(0, T)P`, so `(Â, Ĉ)` is observable iff `(A, C)` is,
and `𝓝(Ô) = P⁻¹𝓝(𝒪)`.
DECISION (as Ch. 13's `gramian_similarity` and `controllable_similarity_iff`): the Gramian identity
and the equivalence are stated for every real `T`, the
equivalence horizon by horizon. `P⁻¹𝓝(𝒪)` is the image of `𝓝(𝒪)` under `x ↦ P⁻¹x`. -/
private theorem obs_invariance (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    observabilityMatrix (P⁻¹ * A * P) (C * P) = observabilityMatrix A C * P ∧
    (∀ T : ℝ, obsGramian (P⁻¹ * A * P) (C * P) T = Pᵀ * obsGramian A C T * P) ∧
    (∀ T : ℝ, ObservableOn (P⁻¹ * A * P) (C * P) T ↔ ObservableOn A C T) ∧
    LinearMap.ker (observabilityMatrix (P⁻¹ * A * P) (C * P)).mulVecLin =
      (LinearMap.ker (observabilityMatrix A C).mulVecLin).map P⁻¹.mulVecLin := by
  have hpow : ∀ k : ℕ, (P⁻¹ * A * P) ^ k = P⁻¹ * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [nonsing_inv_mul _ hP]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
  have hO : observabilityMatrix (P⁻¹ * A * P) (C * P) = observabilityMatrix A C * P := by
    ext ⟨k, i⟩ j
    have : C * P * (P⁻¹ * A * P) ^ (k : ℕ) = C * A ^ (k : ℕ) * P := by
      rw [hpow]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
    rw [Matrix.mul_apply]
    simp only [observabilityMatrix, of_apply]
    rw [this, Matrix.mul_apply]
  have hQ : IsUnit ((P⁻¹)ᵀ).det := by rw [det_transpose]; exact isUnit_nonsing_inv_det P hP
  have hQi : ((P⁻¹)ᵀ)⁻¹ = Pᵀ := by rw [transpose_nonsing_inv,
    nonsing_inv_nonsing_inv _ (by rwa [det_transpose])]
  have hAt : (P⁻¹ * A * P)ᵀ = ((P⁻¹)ᵀ)⁻¹ * Aᵀ * (P⁻¹)ᵀ := by
    rw [hQi, transpose_mul, transpose_mul, Matrix.mul_assoc]
  have hCt : (C * P)ᵀ = ((P⁻¹)ᵀ)⁻¹ * Cᵀ := by rw [hQi, transpose_mul]
  refine ⟨hO, fun T => ?_, fun T => ?_, ?_⟩
  · rw [obsGramian_eq_gramian, obsGramian_eq_gramian, hAt, hCt, gramian_similarity _ _ _ hQ, hQi,
      transpose_transpose]
  · have hy : ∀ (t : ℝ) (x : Fin n → ℝ), (C * P) *ᵥ (NormedSpace.exp ((t : ℝ) • (P⁻¹ * A * P)) *ᵥ
      x) =
        C *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ (P *ᵥ x)) := by
      intro t x
      rw [expm_similarity A P hP]
      simp only [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
    simp only [ObservableOn, hy]
    constructor
    · intro h x x' hx
      have h1 := h (P⁻¹ *ᵥ x) (P⁻¹ *ᵥ x') (by
        simpa only [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec] using hx)
      have h2 := congrArg (P *ᵥ ·) h1
      simpa only [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec] using h2
    · intro h x x' hx
      have h2 := congrArg (P⁻¹ *ᵥ ·) (h _ _ hx)
      simpa only [mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec] using h2
  · rw [hO]
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hx
      exact ⟨P *ᵥ x, by rwa [mulVec_mulVec], by
        rw [mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one, hy]

end S16

/-! ## From `Structure/Duality.lean` -/

section S17

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:duality` (i) `𝒪(A, C)ᵀ = 𝒞(Aᵀ, Cᵀ)`; (ii) `W_o(0, T)` of `(A, C)` is the
controllability Gramian `W_c(0, T)` of `(Aᵀ, Cᵀ)`; (iii) `𝓝(𝒪(A, C)) = 𝓡(𝒞(Aᵀ, Cᵀ))^⊥`;
(iv) `(A, C)` is observable iff `(Aᵀ, Cᵀ)` is controllable.
DECISION: (ii) for every real `T`; (iv) horizon by horizon for every `T > 0` (it implies the
horizonless reading); `⊥` is with respect to the dot product. -/
private theorem duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (observabilityMatrix A C)ᵀ = controllabilityMatrix Aᵀ Cᵀ ∧
    (∀ T : ℝ, obsGramian A C T = gramian Aᵀ Cᵀ T) ∧
    (LinearMap.ker (observabilityMatrix A C).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ z ∈ LinearMap.range (controllabilityMatrix Aᵀ Cᵀ).mulVecLin, z ⬝ᵥ x = 0} ∧
    ∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ ControllableOn Aᵀ Cᵀ T) := by
  have h1 : (observabilityMatrix A C)ᵀ = controllabilityMatrix Aᵀ Cᵀ := by
    ext i q
    simp only [transpose_apply, observabilityMatrix, controllabilityMatrix, of_apply, ←
        transpose_pow,
      ← transpose_mul]
  refine ⟨h1, obsGramian_eq_gramian A C, ?_, fun T hT => observableOn_iff_controllableOn A C hT⟩
  have key : ∀ w x, (observabilityMatrix A C)ᵀ *ᵥ w ⬝ᵥ x = w ⬝ᵥ observabilityMatrix A C *ᵥ x := fun
      w x => by
    rw [mulVec_transpose, dotProduct_mulVec]
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
    LinearMap.mem_range, forall_exists_index, ← h1]
  constructor
  · rintro hx _ w rfl
    rw [key, hx, dotProduct_zero]
  · intro h
    have := h _ (observabilityMatrix A C *ᵥ x) rfl
    rw [key] at this
    exact dotProduct_self_eq_zero.1 this

end S17

/-! ## From `Structure/Kalman.lean` -/

section S19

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

end S19

/-! ## From `Structure/Realization.lean` -/

section S22

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsRealization A B C h`: `(A, B, C)` is a realization of the matrix function `h` on
`[0, ∞)`, that is, `h(t) = Ce^{At}B` for all `t ≥ 0`. Its dimension is the size `n` of `A`.
`h` is a function on all of `ℝ`; only `t ≥ 0` is constrained. Two realizations of a common `h`
are equivalent; `exists_isRealization_and_isRealization_iff` states this as equality of the
impulse responses.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.1. -/
@[blueprint "def:isRealization"
  (title := "Realization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $B$ and $C$ be real matrices of sizes
    $n\times m$ and $p\times n$ (with the $m$ columns and the $p$ rows indexed by any finite
    sets), and let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$. The triple $(A, B, C)$ is a
    \emph{realization} of $h$ on $[0, \infty)$ if
    \[
    h(t) = Ce^{At}B \qquad\text{for all } t \ge 0 .
    \]
    The integer $n$ is the \emph{dimension} of the realization. Only the values of $h$ on
    $[0, \infty)$ matter.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.1.
  -/)]
def IsRealization (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (h : ℝ → Matrix κ ι ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → h t = C * NormedSpace.exp ((t : ℝ) • A) * B

/-- `markov A B C k`, the `k`-th Markov parameter `h_k = CA^kB` of `(A, B, C)`, for
`k = 0, 1, 2, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.2. -/
@[blueprint "def:markov"
  (title := "Markov parameters")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, and let $B$ and $C$ be real matrices of
    sizes $n\times m$ and $p\times n$ (with the $m$ columns and the $p$ rows indexed by any
    finite sets). The \emph{Markov parameters} of $(A, B, C)$ are the $p\times m$ matrices
    \[
    h_k = CA^kB, \qquad k = 0, 1, 2, \dots .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.2.
  -/)]
def markov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (k : ℕ) : Matrix κ ι ℝ :=
  C * A ^ k * B

/-- `hankel h r s`, the Hankel matrix `ℋ_{r,s}` of a sequence `h₀, h₁, …` of `p × m` matrices:
the `rp × sm` block matrix whose `(i, j)` block is `h_{i+j}`, `i < r`, `j < s`. Rows are indexed
by `(i, a)`, row `a` of block row `i`, and columns by `(j, b)`, column `b` of block column `j`, as
in `obsMatrixN` and `ctrbMatrixN`. It is defined for all `r, s : ℕ`; `r = 0` or `s = 0` gives an
empty matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.3. -/
@[blueprint "def:hankel"
  (title := "Hankel matrix")
  (statement := /-- Let $h_0, h_1, h_2, \dots$ be real $p\times m$ matrices (with the $p$ rows
    and the $m$ columns indexed by any finite sets) and $r, s \in \mathbb{N}$. The
    \emph{Hankel matrix} $\mathcal{H}_{r,s}$ is the $rp \times sm$ block matrix whose
    $(i, j)$ block is $h_{i+j}$, $i = 0, \dots, r-1$, $j = 0, \dots, s-1$:
    \[
    \mathcal{H}_{r,s} =
    \begin{bmatrix}h_0 & h_1 & \cdots & h_{s-1}\\
          h_1 & h_2 & \cdots & h_s\\
          \vdots & \vdots & & \vdots\\
          h_{r-1} & h_r & \cdots & h_{r+s-2}\end{bmatrix} .
    \]
    For $r = 0$ or $s = 0$ it is the empty matrix.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.3.
  -/)]
def hankel (h : ℕ → Matrix κ ι ℝ) (r s : ℕ) :
    Matrix (Fin r × κ) (Fin s × ι) ℝ :=
  Matrix.of fun q c => h ((q.1 : ℕ) + (c.1 : ℕ)) q.2 c.2

/-- `hankelShift h r s`, the shifted Hankel matrix `ℋ^↑_{r,s}` of a sequence `h₀, h₁, …`: the
same array as `ℋ_{r,s}` (`hankel`) with every index raised by one, so its `(i, j)` block is
`h_{i+j+1}`. It is (definitionally) `ℋ_{r,s}` of the sequence `h₁, h₂, …`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.3. -/
@[blueprint "def:hankelShift"
  (title := "Shifted Hankel matrix")
  (statement := /-- Let $h_0, h_1, h_2, \dots$ be real $p\times m$ matrices (with the $p$ rows
    and the $m$ columns indexed by any finite sets) and $r, s \in \mathbb{N}$. The
    \emph{shifted Hankel matrix} $\mathcal{H}^{\uparrow}_{r,s}$ is the $rp \times sm$ block
    matrix whose $(i, j)$ block is $h_{i+j+1}$, $i = 0, \dots, r-1$, $j = 0, \dots, s-1$: the
    Hankel matrix (\cref{def:hankel}) $\mathcal{H}_{r,s}$ of the sequence
    $h_1, h_2, h_3, \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.3.
  -/)]
def hankelShift (h : ℕ → Matrix κ ι ℝ) (r s : ℕ) :
    Matrix (Fin r × κ) (Fin s × ι) ℝ :=
  Matrix.of fun q c => h ((q.1 : ℕ) + (c.1 : ℕ) + 1) q.2 c.2

/-- `hankelRank h`, the Hankel rank `ρ(h) = max_{r,s} rank ℋ_{r,s}` of a sequence `h₀, h₁, …`
(`hankel`), written as a supremum in `ℕ`. If the ranks are unbounded the supremum is a junk
value; for the Markov parameters of a realization of dimension `n` they are bounded by `n`
(`rank_hankel_markov_le`), the maximum is attained, and `ρ(h) = rank ℋ_{n,n}`
(`hankelRank_markov_eq_rank_hankel`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "def:hankelRank"
  (title := "Hankel rank")
  (statement := /-- Let $h_0, h_1, h_2, \dots$ be real $p\times m$ matrices (with the $p$ rows
    and the $m$ columns indexed by any finite sets). The \emph{Hankel rank} of the sequence is
    \[
    \rho(h) = \sup_{r \in \mathbb{N}} \, \sup_{s \in \mathbb{N}}
    \operatorname{rank}\,\mathcal{H}_{r,s} ,
    \]
    with $\mathcal{H}_{r,s}$ the Hankel matrix (\cref{def:hankel}) and the suprema taken in
    $\mathbb{N}$ (where the supremum of an unbounded set is $0$, a junk value). For the Markov
    parameters of a realization of dimension $n$ the ranks are bounded by $n$
    (\cref{thm:rank-hankel-markov-le}), the supremum is a maximum, and it equals
    $\operatorname{rank}\,\mathcal{H}_{n,n}$ (\cref{thm:hankelRank-markov-eq-rank-hankel}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)]
noncomputable def hankelRank (h : ℕ → Matrix κ ι ℝ) : ℕ :=
  ⨆ r : ℕ, ⨆ s : ℕ, (hankel h r s).rank

/-- `(A, B, C)` is a minimal realization of `h`: it is a realization of `h` (`IsRealization`),
and every realization `(A', B', C')` of `h`, of any dimension `k`, has `n ≤ k`. No realization
of `h` has smaller dimension.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.5. -/
@[blueprint "def:isMinimalRealization"
  (title := "Minimal realization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $h : \mathbb{R} \to \mathbb{R}^{p\times m}$. The triple
    $(A, B, C)$ is a \emph{minimal realization} of $h$ if it is a realization of $h$
    (\cref{def:isRealization}) and every realization
    $(\tilde A, \tilde B, \tilde C)$ of $h$, with $\tilde A \in \mathbb{R}^{k\times k}$ for any
    $k$, has $n \le k$: no realization of $h$ has smaller dimension.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.5.
  -/)]
def IsMinimalRealization (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (h : ℝ → Matrix κ ι ℝ) : Prop :=
  IsRealization A B C h ∧
    ∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) ι ℝ)
      (C' : Matrix κ (Fin k) ℝ), IsRealization A' B' C' h → n ≤ k

/-- `l16:def:realization` `(A, B, C)` is a realization of `h` iff `h(t) = Ce^{At}B` for all
`t ≥ 0` (`IsRealization`, unfolded); two realizations are equivalent (realizations of
the same `h`) iff their impulse responses agree on `t ≥ 0`.
DECISION: "equivalent" is not a separate definition: it is this equality of impulse
responses, which is how `markov_determines` states it. -/
private theorem realization_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {k : ℕ}
    (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) :
    (IsRealization A B C h ↔ ∀ t : ℝ, 0 ≤ t → h t = C * NormedSpace.exp ((t : ℝ) • A) * B) ∧
    ((∃ g : ℝ → Matrix (Fin p) (Fin m) ℝ, IsRealization A B C g ∧ IsRealization A' B' C' g) ↔
      ∀ t : ℝ, 0 ≤ t → C * NormedSpace.exp ((t : ℝ) • A) * B = C' * NormedSpace.exp ((t : ℝ) • A')
          * B') := by
  refine ⟨Iff.rfl, ?_, ?_⟩
  · rintro ⟨g, hg, hg'⟩ t ht
    rw [← hg t ht, hg' t ht]
  · intro hh
    exact ⟨fun t => C * NormedSpace.exp ((t : ℝ) • A) * B, fun _ _ => rfl, fun t ht => hh t ht⟩

/-- `l16:def:markov` The Markov parameters of `(A, B, C)` are `h_k = CA^kB` (`markov`,
unfolded). -/
private theorem markov_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) :
    markov A B C k = C * A ^ k * B := by
  rfl

/-- Helper (no book label, l16:pro:markov): the entry `(a, b)` of `C e^{At} X` has derivative
the entry `(a, b)` of `C e^{At} A X`. -/
theorem hasDerivAt_mul_expm_mul_apply {κ ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (X : Matrix (Fin n) ι ℝ)
    (a : κ) (b : ι) (t : ℝ) :
    HasDerivAt (fun s => (C * NormedSpace.exp ((s : ℝ) • A) * X) a b) ((C * NormedSpace.exp ((t :
        ℝ) • A) * (A * X)) a b) t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (C * M * X) a b
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
  have e : L (NormedSpace.exp ((t : ℝ) • A) * A) = (C * NormedSpace.exp ((t : ℝ) • A) * (A * X)) a
      b := by
    change (C * (NormedSpace.exp ((t : ℝ) • A) * A) * X) a b = _
    simp only [Matrix.mul_assoc]
  exact h.congr_deriv e

/-- Helper (no book label, l16:pro:markov): equal impulse responses on `t ≥ 0` give
`Ce^{At}AʲB = C'e^{A't}A'ʲB'` for every `j` and `t > 0`. -/
theorem mul_expm_mul_pow_mul_eq_of_impulse_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → C * NormedSpace.exp ((t : ℝ) • A) * B = C' * NormedSpace.exp ((t : ℝ) •
        A') * B') (j : ℕ) :
    ∀ t : ℝ, 0 < t → C * NormedSpace.exp ((t : ℝ) • A) * (A ^ j * B) = C' * NormedSpace.exp ((t :
        ℝ) • A') * (A' ^ j * B') := by
  induction j with
  | zero => intro t ht; simpa using h t ht.le
  | succ j ih =>
    intro t ht
    ext a b
    have hG := (hasDerivAt_mul_expm_mul_apply A C (A ^ j * B) a b t).sub
      (hasDerivAt_mul_expm_mul_apply A' C' (A' ^ j * B') a b t)
    have hev : (fun s => (C * NormedSpace.exp ((s : ℝ) • A) * (A ^ j * B)) a b - (C' *
        NormedSpace.exp ((s : ℝ) • A') * (A' ^ j * B')) a b)
        =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [ih s hs, sub_self]
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have := hG.unique h0
    rw [sub_eq_zero] at this
    simpa only [pow_succ', Matrix.mul_assoc] using this

/-- Two realizations `(A, B, C)` and `(A', B', C')`, of possibly different dimensions `n` and
`k`, have the same impulse response on `t ≥ 0`, `Ce^{At}B = C'e^{A't}B'`, iff they have the same
Markov parameters, `CA^jB = C'A'^jB'` for every `j` (`markov`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.1. -/
@[blueprint "thm:markov-determines"
  (title := "Markov parameters determine the impulse response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $A' \in \mathbb{R}^{k\times k}$,
    $B' \in \mathbb{R}^{k\times m}$, $C' \in \mathbb{R}^{p\times k}$. Then
    \[
    Ce^{At}B = C'e^{A't}B' \ \text{ for all } t \ge 0
    \quad\Longleftrightarrow\quad
    CA^jB = C'A'^jB' \ \text{ for all } j \in \mathbb{N} ,
    \]
    that is, two realizations are equivalent (\cref{def:isRealization}) if and only if they have
    the same Markov parameters (\cref{def:markov}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.1.
  -/)
  (proof := /-- ($\Rightarrow$) Since $\frac{d}{dt}e^{At} = e^{At}A$, the function
    $t \mapsto Ce^{At}A^jB$ has derivative $Ce^{At}A^{j+1}B$. By induction on $j$, the
    functions $Ce^{At}A^jB$ and $C'e^{A't}A'^jB'$ agree for $t > 0$: they agree for $j = 0$, and
    if they agree on the open set $t > 0$ so do their derivatives. Both sides are continuous in
    $t$ and $0$ lies in the closure of $(0, \infty)$, so they agree at $t = 0$, which gives
    $CA^jB = C'A'^jB'$.

    ($\Leftarrow$) The exponential series converges for every $t$, so
    $Ce^{At}B = \sum_{j\ge0} CA^jB\,t^j/j!$ (\cref{thm:hasSum-mul-expm-mul}), which depends on
    the realization only through its Markov parameters. -/)]
theorem markov_determines (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ t : ℝ, 0 ≤ t → C * NormedSpace.exp ((t : ℝ) • A) * B = C' * NormedSpace.exp ((t : ℝ) • A') *
        B') ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' := by
  constructor
  · intro h j
    have hpos := mul_expm_mul_pow_mul_eq_of_impulse_eq A B C A' B' C' h j
    have hcl : IsClosed {t : ℝ | C * NormedSpace.exp ((t : ℝ) • A) * (A ^ j * B) = C' *
        NormedSpace.exp ((t : ℝ) • A') * (A' ^ j * B')} :=
      isClosed_eq ((continuous_const.matrix_mul (continuous_expm A)).matrix_mul continuous_const)
        ((continuous_const.matrix_mul (continuous_expm A')).matrix_mul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
    have := hcl.closure_subset_iff.mpr (fun t ht => hpos t ht) h0
    simpa [expm_zero, Matrix.mul_assoc] using this
  · intro h t _
    exact mul_expm_mul_eq_of_mul_pow_mul_eq A B C A' B' C' h t

/-- The zero-state responses of the discrete-time systems `x(t+1) = Ax(t) + Bu(t)`,
`y(t) = Cx(t)` and `x(t+1) = A'x(t) + B'u(t)`, `y(t) = C'x(t)` (`dtState` from `x(0) = 0`)
agree for every input sequence `u` at every time `t` iff the Markov parameters agree,
`CA^jB = C'A'^jB'` for every `j` (`markov`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.1. -/
@[blueprint "thm:markov-determines-dt"
  (title := "Discrete time: Markov parameters determine the zero-state response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $A' \in \mathbb{R}^{k\times k}$,
    $B' \in \mathbb{R}^{k\times m}$, $C' \in \mathbb{R}^{p\times k}$. For an input sequence
    $u : \mathbb{N} \to \mathbb{R}^m$ let $x$ and $x'$ be the states of
    $x(t+1) = Ax(t) + Bu(t)$ and $x'(t+1) = A'x'(t) + B'u(t)$ with $x(0) = 0$, $x'(0) = 0$. Then
    $Cx(t) = C'x'(t)$ for every input sequence $u$ and every $t \in \mathbb{N}$ if and only if
    \[
    CA^jB = C'A'^jB' \qquad \text{for all } j \in \mathbb{N}
    \]
    (\cref{def:markov}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.1.
  -/)
  (proof := /-- From $x(0) = 0$ the output is the convolution
    \[
    Cx(t) = \sum_{i=0}^{t-1} CA^{t-1-i}Bu(i) ,
    \]
    so equal Markov parameters give equal outputs for every input. Conversely, the input
    $u(0) = e_b$, $u(i) = 0$ for $i \ge 1$, gives $Cx(j + 1) = CA^jBe_b$, the $b$-th column of
    $CA^jB$; equal outputs therefore give equal Markov parameters column by column. -/)]
theorem markov_determines_dt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (t : ℕ), C *ᵥ dtState A B 0 u t = C' *ᵥ dtState A' B' 0 u t) ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' := by
  have hform : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin l) ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ),
      C *ᵥ dtState A B 0 u t = ∑ i : Fin t, (C * A ^ (t - 1 - i) * B) *ᵥ u i := by
    intro l A B C u t
    rw [dtState_eq, mulVec_zero, zero_add, mulVec_sum]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h j
    ext a b
    let u : ℕ → Fin m → ℝ := fun i => if i = 0 then Pi.single b 1 else 0
    have key : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin l) ℝ), (C *ᵥ dtState A B 0 u (j + 1)) a = (C * A ^ j * B) a b := by
      intro l A B C
      rw [hform, Finset.sum_eq_single (0 : Fin (j + 1))]
      · simp [u]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [u, this]
      · simp
    rw [← key A B C, ← key A' B' C', h u (j + 1)]
  · intro h u t
    rw [hform, hform]
    simp only [h]

/-- `l16:def:hankel` The `(i, j)` block of `ℋ_{r,s}` is `h_{i+j}` and that of `ℋ^↑_{r,s}` is
`h_{i+j+1}`; `ℋ^↑_{r,s}` is `ℋ_{r,s}` of the sequence with every index raised by one
(`hankel`, `hankelShift`, unfolded).
DECISION: defined for all `r, s : ℕ` (`r = 0` or `s = 0` gives an empty matrix); the book's
`r, s ≥ 1` is a hypothesis wherever it matters. -/
private theorem hankel_spec (h : ℕ → Matrix (Fin p) (Fin m) ℝ) (r s : ℕ) :
    (∀ (i : Fin r) (j : Fin s) (a : Fin p) (b : Fin m),
      hankel h r s (i, a) (j, b) = h ((i : ℕ) + (j : ℕ)) a b) ∧
    (∀ (i : Fin r) (j : Fin s) (a : Fin p) (b : Fin m),
      hankelShift h r s (i, a) (j, b) = h ((i : ℕ) + (j : ℕ) + 1) a b) ∧
    hankelShift h r s = hankel (fun k => h (k + 1)) r s := by
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- `l16:pro:factor` With `h_k = CA^kB`, `ℋ_{r,s} = 𝒪_r 𝒞_s` and `ℋ^↑_{r,s} = 𝒪_r A 𝒞_s`, where
`𝒪_r = obsMatrixN A C r`, `𝒞_s = ctrbMatrixN A B s`; consequently `rank ℋ_{r,s} ≤ n`. -/
private theorem hankel_factor (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s ∧
    hankelShift (markov A B C) r s = obsMatrixN A C r * A * ctrbMatrixN A B s ∧
    (hankel (markov A B C) r s).rank ≤ n := by
  have h1 : hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have : C * A ^ ((i : ℕ) + (j : ℕ)) * B = (C * A ^ (i : ℕ)) * (A ^ (j : ℕ) * B) := by
      rw [pow_add]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    change (C * A ^ ((i : ℕ) + (j : ℕ)) * B) a b =
      ∑ l, (C * A ^ (i : ℕ)) a l * (A ^ (j : ℕ) * B) l b
    rw [this, Matrix.mul_apply]
  refine ⟨h1, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    have : C * A ^ ((i : ℕ) + (j : ℕ) + 1) * B =
        (C * A ^ (i : ℕ)) * A * (A ^ (j : ℕ) * B) := by
      rw [show (i : ℕ) + (j : ℕ) + 1 = (i : ℕ) + 1 + (j : ℕ) by omega, pow_add, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    change (C * A ^ ((i : ℕ) + (j : ℕ) + 1) * B) a b =
      ∑ l, (C * A ^ (i : ℕ) * A) a l * (A ^ (j : ℕ) * B) l b
    rw [this, Matrix.mul_apply]
  · rw [h1]
    exact (rank_mul_le_right _ _).trans (rank_le_card_height _ |>.trans (by simp))

/-- Helper (no book label, l16:pro:stabilize): `𝒪_N(A, C) = 𝒞_N(Aᵀ, Cᵀ)ᵀ`. -/
theorem obsMatrixN_eq_transpose_ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    obsMatrixN A C N = (ctrbMatrixN Aᵀ Cᵀ N)ᵀ := by
  ext ⟨i, a⟩ l
  simp only [obsMatrixN, ctrbMatrixN, of_apply, transpose_apply]
  rw [← transpose_pow, ← transpose_mul, transpose_apply]

/-- Helper (no book label, l16:pro:stabilize): the kernel of `Mᵀ` is determined by the range
of `M`. -/
theorem ker_transpose_eq_of_range_eq {α β β' : Type} [Fintype α] [Fintype β] [Fintype β']
    (M : Matrix α β ℝ) (M' : Matrix α β' ℝ)
    (h : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) :
    LinearMap.ker Mᵀ.mulVecLin = LinearMap.ker M'ᵀ.mulVecLin := by
  have key : ∀ {γ : Type} [Fintype γ] (N : Matrix α γ ℝ) (x : α → ℝ),
      x ∈ LinearMap.ker Nᵀ.mulVecLin ↔ ∀ y ∈ LinearMap.range N.mulVecLin, x ⬝ᵥ y = 0 := by
    intro γ _ N x
    classical
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · rintro hx _ ⟨v, rfl⟩
      rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, hx, zero_dotProduct]
    · intro hx
      ext c
      have := hx _ ⟨Pi.single c 1, rfl⟩
      rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single,
        mul_one] at this
      exact this
  ext x
  exact (key M x).trans (h ▸ (key M' x).symm)

/-- Helper (no book label, l16:pro:stabilize): `rank (OK)` depends only on `ker O` and
`range K`. -/
theorem rank_mul_eq_of_ker_eq_of_range_eq {α α' β β' : Type} [Fintype β] [Fintype β']
    (O : Matrix α (Fin n) ℝ) (O' : Matrix α' (Fin n) ℝ) (K : Matrix (Fin n) β ℝ)
    (K' : Matrix (Fin n) β' ℝ) (hO : LinearMap.ker O.mulVecLin = LinearMap.ker O'.mulVecLin)
    (hK : LinearMap.range K.mulVecLin = LinearMap.range K'.mulVecLin) :
    (O * K).rank = (O' * K').rank := by
  have aux : ∀ {α β : Type} [Fintype β] (O : Matrix α (Fin n) ℝ)
      (K : Matrix (Fin n) β ℝ), (O * K).rank +
        Module.finrank ℝ ((LinearMap.ker O.mulVecLin).comap
          (LinearMap.range K.mulVecLin).subtype) =
        Module.finrank ℝ (LinearMap.range K.mulVecLin) := by
    intro α β _ O K
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.range_subtype
      (LinearMap.range K.mulVecLin), ← LinearMap.range_comp, ← LinearMap.ker_comp,
      Submodule.range_subtype]
    exact LinearMap.finrank_range_add_finrank_ker _
  have h1 := aux O K
  have h2 := aux O' K'
  rw [hO, hK] at h1
  omega

/-- `rank ℋ_{r,s}` is nondecreasing in `r`: for any sequence `h₀, h₁, …` of matrices and
`r ≤ r'`, `rank ℋ_{r,s} ≤ rank ℋ_{r',s}` (`hankel`). This is the monotonicity in `r` of
Proposition 16.3, for every sequence, not only Markov parameters.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.3. -/
@[blueprint "thm:rank-hankel-mono-left"
  (title := "The rank of a Hankel matrix is nondecreasing in the number of block rows")
  (latexEnv := "lemma")
  (statement := /-- Let $h_0, h_1, h_2, \dots$ be real matrices of a common size (rows and
    columns indexed by finite sets) and let $r \le r'$ and $s$ be natural numbers. Then the
    Hankel matrices (\cref{def:hankel}) satisfy
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} \le \operatorname{rank}\,\mathcal{H}_{r',s} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.3.
  -/)
  (proof := /-- $\mathcal{H}_{r,s}$ consists of the first $r$ block rows of
    $\mathcal{H}_{r',s}$, and the rank of a submatrix is at most the rank of the matrix. -/)]
theorem rank_hankel_mono_left {κ ι : Type*} [Fintype ι]
    (h : ℕ → Matrix κ ι ℝ) (r r' s : ℕ) (hr : r ≤ r') :
    (hankel h r s).rank ≤ (hankel h r' s).rank := by
  have : hankel h r s =
      (hankel h r' s).submatrix (fun q : Fin r × κ => (Fin.castLE hr q.1, q.2)) id := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [hankel]
  rw [this]
  exact rank_submatrix_le _ _ _

/-- `rank ℋ_{r,s}` is nondecreasing in `s`: for any sequence `h₀, h₁, …` of matrices and
`s ≤ s'`, `rank ℋ_{r,s} ≤ rank ℋ_{r,s'}` (`hankel`). This is the monotonicity in `s` of
Proposition 16.3, for every sequence, not only Markov parameters.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.3. -/
@[blueprint "thm:rank-hankel-mono-right"
  (title := "The rank of a Hankel matrix is nondecreasing in the number of block columns")
  (latexEnv := "lemma")
  (statement := /-- Let $h_0, h_1, h_2, \dots$ be real matrices of a common size (rows and
    columns indexed by finite sets) and let $r$ and $s \le s'$ be natural numbers. Then the
    Hankel matrices (\cref{def:hankel}) satisfy
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} \le \operatorname{rank}\,\mathcal{H}_{r,s'} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.3.
  -/)
  (proof := /-- $\mathcal{H}_{r,s}$ consists of the first $s$ block columns of
    $\mathcal{H}_{r,s'}$, and the rank of a submatrix is at most the rank of the matrix. -/)]
theorem rank_hankel_mono_right {κ ι : Type*} [Fintype ι]
    (h : ℕ → Matrix κ ι ℝ) (r s s' : ℕ) (hs : s ≤ s') :
    (hankel h r s).rank ≤ (hankel h r s').rank := by
  have : hankel h r s =
      (hankel h r s').submatrix id (fun q : Fin s × ι => (Fin.castLE hs q.1, q.2)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [hankel]
  rw [this]
  exact rank_submatrix_le _ _ _

/-- `l16:pro:stabilize` Rank stabilization. For the Markov parameters of a realization of
dimension `n`: `𝓝(𝒪_r) = 𝓝(𝒪_n)` for `r ≥ n`, `ℛ(𝒞_s) = ℛ(𝒞_n)` for `s ≥ n`,
`rank ℋ_{r,s} = rank ℋ_{n,n}` for `r, s ≥ n`, and `rank ℋ_{r,s}` is nondecreasing in `r` and in
`s`. -/
private theorem rank_stabilizes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r : ℕ, n ≤ r →
      LinearMap.ker (obsMatrixN A C r).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin) ∧
    (∀ s : ℕ, n ≤ s → LinearMap.range (ctrbMatrixN A B s).mulVecLin =
      LinearMap.range (ctrbMatrixN A B n).mulVecLin) ∧
    (∀ r s : ℕ, n ≤ r → n ≤ s →
      (hankel (markov A B C) r s).rank = (hankel (markov A B C) n n).rank) ∧
    (∀ r r' s : ℕ, r ≤ r' →
      (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) r' s).rank) ∧
    (∀ r s s' : ℕ, s ≤ s' →
      (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) r s').rank) := by
  have hO : ∀ r : ℕ, n ≤ r →
      LinearMap.ker (obsMatrixN A C r).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin := by
    intro r hr
    rw [obsMatrixN_eq_transpose_ctrbMatrixN, obsMatrixN_eq_transpose_ctrbMatrixN]
    exact ker_transpose_eq_of_range_eq _ _ ((range_ctrbMatrixN_const Aᵀ Cᵀ).1 r hr)
  have hK := (range_ctrbMatrixN_const A B).1
  refine ⟨hO, hK, ?_, rank_hankel_mono_left _, rank_hankel_mono_right _⟩
  intro r s hr hs
  rw [(hankel_factor A B C r s).1, (hankel_factor A B C n n).1]
  exact rank_mul_eq_of_ker_eq_of_range_eq _ _ _ _ (hO r hr) (hK s hs)

/-- The impulse response is the series of the Markov parameters:
`Ce^{At}B = ∑ₖ (tᵏ/k!) CAᵏB` for every `t ∈ ℝ`, as a `HasSum`. This is the last part of
George's `hankelRank_spec` (`h(t) = ∑ₖ hₖ tᵏ/k!`, with `hₖ = markov A B C k`, definitionally
`CAᵏB`), for `B` and `C` with rows and columns indexed by any types.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "thm:hasSum-mul-expm-mul"
  (title := "The impulse response is the series of the Markov parameters")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$ (the $m$ columns and $p$ rows indexed by any types), and let
    $t \in \mathbb{R}$. With the Markov parameters $h_k = CA^kB$ (\cref{def:markov}), the series
    \[
    \sum_{k=0}^\infty \frac{t^k}{k!}\,h_k
    \]
    converges, and its sum is $Ce^{At}B$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)
  (proof := /-- The exponential series $e^{At} = \sum_{k\ge0} (tA)^k/k!$ converges, and
    $M \mapsto CMB$ is a continuous linear map, so it maps the series termwise:
    $Ce^{At}B = \sum_{k\ge0} C\,\frac{t^kA^k}{k!}\,B = \sum_{k\ge0} \frac{t^k}{k!}\,CA^kB$. -/)]
theorem hasSum_mul_expm_mul {κ ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (C : Matrix κ (Fin n) ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (C * A ^ k * B)) (C * NormedSpace.exp ((t :
        ℝ) • A) * B) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix κ ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C * M * B
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h1 : HasSum (fun k : ℕ => L ((k.factorial⁻¹ : ℝ) • (t • A) ^ k)) (C * NormedSpace.exp ((t :
      ℝ) • A) * B) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL L
  convert h1 using 1
  funext k
  change _ = C * ((k.factorial⁻¹ : ℝ) • (t • A) ^ k) * B
  rw [smul_pow, smul_smul, Matrix.mul_smul, Matrix.smul_mul, div_eq_inv_mul]

/-- `l16:def:hankelrank` For the Markov parameters of a realization of dimension `n`, the Hankel
rank `ρ(h) = max_{r,s} rank ℋ_{r,s}` (`hankelRank`) bounds every `rank ℋ_{r,s}`, is
attained, and equals `rank ℋ_{n,n}`; the same holds with the dimension `k` of any other
realization with the same Markov parameters; and the impulse response is
`h(t) = ∑ₖ hₖ tᵏ / k!`. -/
private theorem hankelRank_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r s : ℕ, (hankel (markov A B C) r s).rank ≤ hankelRank (markov A B C)) ∧
    (∃ r s : ℕ, (hankel (markov A B C) r s).rank = hankelRank (markov A B C)) ∧
    hankelRank (markov A B C) = (hankel (markov A B C) n n).rank ∧
    (∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
      (C' : Matrix (Fin p) (Fin k) ℝ), (∀ j : ℕ, markov A' B' C' j = markov A B C j) →
        hankelRank (markov A B C) = (hankel (markov A B C) k k).rank) ∧
    ∀ t : ℝ, HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • markov A B C k)
      (C * NormedSpace.exp ((t : ℝ) • A) * B) := by
  have main : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin l) ℝ),
      (∀ r s : ℕ, (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) l l).rank) ∧
      hankelRank (markov A B C) = (hankel (markov A B C) l l).rank := by
    intro l A B C
    obtain ⟨-, -, hst, hmr, hms⟩ := rank_stabilizes A B C
    have hb : ∀ r s : ℕ,
        (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) l l).rank := by
      intro r s
      calc (hankel (markov A B C) r s).rank
          ≤ (hankel (markov A B C) (max r l) s).rank := hmr _ _ _ (le_max_left _ _)
        _ ≤ (hankel (markov A B C) (max r l) (max s l)).rank := hms _ _ _ (le_max_left _ _)
        _ = _ := hst _ _ (le_max_right _ _) (le_max_right _ _)
    have hbdd : ∀ r : ℕ, BddAbove (Set.range fun s => (hankel (markov A B C) r s).rank) :=
      fun r => ⟨_, by rintro _ ⟨s, rfl⟩; exact hb r s⟩
    have hsup : ∀ r : ℕ, (⨆ s : ℕ, (hankel (markov A B C) r s).rank) ≤
        (hankel (markov A B C) l l).rank := fun r => ciSup_le (hb r)
    refine ⟨hb, le_antisymm (ciSup_le hsup) ?_⟩
    calc (hankel (markov A B C) l l).rank ≤ ⨆ s : ℕ, (hankel (markov A B C) l s).rank :=
          le_ciSup (hbdd l) l
      _ ≤ hankelRank (markov A B C) :=
          le_ciSup (f := fun r => ⨆ s : ℕ, (hankel (markov A B C) r s).rank)
            ⟨_, by rintro _ ⟨r, rfl⟩; exact hsup r⟩ l
  obtain ⟨hb, heq⟩ := main A B C
  refine ⟨fun r s => heq ▸ hb r s, ⟨n, n, heq.symm⟩, heq, ?_, ?_⟩
  · intro k A' B' C' hk
    have hf : markov A' B' C' = markov A B C := funext hk
    rw [← hf]
    exact (main A' B' C').2
  · intro t
    exact hasSum_mul_expm_mul A B C t

/-- `l16:def:minimal` A realization of `h` is minimal iff no realization of `h` has smaller
dimension (`IsMinimalRealization`, unfolded). -/
private theorem minimal_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : ℝ → Matrix (Fin p) (Fin m) ℝ) :
    IsMinimalRealization A B C h ↔
      IsRealization A B C h ∧
        ∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
          (C' : Matrix (Fin p) (Fin k) ℝ), IsRealization A' B' C' h → n ≤ k := by
  exact Iff.rfl

/-- `l16:thm:hokalman` (part: the data used) `ℋ_{N,N}` and `ℋ^↑_{N,N}` use exactly the first `2N`
parameters `h₀, …, h_{2N-1}`: sequences that agree there have the same two matrices. -/
private theorem hankel_uses_first (N : ℕ) (h h' : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (hh : ∀ j : ℕ, j < 2 * N → h j = h' j) :
    hankel h N N = hankel h' N N ∧ hankelShift h N N = hankelShift h' N N := by
  constructor
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hankel, of_apply]
    rw [hh _ (by omega)]
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hankelShift, of_apply]
    rw [hh _ (by omega)]

/-- Helper (no book label, l16:lem:factor): a matrix of full column rank `n` has a left inverse. -/
theorem exists_left_inverse_of_rank_eq {ι : Type*} [Fintype ι] (O : Matrix ι (Fin n) ℝ) (hO :
    O.rank = n) :
    ∃ L : Matrix (Fin n) ι ℝ, L * O = 1 := by
  have hu : IsUnit (Oᵀ * O) :=
    (rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_transpose_mul_self, hO])
  exact ⟨(Oᵀ * O)⁻¹ * Oᵀ, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]⟩

/-- Helper (no book label, l16:lem:factor): a matrix of full row rank `n` has a right inverse. -/
theorem exists_right_inverse_of_rank_eq {κ : Type*} [Fintype κ] (K : Matrix (Fin n) κ ℝ) (hK :
    K.rank = n) :
    ∃ R : Matrix κ (Fin n) ℝ, K * R = 1 := by
  have hu : IsUnit (K * Kᵀ) :=
    (rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_self_mul_transpose, hK])
  exact ⟨Kᵀ * (K * Kᵀ)⁻¹, by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]⟩

/-- Helper (no book label, l16:lem:factor): `fullRank_factorization` for any finite row/column
index types. -/
theorem fullRank_factorization_of_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (O O' : Matrix ι (Fin n) ℝ) (K K' : Matrix (Fin n) κ ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : O * K = O' * K') :
    (∃! T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ O' = O * T ∧ K' = T⁻¹ * K) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det → O' = O * T → K' = T⁻¹ * K →
      (∀ R : Matrix κ (Fin n) ℝ, K' * R = 1 → T = K * R) ∧
      (∀ L : Matrix (Fin n) ι ℝ, L * O' = 1 → T⁻¹ = L * O) := by
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank_eq O hO
  obtain ⟨L', hL'⟩ := exists_left_inverse_of_rank_eq O' hO'
  obtain ⟨R, hR⟩ := exists_right_inverse_of_rank_eq K hK
  obtain ⟨R', hR'⟩ := exists_right_inverse_of_rank_eq K' hK'
  have hO'eq : O' = O * (K * R') := by
    rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, hR', Matrix.mul_one]
  have hK'eq : K' = L' * O * K := by
    rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hL', Matrix.one_mul]
  have hTU : K * R' * (L' * O) = 1 := by
    calc K * R' * (L' * O) = (L * O) * (K * R' * (L' * O)) * (K * R) := by
          rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
      _ = L * (O * (K * R') * (L' * O * K)) * R := by simp only [Matrix.mul_assoc]
      _ = L * (O * K) * R := by rw [← hO'eq, ← hK'eq, hf]
      _ = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one, hL]
  have hTdet : IsUnit (K * R').det := Matrix.isUnit_det_of_right_inverse hTU
  have hTinv : (K * R')⁻¹ = L' * O := Matrix.inv_eq_right_inv hTU
  refine ⟨⟨K * R', ⟨hTdet, hO'eq, by rw [hTinv]; exact hK'eq⟩, ?_⟩, ?_⟩
  · rintro T₁ ⟨-, h1, -⟩
    rw [show T₁ = L * O' by rw [h1, ← Matrix.mul_assoc, hL, Matrix.one_mul], hO'eq,
      ← Matrix.mul_assoc, hL, Matrix.one_mul]
  · intro T hT hOT hKT
    refine ⟨fun R₁ hR₁ => ?_, fun L₁ hL₁ => ?_⟩
    · have : K = T * K' := by
        rw [hKT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
      rw [this, Matrix.mul_assoc, hR₁, Matrix.mul_one]
    · have : O = O' * T⁻¹ := by
        rw [hOT, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
      rw [this, ← Matrix.mul_assoc, hL₁, Matrix.one_mul]

/-- `l16:lem:factor` Full-rank factorizations. If `ℋ ∈ ℝ^{q×ℓ}` has rank `n` and
`ℋ = 𝒪𝒞 = 𝒪'𝒞'` with `𝒪, 𝒪' ∈ ℝ^{q×n}` of full column rank and `𝒞, 𝒞' ∈ ℝ^{n×ℓ}` of full row
rank, there is a unique invertible `T` with `𝒪' = 𝒪T`, `𝒞' = T⁻¹𝒞`; moreover `T = 𝒞𝒞'^♯` for
every right inverse `𝒞'^♯` of `𝒞'` and `T⁻¹ = 𝒪'^♯𝒪` for every left inverse `𝒪'^♯` of `𝒪'`. -/
private theorem fullRank_factorization {q l : ℕ} (H : Matrix (Fin q) (Fin l) ℝ) (hH : H.rank = n)
    (O O' : Matrix (Fin q) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin l) ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : H = O * K) (hf' : H = O' * K') :
    (∃! T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ O' = O * T ∧ K' = T⁻¹ * K) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det → O' = O * T → K' = T⁻¹ * K →
      (∀ R : Matrix (Fin l) (Fin n) ℝ, K' * R = 1 → T = K * R) ∧
      (∀ L : Matrix (Fin n) (Fin q) ℝ, L * O' = 1 → T⁻¹ = L * O) := by
  -- `rank ℋ = n` follows from the other hypotheses; it is not needed.
  have _ := hH
  exact fullRank_factorization_of_fintype O O' K K' hO hO' hK hK' (hf ▸ hf')

/-- Helper (no book label, l16:thm:hankelrank): `rank (𝒪𝒞) + dim (ℛ(𝒞) ∩ 𝓝(𝒪)) = dim ℛ(𝒞)`. -/
theorem rank_mul_add_finrank_range_inf_ker {ι κ : Type*} [Fintype κ]
    (O : Matrix ι (Fin n) ℝ) (K : Matrix (Fin n) κ ℝ) :
    (O * K).rank + Module.finrank ℝ (LinearMap.range K.mulVecLin ⊓ LinearMap.ker O.mulVecLin :
      Submodule ℝ (Fin n → ℝ)) = Module.finrank ℝ (LinearMap.range K.mulVecLin) := by
  set S := LinearMap.range K.mulVecLin
  have h1 : (O * K).rank = Module.finrank ℝ (LinearMap.range (O.mulVecLin.domRestrict S)) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_domRestrict]
  have h2 : Module.finrank ℝ (S ⊓ LinearMap.ker O.mulVecLin : Submodule ℝ (Fin n → ℝ)) =
      Module.finrank ℝ (LinearMap.ker (O.mulVecLin.domRestrict S)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [h1, h2, LinearMap.finrank_range_add_finrank_ker]

/-- `l16:thm:hankelrank` Hankel rank and the Kalman decomposition: `rank ℋ_{n,n} = rank (𝒪𝒞)
= n₁`, `n₁ = dim Z₁` the dimension of the controllable and observable part (l15:thm:kalman);
in particular `ρ(h) = n` iff `(A, B)` is controllable and `(A, C)` observable.
DECISION: `𝒪`, `𝒞` are the `n`-block Kalman matrices `observabilityMatrix A C`,
`controllabilityMatrix A B`; `n₁`
is `dim Z₁ = finrank (kalZ A B C 0)`, the size of the first block of every Kalman basis. -/
private theorem hankelRank_kalman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (hankel (markov A B C) n n).rank = (observabilityMatrix A C * controllabilityMatrix A B).rank ∧
    (observabilityMatrix A C * controllabilityMatrix A B).rank = Module.finrank ℝ (kalZ A B C 0) ∧
    (hankelRank (markov A B C) = n ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T) := by
  have hfac : hankel (markov A B C) n n = observabilityMatrix A C * controllabilityMatrix A B :=
    (hankel_factor A B C n n).1
  have e := rank_mul_add_finrank_range_inf_ker (observabilityMatrix A C) (controllabilityMatrix A B)
  change _ + Module.finrank ℝ (reachableSubspace A B ⊓ unobsSub A C : Submodule ℝ (Fin n → ℝ)) =
    Module.finrank ℝ (reachableSubspace A B) at e
  have hrK : (controllabilityMatrix A B).rank = Module.finrank ℝ (reachableSubspace A B) := rfl
  obtain ⟨d1, d0, d3, d2⟩ := kalman_dims A B C
  beta_reduce at d1 d0 d3 d2
  have hKle : (controllabilityMatrix A B).rank ≤ n := by
    simpa using Matrix.rank_le_card_height (controllabilityMatrix A B)
  have hOle : (observabilityMatrix A C).rank ≤ n := by
    simpa using Matrix.rank_le_card_width (observabilityMatrix A C)
  have h2 : (observabilityMatrix A C * controllabilityMatrix A B).rank = Module.finrank ℝ (kalZ A B
      C 0) := by
    omega
  refine ⟨by rw [hfac], h2, ?_⟩
  rw [(hankelRank_spec A B C).2.2.1, hfac, h2]
  have hc : (∀ T : ℝ, 0 < T → ControllableOn A B T) ↔ (controllabilityMatrix A B).rank = n :=
    ⟨fun h => (controllableOn_iff_rank_ctrb A B one_pos).1 (h 1 one_pos),
      fun h T hT => (controllableOn_iff_rank_ctrb A B hT).2 h⟩
  rw [hc, (kalman_rank_obs A C).2.2]
  omega

/-- Helper (no book label, l16:thm:minimal): every `(A, B, C)` has a Kalman basis (bases of `Z₁,
…, Z₄` in order). -/
theorem exists_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : ∃ P, IsKalmanBasis A B C P := by
  classical
  obtain ⟨-, -, -, -, hint⟩ := kalman_subspaces A B C
  obtain ⟨-, -, hsum⟩ := finrank_kalZ A B C
  obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet A B C
  let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
  have hs : d 0 + d 1 + d 2 + d 3 = n := hsum
  let bas : (r : Fin 4) → Module.Basis (Fin (d r)) ℝ (kalZ A B C r) :=
    fun r => Module.finBasis ℝ _
  let cb := hint.collectedBasis bas
  let off : Fin 4 → ℕ := ![0, d 0, d 0 + d 1, d 0 + d 1 + d 2]
  let e : Fin n → (Σ r : Fin 4, Fin (d r)) := fun j =>
    if h0 : (j : ℕ) < d 0 then ⟨0, ⟨j, h0⟩⟩
    else if h1 : (j : ℕ) < d 0 + d 1 then ⟨1, ⟨j - d 0, by omega⟩⟩
    else if h2 : (j : ℕ) < d 0 + d 1 + d 2 then ⟨2, ⟨j - (d 0 + d 1), by omega⟩⟩
    else ⟨3, ⟨j - (d 0 + d 1 + d 2), by have := j.2; omega⟩⟩
  have hcase : ∀ j : Fin n, off (e j).1 + ((e j).2 : ℕ) = j ∧
      ((j : ℕ) < d 0 → (e j).1 = 0) ∧
      (d 0 ≤ (j : ℕ) → (j : ℕ) < d 0 + d 1 → (e j).1 = 1) ∧
      (d 0 + d 1 ≤ (j : ℕ) → (j : ℕ) < d 0 + d 1 + d 2 → (e j).1 = 2) ∧
      (d 0 + d 1 + d 2 ≤ (j : ℕ) → (e j).1 = 3) := by
    intro j
    by_cases h0 : (j : ℕ) < d 0
    · have hej : e j = ⟨0, ⟨j, h0⟩⟩ := dite_eq_left h0
      rw [hej]
      refine ⟨by simp [off], fun _ => rfl, fun h _ => by omega, fun h _ => by omega,
        fun h => by omega⟩
    by_cases h1 : (j : ℕ) < d 0 + d 1
    · have hej : e j = ⟨1, ⟨j - d 0, by omega⟩⟩ := by simp only [e, dite_eq_right h0, dite_eq_left
        h1]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ _ => rfl, fun h _ => by omega,
        fun h => by omega⟩
    by_cases h2 : (j : ℕ) < d 0 + d 1 + d 2
    · have hej : e j = ⟨2, ⟨j - (d 0 + d 1), by omega⟩⟩ := by
        simp only [e, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ h => by omega, fun _ _ => rfl,
        fun h => by omega⟩
    · have hej : e j = ⟨3, ⟨j - (d 0 + d 1 + d 2), by have := j.2; omega⟩⟩ := by
        simp only [e, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ h => by omega, fun _ h => by omega,
        fun _ => rfl⟩
  have hv : ∀ j : Fin n, off (e j).1 + ((e j).2 : ℕ) = j := fun j => (hcase j).1
  have he : Function.Injective e := by
    intro j j' h
    have := hv j
    rw [h, hv j'] at this
    exact Fin.ext this.symm
  have hblk : ∀ r : Fin 4, ∀ j ∈ kalIdx A B C r, (e j).1 = r := by
    intro r j hj
    fin_cases r
    · change j ∈ kalIdx A B C 0 at hj
      rw [k0, mem_idxSet] at hj
      replace hj : 0 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 := hj
      exact (hcase j).2.1 (by omega)
    · change j ∈ kalIdx A B C 1 at hj
      rw [k1, mem_idxSet] at hj
      replace hj : d 0 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 := hj
      exact (hcase j).2.2.1 (by omega) (by omega)
    · change j ∈ kalIdx A B C 2 at hj
      rw [k2, mem_idxSet] at hj
      replace hj : d 0 + d 1 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 + d 2 := hj
      exact (hcase j).2.2.2.1 (by omega) (by omega)
    · change j ∈ kalIdx A B C 3 at hj
      rw [k3, mem_idxSet] at hj
      replace hj : d 0 + d 1 + d 2 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 + d 2 + d 3 := hj
      exact (hcase j).2.2.2.2 (by omega)
  refine ⟨Matrix.of fun i j => cb (e j) i, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    exact cb.linearIndependent.comp e he
  · intro r j hj
    have hm := hint.collectedBasis_mem bas (e j)
    rw [hblk r j hj] at hm
    exact hm

/-- Helper (no book label, l16:pro:markov): two realizations of the same `h` have the same Markov
parameters. -/
theorem markov_eq_of_isRealization {k : ℕ} {h : ℝ → Matrix (Fin p) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {A' : Matrix (Fin k) (Fin k) ℝ} {B' : Matrix (Fin k) (Fin m) ℝ}
    {C' : Matrix (Fin p) (Fin k) ℝ} (hr : IsRealization A B C h)
    (hr' : IsRealization A' B' C' h) : ∀ j, markov A' B' C' j = markov A B C j := fun j =>
  ((markov_determines A B C A' B' C').1
    (fun t ht => by rw [← hr t ht, ← hr' t ht]) j).symm

/-- Helper (no book label, l16:thm:minimal): `ρ(h)` is at most the dimension of any realization
with the same Markov parameters. -/
theorem hankelRank_markov_le_of_markov_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (heq : ∀ j, markov A' B' C' j = markov A B C j) : hankelRank (markov A B C) ≤ k := by
  rw [(hankelRank_spec A B C).2.2.2.1 k A' B' C' heq,
    show markov A B C = markov A' B' C' from funext fun j => (heq j).symm]
  exact (hankel_factor A' B' C' k k).2.2

/-- A realization `(A, B, C)` of `h` is minimal (`IsMinimalRealization`) iff `(A, B)` is
controllable and `(A, C)` is observable (on every `[0, T]`, `T > 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.2. -/
@[blueprint "thm:minimal-iff"
  (title := "A realization is minimal iff it is controllable and observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a realization of
    $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ (\cref{def:isRealization}). Then $(A, B, C)$ is
    a minimal realization of $h$ (\cref{def:isMinimalRealization}) if and only if $(A, B)$ is
    controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}) and $(A, C)$ is
    observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.2(ii).
  -/)
  (proof := /-- Let $\rho$ be the Hankel rank of the Markov parameters $CA^kB$. If $(A, B, C)$
    is controllable and observable, then $\rho = n$
    (\cref{thm:hankelRank-markov-eq-iff-controllableOn-and-observableOn}). Every realization
    of $h$, of dimension $k$, has the same Markov parameters (Proposition~16.1), and their
    Hankel rank is at most $k$ (Proposition~16.2, Definition~16.4); so $n \le k$, and
    $(A, B, C)$ is minimal.

    Conversely, let $(A, B, C)$ be minimal and let $P$ be a Kalman basis matrix
    (\cref{def:isKalmanBasis}). The block triple $(A_{11}, B_1, C_1)$ is a realization of $h$
    (\cref{thm:mul-exp-smul-mul-eq-of-isKalmanBasis}) of dimension $n_1 = \dim Z_1$
    (\cref{thm:card-kalIdx}), so minimality gives $n \le n_1$. Also
    $\rho = \operatorname{rank}\,\mathcal{H}_{n,n} = n_1$
    (\cref{thm:rank-hankel-markov-eq-rank-observabilityMatrix-mul-controllabilityMatrix},
    \cref{thm:rank-observabilityMatrix-mul-controllabilityMatrix-eq-finrank-kalZ}) and
    $n_1 \le n$. Hence $\rho = n$, and the realization is controllable and observable by
    \cref{thm:hankelRank-markov-eq-iff-controllableOn-and-observableOn}. -/)]
theorem minimal_iff (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) :
    IsMinimalRealization A B C h ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T := by
  obtain ⟨h1, h2, h3⟩ := hankelRank_kalman A B C
  constructor
  · intro hmin
    obtain ⟨P, hP⟩ := exists_isKalmanBasis A B C
    obtain ⟨hio, -, -⟩ := io_map A B C P hP
    have hr1 : IsRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
        (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h :=
      fun t ht => by rw [hr t ht]; exact hio t ht
    have hle := hmin.2 _ _ _ _ hr1
    have hcard := (kalIdx_partition A B C).1 0
    have hOK : (observabilityMatrix A C * controllabilityMatrix A B).rank ≤ n := by
      have := (Matrix.rank_mul_le_left (observabilityMatrix A C) (controllabilityMatrix A B)).trans
        (Matrix.rank_le_card_width (observabilityMatrix A C))
      simpa using this
    rw [← h3, (hankelRank_spec A B C).2.2.1, h1, h2]
    omega
  · intro hco
    refine ⟨hr, fun k A' B' C' hr' => ?_⟩
    rw [← h3.2 hco]
    exact hankelRank_markov_le_of_markov_eq A B C A' B' C' (markov_eq_of_isRealization hr hr')

/-- Let `h` have a realization `(A₀, B₀, C₀)`, and let `ρ(h)` be the Hankel rank (`hankelRank`)
of its Markov parameters `markov A₀ B₀ C₀`. Every minimal realization `(A, B, C)` of `h`
(`IsMinimalRealization`) has dimension `n = ρ(h)`. Every realization of `h` has the same Markov
parameters, so `ρ(h)` does not depend on the realization chosen.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.2. -/
@[blueprint "thm:minimal-dim"
  (title := "Minimal realizations have the dimension of the Hankel rank")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}), and let $\rho(h)$ be the Hankel rank
    (\cref{def:hankelRank}) of its Markov parameters $C_0A_0^kB_0$ (\cref{def:markov}). If
    $(A, B, C)$, with $A \in \mathbb{R}^{n\times n}$, is a minimal realization of $h$
    (\cref{def:isMinimalRealization}), then
    \[
    n = \rho(h) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.2(i).
  -/)
  (proof := /-- By \cref{thm:minimal-iff} $(A, B, C)$ is controllable and observable, so by
    \cref{thm:hankelRank-markov-eq-iff-controllableOn-and-observableOn} the Hankel rank of its
    Markov parameters $CA^kB$ is $n$. Since $(A, B, C)$ and $(A_0, B_0, C_0)$ both realize $h$,
    their Markov parameters agree (Proposition~16.1), so $\rho(h) = n$. -/)]
theorem minimal_dim (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hmin : IsMinimalRealization A B C h) :
    n = hankelRank (markov A₀ B₀ C₀) := by
  have hco := (minimal_iff h A B C hmin.1).1 hmin
  rw [← show markov A B C = markov A₀ B₀ C₀ from funext (markov_eq_of_isRealization h₀ hmin.1),
    (hankelRank_kalman A B C).2.2.2 hco]

/-- The controllable and observable part `(A₁₁, B₁, C₁)` of any realization `(A, B, C)` of `h`,
the blocks of `P⁻¹AP`, `P⁻¹B` and `CP` on the indices of `z₁` in any Kalman basis `P`
(`IsKalmanBasis`), is a minimal realization of `h` (`IsMinimalRealization`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.2. -/
@[blueprint "thm:minimal-kalman"
  (title := "The controllable and observable part is a minimal realization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a realization of
    $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ (\cref{def:isRealization}). Let
    $I_1, \dots, I_4$ be the Kalman index blocks (\cref{def:kalIdx}) and $P$ a Kalman basis
    matrix (\cref{def:isKalmanBasis}), and let $A_{11} = (P^{-1}AP)_{I_1I_1}$
    (\cref{def:blk}), $B_1 = (P^{-1}B)_{I_1,:}$ (\cref{def:rowsOf}) and
    $C_1 = (CP)_{:,I_1}$ (\cref{def:colsOf}). Then $(A_{11}, B_1, C_1)$ is a minimal
    realization of $h$ (\cref{def:isMinimalRealization}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.2(iii).
  -/)
  (proof := /-- For $t \ge 0$, $h(t) = Ce^{At}B = C_1e^{A_{11}t}B_1$
    (\cref{thm:mul-exp-smul-mul-eq-of-isKalmanBasis}), so $(A_{11}, B_1, C_1)$ realizes $h$.
    The pair $(A_{11}, B_1)$ is controllable
    (\cref{thm:controllableOn-blk-kalIdx-of-isKalmanBasis}) and $(A_{11}, C_1)$ is observable
    (\cref{thm:observableOn-blk-kalIdx-of-isKalmanBasis}), so the realization is minimal by
    \cref{thm:minimal-iff}. -/)]
theorem minimal_kalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    IsMinimalRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
      (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h := by
  obtain ⟨hio, -, -⟩ := io_map A B C P hP
  have hr1 : IsRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
      (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h :=
    fun t ht => by rw [hr t ht]; exact hio t ht
  obtain ⟨-, hc, -, ho⟩ := kalman_pairs A B C P hP
  exact (minimal_iff h _ _ _ hr1).2 ⟨hc, ho⟩

/-- Helper (no book label, l16:thm:unique): `𝒪^♯(𝒪X𝒞)𝒞^♯ = X` for a left inverse of `𝒪` and a
right inverse of `𝒞`. -/
theorem mul_mul_mul_cancel_of_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] {O : Matrix ι (Fin n)
    ℝ}
    {K : Matrix (Fin n) κ ℝ} {L : Matrix (Fin n) ι ℝ} {R : Matrix κ (Fin n) ℝ}
    (hL : L * O = 1) (hR : K * R = 1) (X : Matrix (Fin n) (Fin n) ℝ) :
    L * (O * X * K) * R = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_assoc, hR,
    Matrix.mul_one]

/-- Helper (no book label, l16:thm:unique): `T⁻¹(TXT⁻¹)T = X`. -/
theorem inv_mul_conj_mul_cancel {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (X : Matrix (Fin n) (Fin n) ℝ) : T⁻¹ * (T * X * T⁻¹) * T = X := by
  rw [Matrix.mul_assoc T X, ← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]

/-- `l16:thm:unique` Minimal realizations are similar. If `(A, B, C)` and `(A', B', C')` are
minimal realizations of the same `h`, of common dimension `n`, with Kalman matrices `𝒪, 𝒞` and
`𝒪', 𝒞'`, then `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` is invertible, `A' = T⁻¹AT`, `B' = T⁻¹B`, `C' = CT`,
`T⁻¹ = (𝒪'ᵀ𝒪')⁻¹𝒪'ᵀ𝒪`, `𝒪' = 𝒪T`, `𝒞' = T⁻¹𝒞`, and `T` is the only invertible matrix with the
three similarity relations. -/
private theorem minimal_similar (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let O := observabilityMatrix A C
    let K := controllabilityMatrix A B
    let O' := observabilityMatrix A' C'
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    IsUnit T.det ∧ A' = T⁻¹ * A * T ∧ B' = T⁻¹ * B ∧ C' = C * T ∧
    T⁻¹ = (O'ᵀ * O')⁻¹ * O'ᵀ * O ∧ O' = O * T ∧ K' = T⁻¹ * K ∧
    ∀ T' : Matrix (Fin n) (Fin n) ℝ, IsUnit T'.det → A' = T'⁻¹ * A * T' → B' = T'⁻¹ * B →
      C' = C * T' → T' = T := by
  intro O K O' K' T
  have hr := hmin.1
  have hr' := hmin'.1
  obtain ⟨hc, ho⟩ := (minimal_iff h A B C hr).1 hmin
  obtain ⟨hc', ho'⟩ := (minimal_iff h A' B' C' hr').1 hmin'
  have hK : K.rank = n := (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
  have hK' : K'.rank = n := (controllableOn_iff_rank_ctrb A' B' one_pos).1 (hc' 1 one_pos)
  have hO : O.rank = n := (kalman_rank_obs A C).2.2.1 ho
  have hO' : O'.rank = n := (kalman_rank_obs A' C').2.2.1 ho'
  have hmk : markov A B C = markov A' B' C' := funext fun j => (markov_eq_of_isRealization hr hr'
      j).symm
  have hf : O * K = O' * K' := by
    have h1 := (hankel_factor A B C n n).1
    have h2 := (hankel_factor A' B' C' n n).1
    rw [hmk] at h1
    exact h1.symm.trans h2
  have hfs : O * A * K = O' * A' * K' := by
    have h1 := (hankel_factor A B C n n).2.1
    have h2 := (hankel_factor A' B' C' n n).2.1
    rw [hmk] at h1
    exact h1.symm.trans h2
  obtain ⟨⟨T₀, ⟨hT₀, hOT, hKT⟩, huniq⟩, hall⟩ := fullRank_factorization_of_fintype O O' K K' hO hO'
      hK hK' hf
  have hu' : IsUnit (K' * K'ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1
    ((rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_self_mul_transpose, hK']))
  have hRi : K' * (K'ᵀ * (K' * K'ᵀ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu']
  have hu'' : IsUnit (O'ᵀ * O').det := (Matrix.isUnit_iff_isUnit_det _).1
    ((rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_transpose_mul_self, hO']))
  have hLi : (O'ᵀ * O')⁻¹ * O'ᵀ * O' = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu'']
  have hTT : T₀ = T := by
    rw [(hall T₀ hT₀ hOT hKT).1 _ hRi, ← Matrix.mul_assoc]
  rw [hTT] at hT₀ hOT hKT huniq
  have hTinv : T⁻¹ = (O'ᵀ * O')⁻¹ * O'ᵀ * O := (hall T hT₀ hOT hKT).2 _ hLi
  obtain ⟨L₀, hL₀⟩ := exists_left_inverse_of_rank_eq O hO
  obtain ⟨R₀, hR₀⟩ := exists_right_inverse_of_rank_eq K hK
  have hkey : O * (T * A' * T⁻¹) * K = O * A * K := by
    calc O * (T * A' * T⁻¹) * K = (O * T) * A' * (T⁻¹ * K) := by simp only [Matrix.mul_assoc]
      _ = O' * A' * K' := by rw [← hOT, ← hKT]
      _ = O * A * K := hfs.symm
  have hA : T * A' * T⁻¹ = A := by
    rw [← mul_mul_mul_cancel_of_mul_eq_one hL₀ hR₀ (T * A' * T⁻¹), hkey,
        mul_mul_mul_cancel_of_mul_eq_one hL₀ hR₀ A]
  have hA' : A' = T⁻¹ * A * T := by rw [← hA, inv_mul_conj_mul_cancel hT₀]
  have hB' : B' = T⁻¹ * B := by
    ext i b
    have := congrFun (congrFun hKT i) (⟨0, Fin.pos i⟩, b)
    simpa [K, K', controllabilityMatrix, Matrix.mul_apply, Matrix.one_apply] using this
  have hC' : C' = C * T := by
    ext a j
    have := congrFun (congrFun hOT (⟨0, Fin.pos j⟩, a)) j
    simpa [O, O', observabilityMatrix, Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨hT₀, hA', hB', hC', hTinv, hOT, hKT, fun T' hT' hA'' hB'' hC'' => ?_⟩
  apply huniq
  refine ⟨hT', ?_, ?_⟩
  · change observabilityMatrix A' C' = observabilityMatrix A C * T'
    rw [hA'', hC'']
    exact (obs_invariance A C T' hT').1
  · change controllabilityMatrix A' B' = T'⁻¹ * controllabilityMatrix A B
    rw [hA'', hB'']
    exact ctrbMatrix_similarity A B T' hT'

/-- Helper (no book label, l16:cor:invariants): two minimal realizations of common dimension are
similar. -/
theorem exists_similar_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin
    n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ A' = T⁻¹ * A * T :=
  ⟨_, (minimal_similar h A B C A' B' C' hmin hmin').1,
    (minimal_similar h A B C A' B' C' hmin hmin').2.1⟩

/-- Helper (no book label, l16:cor:invariants): `SS' = 1` gives `charpoly (S'MS) = charpoly M`. -/
theorem charpoly_conj_of_mul_eq_one {R : Type*} [CommRing R] {k : ℕ} (M S S' : Matrix (Fin k) (Fin
    k) R)
    (h : S * S' = 1) : (S' * M * S).charpoly = M.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

/-- Helper (no book label, l16:cor:invariants): conjugation keeps the dimension of the nullspace. -/
theorem finrank_ker_conj_of_mul_eq_one {k : ℕ} (X S S' : Matrix (Fin k) (Fin k) ℂ) (h1 : S * S' = 1)
    (h2 : S' * S = 1) :
    Module.finrank ℂ (LinearMap.ker (S' * X * S).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (S' * X * S).mulVecLin
  have e2 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hr : (S' * X * S).rank = X.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det S _ (Matrix.isUnit_det_of_right_inverse h1),
      Matrix.rank_mul_eq_right_of_isUnit_det S' _ (Matrix.isUnit_det_of_right_inverse h2)]
  have hr' : Module.finrank ℂ (LinearMap.range (S' * X * S).mulVecLin) =
      Module.finrank ℂ (LinearMap.range X.mulVecLin) := hr
  omega

/-- Helper (no book label, l16:cor:invariants): `(S'YS)ʲ = S'YʲS` when `SS' = S'S = 1`. -/
theorem conj_pow_of_two_sided_inverse {R : Type*} [CommRing R] {k : ℕ} (Y S S' : Matrix (Fin k) (Fin
    k) R)
    (h : S * S' = 1) (h2 : S' * S = 1) (j : ℕ) : (S' * Y * S) ^ j = S' * Y ^ j * S := by
  induction j with
  | zero => simp [h2]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc S' * Y ^ j * S * (S' * Y * S) = S' * Y ^ j * (S * S') * Y * S := by
          simp only [Matrix.mul_assoc]
      _ = S' * (Y ^ j * Y) * S := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- `l16:cor:invariants` (part: minimal realizations) Let `h` have a realization
`(A₀, B₀, C₀)` with Hankel rank `n`. Any two minimal realizations of `h` (of any dimensions
`k`, `k'`) have the same characteristic polynomial, the same eigenvalues with the same algebraic
and geometric multiplicities, and the same Jordan structure.
DECISION: "Jordan structure" is the sequence `dim 𝓝((A - λI)^j)`, `j = 0, 1, …`, for every
`λ ∈ ℂ`, which determines the number and sizes of the Jordan blocks of each eigenvalue (no
Jordan form is needed). Geometric multiplicity is `dim 𝓝(A - λI)` over `ℂ`; algebraic
multiplicity is the root multiplicity in the complex characteristic polynomial. -/
private theorem minimal_invariants (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    A.charpoly = A'.charpoly ∧
    spectrum ℂ (complexify A) = spectrum ℂ (complexify A') ∧
    (∀ μ : ℂ, (complexify A).charpoly.rootMultiplicity μ = (complexify
        A').charpoly.rootMultiplicity μ) ∧
    (∀ μ : ℂ,
      Module.finrank ℂ (LinearMap.ker (complexify A - μ • (1 : Matrix (Fin k) (Fin k)
          ℂ)).mulVecLin) =
        Module.finrank ℂ
          (LinearMap.ker (complexify A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)).mulVecLin)) ∧
    ∀ (μ : ℂ) (j : ℕ),
      Module.finrank ℂ
          (LinearMap.ker ((complexify A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ j).mulVecLin) =
        Module.finrank ℂ
          (LinearMap.ker ((complexify A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)) ^ j).mulVecLin) :=
              by
  -- the Hankel rank `n` itself is not needed: both dimensions equal `ρ(h)` by `minimal_dim`
  have _ := hρ
  have hk := minimal_dim h A₀ B₀ C₀ h₀ A B C hmin
  have hk' := minimal_dim h A₀ B₀ C₀ h₀ A' B' C' hmin'
  have hkk : k = k' := hk.trans hk'.symm
  subst hkk
  obtain ⟨T, hT, rfl⟩ := exists_similar_of_isMinimalRealization h A B C A' B' C' hmin hmin'
  set S := complexify T
  set S' := complexify T⁻¹
  have h1 : S * S' = 1 := by
    rw [← complexify_mul, Matrix.mul_nonsing_inv _ hT, complexify_one']
  have h2 : S' * S = 1 := by
    rw [← complexify_mul, Matrix.nonsing_inv_mul _ hT, complexify_one']
  have hc : complexify (T⁻¹ * A * T) = S' * complexify A * S := by rw [complexify_mul,
      complexify_mul]
  have hsub : ∀ μ : ℂ, complexify (T⁻¹ * A * T) - μ • (1 : Matrix (Fin k) (Fin k) ℂ) =
      S' * (complexify A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) * S := by
    intro μ
    rw [hc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]
  have hcC : (complexify (T⁻¹ * A * T)).charpoly = (complexify A).charpoly := by
    rw [hc, charpoly_conj_of_mul_eq_one _ _ _ h1]
  refine ⟨(charpoly_conj_of_mul_eq_one A T T⁻¹ (Matrix.mul_nonsing_inv _ hT)).symm,
    (spectrum_complexify_conj_inv A T hT).symm, fun μ => by rw [hcC], fun μ => ?_, fun μ j => ?_⟩
  · rw [hsub, finrank_ker_conj_of_mul_eq_one _ _ _ h1 h2]
  · rw [hsub, conj_pow_of_two_sided_inverse _ _ _ h1 h2, finrank_ker_conj_of_mul_eq_one _ _ _ h1 h2]

/-- Helper (no book label, l16:cor:invariants): the square block of `M` on `{i | b i = a}` has the
characteristic polynomial of `blk s s M` for that index set `s`. -/
theorem charpoly_toSquareBlock_eq_blk {R α : Type*} [CommRing R] [DecidableEq α]
    (M : Matrix (Fin n) (Fin n) R) (b : Fin n → α) (a : α) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b i = a) :
    (M.toSquareBlock b a).charpoly = (blk s s M).charpoly := by
  let σ : Fin s.card ≃ {i // b i = a} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight hs)
  have hσ : ∀ x, ((σ x : {i // b i = a}) : Fin n) = s.orderEmbOfFin rfl x := fun x => by
    simp [σ, Finset.coe_orderIsoOfFin_apply]
  have : blk s s M = reindex σ.symm σ.symm (M.toSquareBlock b a) := by
    ext x y
    simp [blk, toSquareBlock_def, hσ]
  rw [this, charpoly_reindex]

/-- For any realization `(A, B, C)` of `h` and any Kalman basis `P` (`IsKalmanBasis`), the
characteristic polynomial of `A` is that of any minimal realization `(A', B', C')` of `h`
(`IsMinimalRealization`) times those of the hidden blocks `A₂₂`, `A₃₃`, `A₄₄` of `P⁻¹AP`:
`χ_A = χ_{A'} χ_{A₂₂} χ_{A₃₃} χ_{A₄₄}`. The impulse response says nothing about the hidden
blocks.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:charpoly-hidden"
  (title := "The characteristic polynomial of a non-minimal realization")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a realization of
    $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ (\cref{def:isRealization}). Let
    $I_1, \dots, I_4$ be the Kalman index blocks (\cref{def:kalIdx}), $P$ a Kalman basis matrix
    (\cref{def:isKalmanBasis}), $\hat A = P^{-1}AP$ and $A_{ii} = \hat A_{I_iI_i}$
    (\cref{def:blk}). If $(\tilde A, \tilde B, \tilde C)$, with
    $\tilde A \in \mathbb{R}^{k\times k}$, is a minimal realization of $h$
    (\cref{def:isMinimalRealization}), then
    \[
    \chi_A = \chi_{\tilde A}\,\chi_{A_{22}}\,\chi_{A_{33}}\,\chi_{A_{44}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- Similar matrices have the same characteristic polynomial, so
    $\chi_A = \chi_{\hat A}$. In the Kalman form the blocks $A_{12}$, $A_{14}$, $A_{31}$,
    $A_{32}$, $A_{34}$, $A_{41}$, $A_{42}$ vanish (\cref{thm:A12-eq-zero-of-isKalmanBasis} to
    \cref{thm:A42-eq-zero-of-isKalmanBasis}), so with the blocks ordered $(z_3, z_1, z_4, z_2)$
    the matrix $\hat A$ is block lower triangular, and
    $\chi_{\hat A} = \chi_{A_{11}}\chi_{A_{22}}\chi_{A_{33}}\chi_{A_{44}}$. Finally
    $(A_{11}, B_1, C_1)$ is a minimal realization of $h$ (\cref{thm:minimal-kalman}), so
    $\chi_{A_{11}} = \chi_{\tilde A}$ (\cref{thm:charpoly-eq-of-isMinimalRealization}). -/)]
theorem charpoly_hidden (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (hmin : IsMinimalRealization A' B' C' h) :
    let I := kalIdx A B C
    let Ahat := P⁻¹ * A * P
    A.charpoly = A'.charpoly * (blk (I 1) (I 1) Ahat).charpoly *
      (blk (I 2) (I 2) Ahat).charpoly * (blk (I 3) (I 3) Ahat).charpoly := by
  classical
  intro I Ahat
  have hPu := hP.1
  have hmk := minimal_kalman h A B C hr P hP
  have h1 : (blk (I 0) (I 0) Ahat).charpoly = A'.charpoly :=
    (minimal_invariants h A B C hr rfl _ _ _ A' B' C' hmk hmin).1
  have hA : A.charpoly = Ahat.charpoly :=
    (charpoly_conj_of_mul_eq_one A P P⁻¹ (Matrix.mul_nonsing_inv _ hPu)).symm
  obtain ⟨-, -, -, z01, z03, z20, z21, z23, z30, z31, -⟩ := kalman_form A B C P hP
  obtain ⟨-, hcov, hdisj⟩ := kalIdx_partition A B C
  let rr : Fin n → Fin 4 := fun i =>
    if i ∈ I 0 then 0 else if i ∈ I 1 then 1 else if i ∈ I 2 then 2 else 3
  have hrr : ∀ i, i ∈ I (rr i) := by
    intro i
    obtain ⟨s, hs⟩ := hcov i
    simp only [rr]
    split_ifs with c0 c1 c2
    · exact c0
    · exact c1
    · exact c2
    · fin_cases s
      · exact absurd hs c0
      · exact absurd hs c1
      · exact absurd hs c2
      · exact hs
  have hmem : ∀ i s, i ∈ I s ↔ rr i = s := by
    intro i s
    constructor
    · intro hs
      by_contra hne
      exact hdisj (rr i) s hne i (hrr i) hs
    · rintro rfl; exact hrr i
  let σ : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let b : Fin n → Fin 4 := fun i => σ (rr i)
  have hb : Ahat.BlockTriangular b := by
    intro i j hij
    have hi := hrr i
    have hj := hrr j
    simp only [b] at hij
    generalize rr i = ri at hi hij
    generalize rr j = rj at hj hij
    fin_cases ri <;> fin_cases rj <;> simp [σ] at hij
    · exact z01 i hi j hj
    · exact z20 i hi j hj
    · exact z21 i hi j hj
    · exact z23 i hi j hj
    · exact z30 i hi j hj
    · exact z31 i hi j hj
  have hblk : ∀ (a s : Fin 4), (∀ x : Fin 4, σ x = a ↔ x = s) →
      (Ahat.toSquareBlock b a).charpoly = (blk (I s) (I s) Ahat).charpoly := by
    intro a s hs
    exact charpoly_toSquareBlock_eq_blk Ahat b a (I s) (fun i => by
      rw [hmem i s]; exact (hs (rr i)).symm)
  rw [hA, hb.charpoly, Finset.prod_subset (Finset.subset_univ (Finset.image b Finset.univ))]
  · rw [Fin.prod_univ_four, hblk 0 1 (by decide), hblk 1 0 (by decide), hblk 2 3 (by decide),
      hblk 3 2 (by decide), h1]
    ring
  · intro a _ ha
    have : IsEmpty {i // b i = a} :=
      ⟨fun ⟨i, hi⟩ => ha (Finset.mem_image.mpr ⟨i, by simp, hi⟩)⟩
    exact Matrix.charpoly_isEmpty

/-- Helper (no book label, l16:thm:hokalman): `h` has a minimal realization of dimension `ρ(h)`. -/
theorem exists_isMinimalRealization_of_hankelRank (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) :
    ∃ (A₁ : Matrix (Fin n) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin m) ℝ)
      (C₁ : Matrix (Fin p) (Fin n) ℝ), IsMinimalRealization A₁ B₁ C₁ h := by
  obtain ⟨P, hP⟩ := exists_isKalmanBasis A₀ B₀ C₀
  obtain ⟨d, A₁, B₁, C₁, hm⟩ : ∃ (d : ℕ) (A₁ : Matrix (Fin d) (Fin d) ℝ)
      (B₁ : Matrix (Fin d) (Fin m) ℝ) (C₁ : Matrix (Fin p) (Fin d) ℝ),
      IsMinimalRealization A₁ B₁ C₁ h := ⟨_, _, _, _, minimal_kalman h A₀ B₀ C₀ h₀ P hP⟩
  have hd : d = n := (minimal_dim h A₀ B₀ C₀ h₀ A₁ B₁ C₁ hm).trans hρ
  subst hd
  exact ⟨A₁, B₁, C₁, hm⟩

/-- Helper (no book label, l16:thm:hokalman): a realization similar to a minimal one is minimal. -/
theorem isMinimalRealization_conj {h : ℝ → Matrix (Fin p) (Fin m) ℝ} {A₁ : Matrix (Fin n) (Fin n) ℝ}
    {B₁ : Matrix (Fin n) (Fin m) ℝ} {C₁ : Matrix (Fin p) (Fin n) ℝ}
    (hm : IsMinimalRealization A₁ B₁ C₁ h) {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    IsMinimalRealization (T⁻¹ * A₁ * T) (T⁻¹ * B₁) (C₁ * T) h := by
  have hmk : ∀ j : ℕ, C₁ * A₁ ^ j * B₁ = C₁ * T * (T⁻¹ * A₁ * T) ^ j * (T⁻¹ * B₁) := by
    intro j
    rw [inv_mul_mul_pow _ _ hT]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT]
  refine ⟨fun t ht => ?_, fun k A' B' C' hr' => hm.2 k A' B' C' hr'⟩
  rw [hm.1 t ht]
  exact (markov_determines A₁ B₁ C₁ _ _ _).2 hmk t ht

/-- Helper (no book label, l16:thm:hokalman): the Ho–Kalman triple is `(T⁻¹A₁T, T⁻¹B₁, C₁T)` for a
controllable and observable `(A₁, B₁, C₁)` with the same Markov parameters. -/
theorem ho_kalman_triple_eq_conj (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (A₁ : Matrix (Fin n) (Fin n) ℝ)
    (B₁ : Matrix (Fin n) (Fin m) ℝ) (C₁ : Matrix (Fin p) (Fin n) ℝ)
    (hc : (controllabilityMatrix A₁ B₁).rank = n) (ho : (observabilityMatrix A₁ C₁).rank = n)
    (heq : ∀ j, markov A₁ B₁ C₁ j = markov A₀ B₀ C₀ j) (hnN : n ≤ N)
    (O : Matrix (Fin N × Fin p) (Fin n) ℝ) (K : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (L : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1)
    (R : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧
      L * hankelShift (markov A₀ B₀ C₀) N N * R = T⁻¹ * A₁ * T ∧
      K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b)) = T⁻¹ * B₁ ∧
      O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id = C₁ * T := by
  have hmk : markov A₀ B₀ C₀ = markov A₁ B₁ C₁ := funext fun j => (heq j).symm
  obtain ⟨hf₁, hs₁, -⟩ := hankel_factor A₁ B₁ C₁ N N
  rw [← hmk] at hf₁ hs₁
  obtain ⟨hker, hran, -⟩ := rank_stabilizes A₁ B₁ C₁
  have hO₁ : (obsMatrixN A₁ C₁ N).rank = n := by
    have e1 := LinearMap.finrank_range_add_finrank_ker (obsMatrixN A₁ C₁ N).mulVecLin
    have e2 := LinearMap.finrank_range_add_finrank_ker (obsMatrixN A₁ C₁ n).mulVecLin
    rw [hker N hnN] at e1
    have : (obsMatrixN A₁ C₁ n).rank = n := ho
    change Module.finrank ℝ (LinearMap.range (obsMatrixN A₁ C₁ N).mulVecLin) = n
    change Module.finrank ℝ (LinearMap.range (obsMatrixN A₁ C₁ n).mulVecLin) = n at this
    omega
  have hK₁ : (ctrbMatrixN A₁ B₁ N).rank = n := by
    change Module.finrank ℝ (LinearMap.range (ctrbMatrixN A₁ B₁ N).mulVecLin) = n
    rw [hran N hnN]
    exact hc
  obtain ⟨⟨T, ⟨hT, hOT, hKT⟩, -⟩, -⟩ :=
    fullRank_factorization_of_fintype _ O _ K hO₁ hO hK₁ hK (hf₁.symm.trans hf)
  have eO : obsMatrixN A₁ C₁ N = O * T⁻¹ := by
    rw [hOT, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
  have eK : ctrbMatrixN A₁ B₁ N = T * K := by
    rw [hKT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · rw [hs₁, eO, eK, show O * T⁻¹ * A₁ * (T * K) = O * (T⁻¹ * A₁ * T) * K by
      simp only [Matrix.mul_assoc], mul_mul_mul_cancel_of_mul_eq_one hL hR]
  · ext i b
    rw [hKT]
    simp [ctrbMatrixN, Matrix.mul_apply, Matrix.one_apply]
  · ext a j
    rw [hOT]
    simp [obsMatrixN, Matrix.mul_apply, Matrix.one_apply]

/-- Helper (no book label, l16:thm:hokalman): a minimal realization of dimension `n = rank
ℋ_{N,N}`, with full-rank Kalman matrices, the same Markov parameters, and `n ≤ N`. -/
theorem exists_isMinimalRealization_of_rank_hankel (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) {k :
    ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n) :
    ∃ (A₁ : Matrix (Fin n) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin m) ℝ)
      (C₁ : Matrix (Fin p) (Fin n) ℝ), IsMinimalRealization A₁ B₁ C₁ h ∧
      (controllabilityMatrix A₁ B₁).rank = n ∧ (observabilityMatrix A₁ C₁).rank = n ∧
      (∀ j, markov A₁ B₁ C₁ j = markov A₀ B₀ C₀ j) ∧ n ≤ N := by
  have hρ : hankelRank (markov A₀ B₀ C₀) = n := by
    rw [(hankelRank_spec A₀ B₀ C₀).2.2.1,
      ← (rank_stabilizes A₀ B₀ C₀).2.2.1 N N hk hk, hn]
  obtain ⟨A₁, B₁, C₁, hm⟩ := exists_isMinimalRealization_of_hankelRank h A₀ B₀ C₀ h₀ hρ
  obtain ⟨hc, ho⟩ := (minimal_iff h _ _ _ hm.1).1 hm
  have hnk : n ≤ k := hm.2 k A₀ B₀ C₀ h₀
  exact ⟨A₁, B₁, C₁, hm, (controllableOn_iff_rank_ctrb A₁ B₁ one_pos).1 (hc 1 one_pos),
    (kalman_rank_obs A₁ C₁).2.2.1 ho, markov_eq_of_isRealization h₀ hm.1, by omega⟩

/-- The Ho–Kalman algorithm. Let `(A₀, B₀, C₀)` realize `h` (`IsRealization`) with dimension
`k ≤ N`, `N > 0`, and Markov parameters `h_j = C₀A₀ʲB₀` (`markov`), and let
`n = rank ℋ_{N,N}`. Take any full-rank factorization `ℋ_{N,N} = 𝒪𝒞` (`𝒪 ∈ ℝ^{Np×n}`,
`𝒞 ∈ ℝ^{n×Nm}`, both of rank `n`), a left inverse `𝒪^♯` of `𝒪` and a right inverse `𝒞^♯` of `𝒞`.
Then `A = 𝒪^♯ℋ^↑_{N,N}𝒞^♯`, `B` = the first `m` columns of `𝒞` and `C` = the first `p` rows of
`𝒪` form a minimal realization of `h` (`IsMinimalRealization`). Only `h₀, …, h_{2N-1}` enter
(`hankel_eq_of_forall_lt_two_mul`, `hankelShift_eq_of_forall_lt_two_mul`), and other choices
give similar triples (`exists_conj_of_hoKalman`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.4. -/
@[blueprint "thm:ho-kalman"
  (title := "Ho–Kalman")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$, let $N > 0$, and let
    $(A_0, B_0, C_0)$ be a realization of $h$ (\cref{def:isRealization}) of dimension
    $k \le N$, with Markov parameters $h_j = C_0A_0^jB_0$ (\cref{def:markov}). Let
    $n = \operatorname{rank}\mathcal{H}_{N,N}$ (\cref{def:hankel}), let
    $\mathcal{H}_{N,N} = \mathcal{O}\mathcal{C}$ with
    $\mathcal{O} \in \mathbb{R}^{Np\times n}$ and $\mathcal{C} \in \mathbb{R}^{n\times Nm}$ both
    of rank $n$, and let $\mathcal{O}^\sharp \in \mathbb{R}^{n\times Np}$ and
    $\mathcal{C}^\sharp \in \mathbb{R}^{Nm\times n}$ satisfy
    $\mathcal{O}^\sharp\mathcal{O} = I_n$ and $\mathcal{C}\mathcal{C}^\sharp = I_n$. Set
    \[
    A = \mathcal{O}^\sharp\,\mathcal{H}^{\uparrow}_{N,N}\,\mathcal{C}^\sharp, \qquad
    B = \mathcal{C}\begin{bmatrix}I_m\\ 0\end{bmatrix}, \qquad
    C = \begin{bmatrix}I_p & 0\end{bmatrix}\mathcal{O}
    \]
    (\cref{def:hankelShift}): $B$ is the first $m$ columns of $\mathcal{C}$ and $C$ the first
    $p$ rows of $\mathcal{O}$. Then $(A, B, C)$ is a minimal realization of $h$
    (\cref{def:isMinimalRealization}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.4.
  -/)
  (proof := /-- Since $k \le N$, Proposition~16.3 gives
    $\operatorname{rank}\mathcal{H}_{N,N} = \rho(h)$, so by Theorem~16.2 there is a minimal
    realization $(A_1, B_1, C_1)$ of $h$ of dimension $n$; it is controllable and observable
    and has the Markov parameters $h_j$. By Proposition~16.2
    \[
    \mathcal{H}_{N,N} = \mathcal{O}_1\mathcal{C}_1, \qquad
    \mathcal{H}^{\uparrow}_{N,N} = \mathcal{O}_1A_1\mathcal{C}_1 ,
    \]
    with $\mathcal{O}_1$, $\mathcal{C}_1$ the $N$-block observability and controllability
    matrices of $(A_1, B_1, C_1)$ (\cref{def:obsMatrixN}, \cref{def:ctrbMatrixN}). Since
    $N \ge n$ they have rank $n$, by observability and controllability. So
    $\mathcal{H}_{N,N} = \mathcal{O}\mathcal{C} = \mathcal{O}_1\mathcal{C}_1$ are two full-rank
    factorizations, and \cref{thm:existsUnique-eq-mul-of-fullRank-factorizations} gives an
    invertible $T$ with $\mathcal{O} = \mathcal{O}_1T$ and $\mathcal{C} = T^{-1}\mathcal{C}_1$.
    Then
    \[
    A = \mathcal{O}^\sharp\mathcal{O}\,T^{-1}A_1T\,\mathcal{C}\mathcal{C}^\sharp = T^{-1}A_1T,
    \]
    the first $m$ columns of $\mathcal{C} = T^{-1}\mathcal{C}_1$ are $T^{-1}B_1$, and the first
    $p$ rows of $\mathcal{O} = \mathcal{O}_1T$ are $C_1T$. A change of coordinates keeps the
    Markov parameters, hence the impulse response, and the dimension; so
    $(A, B, C) = (T^{-1}A_1T, T^{-1}B_1, C_1T)$ is a minimal realization of $h$. -/)]
theorem ho_kalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n)
    (O : Matrix (Fin N × Fin p) (Fin n) ℝ) (K : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (L : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1)
    (R : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) :
    IsMinimalRealization (L * hankelShift (markov A₀ B₀ C₀) N N * R)
      (K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b)))
      (O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id) h := by
  obtain ⟨A₁, B₁, C₁, hm, hc, ho, heq, hnN⟩ := exists_isMinimalRealization_of_rank_hankel h N A₀ B₀
      C₀ hk h₀ hn
  obtain ⟨T, hT, hA, hB, hC⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O K hf hO hK L hL R hR
  rw [hA, hB, hC]
  exact isMinimalRealization_conj hm hT

/-- `l16:thm:hokalman` (part: similar realizations) Different factorizations and inverses give
similar realizations: for two choices `(𝒪, 𝒞, 𝒪^♯, 𝒞^♯)` and `(𝒪₂, 𝒞₂, 𝒪₂^♯, 𝒞₂^♯)` the two
triples `(A, B, C)`, `(A₂, B₂, C₂)` satisfy `A₂ = T⁻¹AT`, `B₂ = T⁻¹B`, `C₂ = CT` for an invertible
`T`. DECISION: hypotheses as in `ho_kalman`. -/
private theorem ho_kalman_similar (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n)
    (O O₂ : Matrix (Fin N × Fin p) (Fin n) ℝ) (K K₂ : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (hf₂ : hankel (markov A₀ B₀ C₀) N N = O₂ * K₂) (hO₂ : O₂.rank = n) (hK₂ : K₂.rank = n)
    (L L₂ : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1) (hL₂ : L₂ * O₂ = 1)
    (R R₂ : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) (hR₂ : K₂ * R₂ = 1) :
    let A := L * hankelShift (markov A₀ B₀ C₀) N N * R
    let B := K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C := O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    let A₂ := L₂ * hankelShift (markov A₀ B₀ C₀) N N * R₂
    let B₂ := K₂.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C₂ := O₂.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ A₂ = T⁻¹ * A * T ∧ B₂ = T⁻¹ * B ∧
      C₂ = C * T := by
  dsimp only
  obtain ⟨A₁, B₁, C₁, -, hc, ho, heq, hnN⟩ := exists_isMinimalRealization_of_rank_hankel h N A₀ B₀
      C₀ hk h₀ hn
  obtain ⟨T₁, hT₁, hA, hB, hC⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O K hf hO hK L hL R hR
  obtain ⟨T₂, hT₂, hA₂, hB₂, hC₂⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O₂ K₂ hf₂ hO₂ hK₂ L₂ hL₂ R₂ hR₂
  have hSinv : (T₁⁻¹ * T₂)⁻¹ = T₂⁻¹ * T₁ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hT₁]
  refine ⟨T₁⁻¹ * T₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hT₁).mul hT₂
  · rw [hA, hA₂, hSinv]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]
  · rw [hB, hB₂, hSinv]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]
  · rw [hC, hC₂]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]

end S22

/-! ## From `Structure/BalancedTruncation.lean` -/

section S23

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsHSV A B C σ`: `σ = (σ₁, …, σₙ)` lists the Hankel singular values of `(A, B, C)`, `A`
Hurwitz. That is, `σ₁ ≥ ⋯ ≥ σₙ ≥ 0` and the `σᵢ²` are the eigenvalues of `W_cW_o`, with their
algebraic multiplicities: `det(sI - W_cW_o) = ∏ᵢ (s - σᵢ²)`. The Gramians are the
infinite-horizon ones, `gramianInf` and `obsGramianInf`. The index `i` counts from `0`, for the
book's `σ_{i+1}`. By `hsv_exists_unique` exactly one such `σ` exists.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.6. -/
@[blueprint "def:isHSV"
  (title := "Hankel singular values")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $B$ be a real matrix with $n$ rows
    and $C$ a real matrix with $n$ columns, and let $W_c = W_{c,\infty}(A, B)$ and
    $W_o = W_{o,\infty}(A, C)$ be the infinite-horizon Gramians (\cref{def:gramianInf},
    \cref{def:obsGramianInf}). A vector $\sigma \in \mathbb{R}^n$ lists the \emph{Hankel singular
    values} of $(A, B, C)$ if $A$ is Hurwitz (\cref{def:stability-isHurwitz}),
    \[
    \sigma_1 \ge \sigma_2 \ge \dots \ge \sigma_n \ge 0,
    \qquad
    \det(sI - W_cW_o) = \prod_{i=1}^n (s - \sigma_i^2) ,
    \]
    that is, the $\sigma_i$ are the square roots of the eigenvalues of $W_cW_o$, ordered
    decreasingly and repeated according to algebraic multiplicity.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.6.
  -/)]
def IsHSV (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (σ : Fin n → ℝ) : Prop :=
  IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
    (gramianInf A B * obsGramianInf A C).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ^ 2))

/-- `IsBalanced A B C σ`: the realization `(A, B, C)`, `A` Hurwitz, is balanced with Gramian
`Σ = diag(σ₁, …, σₙ)`, `σ₁ ≥ ⋯ ≥ σₙ ≥ 0`: its infinite-horizon Gramians are equal and diagonal,
`W_c = W_o = Σ` (`gramianInf`, `obsGramianInf`). The vector `σ` is an argument (the book's `Σ`);
"balanced" without `Σ` is `∃ σ, IsBalanced A B C σ`. The book's `σᵢ` is `σ (i - 1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.7. -/
@[blueprint "def:isBalanced"
  (title := "Balanced realization")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, let $B$ and $C$ be real matrices of sizes
    $n\times m$ and $p\times n$ (with the $m$ columns and the $p$ rows indexed by any finite
    sets), and let $\sigma_1, \dots, \sigma_n \in \mathbb{R}$. The realization $(A, B, C)$ is
    \emph{balanced} with Gramian $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ if
    $A$ is Hurwitz (\cref{def:stability-isHurwitz}), $\sigma_1 \ge \dots \ge \sigma_n \ge 0$,
    and its two infinite-horizon Gramians (\cref{def:gramianInf}, \cref{def:obsGramianInf}) are
    equal and diagonal,
    \[
    W_c = W_o = \Sigma .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.7.
  -/)]
def IsBalanced (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (σ : Fin n → ℝ) : Prop :=
  IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
    gramianInf A B = Matrix.diagonal σ ∧ obsGramianInf A C = Matrix.diagonal σ

/-- `PastInput u`: `u ∈ 𝒰₋`, an input on `(-∞, 0]` of finite energy, that is, square integrable
on `(-∞, 0]`. The book asks for piecewise continuous inputs of finite energy; square integrable
is the larger class (as `Admissible` in Chapter 13). The values of `u` on `(0, ∞)` play no role.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "def:pastInput"
  (title := "Finite-energy past input")
  (statement := /-- A signal $u : \mathbb{R} \to \mathbb{R}^m$ (the $m$ components indexed by any
    finite set) is a \emph{finite-energy past input}, $u \in \mathcal U_-$, if it is square
    integrable on $(-\infty, 0]$:
    \[
    \int_{-\infty}^0 \lVert u(\tau)\rVert_2^2\,d\tau < \infty
    \]
    (with $u$ almost everywhere strongly measurable there). The book takes the piecewise
    continuous inputs of finite energy; square integrable is the larger class. The values of
    $u$ on $(0, \infty)$ play no role.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)]
def PastInput (u : ℝ → ι → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Iic 0))

/-- `pastReachOp A B u`, the past reachability operator `𝓛_{r,∞}`:
`𝓛_{r,∞}u = ∫_{-∞}^0 e^{-Aτ}Bu(τ) dτ`, the state at time `0` reached from rest in the distant
past. The integral is the Bochner integral, `0` when the integrand is not integrable; for `A`
Hurwitz and `u` a finite-energy past input (`PastInput`) it converges.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "def:pastReachOp"
  (title := "Past reachability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $B$ be a real $n\times m$ matrix
    (the columns indexed by any finite set). The \emph{past reachability operator}
    $\mathcal L_{r,\infty}$ maps a signal $u : \mathbb{R} \to \mathbb{R}^m$ to
    \[
    \mathcal L_{r,\infty}u = \int_{-\infty}^0 e^{-A\tau}Bu(\tau)\,d\tau \in \mathbb{R}^n ,
    \]
    the state at time $0$ of $\dot x = Ax + Bu$ driven from rest in the distant past. The
    integral is taken to be $0$ when the integrand is not integrable on $(-\infty, 0]$; for $A$
    Hurwitz (\cref{def:stability-isHurwitz}) and $u$ a finite-energy past input
    (\cref{def:pastInput}) it converges.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)]
noncomputable def pastReachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Iic 0, NormedSpace.exp (((-τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)

/-- `pastReachAdj A B x`, the adjoint `𝓛_{r,∞}^*` of the past reachability operator, given by its
formula: `(𝓛_{r,∞}^* x)(τ) = Bᵀe^{-Aᵀτ}x` for `τ ≤ 0`, and `0` for `τ > 0`. That it is the
adjoint is `pastReachOp_dot`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "def:pastReachAdj"
  (title := "Adjoint of the past reachability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $B$ be a real $n\times m$ matrix
    (the columns indexed by any finite set). For $x \in \mathbb{R}^n$, the signal
    $\mathcal L_{r,\infty}^*x : \mathbb{R} \to \mathbb{R}^m$ is
    \[
    (\mathcal L_{r,\infty}^*x)(\tau) =
    \begin{cases} B^{\mathsf T} e^{-A^{\mathsf T}\tau}x, & \tau \le 0, \\ 0, & \tau > 0 .
    \end{cases}
    \]
    It is the adjoint of the past reachability operator (\cref{def:pastReachOp},
    \cref{thm:pastReachOp-dot}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)]
noncomputable def pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x : Fin n → ℝ) : ℝ → ι → ℝ :=
  (Set.Iic (0 : ℝ)).indicator fun τ => Bᵀ *ᵥ ((NormedSpace.exp (((-τ) : ℝ) • A))ᵀ *ᵥ x)

/-- `obsInfAdj A C y`, the adjoint `𝓛_{o,∞}^*` of the infinite-horizon observability operator
`𝓛_{o,∞} x = (t ↦ Ce^{At}x)` (`obsOp`), given by its formula:
`𝓛_{o,∞}^* y = ∫_0^∞ e^{Aᵀt}Cᵀy(t) dt`, `0` when the integrand is not integrable. That it is
the adjoint is `integral_obsOp_dot`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "def:obsInfAdj"
  (title := "Adjoint of the infinite-horizon observability operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $C$ be a real $p\times n$ matrix
    (the rows indexed by any finite set). For a signal $y : \mathbb{R} \to \mathbb{R}^p$,
    \[
    \mathcal L_{o,\infty}^*y = \int_0^\infty e^{A^{\mathsf T} t}C^{\mathsf T} y(t)\,dt
    \in \mathbb{R}^n ,
    \]
    taken to be $0$ when the integrand is not integrable on $(0, \infty)$. It is the adjoint of
    the observability operator $\mathcal L_{o,\infty}x = (t \mapsto Ce^{At}x)$ on $[0, \infty)$
    (\cref{def:obsOp}, \cref{thm:integral-obsOp-dot}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)]
noncomputable def obsInfAdj (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (y : ℝ → κ → ℝ) : Fin n → ℝ :=
  ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)

/-- Helper (no book label, l16:pro:transform): a similarity transform of a Hurwitz matrix is
Hurwitz. -/
theorem isHurwitz_similarity (A P : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hP : IsUnit P.det) : IsHurwitz (P⁻¹ * A * P) := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  rw [spectrum_complexify_conj_inv A P hP]
  exact (isHurwitz_iff_forall_mem_spectrum A).1 hA

/-- `l16:pro:transform` Gramians under a change of coordinates `x = Pz`: `Ŵ_c = P⁻¹W_cP⁻ᵀ`,
`Ŵ_o = PᵀW_oP`, `Ŵ_cŴ_o = P⁻¹W_cW_oP`; the eigenvalues of the product, with their
multiplicities (the characteristic polynomial), are the same in every coordinate system.
Standing assumption: `A` Hurwitz. -/
private theorem gramians_transform (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Wc' := gramianInf (P⁻¹ * A * P) (P⁻¹ * B)
    let Wo' := obsGramianInf (P⁻¹ * A * P) (C * P)
    Wc' = P⁻¹ * Wc * (P⁻¹)ᵀ ∧ Wo' = Pᵀ * Wo * P ∧ Wc' * Wo' = P⁻¹ * (Wc * Wo) * P ∧
    (Wc' * Wo').charpoly = (Wc * Wo).charpoly := by
  intro Wc Wo Wc' Wo'
  have hA' := isHurwitz_similarity A P hA hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  have h2 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hc : Wc' = P⁻¹ * Wc * (P⁻¹)ᵀ := by
    symm
    apply (gramianInf_spec _ _ hA').2.2.1
    have hL := (gramianInf_spec A B hA).2.1
    calc P⁻¹ * A * P * (P⁻¹ * Wc * P⁻¹ᵀ) + P⁻¹ * Wc * P⁻¹ᵀ * (P⁻¹ * A * P)ᵀ
        = P⁻¹ * A * (P * P⁻¹) * Wc * P⁻¹ᵀ + P⁻¹ * Wc * (P⁻¹ᵀ * Pᵀ) * Aᵀ * P⁻¹ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = P⁻¹ * (A * Wc + Wc * Aᵀ) * P⁻¹ᵀ := by
          rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = -(P⁻¹ * B * (P⁻¹ * B)ᵀ) := by
          rw [hL]; simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have ho : Wo' = Pᵀ * Wo * P := by
    symm
    apply (obsGramianInf_spec _ _ hA').2.2.2.2.1
    have hL := (obsGramianInf_spec A C hA).2.2.2.1
    calc (P⁻¹ * A * P)ᵀ * (Pᵀ * Wo * P) + Pᵀ * Wo * P * (P⁻¹ * A * P)
        = Pᵀ * Aᵀ * (P⁻¹ᵀ * Pᵀ) * Wo * P + Pᵀ * Wo * (P * P⁻¹) * A * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (Aᵀ * Wo + Wo * A) * P := by
          rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = -((C * P)ᵀ * (C * P)) := by
          rw [hL]; simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hprod : Wc' * Wo' = P⁻¹ * (Wc * Wo) * P := by
    rw [hc, ho]
    calc P⁻¹ * Wc * P⁻¹ᵀ * (Pᵀ * Wo * P) = P⁻¹ * Wc * (P⁻¹ᵀ * Pᵀ) * Wo * P := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨hc, ho, hprod, ?_⟩
  rw [hprod, charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- `l16:lem:xyyx` For `X, Y ∈ ℝ^{n×n}`, `det(sI - XY) = det(sI - YX)`; hence `XY` and `YX` have the
same eigenvalues with the same algebraic multiplicities. -/
private theorem xy_yx_charpoly (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X * Y).charpoly = (Y * X).charpoly ∧
    spectrum ℂ (complexify (X * Y)) = spectrum ℂ (complexify (Y * X)) ∧
    ∀ μ : ℂ, (complexify (X * Y)).charpoly.rootMultiplicity μ =
      (complexify (Y * X)).charpoly.rootMultiplicity μ := by
  have h : (complexify (X * Y)).charpoly = (complexify (Y * X)).charpoly := by
    rw [complexify_mul, complexify_mul, charpoly_mul_comm]
  refine ⟨charpoly_mul_comm X Y, ?_, fun μ => by rw [h]⟩
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, h]

/-- `l16:def:hsv` `σ` lists the Hankel singular values of `(A, B, C)`, `A` Hurwitz, iff
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0` and the `σᵢ²` are the eigenvalues of `W_cW_o` with multiplicity
(`IsHSV`, unfolded). -/
private theorem hsv_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsHSV A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      (gramianInf A B * obsGramianInf A C).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ^ 2)) :=
  Iff.rfl

/-- `l16:def:balanced` `(A, B, C)`, `A` Hurwitz, is balanced with `Σ = diag(σ₁, …, σₙ)`,
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0`, iff `W_c = W_o = Σ` (`IsBalanced`, unfolded). -/
private theorem balanced_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsBalanced A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      gramianInf A B = diagonal σ ∧ obsGramianInf A C = diagonal σ :=
  Iff.rfl

/-- `l16:thm:truncation` (part: i) Let `(Â, B̂, Ĉ)` be balanced with `Σ = diag σ` (`Â` Hurwitz)
and minimal, partitioned after its `r`th coordinate, with `σ_r > σ_{r+1}`. The truncated model
`(A₁₁, B₁, C₁)` satisfies `A₁₁Σ₁ + Σ₁A₁₁ᵀ = -B₁B₁ᵀ` and `A₁₁ᵀΣ₁ + Σ₁A₁₁ = -C₁ᵀC₁`.
DECISION: "partitioned as above" = the first `r` coordinates (`Fin.castLE`); `σ_r > σ_{r+1}`
forces `0 < r < n`, written as hypotheses; the book's `σ_r`, `σ_{r+1}` are `σ (r-1)`, `σ r`. -/
private theorem truncation_lyapunov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) (r : ℕ)
        (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    let S₁ := diagonal (σ ∘ ι)
    A₁₁ * S₁ + S₁ * A₁₁ᵀ = -(B₁ * B₁ᵀ) ∧ A₁₁ᵀ * S₁ + S₁ * A₁₁ = -(C₁ᵀ * C₁) := by
  -- only the balanced Lyapunov equations are needed (minimality and the gap are not)
  have _ := hmin
  have _ := hr0
  have _ := hgap
  intro ι A₁₁ B₁ C₁ S₁
  obtain ⟨hA, -, -, hc, ho⟩ := hbal
  have hLc := (gramianInf_spec A B hA).2.1
  have hLo := (obsGramianInf_spec A C hA).2.2.2.1
  rw [hc] at hLc
  rw [ho] at hLo
  constructor
  · ext i j
    have := congrFun (congrFun hLc (ι i)) (ι j)
    simp only [A₁₁, B₁, S₁]
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this
  · ext i j
    have := congrFun (congrFun hLo (ι i)) (ι j)
    simp only [A₁₁, C₁, S₁]
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this

/-- Helper (no book label, l16:pro:product): two real matrices with the same columns and the
same kernel have the same rank. -/
theorem rank_eq_rank_of_mulVec_eq_zero_iff {ν κ κ' : Type*} [Fintype ν]
    (M : Matrix κ ν ℝ) (N : Matrix κ' ν ℝ) (h : ∀ x, M *ᵥ x = 0 ↔ N *ᵥ x = 0) :
    M.rank = N.rank := by
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, h]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [hk] at h1
  unfold Matrix.rank
  omega

/-- Helper (no book label, l16:pro:product): for `A` Hurwitz, `W_c z = 0` iff `zᵀ𝒞 = 0`. -/
theorem gramianInf_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (z : Fin n → ℝ) :
    gramianInf A B *ᵥ z = 0 ↔ z ᵥ* controllabilityMatrix A B = 0 := by
  have hpsd := gramianInf_posSemidef A B hA
  have hpsd1 := gramian_posSemidef A B (zero_le_one' ℝ)
  constructor
  · intro hz
    have hq : z ⬝ᵥ (gramianInf A B *ᵥ z) = 0 := by rw [hz, dotProduct_zero]
    have hle := (gramian_le_gramianInf A B hA 1).dotProduct_mulVec_nonneg z
    have hge := hpsd1.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub, hq] at hle
    rw [star_trivial] at hge
    have h0 : star z ⬝ᵥ (gramian A B 1 *ᵥ z) = 0 := by rw [star_trivial]; linarith
    rw [hpsd1.dotProduct_mulVec_zero_iff] at h0
    have hW1 : (gramian A B 1)ᵀ = gramian A B 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hpsd1.1
    have hrange := range_gramian_eq_range_ctrb A B one_pos
    have key : ∀ y, (z ᵥ* controllabilityMatrix A B) ⬝ᵥ y = 0 := by
      intro y
      have hy : controllabilityMatrix A B *ᵥ y ∈ LinearMap.range (controllabilityMatrix A
          B).mulVecLin := ⟨y, rfl⟩
      rw [← hrange] at hy
      obtain ⟨y', hy'⟩ := hy
      rw [← dotProduct_mulVec, ← hy', mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose,
        hW1, h0, zero_dotProduct]
    exact dotProduct_self_eq_zero.1 (key _)
  · intro hz
    have hk := (vecMul_ctrbMatrix_eq_zero_iff A B z).1 hz
    have he := vecMul_expm_eq_zero A B z hk
    rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial, (gramianInf_quad A B hA z).2]
    simp [he]

/-- Helper (no book label, l16:pro:product): for `A` Hurwitz, `W_o z = 0` iff `𝒪z = 0`. -/
theorem obsGramianInf_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (z : Fin n → ℝ) :
    obsGramianInf A C *ᵥ z = 0 ↔ observabilityMatrix A C *ᵥ z = 0 := by
  rw [obsGramianInf_eq_gramianInf,
    gramianInf_mulVec_eq_zero_iff _ _ (isHurwitz_transpose A hA), ← (duality A C).1,
    vecMul_transpose]

/-- Helper (no book label, l16:pro:product): for `S` positive semidefinite, `Sx = 0` iff
`S²x = 0`. -/
theorem mulVec_eq_zero_iff_mul_self_mulVec_of_posSemidef {S : Matrix (Fin n) (Fin n) ℝ} (hS :
    S.PosSemidef)
    (x : Fin n → ℝ) : S *ᵥ x = 0 ↔ (S * S) *ᵥ x = 0 := by
  have hSt : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.1
  constructor
  · intro h
    rw [← mulVec_mulVec, h, mulVec_zero]
  · intro h
    have : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSt, mulVec_mulVec, h, zero_dotProduct]
    exact dotProduct_self_eq_zero.1 this

/-- `l16:pro:product` Eigenvalues of the Gramian product (`A` Hurwitz, standing). For the
positive semidefinite square root `S = W_c^{1/2}`, `W_cW_o` and the symmetric positive
semidefinite `SW_oS` have the same characteristic polynomial; the eigenvalues of `W_cW_o` are
real and nonnegative; the number of nonzero ones, with multiplicity, is `n₁ = dim Z₁`; and all
`n` are positive iff the realization is minimal (for its own impulse response).
DECISION: "the PSD square root" is any `S ⪰ 0` with `S² = W_c` (unique, l04:thm:spectral); the
number of nonzero eigenvalues is `n` minus the multiplicity of the root `0`. -/
private theorem gramian_product_eigs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hS2 : S * S = gramianInf A B) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    (Wc * Wo).charpoly = (S * Wo * S).charpoly ∧ (S * Wo * S).PosSemidef ∧
    (∀ μ ∈ spectrum ℂ (complexify (Wc * Wo)), μ.im = 0 ∧ 0 ≤ μ.re) ∧
    n - (Wc * Wo).charpoly.rootMultiplicity 0 = Module.finrank ℝ (kalZ A B C 0) ∧
    ((∀ μ ∈ spectrum ℂ (complexify (Wc * Wo)), 0 < μ.re) ↔
      IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) := by
  intro Wc Wo
  have hWo := (obsGramianInf_spec A C hA).2.2.1
  have hSt : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.1
  have hcp : (Wc * Wo).charpoly = (S * Wo * S).charpoly := by
    change (gramianInf A B * Wo).charpoly = _
    rw [← hS2, Matrix.mul_assoc, charpoly_mul_comm]
  have hM : (S * Wo * S).PosSemidef := by
    have := hWo.conjTranspose_mul_mul_same S
    rwa [conjTranspose_eq_transpose_of_trivial, hSt] at this
  set M := S * Wo * S with hMdef
  have hH := hM.1
  set ev := hH.eigenvalues with hev
  have hev0 : ∀ i, 0 ≤ ev i := hM.eigenvalues_nonneg
  have hcharM : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ev i)) := by
    simpa using hH.charpoly_eq
  have hC : (complexify (Wc * Wo)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((ev i : ℂ))) := by
    rw [show complexify (Wc * Wo) = (Wc * Wo).map Complex.ofRealHom from rfl, charpoly_map, hcp,
      hcharM, Polynomial.map_prod]
    simp
  have hspec : ∀ μ, μ ∈ spectrum ℂ (complexify (Wc * Wo)) ↔ ∃ i, μ = (ev i : ℂ) := by
    intro μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hC, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  -- the rank of `M`
  have hroots : M.charpoly.roots = Finset.univ.val.map ev := by
    simpa using hH.roots_charpoly_eq_eigenvalues
  have hmult : (Wc * Wo).charpoly.rootMultiplicity 0 =
      (Finset.univ.filter fun i => 0 = ev i).card := by
    classical
    rw [hcp, ← Polynomial.count_roots, hroots, Multiset.count_map]
    rfl
  have hrankM : M.rank = Fintype.card {i // ev i ≠ 0} := hH.rank_eq_card_non_zero_eigs
  have hrank1 : M.rank = (observabilityMatrix A C * S).rank := by
    refine rank_eq_rank_of_mulVec_eq_zero_iff _ _ fun x => ?_
    rw [← hM.dotProduct_mulVec_zero_iff, star_trivial, hMdef, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, hSt]
    rw [show (S *ᵥ x) ⬝ᵥ (Wo *ᵥ (S *ᵥ x)) = star (S *ᵥ x) ⬝ᵥ (Wo *ᵥ (S *ᵥ x)) by
      rw [star_trivial], hWo.dotProduct_mulVec_zero_iff, ← mulVec_mulVec]
    exact obsGramianInf_mulVec_eq_zero_iff A C hA _
  have hrank2 : (observabilityMatrix A C * S).rank = (observabilityMatrix A C *
      controllabilityMatrix A B).rank := by
    rw [← rank_transpose, ← rank_transpose (observabilityMatrix A C * controllabilityMatrix A B),
        transpose_mul,
      transpose_mul, hSt]
    refine rank_eq_rank_of_mulVec_eq_zero_iff _ _ fun y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_zero_iff_mul_self_mulVec_of_posSemidef hS, hS2,
      gramianInf_mulVec_eq_zero_iff A B hA, mulVec_transpose, mulVec_transpose]
  have hkal := hankelRank_kalman A B C
  have hcard : Fintype.card {i // ev i ≠ 0} + (Finset.univ.filter fun i => 0 = ev i).card = n := by
    have h1 : (Finset.univ.filter fun i => 0 = ev i) =
        Finset.univ.filter fun i => ¬ (ev i ≠ 0) := by
      ext i
      simp [eq_comm]
    rw [Fintype.card_subtype, h1, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hn1 : Fintype.card {i // ev i ≠ 0} = Module.finrank ℝ (kalZ A B C 0) := by
    rw [← hrankM, hrank1, hrank2, hkal.2.1]
  refine ⟨hcp, hM, fun μ hμ => ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (hspec μ).1 hμ
    exact ⟨Complex.ofReal_im _, by simpa using hev0 i⟩
  · rw [hmult, ← hn1]
    omega
  · rw [minimal_iff (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B) A B C (fun _ _ => rfl),
      ← hkal.2.2, (hankelRank_spec A B C).2.2.1, hkal.1, ← hrank2,
      ← hrank1, hrankM]
    constructor
    · intro h
      have hall : ∀ i, ev i ≠ 0 := fun i => by
        have := h _ ((hspec _).2 ⟨i, rfl⟩)
        simp only [Complex.ofReal_re] at this
        exact this.ne'
      rw [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => hall i, Finset.card_univ,
        Fintype.card_fin]
    · intro h μ hμ
      obtain ⟨i, rfl⟩ := (hspec μ).1 hμ
      simp only [Complex.ofReal_re]
      have hall : ∀ i, ev i ≠ 0 := by
        rw [Fintype.card_subtype] at h
        have h' : (Finset.univ.filter fun i => ev i ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])
        intro i
        have : i ∈ Finset.univ.filter fun i => ev i ≠ 0 := by rw [h']; exact Finset.mem_univ i
        exact (Finset.mem_filter.1 this).2
      exact lt_of_le_of_ne (hev0 i) (hall i).symm

/-- Helper (no book label, l16:thm:truncation): `toℂ` commutes with negation. -/
theorem complexify_neg {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) : complexify (-X) = -complexify X
    := by
  ext i j
  simp [complexify]

/-- Helper (no book label, l16:thm:truncation): `(complexify X)ᴴ = complexify Xᵀ`. -/
theorem complexify_conjTranspose {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) :
    (complexify X)ᴴ = complexify Xᵀ := by
  ext i j
  simp [complexify, conjTranspose_apply]

/-- Helper (no book label, l16:thm:truncation): `x⋆y = conj (y⋆x)` on `ℂⁿ`. -/
theorem star_dotProduct_eq_conj_swap (x y : Fin n → ℂ) :
    star x ⬝ᵥ y = starRingEnd ℂ (star y ⬝ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Helper (no book label, l16:thm:truncation): the complexified Lyapunov equation
`A'ᵀΣ + ΣA' = -LᵀL`, `Σ = diag σ`, applied to a complex vector. -/
theorem lyapunov_diagonal_mulVec_toℂ {k : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin k)
    (Fin n) ℝ)
    (σ : Fin n → ℝ) (hL : A'ᵀ * diagonal σ + diagonal σ * A' = -(Lᵀ * L)) (x : Fin n → ℂ) :
    complexify A'ᵀ *ᵥ (fun i => (σ i : ℂ) * x i) + (fun i => (σ i : ℂ) * (complexify A' *ᵥ x) i) =
      -(complexify Lᵀ *ᵥ (complexify L *ᵥ x)) := by
  have hD : complexify (diagonal σ) = diagonal fun i => (σ i : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [complexify, h]
  have h := congrArg (fun X => X *ᵥ x) (congrArg complexify hL)
  simp only [complexify_add, complexify_neg, complexify_mul, hD, add_mulVec, neg_mulVec,
    ← mulVec_mulVec] at h
  rw [← h]
  congr 1
  · congr 1
    funext i
    simp [mulVec_diagonal]
  · funext i
    simp [mulVec_diagonal]

/-- Helper (no book label, l16:thm:truncation): the Lyapunov step of Pernebo–Silverman. Let
`A'ᵀΣ + ΣA' = -LᵀL` with `σⱼ > 0` for `j < r`, and let `w` be supported on the first `r`
coordinates with `(A'w)ⱼ = μwⱼ` for `j < r`. Then `Re μ ≤ 0` if `w ≠ 0`; and if `Re μ = 0`,
then `Lw = 0` and `Σw` satisfies the same with `A'ᵀ` and `conj μ`. -/
theorem lyapunov_diagonal_eigvec_re_nonpos {k : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin
    k) (Fin n) ℝ)
    (σ : Fin n → ℝ) (r : ℕ) (hL : A'ᵀ * diagonal σ + diagonal σ * A' = -(Lᵀ * L))
    (hd : ∀ j : Fin n, (j : ℕ) < r → 0 < σ j) (μ : ℂ) (w : Fin n → ℂ)
    (hsupp : ∀ j : Fin n, r ≤ (j : ℕ) → w j = 0)
    (heig : ∀ j : Fin n, (j : ℕ) < r → (complexify A' *ᵥ w) j = μ * w j) :
    (w ≠ 0 → μ.re ≤ 0) ∧
    (μ.re = 0 → complexify L *ᵥ w = 0 ∧ ∀ j : Fin n, (j : ℕ) < r →
      (complexify A'ᵀ *ᵥ (fun i => (σ i : ℂ) * w i)) j = starRingEnd ℂ μ * ((σ j : ℂ) * w j)) := by
  have hE := lyapunov_diagonal_mulVec_toℂ A' L σ hL w
  set Dw : Fin n → ℂ := fun i => (σ i : ℂ) * w i with hDw
  set Lw := complexify L *ᵥ w with hLw
  have hP1 : star Dw ⬝ᵥ (complexify A' *ᵥ w) = μ * (star Dw ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < r
    · rw [heig j hj]; ring
    · simp [hDw, hsupp j (not_lt.1 hj)]
  have hT1 : star w ⬝ᵥ (complexify A'ᵀ *ᵥ Dw) = starRingEnd ℂ (star Dw ⬝ᵥ (complexify A' *ᵥ w)) :=
      by
    rw [← complexify_conjTranspose, dotProduct_mulVec, ← star_mulVec, star_dotProduct_eq_conj_swap]
  have hT2 : star w ⬝ᵥ (fun i => (σ i : ℂ) * (complexify A' *ᵥ w) i) =
      star Dw ⬝ᵥ (complexify A' *ᵥ w) := by
    simp only [dotProduct, hDw, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : star w ⬝ᵥ (complexify Lᵀ *ᵥ Lw) = star Lw ⬝ᵥ Lw := by
    rw [← complexify_conjTranspose, dotProduct_mulVec, ← star_mulVec]
  set q : ℝ := ∑ j, σ j * Complex.normSq (w j) with hq
  set l : ℝ := ∑ i, Complex.normSq (Lw i) with hl
  have hqc : star Dw ⬝ᵥ w = (q : ℂ) := by
    simp only [dotProduct, hDw, hq, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlc : star Lw ⬝ᵥ Lw = (l : ℂ) := by
    simp only [dotProduct, hl, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have hmain : starRingEnd ℂ (μ * q) + μ * q = -(l : ℂ) := by
    have := congrArg (fun v => star w ⬝ᵥ v) hE
    simp only [dotProduct_add, dotProduct_neg] at this
    rw [hT1, hT2, hR, hP1, hqc, hlc] at this
    exact this
  have hre : μ.re * q + μ.re * q = -l := by
    have := congrArg Complex.re hmain
    simpa using this
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun j _ => by
    by_cases hj : (j : ℕ) < r
    · exact mul_nonneg (hd j hj).le (Complex.normSq_nonneg _)
    · simp [hsupp j (not_lt.1 hj)]
  have hl0 : 0 ≤ l := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  refine ⟨fun hw0 => ?_, fun hμ => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have hjr : (j : ℕ) < r := by
      by_contra h
      exact hj (hsupp j (not_lt.1 h))
    have hqpos : 0 < q := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => σ j * Complex.normSq (w j))
        (fun i _ => ?_) (Finset.mem_univ j))
      · exact mul_pos (hd j hjr) (Complex.normSq_pos.2 hj)
      · by_cases hi : (i : ℕ) < r
        · exact mul_nonneg (hd i hi).le (Complex.normSq_nonneg _)
        · simp [hsupp i (not_lt.1 hi)]
    nlinarith
  · have hl00 : l = 0 := by rw [hμ] at hre; linarith
    have hLw0 : Lw = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (Lw i)).1
        hl00 i (Finset.mem_univ i)
      simpa using this
    refine ⟨hLw0, fun j hj => ?_⟩
    have h1 := congrFun hE j
    rw [hLw0, mulVec_zero, neg_zero] at h1
    simp only [Pi.add_apply, Pi.zero_apply, heig j hj] at h1
    have hconj : starRingEnd ℂ μ = -μ := by
      apply Complex.ext <;> simp [hμ]
    rw [hconj]
    linear_combination h1

/-- Helper (no book label, l16:thm:truncation): an eigenvector gives a point of the spectrum. -/
theorem mem_spectrum_of_mulVec_eq_smul_complex {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {x : Fin n →
    ℂ}
    (hx : x ≠ 0) (h : M *ᵥ x = μ • x) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, hx, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]

/-- Helper (no book label, l16:thm:truncation): a point of the spectrum has an eigenvector. -/
theorem exists_mulVec_eq_smul_of_mem_spectrum {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ M) : ∃ x : Fin k → ℂ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨x, hx, hx0⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx0
  exact hx0.symm

/-- Let `(A, B, C)` be balanced with Gramian `Σ = diag σ` (`IsBalanced`) and a minimal
realization of `Ce^{At}B`, and let `0 < r < n` with `σ_r > σ_{r+1}` (the book's indexing; in
Lean `σ r < σ (r - 1)`). Then the leading `r × r` block `A₁₁` of `A` is Hurwitz. Minimality is
not used: the gap and `A` Hurwitz suffice (Pernebo and Silverman).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:truncation-hurwitz"
  (title := "Balanced truncation preserves stability")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Then the leading $r\times r$ block $A_{11}$ of
    $A$ is Hurwitz (\cref{def:stability-isHurwitz}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- Let $\Sigma_1 = \operatorname{Diag}(\sigma_1, \dots, \sigma_r) \succ 0$, and let
    $B_1$, $C_1$ be the first $r$ rows of $B$ and the first $r$ columns of $C$.

    \emph{No eigenvalue in the open right half-plane.} If $A_{11}v = \lambda v$, $v \ne 0$, the
    equation $A_{11}^{\mathsf T}\Sigma_1 + \Sigma_1A_{11} = -C_1^{\mathsf T} C_1$
    (\cref{thm:lyapunov-obs-truncation}) gives
    $2\operatorname{Re}(\lambda)\,v^*\Sigma_1v = -\lVert C_1v\rVert_2^2 \le 0$, so
    $\operatorname{Re}\lambda \le 0$.

    \emph{No eigenvalue on the imaginary axis.} Let $E = \mathcal N(A_{11} - i\omega I)$. For
    $x \in E$ the computation above gives $C_1x = 0$, so $\Sigma_1x$ is an eigenvector of
    $A_{11}^{\mathsf T}$ for $-i\omega$; the equation
    $A_{11}\Sigma_1 + \Sigma_1A_{11}^{\mathsf T} = -B_1B_1^{\mathsf T}$
    (\cref{thm:lyapunov-ctrb-truncation}) applied to $\Sigma_1x$ then gives
    $B_1^{\mathsf T}\Sigma_1x = 0$ and $\Sigma_1^2x \in E$. So $E \ne 0$ contains an
    eigenvector $x$ of $\Sigma_1^2$, for an eigenvalue $\mu = \sigma_i^2$ with $i \le r$. The
    off-diagonal blocks of the two full Lyapunov equations give
    $(\Sigma_2^2 - \mu I)A_{21}x = 0$, and $\Sigma_2^2 - \mu I$ is invertible by the gap
    $\sigma_r > \sigma_{r+1}$, so $A_{21}x = 0$. Then $(x, 0)$ is an eigenvector of $A$ for the
    imaginary eigenvalue $i\omega$, contradicting $A$ Hurwitz. -/)]
theorem truncation_hurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) (r : ℕ)
        (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    IsHurwitz (A.submatrix (Fin.castLE hrn.le) (Fin.castLE hrn.le)) := by
  -- minimality is not needed: the gap and `A` Hurwitz suffice (Pernebo–Silverman)
  have _ := hmin
  obtain ⟨hA, hanti, hnn, hc, ho⟩ := hbal
  have hLo : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C) := by
    rw [← ho]; exact (obsGramianInf_spec A C hA).2.2.2.1
  have hLc : Aᵀᵀ * diagonal σ + diagonal σ * Aᵀ = -(Bᵀᵀ * Bᵀ) := by
    rw [transpose_transpose, transpose_transpose, ← hc]
    exact (gramianInf_spec A B hA).2.1
  have hd : ∀ j : Fin n, (j : ℕ) < r → σ ⟨r - 1, by omega⟩ ≤ σ j := fun j hj =>
    hanti (show (j : ℕ) ≤ r - 1 by omega)
  have hd' : ∀ j : Fin n, (j : ℕ) < r → 0 < σ j := fun j hj => by
    have := hd j hj
    have := hnn ⟨r, hrn⟩
    linarith
  have hlow : ∀ j : Fin n, r ≤ (j : ℕ) → σ j ≤ σ ⟨r, hrn⟩ := fun j hj =>
    hanti (show r ≤ (j : ℕ) from hj)
  rw [isHurwitz_iff_forall_mem_spectrum]
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  by_contra hneg
  set w : Fin n → ℂ := fun j => if h : (j : ℕ) < r then v ⟨j, h⟩ else 0 with hw
  have hwsupp : ∀ j : Fin n, r ≤ (j : ℕ) → w j = 0 := fun j hj => by
    simp [hw, not_lt.2 hj]
  have hweig : ∀ j : Fin n, (j : ℕ) < r → (complexify A *ᵥ w) j = μ * w j := by
    intro j hj
    have h1 := congrFun hv ⟨j, hj⟩
    simp only [hw, dite_eq_left hj]
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    simp only [mulVec, dotProduct]
    symm
    refine Fintype.sum_of_injective (Fin.castLE hrn.le) (Fin.castLE_injective _) _ _
      (fun l hl => ?_) (fun k => ?_)
    · have : ¬ (l : ℕ) < r := fun h => hl ⟨⟨l, h⟩, rfl⟩
      simp [this]
    · simp [complexify]
  have hw0 : w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
    intro h
    apply hk
    have := congrFun h (Fin.castLE hrn.le k)
    simpa [hw] using this
  have hre : μ.re = 0 :=
    le_antisymm ((lyapunov_diagonal_eigvec_re_nonpos A C σ r hLo hd' μ w hwsupp hweig).1 hw0)
        (not_lt.1 hneg)
  have hre' : (starRingEnd ℂ μ).re = 0 := by simpa using hre
  -- the subspace `V` of such vectors, invariant under `Σ²`
  let V : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {x | (∀ j : Fin n, r ≤ (j : ℕ) → x j = 0) ∧
        ∀ j : Fin n, (j : ℕ) < r → (complexify A *ᵥ x) j = μ * x j}
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp [hx1 j hj, hy1 j hj]
        · simp [mulVec_add, hx2 j hj, hy2 j hj, mul_add]
      zero_mem' := ⟨fun _ _ => rfl, fun j _ => by simp⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp [hx1 j hj]
        · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, hx2 j hj]
          ring }
  let D2 : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((σ i ^ 2 : ℝ) : ℂ)
  have hstep : ∀ x ∈ V, complexify C *ᵥ x = 0 ∧ complexify Bᵀ *ᵥ (fun i => (σ i : ℂ) * x i) = 0 ∧
      D2 *ᵥ x ∈ V := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨hCx, hx3⟩ := (lyapunov_diagonal_eigvec_re_nonpos A C σ r hLo hd' μ x hx1 hx2).2 hre
    have hx4 : ∀ j : Fin n, r ≤ (j : ℕ) → (fun i => (σ i : ℂ) * x i) j = 0 := fun j hj => by
      simp [hx1 j hj]
    obtain ⟨hBx, hx5⟩ := (lyapunov_diagonal_eigvec_re_nonpos Aᵀ Bᵀ σ r hLc hd' (starRingEnd ℂ μ) _
        hx4 hx3).2 hre'
    refine ⟨hCx, hBx, fun j hj => ?_, fun j hj => ?_⟩
    · simp [D2, mulVec_diagonal, hx1 j hj]
    · have h5 := hx5 j hj
      simp only [transpose_transpose, Complex.conj_conj] at h5
      have hD2x : D2 *ᵥ x = fun i => (σ i : ℂ) * ((σ i : ℂ) * x i) := by
        funext i
        simp [D2, mulVec_diagonal]
        ring
      rw [hD2x, h5]
  have hinv : ∀ x ∈ V, D2.mulVecLin x ∈ V := fun x hx => (hstep x hx).2.2
  let f : Module.End ℂ V := D2.mulVecLin.restrict hinv
  have : Nontrivial V := by
    refine nontrivial_of_ne (⟨w, hwsupp, hweig⟩ : V) 0 ?_
    intro h
    exact hw0 (congrArg Subtype.val h)
  obtain ⟨μ', hμ'⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨x, hxV⟩, hx⟩ := hμ'.exists_hasEigenvector
  have hfx : D2 *ᵥ x = μ' • x := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx.1)
    simpa [f] using this
  have hx0 : x ≠ 0 := fun h => hx.2 (Subtype.ext h)
  obtain ⟨hx1, hx2⟩ := hxV
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx0
  have hkr : (k : ℕ) < r := by
    by_contra h
    exact hk (hx1 k (not_lt.1 h))
  -- `x` is an eigenvector of `Σ` with eigenvalue `s = σ_k`
  set s := σ k with hs
  have hspos : 0 < s := hd' k hkr
  have hμ'k : μ' = ((σ k ^ 2 : ℝ) : ℂ) := by
    have := congrFun hfx k
    simp only [D2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hk this).symm
  have hDx : (fun i => (σ i : ℂ) * x i) = (s : ℂ) • x := by
    funext i
    have := congrFun hfx i
    simp only [D2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hμ'k] at this ⊢
    by_cases hxi : x i = 0
    · simp [hxi]
    · have h2 : σ i ^ 2 = σ k ^ 2 := by exact_mod_cast mul_right_cancel₀ hxi this
      have h3 : σ i = σ k := (sq_eq_sq₀ (hnn i) (hnn k)).1 h2
      rw [h3]
  obtain ⟨hCx, hBx, -⟩ := hstep x ⟨hx1, hx2⟩
  rw [hDx, mulVec_smul] at hBx
  have hBx' : complexify Bᵀ *ᵥ x = 0 := by
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    exact (smul_eq_zero.1 hBx).resolve_left hs0
  have hO := lyapunov_diagonal_mulVec_toℂ A C σ hLo x
  have hK := lyapunov_diagonal_mulVec_toℂ Aᵀ Bᵀ σ hLc x
  rw [hDx, hCx, mulVec_zero, neg_zero, mulVec_smul] at hO
  rw [hDx, hBx', mulVec_zero, neg_zero, mulVec_smul, transpose_transpose] at hK
  -- the lower coordinates of `Ax` vanish, so `x` is an eigenvector of `A`
  have hAx : complexify A *ᵥ x = μ • x := by
    funext j
    by_cases hj : (j : ℕ) < r
    · rw [hx2 j hj, Pi.smul_apply, smul_eq_mul]
    · have hj' := not_lt.1 hj
      rw [Pi.smul_apply, hx1 j hj', smul_zero]
      have hO' := congrFun hO j
      have hK' := congrFun hK j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hO' hK'
      have hlt : σ j < s := by
        have := hlow j hj'
        have := hd k hkr
        linarith
      have hne : ((s ^ 2 - σ j ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : σ j ^ 2 < s ^ 2 := by nlinarith [hnn j]
        exact_mod_cast (sub_pos.2 this).ne'
      have hkey : ((s ^ 2 - σ j ^ 2 : ℝ) : ℂ) * (complexify A *ᵥ x) j = 0 := by
        push_cast
        linear_combination (s : ℂ) * hK' - (σ j : ℂ) * hO'
      exact (mul_eq_zero.1 hkey).resolve_left hne
  have hmem := mem_spectrum_of_mulVec_eq_smul_complex hx0 hAx
  have := (isHurwitz_iff_forall_mem_spectrum A).1 hA μ hmem
  linarith

/-- Helper (no book label, l16:def:hsv): an antitone vector is determined by the polynomial
`∏ᵢ (X - σᵢ)`. -/
theorem antitone_eq_of_prod_X_sub_C_eq {σ τ : Fin n → ℝ} (hσ : Antitone σ) (hτ : Antitone τ)
    (h : ∏ i, (Polynomial.X - Polynomial.C (σ i)) = ∏ i, (Polynomial.X - Polynomial.C (τ i))) :
    σ = τ := by
  have hr : ∀ f : Fin n → ℝ,
      (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = (List.ofFn f : Multiset ℝ) := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C (f i)) =
        (Finset.univ.val.map f).map (fun a => Polynomial.X - Polynomial.C a) := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C, Fin.univ_val_map]
  have := congrArg Polynomial.roots h
  rw [hr, hr, Multiset.coe_eq_coe] at this
  exact List.ofFn_injective
    (this.eq_of_sortedGE (List.sortedGE_ofFn_iff.2 hσ) (List.sortedGE_ofFn_iff.2 hτ))

/-- Helper (no book label, l16:def:hsv): the squares of an antitone nonnegative vector are
antitone. -/
theorem antitone_sq_of_nonneg {σ : Fin n → ℝ} (hσ : Antitone σ) (h0 : ∀ i, 0 ≤ σ i) :
    Antitone fun i => σ i ^ 2 :=
  fun _ j hij => pow_le_pow_left₀ (h0 j) (hσ hij) 2

/-- For `A` Hurwitz the Hankel singular values exist and are unique: exactly one `σ` satisfies
`IsHSV A B C σ`, that is, is antitone, nonnegative, and has the `σᵢ²` as the eigenvalues of
`W_cW_o` with multiplicity. The book's definition presupposes this.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.6. -/
@[blueprint "thm:hsv-exists-unique"
  (title := "The Hankel singular values exist and are unique")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. There is exactly one $\sigma \in \mathbb{R}^n$ that lists the
    Hankel singular values of $(A, B, C)$ (\cref{def:isHSV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.6.
  -/)
  (proof := /-- Let $S$ be the positive semidefinite square root of $W_c$
    (\cref{thm:gramianInf-posSemidef}). By
    \cref{thm:charpoly-gramianInf-mul-obsGramianInf-eq-of-mul-self-eq}, $W_cW_o$ has the
    characteristic polynomial of $SW_oS$, which is symmetric positive semidefinite
    (\cref{thm:posSemidef-mul-obsGramianInf-mul}); its eigenvalues
    $\lambda_1 \ge \dots \ge \lambda_n \ge 0$ give $\sigma_i = \sqrt{\lambda_i}$, and
    $\det(sI - W_cW_o) = \prod_i (s - \sigma_i^2)$. For uniqueness, if $\tau$ also qualifies,
    the decreasing vectors $(\sigma_i^2)$ and $(\tau_i^2)$ are both the roots of
    $\det(sI - W_cW_o)$ with multiplicity, listed in decreasing order, so they are equal; as
    $\sigma_i, \tau_i \ge 0$, $\sigma = \tau$. -/)]
theorem hsv_exists_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃! σ : Fin n → ℝ, IsHSV A B C σ := by
  obtain ⟨S, hS, hS2⟩ := exists_psd_sqrt (gramianInf_posSemidef A B hA)
  obtain ⟨hcp, hM, -⟩ := gramian_product_eigs A B C hA S hS hS2
  have hH := hM.1
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h0 : ∀ j, 0 ≤ hH.eigenvalues₀ j := by
    intro j
    have := hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) j)
    simp only [IsHermitian.eigenvalues] at this
    rwa [Equiv.symm_apply_apply] at this
  set σ : Fin n → ℝ := fun i => Real.sqrt (hH.eigenvalues₀ (Fin.cast hcard.symm i)) with hσdef
  have hσa : Antitone σ := fun i j hij =>
    Real.sqrt_le_sqrt (hH.eigenvalues₀_antitone
      (show Fin.cast hcard.symm i ≤ Fin.cast hcard.symm j from hij))
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hchar : (gramianInf A B * obsGramianInf A C).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
    rw [hcp, hH.charpoly_eq]
    simp only [hσdef, Real.sq_sqrt (h0 _), IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id,
      id]
    rw [Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (fun j => Polynomial.X - Polynomial.C (hH.eigenvalues₀ j))]
    exact (Equiv.prod_comp (finCongr hcard.symm)
      (fun j => Polynomial.X - Polynomial.C (hH.eigenvalues₀ j))).symm
  refine ⟨σ, ⟨hA, hσa, hσ0, hchar⟩, fun τ hτ => ?_⟩
  obtain ⟨-, hτa, hτ0, hτc⟩ := hτ
  have := antitone_eq_of_prod_X_sub_C_eq (antitone_sq_of_nonneg hτa hτ0) (antitone_sq_of_nonneg hσa
      hσ0)
    (hτc.symm.trans hchar)
  funext i
  exact (sq_eq_sq₀ (hτ0 i) (hσ0 i)).1 (congrFun this i)

/-- Helper (no book label, l16:def:hsv): `charpoly (diag d · diag d) = ∏ᵢ (X - dᵢ²)`. -/
theorem charpoly_diagonal_mul_diagonal {k : ℕ} (d : Fin k → ℝ) :
    (diagonal d * diagonal d).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i ^ 2)) := by
  rw [diagonal_mul_diagonal, charpoly_diagonal]
  simp [sq]

/-- `l16:thm:balanced` Balancing transformation. For a minimal realization with `A` Hurwitz:
`W_c > 0` and `W_o > 0`; for any `R` with `W_c = RᵀR` and any spectral decomposition
`RW_oRᵀ = UΣ²Uᵀ` (`U` orthogonal, `σ₁ ≥ ⋯ ≥ σₙ > 0`), `T = RᵀUΣ^{-1/2}` is invertible, the
realization `(T⁻¹AT, T⁻¹B, CT)` is balanced with Gramians `Σ`, and the `σᵢ` are the Hankel
singular values of `(A, B, C)`.
DECISION: "minimal" is minimal for its own impulse response `Ce^{At}B`. -/
private theorem balancing (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    let T := Rᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i))
    (gramianInf A B).PosDef ∧ (obsGramianInf A C).PosDef ∧
    IsUnit T.det ∧ IsBalanced (T⁻¹ * A * T) (T⁻¹ * B) (C * T) σ ∧
    gramianInf (T⁻¹ * A * T) (T⁻¹ * B) = diagonal σ ∧
    obsGramianInf (T⁻¹ * A * T) (C * T) = diagonal σ ∧
    IsHSV A B C σ := by
  intro T
  have hreal : IsRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B) := fun _ _ =>
      rfl
  obtain ⟨hctrl, hobs⟩ := (minimal_iff _ A B C hreal).1 hmin
  have hWc : (gramianInf A B).PosDef := (gramianInf_spec A B hA).2.2.2.2 hctrl
  have hWo : (obsGramianInf A C).PosDef := by
    rw [obsGramianInf_eq_gramianInf]
    exact (gramianInf_spec _ _ (isHurwitz_transpose A hA)).2.2.2.2
      fun t ht => ((duality A C).2.2.2 t ht).1 (hobs t ht)
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => 1 / Real.sqrt (σ i)) with hDdef
  have hsq : ∀ i, Real.sqrt (σ i) * Real.sqrt (σ i) = σ i :=
    fun i => Real.mul_self_sqrt (hσpos i).le
  have hsqpos : ∀ i, 0 < Real.sqrt (σ i) := fun i => Real.sqrt_pos.2 (hσpos i)
  have hD1 : D * diagonal σ * D = 1 := by
    rw [hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have := hsqpos i
    field_simp
    rw [Real.sq_sqrt (hσpos i).le]
  have hD2 : D * diagonal (fun i => σ i ^ 2) * D = diagonal σ := by
    rw [hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    have := hsqpos i
    field_simp
    rw [Real.sq_sqrt (hσpos i).le]
    ring
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hTdet : IsUnit T.det := by
    have hR0 : R.det ≠ 0 := by
      intro h0
      have := hWc.det_pos
      rw [hR, det_mul, det_transpose, h0, mul_zero] at this
      exact lt_irrefl _ this
    have hU0 : U.det ≠ 0 := by
      intro h0
      have := congrArg det hU
      rw [det_mul, det_transpose, h0, mul_zero, det_one] at this
      exact zero_ne_one this
    have hD0 : D.det ≠ 0 := by
      rw [hDdef, det_diagonal, Finset.prod_ne_zero_iff]
      intro i _
      exact one_div_ne_zero (hsqpos i).ne'
    change IsUnit (Rᵀ * U * D).det
    rw [isUnit_iff_ne_zero, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hR0 hU0) hD0
  have hT1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ hTdet
  have hT2 : Tᵀ * T⁻¹ᵀ = 1 := by rw [← transpose_mul, hT1, transpose_one]
  have hTsig : T * diagonal σ * Tᵀ = gramianInf A B := by
    calc T * diagonal σ * Tᵀ = Rᵀ * U * (D * diagonal σ * D) * Uᵀ * R := by
          simp only [T, hDdef, transpose_mul, diagonal_transpose, transpose_transpose,
            Matrix.mul_assoc]
      _ = Rᵀ * (U * Uᵀ) * R := by rw [hD1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = gramianInf A B := by rw [hUUt, Matrix.mul_one, hR]
  have hTo : Tᵀ * obsGramianInf A C * T = diagonal σ := by
    calc Tᵀ * obsGramianInf A C * T = D * Uᵀ * (R * obsGramianInf A C * Rᵀ) * U * D := by
          simp only [T, hDdef, transpose_mul, diagonal_transpose, transpose_transpose,
            Matrix.mul_assoc]
      _ = D * (Uᵀ * U) * diagonal (fun i => σ i ^ 2) * (Uᵀ * U) * D := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = diagonal σ := by rw [hU, Matrix.mul_one, Matrix.mul_one, hD2]
  obtain ⟨hc, ho, -, hchar⟩ := gramians_transform A B C hA T hTdet
  have hc' : gramianInf (T⁻¹ * A * T) (T⁻¹ * B) = diagonal σ := by
    rw [hc, ← hTsig]
    calc T⁻¹ * (T * diagonal σ * Tᵀ) * T⁻¹ᵀ = (T⁻¹ * T) * diagonal σ * (Tᵀ * T⁻¹ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal σ := by rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
  have ho' : obsGramianInf (T⁻¹ * A * T) (C * T) = diagonal σ := by rw [ho, hTo]
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => (hσpos i).le
  refine ⟨hWc, hWo, hTdet, ⟨isHurwitz_similarity A T hA hTdet, hσ, hσ0, hc', ho'⟩, hc', ho',
    hA, hσ, hσ0, ?_⟩
  rw [← hchar, hc', ho', charpoly_diagonal_mul_diagonal]

/-- `l16:thm:truncation` (part: iii) Under the hypotheses of `truncation_lyapunov`,
`(A₁₁, B₁, C₁)` is controllable and observable, hence minimal (for its own impulse response),
and balanced with Gramians `Σ₁`: its Hankel singular values are `σ₁, …, σ_r`. -/
private theorem truncation_minimal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) (r : ℕ)
        (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    (∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T) ∧ (∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T) ∧
    IsMinimalRealization A₁₁ B₁ C₁ (fun t => C₁ * NormedSpace.exp ((t : ℝ) • A₁₁) * B₁) ∧
    IsBalanced A₁₁ B₁ C₁ (σ ∘ ι) ∧ IsHSV A₁₁ B₁ C₁ (σ ∘ ι) := by
  intro ι A₁₁ B₁ C₁
  have hH : IsHurwitz A₁₁ := truncation_hurwitz A B C σ hbal hmin r hr0 hrn hgap
  obtain ⟨hL1, hL2⟩ := truncation_lyapunov A B C σ hbal hmin r hr0 hrn hgap
  obtain ⟨-, hanti, hnn, -, -⟩ := hbal
  have hpos : ∀ i, 0 < (σ ∘ ι) i := by
    intro i
    have h1 : σ ⟨r - 1, by omega⟩ ≤ σ (ι i) := hanti (by
      change ((ι i : Fin n) : ℕ) ≤ r - 1
      simp only [ι, Fin.val_castLE]
      omega)
    have h2 := hnn ⟨r, hrn⟩
    simp only [Function.comp_apply]
    linarith
  have hc : gramianInf A₁₁ B₁ = diagonal (σ ∘ ι) := ((gramianInf_spec _ _ hH).2.2.1 _ hL1).symm
  have ho : obsGramianInf A₁₁ C₁ = diagonal (σ ∘ ι) :=
    ((obsGramianInf_spec _ _ hH).2.2.2.2.1 _ hL2).symm
  have hPD : (diagonal (σ ∘ ι)).PosDef := PosDef.diagonal hpos
  have hctrl : ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T :=
    (gramianInf_spec _ _ hH).2.2.2.1 (hc ▸ hPD)
  have hobs : ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T := by
    have h := ho ▸ hPD
    rw [obsGramianInf_eq_gramianInf] at h
    intro T hT
    exact ((duality A₁₁ C₁).2.2.2 T hT).2
      ((gramianInf_spec _ _ (isHurwitz_transpose A₁₁ hH)).2.2.2.1 h T hT)
  have hmono : Antitone (σ ∘ ι) := fun a b hab => hanti (show ι a ≤ ι b from hab)
  refine ⟨hctrl, hobs, (minimal_iff _ A₁₁ B₁ C₁ fun _ _ => rfl).2
    ⟨hctrl, hobs⟩, ⟨hH, hmono, fun i => (hpos i).le, hc, ho⟩, hH, hmono, fun i => (hpos i).le, ?_⟩
  rw [hc, ho, charpoly_diagonal_mul_diagonal]

/-- Helper (no book label, l16:thm:hankelop): `‖v‖² ≤ v ⬝ v` for the sup norm. -/
theorem norm_sq_le_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

/-- Helper (no book label, l16:thm:hankelop): the dot product of two square-integrable vector
signals is integrable. -/
theorem integrable_dotProduct_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {u w : α → Fin k → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun a => u a ⬝ᵥ w a) μ := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hw2 := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  refine Integrable.mono' ((hu2.add hw2).const_mul k) ?_ (Eventually.of_forall fun a => ?_)
  · exact continuous_dotProduct_fst_snd.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  · rw [Real.norm_eq_abs]
    have h1 : |u a ⬝ᵥ w a| ≤ ∑ _i : Fin k, ‖u a‖ * ‖w a‖ := by
      unfold dotProduct
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have e1 : |u a i| ≤ ‖u a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u a) i
      have e2 : |w a i| ≤ ‖w a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w a) i
      exact mul_le_mul e1 e2 (abs_nonneg _) (norm_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ‖u a‖ * ‖w a‖ ≤ ‖u a‖ ^ 2 + ‖w a‖ ^ 2 := by
      nlinarith [norm_nonneg (u a), norm_nonneg (w a)]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- Helper (no book label, l16:thm:hankelop): `(∫ g) ⬝ x = ∫ g ⬝ x` for integrable `g`. -/
theorem integral_dotProduct_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {g : α → Fin k → ℝ} (hg : Integrable g μ) (x : Fin k → ℝ) :
    (∫ a, g a ∂μ) ⬝ᵥ x = ∫ a, g a ⬝ᵥ x ∂μ := by
  have hgi := hg.eval
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun i _ => (hgi i).mul_const (x i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_integral hgi, MeasureTheory.integral_mul_const]

/-- Helper (no book label, l16:thm:hankelop): `M (∫ g) = ∫ M g` for integrable `g`. -/
theorem mulVec_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {g : α → Fin l → ℝ} (hg : Integrable g μ) :
    M *ᵥ (∫ a, g a ∂μ) = ∫ a, M *ᵥ g a ∂μ := by
  have hgi := hg.eval
  have hMg : ∀ i, Integrable (fun a => (M *ᵥ g a) i) μ := fun i => by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ => (hgi j).const_mul _
  ext i
  rw [eval_integral hMg]
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ => (hgi j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_integral hgi, MeasureTheory.integral_const_mul]

/-- Helper (no book label, l16:thm:hankelop): an entrywise integral of a matrix function times
a vector is the integral of the product. -/
theorem of_setIntegral_apply_mulVec {s : Set ℝ} {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) s) (x : Fin l → ℝ) :
    (Matrix.of fun i j => ∫ t in s, M t i j) *ᵥ x = ∫ t in s, M t *ᵥ x := by
  have hMx : ∀ i, Integrable (fun t => (M t *ᵥ x) i) (volume.restrict s) := fun i => by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ => (hM i j).mul_const _
  ext i
  rw [eval_integral hMx]
  simp only [mulVec, dotProduct, of_apply]
  rw [integral_finsetSum _ fun j _ => (hM i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const]

/-- Helper (no book label, l16:thm:hankelop): integrability on `(0, ∞)` transfers to
`τ ↦ f(-τ)` on `(-∞, 0]`. -/
theorem integrableOn_Iic_comp_neg_of_Ioi {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0)) : IntegrableOn (fun τ => f (-τ)) (Set.Iic 0) := by
  have h : IntegrableOn f (Set.Ici (-0)) := by
    rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  exact IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) h

/-- Helper (no book label, l16:thm:hankelop): a continuous signal whose squared Euclidean norm
is integrable on `s` is square-integrable on `s`. -/
theorem memLp_two_of_integrableOn_dotProduct_self {s : Set ℝ} {k : ℕ} {f : ℝ → Fin k → ℝ} (hf :
    Continuous f)
    (h : IntegrableOn (fun t => f t ⬝ᵥ f t) s) : MemLp f 2 (volume.restrict s) := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ?_
  refine Integrable.mono' h (hf.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sq_le_dotProduct_self (f t)

/-- Helper (no book label, l16:thm:hankelop): `(P Q v) ⬝ x = v ⬝ (Qᵀ Pᵀ x)`. -/
theorem mulVec_mulVec_dotProduct_eq_transpose {a b c : ℕ} (P : Matrix (Fin a) (Fin b) ℝ) (Q : Matrix
    (Fin b) (Fin c) ℝ)
    (v : Fin c → ℝ) (x : Fin a → ℝ) : (P *ᵥ (Q *ᵥ v)) ⬝ᵥ x = v ⬝ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ x)) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, dotProduct_comm, dotProduct_mulVec,
    mulVec_transpose, dotProduct_comm]

/-- If `A` is Hurwitz, then for every `x ∈ ℝⁿ` the signal `𝓛_{r,∞}^* x = (τ ↦ Bᵀe^{-Aᵀτ}x)`
on `(-∞, 0]` (`pastReachAdj`) is a finite-energy past input (`PastInput`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:pastInput-pastReachAdj"
  (title := "The adjoint of the past reachability operator has finite energy")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. For every
    $x \in \mathbb{R}^n$, $\mathcal L_{r,\infty}^*x$ (\cref{def:pastReachAdj}) is a
    finite-energy past input (\cref{def:pastInput}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- The signal is continuous on $(-\infty, 0]$, and substituting $t = -\tau$ its
    energy is
    \[
    \int_{-\infty}^0 \lVert B^{\mathsf T} e^{-A^{\mathsf T}\tau}x\rVert_2^2\,d\tau
    = \int_0^\infty \lVert B^{\mathsf T} e^{A^{\mathsf T} t}x\rVert_2^2\,dt ,
    \]
    the output energy of $(A^{\mathsf T}, B^{\mathsf T})$ from $x$, finite because
    $A^{\mathsf T}$ is Hurwitz (Theorem~14.4). -/)]
theorem pastInput_pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) : PastInput (pastReachAdj A B x) := by
  have h7 := (obsGramianInf_spec Aᵀ Bᵀ (isHurwitz_transpose A hA)).2.2.2.2.2.2.1 x
  have hc : Continuous fun τ : ℝ => Bᵀ *ᵥ ((NormedSpace.exp (((-τ) : ℝ) • A))ᵀ *ᵥ x) :=
    continuous_const.matrix_mulVec
      ((((continuous_expm A).comp continuous_neg).matrix_transpose).matrix_mulVec
        continuous_const)
  have hint : IntegrableOn (fun τ => (Bᵀ *ᵥ ((NormedSpace.exp (((-τ) : ℝ) • A))ᵀ *ᵥ x)) ⬝ᵥ
      (Bᵀ *ᵥ ((NormedSpace.exp (((-τ) : ℝ) • A))ᵀ *ᵥ x))) (Set.Iic 0) := by
    simp only [expm_transpose]
    exact integrableOn_Iic_comp_neg_of_Ioi
      (f := fun t => (Bᵀ *ᵥ (NormedSpace.exp ((t : ℝ) • Aᵀ) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (NormedSpace.exp ((t :
          ℝ) • Aᵀ) *ᵥ x))) h7.1
  unfold PastInput pastReachAdj
  exact (memLp_congr_ae (indicator_ae_eq_restrict measurableSet_Iic.nullMeasurableSet)).2
    (memLp_two_of_integrableOn_dotProduct_self hc hint)

/-- Helper (no book label, l16:thm:hankelop, part 2): for a past input `u`, the integrand of
`𝓛_{r,∞} u` is integrable on `(-∞, 0]`. -/
theorem integrableOn_pastReachOp_integrand (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (hA : IsHurwitz A) {u : ℝ → Fin m → ℝ} (hu : PastInput u) :
    IntegrableOn (fun τ => NormedSpace.exp (((-τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) (Set.Iic 0) := by
  refine Integrable.of_eval fun i => ?_
  have h := integrable_dotProduct_of_memLp_two hu (pastInput_pastReachAdj A B hA (Pi.single i 1))
  refine IntegrableOn.congr_fun h (fun τ hτ => ?_) measurableSet_Iic
  simp only [pastReachAdj, Set.indicator_of_mem hτ]
  rw [← mulVec_mulVec_dotProduct_eq_transpose, dotProduct_single_one]

/-- If `A` is Hurwitz, `𝓛_{r,∞}^*` (`pastReachAdj`) is the adjoint of `𝓛_{r,∞}`
(`pastReachOp`): for every finite-energy past input `u` (`PastInput`) and every `x ∈ ℝⁿ`,
`⟨𝓛_{r,∞}u, x⟩ = ∫_{-∞}^0 u(τ)ᵀ(𝓛_{r,∞}^* x)(τ) dτ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:pastReachOp-dot"
  (title := "The adjoint of the past reachability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. For every finite-energy
    past input $u$ (\cref{def:pastInput}) and every $x \in \mathbb{R}^n$,
    \[
    (\mathcal L_{r,\infty}u)^{\mathsf T} x
    = \int_{-\infty}^0 u(\tau)^{\mathsf T}(\mathcal L_{r,\infty}^*x)(\tau)\,d\tau
    \]
    (\cref{def:pastReachOp}, \cref{def:pastReachAdj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- Each component of the integrand $e^{-A\tau}Bu(\tau)$ is the product
    $u(\tau)^{\mathsf T}(\mathcal L_{r,\infty}^*e_i)(\tau)$ of two square integrable signals on
    $(-\infty, 0]$ (\cref{thm:pastInput-pastReachAdj}), so it is integrable and the integral may
    be paired with $x$ inside: $(e^{-A\tau}Bu(\tau))^{\mathsf T} x
    = u(\tau)^{\mathsf T} B^{\mathsf T} e^{-A^{\mathsf T}\tau}x$. -/)]
theorem pastReachOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (u : ℝ → Fin m → ℝ) (hu : PastInput u) (x : Fin n → ℝ) :
    pastReachOp A B u ⬝ᵥ x = ∫ τ in Set.Iic 0, u τ ⬝ᵥ pastReachAdj A B x τ := by
  unfold pastReachOp
  rw [integral_dotProduct_const (integrableOn_pastReachOp_integrand A B hA hu) x]
  refine setIntegral_congr_fun measurableSet_Iic fun τ hτ => ?_
  simp only [pastReachAdj, Set.indicator_of_mem hτ]
  exact mulVec_mulVec_dotProduct_eq_transpose _ _ _ _

/-- If `A` is Hurwitz, `𝓛_{r,∞}𝓛_{r,∞}^* = W_c`: for every `x ∈ ℝⁿ`,
`pastReachOp A B (pastReachAdj A B x) = W_c x` (`gramianInf`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:pastReachOp-pastReachAdj"
  (title := "The past reachability operator and the controllability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $B \in \mathbb{R}^{n\times m}$. For every
    $x \in \mathbb{R}^n$,
    \[
    \mathcal L_{r,\infty}\mathcal L_{r,\infty}^*x = W_cx
    \]
    (\cref{def:pastReachOp}, \cref{def:pastReachAdj}), with $W_c$ the infinite-horizon
    controllability Gramian (\cref{def:gramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- By the substitution $t = -\tau$,
    \[
    \mathcal L_{r,\infty}\mathcal L_{r,\infty}^*x
    = \int_{-\infty}^0 e^{-A\tau}BB^{\mathsf T} e^{-A^{\mathsf T}\tau}x\,d\tau
    = \int_0^\infty e^{At}BB^{\mathsf T} e^{A^{\mathsf T} t}\,dt\;x = W_cx ,
    \]
    the matrix integral converging entrywise because $A$ is Hurwitz. -/)]
theorem pastReachOp_pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    pastReachOp A B (pastReachAdj A B x) = gramianInf A B *ᵥ x := by
  unfold pastReachOp
  have h : ∫ τ in Set.Iic 0, NormedSpace.exp (((-τ) : ℝ) • A) *ᵥ (B *ᵥ pastReachAdj A B x τ) =
      ∫ τ in Set.Iic 0, (fun t => (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ * (NormedSpace.exp ((t :
          ℝ) • A))ᵀ) *ᵥ x) (-τ) :=
    setIntegral_congr_fun measurableSet_Iic fun τ hτ => by
      simp only [pastReachAdj, Set.indicator_of_mem hτ, mulVec_mulVec, Matrix.mul_assoc]
  rw [h, integral_comp_neg_Iic (0 : ℝ) (fun t => (NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ) *ᵥ x),
    neg_zero, gramianInf]
  exact (of_setIntegral_apply_mulVec (fun t => NormedSpace.exp ((t : ℝ) • A) * B * Bᵀ *
      (NormedSpace.exp ((t : ℝ) • A))ᵀ)
    (gramianInf_spec A B hA).1 x).symm

/-- Helper (no book label, l16:thm:hankelop, part 4): `𝓛_{o,∞} x` is continuous and of finite
energy on `[0, ∞)`. -/
theorem continuousOn_and_memLp_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    ContinuousOn (obsOp A C x) (Set.Ici 0) ∧
      MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0)) := by
  have hc : Continuous (obsOp A C x) :=
    continuous_const.matrix_mulVec ((continuous_expm A).matrix_mulVec continuous_const)
  exact ⟨hc.continuousOn,
    memLp_two_of_integrableOn_dotProduct_self hc ((obsGramianInf_spec A C hA).2.2.2.2.2.2.1 x).1⟩

/-- If `A` is Hurwitz, `𝓛_{o,∞}^*` (`obsInfAdj`) is the adjoint of `𝓛_{o,∞}` (`obsOp`) on
`[0, ∞)`: for every `y` square integrable on `(0, ∞)` and every `x ∈ ℝⁿ`,
`∫_0^∞ (𝓛_{o,∞}x)(t)ᵀy(t) dt = xᵀ𝓛_{o,∞}^* y`. The book takes `y` continuous as well; that is
not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:integral-obsOp-dot"
  (title := "The adjoint of the infinite-horizon observability operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. For every
    $y : \mathbb{R} \to \mathbb{R}^p$ square integrable on $(0, \infty)$ and every
    $x \in \mathbb{R}^n$,
    \[
    \int_0^\infty (\mathcal L_{o,\infty}x)(t)^{\mathsf T} y(t)\,dt
    = x^{\mathsf T}\mathcal L_{o,\infty}^*y
    \]
    (\cref{def:obsOp}, \cref{def:obsInfAdj}). The book takes $y$ continuous as well.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- Each component of $e^{A^{\mathsf T} t}C^{\mathsf T} y(t)$ is the product
    $(\mathcal L_{o,\infty}e_i)(t)^{\mathsf T} y(t)$ of two square integrable signals on
    $(0, \infty)$ (\cref{thm:memLp-obsOp}), so it is integrable and the integral may be paired
    with $x$ inside: $(Ce^{At}x)^{\mathsf T} y(t) = x^{\mathsf T} e^{A^{\mathsf T} t}C^{\mathsf T}
    y(t)$. -/)]
theorem integral_obsOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (y : ℝ → Fin p → ℝ) (hy : MemLp y 2 (volume.restrict (Set.Ioi 0)))
    (x : Fin n → ℝ) :
    ∫ t in Set.Ioi 0, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsInfAdj A C y := by
  have hint : IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Ioi 0)
      := by
    refine Integrable.of_eval fun i => ?_
    have h := integrable_dotProduct_of_memLp_two hy (continuousOn_and_memLp_obsOp A C hA (Pi.single
        i 1)).2
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    rw [← dotProduct_single_one ((NormedSpace.exp ((t : ℝ) • A))ᵀ *ᵥ (Cᵀ *ᵥ y t)),
        mulVec_mulVec_dotProduct_eq_transpose,
      transpose_transpose, transpose_transpose]
    rfl
  unfold obsInfAdj
  rw [dotProduct_comm, integral_dotProduct_const hint x]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [mulVec_mulVec_dotProduct_eq_transpose, transpose_transpose, transpose_transpose,
      dotProduct_comm]
  rfl

/-- If `A` is Hurwitz, `𝓛_{o,∞}^*𝓛_{o,∞} = W_o`: for every `x ∈ ℝⁿ`,
`obsInfAdj A C (obsOp A C x) = W_o x` (`obsGramianInf`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:obsInfAdj-obsOp"
  (title := "The observability operator and the observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. For every
    $x \in \mathbb{R}^n$,
    \[
    \mathcal L_{o,\infty}^*\mathcal L_{o,\infty}x = W_ox
    \]
    (\cref{def:obsOp}, \cref{def:obsInfAdj}), with $W_o$ the infinite-horizon observability
    Gramian (\cref{def:obsGramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- $\mathcal L_{o,\infty}^*\mathcal L_{o,\infty}x
    = \int_0^\infty e^{A^{\mathsf T} t}C^{\mathsf T} Ce^{At}x\,dt
    = \int_0^\infty e^{A^{\mathsf T} t}C^{\mathsf T} Ce^{At}\,dt\;x = W_ox$, the matrix integral
    converging entrywise because $A$ is Hurwitz (Theorem~14.4). -/)]
theorem obsInfAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    obsInfAdj A C (obsOp A C x) = obsGramianInf A C *ᵥ x := by
  unfold obsGramianInf
  rw [of_setIntegral_apply_mulVec (fun t => (NormedSpace.exp ((t : ℝ) • A))ᵀ * Cᵀ * C *
      NormedSpace.exp ((t : ℝ) • A))
    (obsGramianInf_spec A C hA).1 x]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [obsOp, mulVec_mulVec, Matrix.mul_assoc]

/-- If `A` is Hurwitz, the Hankel operator `Γ = 𝓛_{o,∞}𝓛_{r,∞}` (`obsOp`, `pastReachOp`) is a
convolution with the impulse response `h(t) = Ce^{At}B`: for every finite-energy past input `u`
(`PastInput`) and every `t`, `(Γu)(t) = ∫_{-∞}^0 Ce^{A(t-τ)}Bu(τ) dτ`, written both as
`∫ C(e^{A(t-τ)}(Bu(τ)))` and as `∫ (Ce^{A(t-τ)}B)u(τ)`. The book states it for `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:obsOp-pastReachOp-eq-integral"
  (title := "The Hankel operator is a convolution")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $\Gamma = \mathcal L_{o,\infty}\mathcal L_{r,\infty}$
    be the Hankel operator (\cref{def:obsOp}, \cref{def:pastReachOp}). For every finite-energy
    past input $u$ (\cref{def:pastInput}) and every $t \in \mathbb{R}$,
    \[
    (\Gamma u)(t) = \int_{-\infty}^0 C\bigl(e^{A(t-\tau)}Bu(\tau)\bigr)\,d\tau
    = \int_{-\infty}^0 h(t - \tau)\,u(\tau)\,d\tau ,
    \qquad h(t) = Ce^{At}B .
    \]
    The book states it for $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- $(\Gamma u)(t) = Ce^{At}\int_{-\infty}^0 e^{-A\tau}Bu(\tau)\,d\tau$. The integrand
    is integrable for $A$ Hurwitz and $u$ of finite energy, so the constant matrix $Ce^{At}$
    passes inside the integral, and $e^{At}e^{-A\tau} = e^{A(t-\tau)}$. -/)]
theorem obsOp_pastReachOp_eq_integral (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (u : ℝ → Fin m → ℝ) (hu : PastInput u)
    (t : ℝ) :
    obsOp A C (pastReachOp A B u) t = ∫ τ in Set.Iic 0, C *ᵥ (NormedSpace.exp (((t - τ) : ℝ) • A)
        *ᵥ (B *ᵥ u τ)) ∧
      obsOp A C (pastReachOp A B u) t = ∫ τ in Set.Iic 0, (C * NormedSpace.exp (((t - τ) : ℝ) • A)
          * B) *ᵥ u τ := by
  have h : obsOp A C (pastReachOp A B u) t =
      ∫ τ in Set.Iic 0, (C * NormedSpace.exp ((t : ℝ) • A)) *ᵥ (NormedSpace.exp (((-τ) : ℝ) • A) *ᵥ
          (B *ᵥ u τ)) := by
    rw [obsOp, mulVec_mulVec, pastReachOp,
      mulVec_integral _ (integrableOn_pastReachOp_integrand A B hA hu)]
  have he : ∀ τ, NormedSpace.exp (((t - τ) : ℝ) • A) = NormedSpace.exp ((t : ℝ) • A) *
      NormedSpace.exp (((-τ) : ℝ) • A) := fun τ => by
    rw [sub_eq_add_neg, expm_add]
  refine ⟨h.trans ?_, h.trans ?_⟩ <;> congr 1 <;> funext τ <;>
    simp only [he, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l16:thm:hankelop, part 8): membership in `ker (M - μI)`. -/
theorem mem_ker_sub_smul_one_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) (v : Fin k → ℝ) :
    v ∈ LinearMap.ker (M - μ • 1).mulVecLin ↔ M *ᵥ v = μ • v := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- Helper (no book label, l16:thm:hankelop, part 8): for `μ ≠ 0`, `XY` and `YX` have
eigenspaces of the same dimension. -/
theorem finrank_ker_mul_sub_smul_comm {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℝ) {μ : ℝ}
    (hμ : μ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (X * Y - μ • 1).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (Y * X - μ • 1).mulVecLin) := by
  have key : ∀ P Q : Matrix (Fin k) (Fin k) ℝ,
      Module.finrank ℝ (LinearMap.ker (P * Q - μ • 1).mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker (Q * P - μ • 1).mulVecLin) := by
    intro P Q
    let f := (Q.mulVecLin.domRestrict (LinearMap.ker (P * Q - μ • 1).mulVecLin)).codRestrict
      (LinearMap.ker (Q * P - μ • 1).mulVecLin) fun v => by
        have hv := (mem_ker_sub_smul_one_iff _ _ _).1 v.2
        rw [mem_ker_sub_smul_one_iff, LinearMap.domRestrict_apply, mulVecLin_apply, mulVec_mulVec,
          Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_smul]
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
    have h1 : Q *ᵥ (v : Fin k → ℝ) = Q *ᵥ w := congrArg Subtype.val hvw
    have h2 := congrArg (P *ᵥ ·) h1
    simp only [mulVec_mulVec] at h2
    rw [(mem_ker_sub_smul_one_iff _ _ _).1 v.2, (mem_ker_sub_smul_one_iff _ _ _).1 w.2] at h2
    exact Subtype.ext (smul_right_injective _ hμ h2)
  exact le_antisymm (key X Y) (key Y X)

/-- Helper (no book label, l16:thm:hankelop, part 8): for a real symmetric matrix, the
dimension of the eigenspace of `μ` is the multiplicity of `μ` as a root of the characteristic
polynomial. -/
theorem finrank_ker_sub_smul_eq_rootMultiplicity {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (M - μ • 1).mulVecLin) = M.charpoly.rootMultiplicity μ := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hs : M = U * diagonal hM.eigenvalues * star U := by
    conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hM.eigenvectorUnitary).2
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hM.eigenvectorUnitary).2
  have hdet : IsUnit U.det := Matrix.isUnit_det_of_right_inverse hUU
  have hdet' : IsUnit (star U).det := Matrix.isUnit_det_of_right_inverse hUU'
  have hsub : M - μ • 1 = U * diagonal (fun i => hM.eigenvalues i - μ) * star U := by
    have hd : diagonal (fun i => hM.eigenvalues i - μ) = diagonal hM.eigenvalues - μ • 1 := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUU, ← hs]
  have hrank : (M - μ • 1).rank = Fintype.card {i // hM.eigenvalues i - μ ≠ 0} := by
    rw [hsub, rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet,
      rank_diagonal]
  have hnull := LinearMap.finrank_range_add_finrank_ker (M - μ • 1).mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  change (M - μ • 1).rank + _ = k at hnull
  have hroot : M.charpoly.rootMultiplicity μ = Fintype.card {i // hM.eigenvalues i = μ} := by
    classical
    rw [← Polynomial.count_roots, hM.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      Fintype.card_subtype]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    simp only [eq_comm (a := μ)]
    rfl
  have hcard : Fintype.card {i // hM.eigenvalues i = μ} +
      Fintype.card {i // hM.eigenvalues i - μ ≠ 0} = k := by
    simp only [ne_eq, sub_eq_zero]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le (fun i => hM.eigenvalues i = μ)
    rw [Fintype.card_fin] at this
    omega
  omega

/-- Helper (no book label, l16:thm:hankelop, part 8): a real PSD matrix has a PSD square
root. -/
theorem exists_posSemidef_mul_self_eq {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosSemidef) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.PosSemidef ∧ S * S = W := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hW.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hs : W = U * diagonal hW.1.eigenvalues * star U := by
    conv_lhs => rw [hW.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hW.1.eigenvectorUnitary).2
  refine ⟨U * diagonal (fun i => Real.sqrt (hW.1.eigenvalues i)) * star U, ?_, ?_⟩
  · rw [star_eq_conjTranspose]
    exact (posSemidef_diagonal_iff.2 fun i => Real.sqrt_nonneg _).mul_mul_conjTranspose_same U
  · calc _ = U * (diagonal (fun i => Real.sqrt (hW.1.eigenvalues i)) * (star U * U) *
          diagonal (fun i => Real.sqrt (hW.1.eigenvalues i))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal hW.1.eigenvalues * star U := by
          rw [hUU', Matrix.mul_one, diagonal_mul_diagonal]
          rw [show (fun i => Real.sqrt (hW.1.eigenvalues i) * Real.sqrt (hW.1.eigenvalues i)) =
            hW.1.eigenvalues from funext fun i => Real.mul_self_sqrt (hW.eigenvalues_nonneg i)]
      _ = W := hs.symm

/-- Helper (no book label, l16:thm:hankelop, part 8): `𝓛_{r,∞}^*` is linear. -/
theorem pastReachAdj_add_smul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x y : Fin n → ℝ) (c : ℝ) :
    pastReachAdj A B (x + y) = pastReachAdj A B x + pastReachAdj A B y ∧
      pastReachAdj A B (c • x) = c • pastReachAdj A B x := by
  constructor <;> funext τ <;> by_cases hτ : τ ∈ Set.Iic (0 : ℝ) <;>
    simp [pastReachAdj, Set.indicator_of_mem, Set.indicator_of_notMem, hτ, mulVec_add,
      mulVec_smul]

/-- Helper (no book label, l16:thm:hankelop, part 8): `𝓛_{r,∞}(c u) = c 𝓛_{r,∞} u`. -/
theorem pastReachOp_smul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (c : ℝ) : pastReachOp A B (c • u) = c • pastReachOp A B u := by
  simp only [pastReachOp, Pi.smul_apply, mulVec_smul, MeasureTheory.integral_smul]

/-- Helper (no book label, l16:thm:hankelop, part 8): for `μ ≠ 0` the span of the
`μ`-eigenvectors of `Γ^*Γ` is finite-dimensional, of the dimension of `ker(W_cW_o - μI)`. -/
theorem finrank_hankel_eigenspace_eq_finrank_ker (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u}) ∧
    Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u}) =
      Module.finrank ℝ
        (LinearMap.ker (gramianInf A B * obsGramianInf A C - μ • 1).mulVecLin) := by
  set Wc := gramianInf A B
  set Wo := obsGramianInf A C
  set E := LinearMap.ker (Wc * Wo - μ • 1).mulVecLin
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (ℝ → Fin m → ℝ) :=
    { toFun := fun v => pastReachAdj A B (Wo *ᵥ v)
      map_add' := fun v w => by
        rw [mulVec_add, (pastReachAdj_add_smul A B _ _ 0).1]
      map_smul' := fun c v => by
        rw [mulVec_smul, (pastReachAdj_add_smul A B _ 0 c).2]
        rfl }
  have hΦ : ∀ v, Φ v = pastReachAdj A B (Wo *ᵥ v) := fun _ => rfl
  have hspan : Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u} =
      LinearMap.range (Φ.domRestrict E) := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro u ⟨-, heq⟩
      rw [obsInfAdj_obsOp A C hA] at heq
      refine ⟨μ⁻¹ • pastReachOp A B u, ?_, ?_⟩
      · have h1 : Wc *ᵥ (Wo *ᵥ pastReachOp A B u) = μ • pastReachOp A B u := by
          rw [← pastReachOp_pastReachAdj A B hA, heq, pastReachOp_smul]
        change _ ∈ E
        rw [mem_ker_sub_smul_one_iff, mulVec_smul, ← mulVec_mulVec, h1, smul_comm]
      · rw [hΦ, mulVec_smul, (pastReachAdj_add_smul A B _ 0 _).2, heq, smul_smul,
          inv_mul_cancel₀ hμ, one_smul]
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      have hv' : Wc *ᵥ (Wo *ᵥ v) = μ • v := by
        rw [mulVec_mulVec]; exact (mem_ker_sub_smul_one_iff _ _ _).1 hv
      apply Submodule.subset_span
      refine ⟨pastInput_pastReachAdj A B hA _, ?_⟩
      rw [hΦ, pastReachOp_pastReachAdj A B hA, obsInfAdj_obsOp A C hA, hv', mulVec_smul,
        (pastReachAdj_add_smul A B _ 0 _).2]
  have hinj : Function.Injective (Φ.domRestrict E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : Φ v = 0 := hv
    have h1 := congrArg (pastReachOp A B) h0
    rw [hΦ, pastReachOp_pastReachAdj A B hA, mulVec_mulVec, (mem_ker_sub_smul_one_iff _ _ _).1 v.2,
      show (0 : ℝ → Fin m → ℝ) = (0 : ℝ) • 0 from (zero_smul ℝ _).symm,
      pastReachOp_smul, zero_smul] at h1
    exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left hμ)
  rw [hspan]
  exact ⟨inferInstance, LinearMap.finrank_range_of_inj hinj⟩

/-- `l16:thm:hankelop` The Hankel operator (`A` Hurwitz). With `𝓛_{r,∞}u = ∫_{-∞}^0 e^{-Aτ}Bu(τ)dτ`
on finite-energy past inputs (`PastInput`, `pastReachOp`) and `𝓛_{o,∞}x = Ce^{At}x` on
`t ≥ 0` (`obsOp`): `𝓛_{r,∞}^* x = Bᵀe^{-Aᵀτ}x` (`pastReachAdj`) is a finite-energy past input and
the adjoint of `𝓛_{r,∞}`, and `𝓛_{r,∞}𝓛_{r,∞}^* = W_c`; `𝓛_{o,∞}x` is continuous of finite
energy on `[0, ∞)`, `𝓛_{o,∞}^* y = ∫_0^∞ e^{Aᵀt}Cᵀy(t)dt` (`obsInfAdj`) is its adjoint, and
`𝓛_{o,∞}^*𝓛_{o,∞} = W_o`; `Γ = 𝓛_{o,∞}𝓛_{r,∞}` is
`(Γu)(t) = ∫_{-∞}^0 Ce^{A(t-τ)}Bu(τ)dτ = ∫_{-∞}^0 h(t-τ)u(τ)dτ`, `t ≥ 0`; and every nonzero real
`μ` is an eigenvalue of `Γ^*Γ` with multiplicity equal to its multiplicity as an eigenvalue of
`W_cW_o` (in particular `0` when it is not one).
DECISION: input class square-integrable on `(-∞, 0]` (the book: piecewise continuous of finite
energy), outputs continuous of finite energy on `[0, ∞)`, inner products `∫ u ⬝ v`; the adjoints
are given by their formulas, and the adjoint identities are claims; `Γ^* = 𝓛_{r,∞}^*𝓛_{o,∞}^*`;
the multiplicity of an eigenvalue `μ` of the self-adjoint `Γ^*Γ` is the dimension of its
eigenspace (claimed finite-dimensional), that of `W_cW_o` the root multiplicity in its
characteristic polynomial (the eigenvalues of `W_cW_o` are real: l16:pro:product). -/
private theorem hankel_operator (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Γ : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun u => obsOp A C (pastReachOp A B u)
    let ΓsΓ : (ℝ → Fin m → ℝ) → ℝ → Fin m → ℝ :=
      fun u => pastReachAdj A B (obsInfAdj A C (Γ u))
    (∀ x : Fin n → ℝ, PastInput (pastReachAdj A B x)) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ x : Fin n → ℝ,
      pastReachOp A B u ⬝ᵥ x = ∫ τ in Set.Iic 0, u τ ⬝ᵥ pastReachAdj A B x τ) ∧
    (∀ x : Fin n → ℝ, pastReachOp A B (pastReachAdj A B x) = Wc *ᵥ x) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Ici 0) ∧
      MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0))) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Ici 0) →
      MemLp y 2 (volume.restrict (Set.Ioi 0)) → ∀ x : Fin n → ℝ,
        ∫ t in Set.Ioi 0, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsInfAdj A C y) ∧
    (∀ x : Fin n → ℝ, obsInfAdj A C (obsOp A C x) = Wo *ᵥ x) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ t : ℝ, 0 ≤ t →
      Γ u t = ∫ τ in Set.Iic 0, C *ᵥ (NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) ∧
      Γ u t = ∫ τ in Set.Iic 0, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ u τ) ∧
    ∀ μ : ℝ, μ ≠ 0 →
      FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) ∧
      Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) =
        (Wc * Wo).charpoly.rootMultiplicity μ := by
  intro Wc Wo Γ ΓsΓ
  refine ⟨pastInput_pastReachAdj A B hA, pastReachOp_dot A B hA, pastReachOp_pastReachAdj A B hA,
    continuousOn_and_memLp_obsOp A C hA, fun y _ hy x => integral_obsOp_dot A C hA y hy x,
    obsInfAdj_obsOp A C hA, fun u hu t _ => obsOp_pastReachOp_eq_integral A B C hA u hu t,
    fun μ hμ => ?_⟩
  obtain ⟨hfd, hfr⟩ := finrank_hankel_eigenspace_eq_finrank_ker A B C hA hμ
  refine ⟨hfd, hfr.trans ?_⟩
  obtain ⟨S, hS, hS2⟩ := exists_posSemidef_mul_self_eq (gramianInf_posSemidef A B hA)
  have hGP := gramian_product_eigs A B C hA S hS hS2
  dsimp only at hGP
  obtain ⟨hchar, hpsd, -⟩ := hGP
  change _ = (gramianInf A B * obsGramianInf A C).charpoly.rootMultiplicity μ
  rw [hchar, ← finrank_ker_sub_smul_eq_rootMultiplicity hpsd.isHermitian, ← hS2, Matrix.mul_assoc,
    finrank_ker_mul_sub_smul_comm S (S * obsGramianInf A C) hμ]

/-- Helper (no book label, l16:thm:errorbound): the input `u_y(t) = Bᵀe^{Aᵀ(T-t)}y`. -/
noncomputable def adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) : ℝ → Fin m → ℝ :=
  fun t => Bᵀ *ᵥ ((NormedSpace.exp (((T - t) : ℝ) • A))ᵀ *ᵥ y)

/-- Helper (no book label, l16:thm:errorbound): the cross Gramian
`∫₀ᵀ e^{A₁t}B₁Bᵀe^{Aᵀt} dt`, entrywise. -/
noncomputable def crossGramian {k : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ : Matrix (Fin k) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A₁) * B₁ * Bᵀ * (NormedSpace.exp
      ((t : ℝ) • A))ᵀ) i j

/-- Helper (no book label, l16:thm:errorbound): `u_y` is continuous. -/
theorem continuous_adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) : Continuous (adjInput A B T y) :=
  continuous_const.matrix_mulVec
    (((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose.matrix_mulVec
      continuous_const)

/-- Helper (no book label, l16:thm:errorbound): `𝓛_c(T) u_y = (cross Gramian) y` for any
system `(A₁, B₁)` driven by `u_y`. -/
theorem finalState_adjInput {k : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ : Matrix (Fin k) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) :
    finalState A₁ B₁ T 0 (adjInput A B T y) = crossGramian A₁ B₁ A B T *ᵥ y := by
  have hF : Continuous fun t => NormedSpace.exp ((t : ℝ) • A₁) * B₁ * Bᵀ * (NormedSpace.exp ((t :
      ℝ) • A))ᵀ :=
    ((((continuous_expm A₁).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hg : Continuous fun t => (NormedSpace.exp ((t : ℝ) • A₁) * B₁ * Bᵀ * (NormedSpace.exp ((t :
      ℝ) • A))ᵀ) *ᵥ y :=
    hF.matrix_mulVec continuous_const
  have hM : crossGramian A₁ B₁ A B T *ᵥ y =
      ∫ t in (0)..T, (NormedSpace.exp ((t : ℝ) • A₁) * B₁ * Bᵀ * (NormedSpace.exp ((t : ℝ) • A))ᵀ)
          *ᵥ y := by
    ext i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ)
      i).intervalIntegral_comp_comm
      (hg.intervalIntegrable (μ := volume) 0 T)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    simp only [mulVec, dotProduct, crossGramian, of_apply]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_mul_const]
    · exact fun j _ => ((hF.matrix_elem i j).intervalIntegrable 0 T).mul_const _
  rw [hM, finalState, mulVec_zero, zero_add]
  have := intervalIntegral.integral_comp_sub_left
    (fun s => (NormedSpace.exp ((s : ℝ) • A₁) * B₁ * Bᵀ * (NormedSpace.exp ((s : ℝ) • A))ᵀ) *ᵥ y)
        (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  rw [← this]
  congr 1; ext τ
  simp only [adjInput, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l16:thm:errorbound): the cross Gramian of `(A, B)` with itself is
`W_c(T)`. -/
theorem crossGramian_self (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    crossGramian A B A B T = gramian A B T := rfl

/-- Helper (no book label, l16:thm:errorbound): the energy of `u_y` on `[0, T]` is `yᵀW_c(T)y`. -/
theorem energy_adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) :
    energy T (adjInput A B T y) = y ⬝ᵥ (gramian A B T *ᵥ y) := by
  have hg : Continuous fun τ => NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ adjInput A B T y τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec (continuous_adjInput A B T y))
  rw [← crossGramian_self, ← finalState_adjInput, finalState, mulVec_zero, zero_add, energy,
    dotProduct_intervalIntegral y (hg.intervalIntegrable 0 T)]
  congr 1; ext τ
  simp only [adjInput]
  rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose, vecMul_transpose, dotProduct_comm]

/-- Helper (no book label, l16:thm:errorbound): an input cut off after `T`. -/
noncomputable def truncInput (T : ℝ) (u : ℝ → Fin m → ℝ) : ℝ → Fin m → ℝ :=
  (Set.Iic T).indicator u

/-- Helper (no book label): a constant matrix commutes with an interval integral. -/
theorem mulVec_intervalIntegral' {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : ℝ → Fin l → ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    M *ᵥ (∫ τ in a..b, f τ) = ∫ τ in a..b, M *ᵥ f τ := by
  have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).intervalIntegral_comp_comm hf
  simpa using this.symm

/-- Helper (no book label, l16:thm:errorbound): after the cut-off `T ≤ t`, the state of the
truncated input is the free evolution of the state at `T`. -/
theorem finalState_truncInput {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) {u : ℝ → Fin m → ℝ} (hu : Continuous u) :
    finalState A B t 0 (truncInput T u) = NormedSpace.exp (((t - T) : ℝ) • A) *ᵥ finalState A B T 0
        u := by
  have hcg : Continuous fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  have hcf : Continuous fun τ => NormedSpace.exp (((T - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  set g := fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ truncInput T u τ) with hg
  have h1 : Set.EqOn g (fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) (Set.uIcc 0 T)
      := by
    intro τ hτ
    rw [Set.uIcc_of_le hT] at hτ
    simp only [hg, truncInput, Set.indicator_of_mem (Set.mem_Iic.2 hτ.2)]
  have h2 : Set.EqOn g (fun _ => 0) (Set.uIoc T t) := by
    intro τ hτ
    rw [Set.uIoc_of_le ht] at hτ
    simp only [hg, truncInput, Set.indicator_of_notMem (Set.notMem_Iic.2 hτ.1), mulVec_zero]
  have i1 : IntervalIntegrable g volume 0 T :=
    (hcg.intervalIntegrable 0 T).congr fun τ hτ => (h1 (Set.uIoc_subset_uIcc hτ)).symm
  have i2 : IntervalIntegrable g volume T t :=
    (intervalIntegrable_const (c := (0 : Fin k → ℝ))).congr fun τ hτ => (h2 hτ).symm
  rw [finalState, finalState, mulVec_zero, zero_add, mulVec_zero, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr h1,
    intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => h2 hτ),
    intervalIntegral.integral_zero, add_zero,
    mulVec_intervalIntegral' _ (hcf.intervalIntegrable 0 T)]
  congr 1; ext1 τ
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, sub_add_sub_cancel]

/-- Helper (no book label, l16:thm:errorbound): a continuous input cut off after `T ≥ 0` has
finite energy on `(0, ∞)`, equal to its energy on `[0, T]`. -/
theorem truncInput_memLp_energy {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Continuous u) :
    MemLp (truncInput T u) 2 (volume.restrict (Set.Ioi 0)) ∧
      ∫ t in Set.Ioi 0, truncInput T u t ⬝ᵥ truncInput T u t = energy T u := by
  have hset : Set.Iic T ∩ Set.Ioi 0 = Set.Ioc 0 T := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]; tauto
  refine ⟨?_, ?_⟩
  · rw [truncInput, memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Iic, hset]
    exact admissible_of_continuous hu T
  · have h : (fun t => truncInput T u t ⬝ᵥ truncInput T u t) =
        (Set.Iic T).indicator fun t => u t ⬝ᵥ u t := by
      ext t
      by_cases ht : t ∈ Set.Iic T
      · simp only [truncInput, Set.indicator_of_mem ht]
      · simp only [truncInput, Set.indicator_of_notMem ht, dotProduct_zero]
    rw [h, setIntegral_indicator measurableSet_Iic, Set.inter_comm, hset, energy,
      intervalIntegral.integral_of_le hT]

/-- Helper (no book label, l16:thm:errorbound): `∫_{(T,∞)} f(t - T) dt = ∫_{(0,∞)} f`. -/
theorem setIntegral_Ioi_comp_sub (f : ℝ → ℝ) (T : ℝ) :
    ∫ t in Set.Ioi T, f (t - T) = ∫ t in Set.Ioi 0, f t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Set.Ioi (0 : ℝ)).indicator f) T]
  congr 1; ext t
  by_cases ht : T < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 ht), Set.indicator_of_mem (by simpa using ht)]
  · rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem (by simpa using ht)]

/-- Helper (no book label, l16:thm:errorbound): `|yᵀMy| ≤ (∑ᵢⱼ |Mᵢⱼ|) yᵀy`. -/
theorem abs_dotProduct_mulVec_self_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    |y ⬝ᵥ (M *ᵥ y)| ≤ (∑ i, ∑ j, |M i j|) * (y ⬝ᵥ y) := by
  have hsq : ∀ i, y i * y i ≤ y ⬝ᵥ y := fun i => by
    rw [dotProduct]
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hij : ∀ i j, |y i| * |y j| ≤ y ⬝ᵥ y := fun i j => by
    nlinarith [hsq i, hsq j, abs_mul_abs_self (y i), abs_mul_abs_self (y j),
      sq_nonneg (|y i| - |y j|)]
  have h : y ⬝ᵥ (M *ᵥ y) = ∑ i, ∑ j, y i * (M i j * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |y i|, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)

/-- Helper (no book label, l16:thm:errorbound): pad `z : Fin (r+1) → ℝ` with zeros to `Fin n`. -/
noncomputable def padFirst (r n : ℕ) : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := if h : i.val < r + 1 then z ⟨i.val, h⟩ else 0
  map_add' z w := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c z := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Helper (no book label, l16:thm:errorbound): the padded coordinates vanish. -/
theorem padFirst_apply_of_lt {r n : ℕ} (z : Fin (r + 1) → ℝ) {i : Fin n} (hi : r < i.val) :
    padFirst r n z i = 0 := by
  simp only [padFirst, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · omega
  · rfl

/-- Helper (no book label, l16:thm:errorbound): padding is injective. -/
theorem padFirst_ne_zero {r n : ℕ} (hrn : r < n) {z : Fin (r + 1) → ℝ} (hz : z ≠ 0) :
    padFirst r n z ≠ 0 := by
  intro h
  refine hz (funext fun k => ?_)
  have := congrFun h ⟨k.val, by omega⟩
  simpa only [padFirst, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, k.isLt, ↓reduceDIte]
    using this

/-- Helper (no book label, l16:thm:errorbound): the Hankel lower bound. For a balanced,
controllable `(A, B, C)` with Hankel singular values `σ`, and any `r`-state system
`(A', B', C')`, some finite-energy input makes the error energy at least `(σ_{r+1} - ε)²` times
the input energy. The input is `u_y(t) = Bᵀe^{Aᵀ(T-t)}y` on `[0, T]`, zero afterwards, with
`y ≠ 0` supported on the first `r + 1` coordinates and steering `(A', B')` to `0` at `T`.
The bound needs neither the gap `σ_{r+1} < σ_r` nor stability of the reduced model `(A', B', C')`
(nor `0 < r`); the book's `truncation_lower_bound` keeps those hypotheses, as approved. -/
theorem exists_input_error_ge {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ) (hctrl : ∀ T : ℝ, 0 < T → ControllableOn A B T) (hrn : r < n)
    (A' : Matrix (Fin r) (Fin r) ℝ) (B' : Matrix (Fin r) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin r) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → Fin m → ℝ, MemLp u 2 (volume.restrict (Set.Ioi 0)) ∧
      0 < (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ∧
      let e : ℝ → Fin p → ℝ := fun t =>
        forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
      (¬ IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∨
        (σ ⟨r, hrn⟩ - ε) * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ≤
          Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t)) := by
  obtain ⟨hA, hanti, -, hWc, hWo⟩ := hbal
  set s := σ ⟨r, hrn⟩ with hs
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal σ with hS
  -- the Hankel singular values are positive
  have hSpd : S.PosDef := by
    have := ((controllableOn_iff_gramian_posDef A B one_pos).1 (hctrl 1 one_pos)).add_posSemidef
      (gramian_le_gramianInf A B hA 1)
    rwa [add_sub_cancel, hWc] at this
  have hσpos : ∀ i, 0 < σ i := fun i => by simpa [hS] using hSpd.diag_pos (i := i)
  have hs0 : 0 < s := hσpos _
  -- shrink `ε` to `ε' ≤ s`
  set ε' := min ε s with hε'
  have hε'0 : 0 < ε' := lt_min hε hs0
  have hε's : ε' ≤ s := min_le_right _ _
  set d := s - ε' with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hε's
  set c := ε' * (2 * s - ε') * s with hc
  have hc0 : 0 < c := mul_pos (mul_pos hε'0 (by linarith)) hs0
  -- convergence of the finite-horizon Gramian
  set K : ℝ → ℝ := fun T => ∑ i, ∑ j, |((gramian A B T)ᵀ * S * gramian A B T - S * S * S) i j|
  set K' : ℝ → ℝ := fun T => d ^ 2 * ∑ i, ∑ j, |(gramian A B T - S) i j|
  have hW := gramian_tendsto_gramianInf A B hA
  rw [hWc] at hW
  have hK : Tendsto K atTop (𝓝 0) := by
    have hg : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
        ∑ i, ∑ j, |(Mᵀ * S * M - S * S * S) i j| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((((continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_transpose.matrix_mul
          continuous_const).matrix_mul continuous_id).sub continuous_const).matrix_elem i j).abs
    have h0 : (∑ i, ∑ j, |(Sᵀ * S * S - S * S * S) i j|) = 0 := by
      simp [hS, diagonal_transpose]
    have := (hg.tendsto S).comp hW
    rwa [h0] at this
  have hK' : Tendsto K' atTop (𝓝 0) := by
    have h1 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M - S :=
      (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).sub continuous_const
    have h2 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, |(M - S) i j| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h1.matrix_elem i j).abs
    have hg : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
        d ^ 2 * ∑ i, ∑ j, |(M - S) i j| := continuous_const.mul h2
    have h0 : d ^ 2 * (∑ i, ∑ j, |(S - S) i j|) = 0 := by simp
    have := (hg.tendsto S).comp hW
    rwa [h0] at this
  obtain ⟨T, hT0, hKT, hK'T⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_order.1 hK).2 (c / 2) (half_pos hc0)).and
      ((tendsto_order.1 hK').2 (c / 2) (half_pos hc0)))).exists
  set W := gramian A B T with hWdef
  -- a nonzero `y` on the first `r + 1` coordinates that steers `(A', B')` to `0`
  set L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    (crossGramian A' B' A B T).mulVecLin ∘ₗ padFirst r n
  obtain ⟨z, hzL, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  set y := padFirst r n z with hydef
  have hy0 : y ≠ 0 := padFirst_ne_zero hrn hz0
  have hyr : ∀ i : Fin n, y i ≠ 0 → s ≤ σ i := fun i hi => by
    refine hanti (Fin.le_def.2 ?_)
    by_contra h
    exact hi (padFirst_apply_of_lt z (by simp only at h ⊢; omega))
  have hker : crossGramian A' B' A B T *ᵥ y = 0 := LinearMap.mem_ker.1 hzL
  -- the input and its energy
  set u := truncInput T (adjInput A B T y) with hudef
  obtain ⟨hmem, hEu⟩ := truncInput_memLp_energy hT0.le (continuous_adjInput A B T y)
  rw [energy_adjInput] at hEu
  have hWpd : W.PosDef := (controllableOn_iff_gramian_posDef A B hT0).1 (hctrl T hT0)
  have hb0 : 0 < y ⬝ᵥ (W *ᵥ y) := by simpa using hWpd.dotProduct_mulVec_pos hy0
  refine ⟨u, hmem, hEu ▸ hb0, ?_⟩
  intro e
  by_cases hint : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0)
  swap
  · exact Or.inl hint
  right
  -- after `T`, the error is the free response from `W y`
  set x := W *ᵥ y with hxdef
  have he : ∀ t ∈ Set.Ioi T, e t = C *ᵥ (NormedSpace.exp (((t - T) : ℝ) • A) *ᵥ x) := fun t ht => by
    have h1 := finalState_truncInput A B hT0.le (le_of_lt ht) (continuous_adjInput A B T y)
    have h2 := finalState_truncInput A' B' hT0.le (le_of_lt ht) (continuous_adjInput A B T y)
    rw [finalState_adjInput, crossGramian_self] at h1
    rw [finalState_adjInput, hker, mulVec_zero] at h2
    simp only [e, forcedOutput, zero_mulVec, add_zero]
    rw [hudef, h1, h2, mulVec_zero, sub_zero]
  -- the error energy after `T` is `xᵀ Σ x`
  have hEe : x ⬝ᵥ (S *ᵥ x) ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t := by
    have hnn : ∀ t, 0 ≤ e t ⬝ᵥ e t := fun t =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 : ∫ t in Set.Ioi T, e t ⬝ᵥ e t ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t :=
      setIntegral_mono_set hint (ae_of_all _ fun t => hnn t)
        (ae_of_all _ fun t (ht : t ∈ Set.Ioi T) => (Set.Ioi_subset_Ioi hT0.le ht : t ∈ Set.Ioi 0))
    have h2 : ∫ t in Set.Ioi T, e t ⬝ᵥ e t =
        ∫ t in Set.Ioi T, (fun τ => (C *ᵥ (NormedSpace.exp ((τ : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ
            (NormedSpace.exp ((τ : ℝ) • A) *ᵥ x))) (t - T) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [he t ht]
    rw [h2, setIntegral_Ioi_comp_sub
      (fun τ => (C *ᵥ (NormedSpace.exp ((τ : ℝ) • A) *ᵥ x)) ⬝ᵥ (C *ᵥ (NormedSpace.exp ((τ : ℝ) • A)
          *ᵥ x))) T,
      ((obsGramianInf_spec A C hA).2.2.2.2.2.2.1 x).2,
      hWo] at h1
    exact h1
  -- the quadratic forms against `Σ`
  have hdiag : ∀ v : Fin n → ℝ, y ⬝ᵥ (Matrix.diagonal v *ᵥ y) = ∑ i, v i * (y i * y i) :=
    fun v => by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hSSS : S * S * S = Matrix.diagonal fun i => σ i * σ i * σ i := by
    simp only [hS, diagonal_mul_diagonal]
  set q := y ⬝ᵥ y with hq
  set yS := y ⬝ᵥ (S *ᵥ y) with hyS
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : s ^ 2 * yS ≤ y ⬝ᵥ ((S * S * S) *ᵥ y) := by
    rw [hyS, hS, hdiag, hSSS, hdiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : y i = 0
    · simp [hi]
    have h := hyr i hi
    have hσ := hσpos i
    have hyy : 0 ≤ y i * y i := mul_self_nonneg _
    have : s ^ 2 ≤ σ i * σ i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hσ.le hyy)]
  have h4 : s * q ≤ yS := by
    rw [hyS, hS, hdiag, hq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : y i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_right (hyr i hi) (mul_self_nonneg _)
  -- comparison with the finite-horizon Gramian
  have ha : y ⬝ᵥ ((S * S * S) *ᵥ y) - K T * q ≤ x ⬝ᵥ (S *ᵥ x) := by
    have hx : x ⬝ᵥ (S *ᵥ x) = y ⬝ᵥ ((Wᵀ * S * W) *ᵥ y) := by
      rw [hxdef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Wᵀ, vecMul_transpose]
    have := abs_dotProduct_mulVec_self_le (Wᵀ * S * W - S * S * S) y
    rw [sub_mulVec, dotProduct_sub, ← hx] at this
    linarith [(abs_le.1 this).1]
  have hb : y ⬝ᵥ (W *ᵥ y) ≤ yS + (∑ i, ∑ j, |(W - S) i j|) * q := by
    have := abs_dotProduct_mulVec_self_le (W - S) y
    rw [sub_mulVec, dotProduct_sub] at this
    linarith [(abs_le.1 this).2]
  have hKq : K T * q ≤ c / 2 * q := mul_le_mul_of_nonneg_right hKT.le hq0
  have hK'q : K' T * q ≤ c / 2 * q := mul_le_mul_of_nonneg_right hK'T.le hq0
  have hb' : d ^ 2 * y ⬝ᵥ (W *ᵥ y) ≤ d ^ 2 * yS + K' T * q := by
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg d)
    simp only [K'] at hK'q ⊢
    nlinarith
  have hgap : 0 ≤ s ^ 2 - d ^ 2 := by nlinarith
  have h5 : (s ^ 2 - d ^ 2) * (s * q) ≤ (s ^ 2 - d ^ 2) * yS :=
    mul_le_mul_of_nonneg_left h4 hgap
  have hcq : (s ^ 2 - d ^ 2) * (s * q) = c * q := by rw [hc, hd]; ring
  have hmain : d ^ 2 * y ⬝ᵥ (W *ᵥ y) ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t := by
    nlinarith
  -- take square roots
  rw [hEu]
  calc (s - ε) * Real.sqrt (y ⬝ᵥ (W *ᵥ y))
      ≤ d * Real.sqrt (y ⬝ᵥ (W *ᵥ y)) :=
        mul_le_mul_of_nonneg_right (by rw [hd]; linarith [min_le_left ε s]) (Real.sqrt_nonneg _)
    _ = Real.sqrt (d ^ 2 * y ⬝ᵥ (W *ᵥ y)) := by
        rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0]
    _ ≤ Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) := Real.sqrt_le_sqrt hmain

end S23

/-! ## From `LinearSystemsBook/Ch16.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace TruncErrorEx

/-- Helper (l16:thm:errorbound): the embedding `E` of the first `r` coordinates. -/
theorem trb_mul_E {k r : ℕ} (hr : r ≤ n) (M : Matrix (Fin k) (Fin n) ℝ) :
    M * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) =
      M.submatrix id (Fin.castLE hr) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Helper (l16:thm:errorbound): `Eᵀ M` keeps the first `r` rows. -/
theorem trb_Et_mul {k r : ℕ} (hr : r ≤ n) (M : Matrix (Fin n) (Fin k) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ * M =
      M.submatrix (Fin.castLE hr) id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Helper (l16:thm:errorbound): `EᵀE = I`. -/
theorem trb_Et_E {r : ℕ} (hr : r ≤ n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ *
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) = 1 := by
  rw [trb_Et_mul]
  ext i j
  simp [Matrix.one_apply, Fin.castLE_inj]

/-- Helper (l16:thm:errorbound): `EEᵀ` is the diagonal projection on the first `r`
coordinates. -/
theorem trb_E_Et {r : ℕ} (hr : r ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ =
      diagonal fun i : Fin n => if (i : ℕ) < r then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [submatrix_apply, transpose_apply, id, Matrix.one_apply]
  by_cases hi : (i : ℕ) < r
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · have h1 : Fin.castLE hr ⟨i, hi⟩ = i := Fin.ext rfl
      rw [h1]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Ne.symm hij]
    · intro b _ hb
      have : i ≠ Fin.castLE hr b := fun h => hb (Fin.ext (by simp [h]))
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro b _
      have : i ≠ Fin.castLE hr b := fun h => hi (by rw [h]; simp)
      simp [this]

/-- Helper (l16:thm:errorbound): `vᵀ(FᵀW + WF)v = 2vᵀWFv` for symmetric `W`. -/
theorem trb_quad_lyap (F W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Fᵀ * W + W * F) *ᵥ v) = 2 * (v ⬝ᵥ (W *ᵥ (F *ᵥ v))) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Fᵀ,
    vecMul_transpose, dotProduct_mulVec v W, ← mulVec_transpose, hW, dotProduct_comm (F *ᵥ v)]
  ring

/-- Helper (l16:thm:errorbound): `v ⬝ (S w) = (S v) ⬝ w` for symmetric `S`. -/
theorem trb_dot_sym (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (v w : Fin n → ℝ) :
    v ⬝ᵥ (S *ᵥ w) = (S *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS]

/-- Helper (l16:thm:errorbound): `(M v) ⬝ w = v ⬝ (Mᵀ w)`. -/
theorem trb_mulVec_dot {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ)
    (w : Fin k → ℝ) : (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Helper (l16:thm:errorbound): the pointwise dissipation inequality for the error system of
a truncation whose discarded Hankel singular values all equal `s`, with the storage function
`V(x, z) = (x - Ez)ᵀΣ(x - Ez) + s²(x + Ez)ᵀΣ⁻¹(x + Ez)` (`E` embeds the first `r`
coordinates): `V̇ ≤ -|y - y_r|² + (2s)²|u|²`. -/
theorem trb_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) (s : ℝ) (hs : 0 < s)
    (hσ : ∀ i, 0 < σ i) (htail : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = s)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C))
    (x : Fin n → ℝ) (z : Fin r → ℝ) (u : Fin m → ℝ) :
    let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr)
    let dz := E *ᵥ (A.submatrix (Fin.castLE hr) (Fin.castLE hr) *ᵥ z +
      B.submatrix (Fin.castLE hr) id *ᵥ u)
    let Si : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (σ i)⁻¹
    2 * ((x - E *ᵥ z) ⬝ᵥ (diagonal σ *ᵥ (A *ᵥ x + B *ᵥ u - dz))) +
      s ^ 2 * (2 * ((x + E *ᵥ z) ⬝ᵥ (Si *ᵥ (A *ᵥ x + B *ᵥ u + dz)))) ≤
    -((C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z) ⬝ᵥ
        (C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z)) + (2 * s) ^ 2 * (u ⬝ᵥ u) := by
  intro E dz Si
  set zh := E *ᵥ z with hzh
  set Sg : Matrix (Fin n) (Fin n) ℝ := diagonal σ with hSg
  set Pd : Matrix (Fin n) (Fin n) ℝ := diagonal fun i : Fin n => if (i : ℕ) < r then 1 else 0
    with hPd
  set Qd : Matrix (Fin n) (Fin n) ℝ := diagonal fun i : Fin n => if (i : ℕ) < r then 0 else 1
    with hQd
  have hPQ : Pd + Qd = 1 := by
    rw [hPd, hQd, diagonal_add, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hEEt : E * Eᵀ = Pd := trb_E_Et hr
  have hEtE : Eᵀ * E = 1 := trb_Et_E hr
  set v := A *ᵥ zh + B *ᵥ u with hv
  set q := Qd *ᵥ v with hq
  have hA1 : A.submatrix (Fin.castLE hr) (Fin.castLE hr) = Eᵀ * A * E := by
    rw [Matrix.mul_assoc, trb_mul_E, trb_Et_mul, submatrix_submatrix]
    rfl
  have hB1 : B.submatrix (Fin.castLE hr) id = Eᵀ * B := (trb_Et_mul hr B).symm
  have hC1 : C.submatrix id (Fin.castLE hr) = C * E := (trb_mul_E hr C).symm
  have hdz : dz = Pd *ᵥ v := by
    simp only [dz, hA1, hB1, hv, hzh, ← hEEt, ← mulVec_mulVec, mulVec_add]
  have hPv : Pd *ᵥ v = v - q := by
    rw [hq, eq_sub_iff_add_eq, ← add_mulVec, hPQ, one_mulVec]
  have h1 : A *ᵥ x + B *ᵥ u - dz = A *ᵥ (x - zh) + q := by
    rw [hdz, hPv, mulVec_sub, hv]
    abel
  have h2 : A *ᵥ x + B *ᵥ u + dz = A *ᵥ (x + zh) + (2 : ℝ) • (B *ᵥ u) - q := by
    rw [hdz, hPv, mulVec_add, hv, two_smul]
    abel
  have hSq : Sg *ᵥ q = s • q := by
    ext i
    simp only [hSg, hq, hQd, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · rw [htail i (not_lt.1 hi)]
  have hSiq : Si *ᵥ q = s⁻¹ • q := by
    ext i
    simp only [Si, hq, hQd, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · rw [htail i (not_lt.1 hi)]
  have hzq : zh ⬝ᵥ q = 0 := by
    have hQ : Qd = 1 - E * Eᵀ := by rw [hEEt, ← hPQ, add_sub_cancel_left]
    rw [hzh, trb_mulVec_dot, hq, mulVec_mulVec, hQ, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hEtE, Matrix.one_mul, sub_self, zero_mulVec, dotProduct_zero]
  have hSgT : Sgᵀ = Sg := diagonal_transpose σ
  have hSiT : Siᵀ = Si := diagonal_transpose _
  have hSgSi : Sg * Si = 1 := by
    rw [hSg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hσ i).ne'
  -- the observability Lyapunov equation
  set δ := x - zh with hδ
  have hobs : 2 * (δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ))) = -((C *ᵥ δ) ⬝ᵥ (C *ᵥ δ)) := by
    rw [← trb_quad_lyap A Sg hSgT δ, ho, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  -- the controllability Lyapunov equation, through `η = Σ⁻¹ω`
  set ω := x + zh with hω
  set η := Si *ᵥ ω with hη
  set b := Bᵀ *ᵥ η with hb
  have hSη : Sg *ᵥ η = ω := by rw [hη, mulVec_mulVec, hSgSi, one_mulVec]
  have hctrl : 2 * (η ⬝ᵥ (A *ᵥ ω)) = -(b ⬝ᵥ b) := by
    have h := trb_quad_lyap Aᵀ Sg hSgT η
    rw [transpose_transpose, hc, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec η B, ← mulVec_transpose, trb_dot_sym Sg hSgT, hSη,
      dotProduct_mulVec ω Aᵀ, vecMul_transpose, dotProduct_comm (A *ᵥ ω)] at h
    rw [hb]
    linarith
  have hδq : δ ⬝ᵥ q = x ⬝ᵥ q := by rw [hδ, sub_dotProduct, hzq, sub_zero]
  have hωq : ω ⬝ᵥ q = x ⬝ᵥ q := by rw [hω, add_dotProduct, hzq, add_zero]
  have e1 : δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ + q)) = δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ)) + s * (x ⬝ᵥ q) := by
    rw [mulVec_add, dotProduct_add, hSq, dotProduct_smul, smul_eq_mul, hδq]
  have e2 : ω ⬝ᵥ (Si *ᵥ (A *ᵥ ω + (2 : ℝ) • (B *ᵥ u) - q)) =
      η ⬝ᵥ (A *ᵥ ω) + 2 * (b ⬝ᵥ u) - s⁻¹ * (x ⬝ᵥ q) := by
    rw [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      hSiq, dotProduct_smul, trb_dot_sym Si hSiT ω (A *ᵥ ω), trb_dot_sym Si hSiT ω (B *ᵥ u),
      hωq, ← hη, dotProduct_mulVec η B, ← mulVec_transpose, ← hb, smul_eq_mul, smul_eq_mul]
  have e3 : C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z = C *ᵥ δ := by
    rw [hC1, ← mulVec_mulVec, ← hzh, hδ, mulVec_sub]
  have hsq : 0 ≤ b ⬝ᵥ b - 4 * (b ⬝ᵥ u) + 4 * (u ⬝ᵥ u) := by
    rw [show b ⬝ᵥ b - 4 * (b ⬝ᵥ u) + 4 * (u ⬝ᵥ u) = ∑ i, (b i - 2 * u i) ^ 2 by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs' : s ^ 2 * s⁻¹ = s := by field_simp
  rw [h1, h2, e1, e2, e3]
  have key : 2 * (δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ)) + s * (x ⬝ᵥ q)) +
      s ^ 2 * (2 * (η ⬝ᵥ (A *ᵥ ω) + 2 * (b ⬝ᵥ u) - s⁻¹ * (x ⬝ᵥ q))) =
      -((C *ᵥ δ) ⬝ᵥ (C *ᵥ δ)) - s ^ 2 * (b ⬝ᵥ b) + 4 * s ^ 2 * (b ⬝ᵥ u) := by
    linear_combination hobs + s ^ 2 * hctrl - 2 * (x ⬝ᵥ q) * hs'
  rw [key]
  nlinarith [mul_nonneg (sq_nonneg s) hsq]

/-- Helper (l16:thm:errorbound): `wᵀ diag(d) w ≥ 0` for `d ≥ 0`. -/
theorem trb_diag_quad_nonneg (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (w : Fin n → ℝ) :
    0 ≤ w ⬝ᵥ (diagonal d *ᵥ w) := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by nlinarith [hd i, mul_self_nonneg (w i)]

/-- Helper (l16:thm:errorbound): a continuous input is piecewise continuous. -/
theorem trb_pwc_of_continuous {g : ℝ → Fin m → ℝ} (hg : Continuous g) :
    IsPiecewiseContinuous 0 g :=
  fun _ => ⟨∅, fun _ _ _ => hg.continuousWithinAt, fun _ hs => by simp at hs⟩

/-- Helper (l16:thm:errorbound): the finite-horizon one-block bound. If the discarded Hankel
singular values all equal `s > 0` (and all are positive, with the balanced Lyapunov equations),
then for a continuous input the truncation error satisfies
`∫₀ᵀ |y - y_r|² ≤ (2s)² ∫₀ᵀ |u|²`. -/
theorem trb_one_step_finite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) (s : ℝ) (hs : 0 < s)
    (hσ : ∀ i, 0 < σ i) (htail : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = s)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C))
    (g : ℝ → Fin m → ℝ) (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) :
    let ι : Fin r → Fin n := Fin.castLE hr
    let e : ℝ → Fin p → ℝ := fun t => forcedOutput A B C 0 0 g t -
      forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 g t
    (∫ t in (0)..T, e t ⬝ᵥ e t) ≤ (2 * s) ^ 2 * ∫ t in (0)..T, g t ⬝ᵥ g t := by
  intro ι e
  set A₁ := A.submatrix ι ι
  set B₁ := B.submatrix ι id
  set C₁ := C.submatrix id ι
  set E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id ι with hE
  set Sg : Matrix (Fin n) (Fin n) ℝ := diagonal σ with hSg
  set Si : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (σ i)⁻¹ with hSi
  set x : ℝ → Fin n → ℝ := fun t => finalState A B t 0 g with hx
  set z : ℝ → Fin r → ℝ := fun t => finalState A₁ B₁ t 0 g with hz
  have hpwc := trb_pwc_of_continuous hg
  obtain ⟨⟨hxs, hx0⟩, -⟩ := LinearSystems.variation_of_constants A B 0 g hpwc
  obtain ⟨⟨hzs, hz0⟩, -⟩ := LinearSystems.variation_of_constants A₁ B₁ 0 g hpwc
  have he : ∀ t, e t = C *ᵥ x t - C₁ *ᵥ z t := fun t => by
    simp only [e, forcedOutput, zero_mulVec, add_zero, x, z, A₁, B₁, C₁]
  set V : ℝ → ℝ := fun t => (x t - E *ᵥ z t) ⬝ᵥ (Sg *ᵥ (x t - E *ᵥ z t)) +
    s ^ 2 * ((x t + E *ᵥ z t) ⬝ᵥ (Si *ᵥ (x t + E *ᵥ z t))) with hV
  set Φ : (Fin n → ℝ) × (Fin r → ℝ) × (Fin m → ℝ) → ℝ := fun q =>
    2 * ((q.1 - E *ᵥ q.2.1) ⬝ᵥ (Sg *ᵥ (A *ᵥ q.1 + B *ᵥ q.2.2 -
      E *ᵥ (A₁ *ᵥ q.2.1 + B₁ *ᵥ q.2.2)))) +
    s ^ 2 * (2 * ((q.1 + E *ᵥ q.2.1) ⬝ᵥ (Si *ᵥ (A *ᵥ q.1 + B *ᵥ q.2.2 +
      E *ᵥ (A₁ *ᵥ q.2.1 + B₁ *ᵥ q.2.2))))) with hΦ
  have hΦc : Continuous Φ := by rw [hΦ]; fun_prop
  have hxc : ContinuousOn x (Set.Icc 0 T) := hxs.1.mono Set.Icc_subset_Ici_self
  have hzc : ContinuousOn z (Set.Icc 0 T) := hzs.1.mono Set.Icc_subset_Ici_self
  have hF : ContinuousOn (fun t => (x t, z t, g t)) (Set.Icc 0 T) :=
    hxc.prodMk (hzc.prodMk hg.continuousOn)
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V (Φ (x t, z t, g t)) t := by
    intro t ht
    have hxd : HasDerivAt x (A *ᵥ x t + B *ᵥ g t) t :=
      (hxs.2 t ht.1.le hg.continuousWithinAt).hasDerivAt (Ici_mem_nhds ht.1)
    have hzd : HasDerivAt z (A₁ *ᵥ z t + B₁ *ᵥ g t) t :=
      (hzs.2 t ht.1.le hg.continuousWithinAt).hasDerivAt (Ici_mem_nhds ht.1)
    have hEz := hasDerivAt_const_mulVec E hzd
    have h1 := hasDerivAt_dotProduct_mulVec_self Sg (diagonal_transpose σ) (hxd.sub hEz)
    have h2 := hasDerivAt_dotProduct_mulVec_self Si (diagonal_transpose _) (hxd.add hEz)
    exact h1.add (h2.const_mul (s ^ 2))
  have hV' : IntervalIntegrable (fun t => Φ (x t, z t, g t)) volume 0 T :=
    (hΦc.comp_continuousOn hF).intervalIntegrable_of_Icc hT
  have hVc : ContinuousOn V (Set.Icc 0 T) := by
    have : Continuous fun q : (Fin n → ℝ) × (Fin r → ℝ) =>
        (q.1 - E *ᵥ q.2) ⬝ᵥ (Sg *ᵥ (q.1 - E *ᵥ q.2)) +
          s ^ 2 * ((q.1 + E *ᵥ q.2) ⬝ᵥ (Si *ᵥ (q.1 + E *ᵥ q.2))) := by fun_prop
    exact (this.comp_continuousOn (hxc.prodMk hzc)).congr fun t _ => rfl
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hT hVc hderiv hV'
  have hee : ContinuousOn (fun t => e t ⬝ᵥ e t) (Set.Icc 0 T) := by
    have : Continuous fun q : (Fin n → ℝ) × (Fin r → ℝ) =>
        (C *ᵥ q.1 - C₁ *ᵥ q.2) ⬝ᵥ (C *ᵥ q.1 - C₁ *ᵥ q.2) := by fun_prop
    refine (this.comp_continuousOn (hxc.prodMk hzc)).congr fun t _ => ?_
    simp only [Function.comp_apply, he]
  have hgg : IntervalIntegrable (fun t => g t ⬝ᵥ g t) volume 0 T :=
    (by fun_prop : Continuous fun t => g t ⬝ᵥ g t).intervalIntegrable 0 T
  have heei : IntervalIntegrable (fun t => e t ⬝ᵥ e t) volume 0 T :=
    hee.intervalIntegrable_of_Icc hT
  have hpt : ∀ t, Φ (x t, z t, g t) ≤ -(e t ⬝ᵥ e t) + (2 * s) ^ 2 * (g t ⬝ᵥ g t) := by
    intro t
    rw [he t]
    exact trb_pointwise A B C σ hr s hs hσ htail hc ho (x t) (z t) (g t)
  have hn : IntervalIntegrable (fun t => -(e t ⬝ᵥ e t)) volume 0 T := heei.neg
  have hc2 : IntervalIntegrable (fun t => (2 * s) ^ 2 * (g t ⬝ᵥ g t)) volume 0 T :=
    hgg.const_mul _
  have hmono := intervalIntegral.integral_mono_on hT hV' (hn.add hc2) fun t _ => hpt t
  rw [intervalIntegral.integral_add hn hc2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, hFTC] at hmono
  have hV0 : V 0 = 0 := by
    simp only [hV, hx, hz, hx0, hz0, mulVec_zero, sub_zero, add_zero, dotProduct_zero, mul_zero]
  have hVT : 0 ≤ V T := by
    refine add_nonneg (trb_diag_quad_nonneg σ (fun i => (hσ i).le) _)
      (mul_nonneg (sq_nonneg s) (trb_diag_quad_nonneg _ (fun i => (inv_pos.2 (hσ i)).le) _))
  linarith

/-- Helper (l16:thm:errorbound): a nonnegative quadratic `a - 2xb + x²c` has `b² ≤ ac`. -/
theorem trb_sq_le_of_quad {a b c : ℝ} (h : ∀ x : ℝ, 0 ≤ a - 2 * x * b + x ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero (a := c) (b := -2 * b) (c := a) fun x => (h x).trans_eq (by ring)
  unfold discrim at hd
  nlinarith

/-- Helper (l16:thm:errorbound): `b² ≤ ac` gives `b ≤ √a √c`. -/
theorem trb_le_sqrt_mul_sqrt {a b c : ℝ} (ha : 0 ≤ a) (h : b ^ 2 ≤ a * c) :
    b ≤ Real.sqrt a * Real.sqrt c := by
  rw [← Real.sqrt_mul ha]
  exact (le_abs_self b).trans (Real.abs_le_sqrt h)

/-- Helper (l16:thm:errorbound): `v ⬝ v ≥ 0`. -/
theorem trb_dot_self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Helper (l16:thm:errorbound): Minkowski's inequality for the Euclidean `L₂` norm
`(∫_s f ⬝ f)^{1/2}` of square-integrable vector signals. -/
theorem trb_minkowski {s : Set ℝ} {k : ℕ} {f g : ℝ → Fin k → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    Real.sqrt (∫ t in s, (f t + g t) ⬝ᵥ (f t + g t)) ≤
      Real.sqrt (∫ t in s, f t ⬝ᵥ f t) + Real.sqrt (∫ t in s, g t ⬝ᵥ g t) := by
  have hff := integrable_dotProduct_of_memLp_two hf hf
  have hfg := integrable_dotProduct_of_memLp_two hf hg
  have hgg := integrable_dotProduct_of_memLp_two hg hg
  have ha : 0 ≤ ∫ t in s, f t ⬝ᵥ f t := integral_nonneg fun t => trb_dot_self_nonneg _
  have hc : 0 ≤ ∫ t in s, g t ⬝ᵥ g t := integral_nonneg fun t => trb_dot_self_nonneg _
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t in s, f t ⬝ᵥ f t) - 2 * x * (∫ t in s, f t ⬝ᵥ g t) +
      x ^ 2 * ∫ t in s, g t ⬝ᵥ g t := by
    intro x
    have hpt : (fun t => (f t - x • g t) ⬝ᵥ (f t - x • g t)) = fun t =>
        f t ⬝ᵥ f t - 2 * x * (f t ⬝ᵥ g t) + x ^ 2 * (g t ⬝ᵥ g t) := by
      funext t
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (g t) (f t)]
      ring
    have h0 : 0 ≤ ∫ t in s, (f t - x • g t) ⬝ᵥ (f t - x • g t) :=
      integral_nonneg fun t => trb_dot_self_nonneg _
    have i1 : Integrable (fun t => f t ⬝ᵥ f t - 2 * x * (f t ⬝ᵥ g t)) (volume.restrict s) :=
      hff.sub (hfg.const_mul _)
    have i2 : Integrable (fun t => x ^ 2 * (g t ⬝ᵥ g t)) (volume.restrict s) := hgg.const_mul _
    have i3 : Integrable (fun t => 2 * x * (f t ⬝ᵥ g t)) (volume.restrict s) := hfg.const_mul _
    rw [hpt, integral_add i1 i2, integral_sub hff i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h0
    exact h0
  have hb := trb_le_sqrt_mul_sqrt ha (trb_sq_le_of_quad hquad)
  have hsum : (fun t => (f t + g t) ⬝ᵥ (f t + g t)) = fun t =>
      f t ⬝ᵥ f t + 2 * (f t ⬝ᵥ g t) + g t ⬝ᵥ g t := by
    funext t
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (g t) (f t)]
    ring
  have i1 : Integrable (fun t => f t ⬝ᵥ f t + 2 * (f t ⬝ᵥ g t)) (volume.restrict s) :=
    hff.add (hfg.const_mul _)
  have i3 : Integrable (fun t => 2 * (f t ⬝ᵥ g t)) (volume.restrict s) := hfg.const_mul _
  rw [hsum, integral_add i1 hgg, integral_add hff i3, MeasureTheory.integral_const_mul]
  calc _ ≤ Real.sqrt ((Real.sqrt (∫ t in s, f t ⬝ᵥ f t) +
        Real.sqrt (∫ t in s, g t ⬝ᵥ g t)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]
        linarith
    _ = _ := Real.sqrt_sq (by positivity)

/-- Helper (l16:thm:errorbound): Cauchy–Schwarz on `(0, T]`:
`(∫_0^T h)² ≤ T ∫_0^T h²`. -/
theorem trb_sq_integral_le {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc 0 T))
    (hh2 : IntegrableOn (fun t => h t ^ 2) (Set.Ioc 0 T)) :
    (∫ t in Set.Ioc 0 T, h t) ^ 2 ≤ (∫ t in Set.Ioc 0 T, h t ^ 2) * T := by
  refine trb_sq_le_of_quad fun x => ?_
  have h0 : 0 ≤ ∫ t in Set.Ioc 0 T, (h t - x) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have hpt : (fun t => (h t - x) ^ 2) = fun t => h t ^ 2 - 2 * x * h t + x ^ 2 := by
    funext t; ring
  have hc : IntegrableOn (fun _ : ℝ => x ^ 2) (Set.Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have i1 : IntegrableOn (fun t => h t ^ 2 - 2 * x * h t) (Set.Ioc 0 T) :=
    hh2.sub (hh.const_mul _)
  have i3 : IntegrableOn (fun t => 2 * x * h t) (Set.Ioc 0 T) := hh.const_mul _
  rw [hpt, integral_add i1 hc, integral_sub hh2 i3,
    MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hT,
    smul_eq_mul] at h0
  linarith

/-- Helper (l16:thm:errorbound): a continuous matrix function times an integrable signal is
interval integrable. -/
theorem trb_intervalIntegrable_mulVec {k l : ℕ} {F : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hF : Continuous F) {w : ℝ → Fin l → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Set.Ioc a b)) :
    IntervalIntegrable (fun τ => F τ *ᵥ w τ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp hF).continuousOn (s := Set.Icc a b))
  have hmeas : AEStronglyMeasurable (fun τ => F τ *ᵥ w τ) (volume.restrict (Set.Ioc a b)) := by
    have hF' : Continuous fun τ => Matrix.of.symm (F τ) := hF
    have hg : Continuous fun q : (Fin k → Fin l → ℝ) × (Fin l → ℝ) => Matrix.of q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hg.comp_aestronglyMeasurable (hF'.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  refine Integrable.mono' (hw.norm.const_mul K) hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_)
  have h1 := hK τ (Set.Ioc_subset_Icc_self hτ)
  rw [Function.comp_apply, Real.norm_eq_abs] at h1
  calc ‖F τ *ᵥ w τ‖ ≤ matNormInf (F τ) * ‖w τ‖ := norm_mulVec_le_matNormInf _ _
    _ ≤ K * ‖w τ‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (norm_nonneg _)

/-- Helper (l16:thm:errorbound): the response integral factors as
`∫₀ᵗ e^{A(t-τ)}Bw = e^{At} ∫₀ᵗ e^{-Aτ}Bw`. -/
theorem trb_integral_factor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (w : ℝ → Fin m → ℝ) (t : ℝ)
    (hint : IntervalIntegrable (fun τ => (NormedSpace.exp (((-τ) : ℝ) • A) * B) *ᵥ w τ) volume 0 t)
        :
    (∫ τ in (0)..t, NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ w τ)) =
      NormedSpace.exp ((t : ℝ) • A) *ᵥ ∫ τ in (0)..t, (NormedSpace.exp (((-τ) : ℝ) • A) * B) *ᵥ w τ
          := by
  have h := ((Matrix.mulVecLin (NormedSpace.exp ((t : ℝ) •
      A))).toContinuousLinearMap).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, sub_eq_add_neg]

/-- Helper (l16:thm:errorbound): the zero-state output of an integrable input is continuous on
`[0, T]`. -/
theorem trb_continuousOn_forcedOutput {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → Fin m → ℝ} (hw : IntegrableOn w (Set.Ioc 0 T)) :
    ContinuousOn (fun t => forcedOutput A B C 0 0 w t) (Set.Icc 0 T) := by
  have hG : Continuous fun τ => NormedSpace.exp (((-τ) : ℝ) • A) * B :=
    ((continuous_expm A).comp continuous_neg).matrix_mul continuous_const
  have hGi := trb_intervalIntegrable_mulVec hG hT hw
  have hprim := intervalIntegral.continuousOn_primitive_interval' hGi Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  have hmv : Continuous fun q : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => C *ᵥ (q.1 *ᵥ q.2) :=
    continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_snd)
  refine (hmv.comp_continuousOn ((continuous_expm A).continuousOn.prodMk hprim)).congr
    fun t ht => ?_
  have hwt : IntegrableOn w (Set.Ioc 0 t) := hw.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  simp only [Function.comp_apply, forcedOutput, finalState, mulVec_zero, zero_add, zero_mulVec,
    add_zero]
  rw [trb_integral_factor A B w t (trb_intervalIntegrable_mulVec hG ht.1 hwt)]

/-- Helper (l16:thm:errorbound): the zero-state output is linear in integrable inputs. -/
theorem trb_forcedOutput_sub {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {t : ℝ} (ht : 0 ≤ t)
    {u v : ℝ → Fin m → ℝ} (hu : IntegrableOn u (Set.Ioc 0 t)) (hv : IntegrableOn v (Set.Ioc 0 t)) :
    forcedOutput A B C 0 0 u t - forcedOutput A B C 0 0 v t = forcedOutput A B C 0 0 (u - v) t := by
  have hiu : IntervalIntegrable (fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ u τ)) volume
      0 t := by
    simpa only [mulVec_mulVec] using
      trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht hu
  have hiv : IntervalIntegrable (fun τ => NormedSpace.exp (((t - τ) : ℝ) • A) *ᵥ (B *ᵥ v τ)) volume
      0 t := by
    simpa only [mulVec_mulVec] using
      trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht hv
  simp only [forcedOutput, finalState, mulVec_zero, zero_add, zero_mulVec, add_zero]
  rw [← mulVec_sub, ← intervalIntegral.integral_sub hiu hiv]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [Pi.sub_apply, mulVec_sub]

/-- Helper (l16:thm:errorbound): on `[0, T]` the zero-state output is bounded by the input
energy: `|y(t)|² ≤ K ∫_0^T |w|²`. -/
theorem trb_forcedOutput_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℝ → Fin m → ℝ, MemLp w 2 (volume.restrict (Set.Ioc 0 T)) →
      ∀ t ∈ Set.Icc 0 T, forcedOutput A B C 0 0 w t ⬝ᵥ forcedOutput A B C 0 0 w t ≤
        K * ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp (continuous_impulse A B C)).continuousOn (s := Set.Icc 0 T))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hMb : ∀ s ∈ Set.Icc 0 T, matNormInf (C * NormedSpace.exp ((s : ℝ) • A) * B) ≤ M := fun s hs
      => by
    have h := hM s hs
    rw [Function.comp_apply, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨p * M ^ 2 * T, by positivity, fun w hw t ht => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hw1 : IntegrableOn w (Set.Ioc 0 T) := hw.integrable one_le_two
  have hwt : IntegrableOn w (Set.Ioc 0 t) := hw1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have hint : IntervalIntegrable (fun τ => (NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ w τ) volume
      0 t :=
    trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht.1 hwt
  rw [forcedOutput_zero_eq A B C 0 w t hint, zero_mulVec, add_zero]
  set y := ∫ τ in (0)..t, (C * NormedSpace.exp (((t - τ) : ℝ) • A) * B) *ᵥ w τ
  set J := ∫ τ in Set.Ioc 0 T, ‖w τ‖
  have hy : ‖y‖ ≤ M * J := by
    have hb : IntervalIntegrable (fun τ => M * ‖w τ‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hwt.norm.const_mul M)
    calc ‖y‖ ≤ ∫ τ in (0)..t, M * ‖w τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun τ hτ =>
            (norm_mulVec_le_matNormInf _ _).trans (mul_le_mul_of_nonneg_right
              (hMb (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩) (norm_nonneg _))) hb
      _ = M * ∫ τ in Set.Ioc 0 t, ‖w τ‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
      _ ≤ M * J := mul_le_mul_of_nonneg_left (setIntegral_mono_set hw1.norm
          (Eventually.of_forall fun τ => norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))) hM0
  have hw2 : IntegrableOn (fun τ => ‖w τ‖ ^ 2) (Set.Ioc 0 T) :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hJ := trb_sq_integral_le hT hw1.norm hw2
  have hW : (∫ τ in Set.Ioc 0 T, ‖w τ‖ ^ 2) ≤ ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ :=
    integral_mono hw2 (integrable_dotProduct_of_memLp_two hw hw)
      fun τ => norm_sq_le_dotProduct_self (w τ)
  calc y ⬝ᵥ y ≤ p * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_sq y
    _ ≤ p * (M * J) ^ 2 := by gcongr
    _ = p * M ^ 2 * J ^ 2 := by ring
    _ ≤ p * M ^ 2 * ((∫ τ in Set.Ioc 0 T, ‖w τ‖ ^ 2) * T) := by gcongr
    _ ≤ p * M ^ 2 * ((∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ) * T) := by gcongr
    _ = p * M ^ 2 * T * ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ := by ring

/-- Helper (l16:thm:errorbound): a signal continuous on `[0, T]` is square-integrable on
`(0, T]`. -/
theorem trb_memLp_of_continuousOn {k : ℕ} {f : ℝ → Fin k → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    M (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hM t (Set.Ioc_subset_Icc_self ht))

/-- Helper (l16:thm:errorbound): `|a - b|² ≤ 2(|a|² + |b|²)`. -/
theorem trb_dot_sub_le {k : ℕ} (a b : Fin k → ℝ) :
    (a - b) ⬝ᵥ (a - b) ≤ 2 * (a ⬝ᵥ a + b ⬝ᵥ b) := by
  have h := trb_dot_self_nonneg (a + b)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  linarith [dotProduct_comm a b]

/-- Helper (l16:thm:errorbound): if `√x ≤ c + D√ε` for every `ε > 0` then `√x ≤ c`. -/
theorem trb_le_of_forall_sqrt {x c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ c + D * Real.sqrt ε) : x ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hD1 : 0 < D + 1 := by linarith
  have hε : 0 < (δ / (D + 1)) ^ 2 := by positivity
  have h1 := h _ hε
  rw [Real.sqrt_sq (by positivity)] at h1
  have h2 : D * (δ / (D + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hD1]
    nlinarith
  linarith

/-- Helper (l16:thm:errorbound): from continuous to finite-energy inputs. If the
difference of the zero-state outputs of two systems satisfies the finite-horizon `L₂` gain
bound `∫₀ᵀ |e|² ≤ γ² ∫₀ᵀ |g|²` for every continuous input `g`, then for every finite-energy
input `u` on `(0, ∞)` the error has finite energy and `‖e‖_{L₂} ≤ γ ‖u‖_{L₂}`. -/
theorem trb_extend {k k' : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin k) ℝ) (A' : Matrix (Fin k') (Fin k') ℝ)
    (B' : Matrix (Fin k') (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k') ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (H : ∀ g : ℝ → Fin m → ℝ, Continuous g → ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0)..T, (forcedOutput A B C 0 0 g t - forcedOutput A' B' C' 0 0 g t) ⬝ᵥ
        (forcedOutput A B C 0 0 g t - forcedOutput A' B' C' 0 0 g t)) ≤
        γ ^ 2 * ∫ t in (0)..T, g t ⬝ᵥ g t)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let e : ℝ → Fin p → ℝ := fun t => forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
    IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤
        γ * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  intro e
  set E : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun w t =>
    forcedOutput A B C 0 0 w t - forcedOutput A' B' C' 0 0 w t with hE
  set U := ∫ t in Set.Ioi 0, u t ⬝ᵥ u t with hU
  have huu : IntegrableOn (fun t => u t ⬝ᵥ u t) (Set.Ioi 0) :=
    integrable_dotProduct_of_memLp_two hu hu
  have hU0 : 0 ≤ U := integral_nonneg fun t => trb_dot_self_nonneg _
  have hũ : MemLp ((Set.Ioi (0 : ℝ)).indicator u) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hu
  have hũ' : MemLp ((Set.Ioi (0 : ℝ)).indicator u) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; exact hũ
  -- the finite-horizon bound
  have hfin : ∀ T : ℝ, 0 ≤ T → IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, e t ⬝ᵥ e t) ≤ γ ^ 2 * U := by
    intro T hT
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have huT : MemLp u 2 (volume.restrict (Set.Ioc 0 T)) :=
      hu.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    have hEc : ∀ w : ℝ → Fin m → ℝ, IntegrableOn w (Set.Ioc 0 T) →
        ContinuousOn (E w) (Set.Icc 0 T) := fun w hw =>
      (trb_continuousOn_forcedOutput A B C hT hw).sub (trb_continuousOn_forcedOutput A' B' C' hT hw)
    have heL : MemLp e 2 (volume.restrict (Set.Ioc 0 T)) :=
      trb_memLp_of_continuousOn (hEc u (huT.integrable one_le_two))
    have hei : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) :=
      integrable_dotProduct_of_memLp_two heL heL
    refine ⟨hei, ?_⟩
    set ET := ∫ t in Set.Ioc 0 T, e t ⬝ᵥ e t with hET
    have hET0 : 0 ≤ ET := integral_nonneg fun t => trb_dot_self_nonneg _
    have hUT : (∫ t in Set.Ioc 0 T, u t ⬝ᵥ u t) ≤ U :=
      setIntegral_mono_set huu (Eventually.of_forall fun t => trb_dot_self_nonneg _)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    obtain ⟨K1, hK1, hb1⟩ := trb_forcedOutput_bound A B C hT
    obtain ⟨K2, hK2, hb2⟩ := trb_forcedOutput_bound A' B' C' hT
    set D := Real.sqrt (T * (2 * (K1 + K2)) * m) + γ * Real.sqrt m with hD
    have hD0 : 0 ≤ D := by positivity
    have key : ∀ ε : ℝ, 0 < ε → Real.sqrt ET ≤ γ * Real.sqrt U + D * Real.sqrt ε := by
      intro ε hε
      obtain ⟨g, -, hgε, hgc, hgm⟩ :=
        hũ'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hε
      rw [ENNReal.ofReal_ofNat] at hgm
      simp only [Real.rpow_two] at hgε
      set w : ℝ → Fin m → ℝ := u - g with hw
      have hgT : MemLp g 2 (volume.restrict (Set.Ioc 0 T)) := hgm.restrict _
      have hwT : MemLp w 2 (volume.restrict (Set.Ioc 0 T)) := huT.sub hgT
      have hu1 : IntegrableOn u (Set.Ioc 0 T) := huT.integrable one_le_two
      have hg1 : IntegrableOn g (Set.Ioc 0 T) := hgT.integrable one_le_two
      -- the energy of `w = u - g` on `(0, T]` is at most `mε`
      have hwε : (∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t) ≤ m * ε := by
        have hint := (memLp_two_iff_integrable_sq_norm (hũ.sub hgm).aestronglyMeasurable).1
          (hũ.sub hgm)
        have hw2 := (memLp_two_iff_integrable_sq_norm hwT.aestronglyMeasurable).1 hwT
        calc (∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t) ≤ ∫ t in Set.Ioc 0 T, (m : ℝ) * ‖w t‖ ^ 2 :=
              integral_mono (integrable_dotProduct_of_memLp_two hwT hwT) (hw2.const_mul _)
                fun t => dotProduct_self_le_card_mul_sq (w t)
          _ = m * ∫ t in Set.Ioc 0 T,
                ‖((Set.Ioi (0 : ℝ)).indicator u - g) t‖ ^ 2 := by
              rw [MeasureTheory.integral_const_mul]
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
              simp only [hw, Pi.sub_apply, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self ht)]
          _ ≤ m * ∫ t, ‖((Set.Ioi (0 : ℝ)).indicator u - g) t‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
                (Eventually.of_forall fun t => by positivity)) (Nat.cast_nonneg _)
          _ ≤ m * ε := by
              gcongr
              exact hgε
      have hlin : ∀ t ∈ Set.Icc 0 T, e t = E w t + E g t := by
        intro t ht
        have hut := hu1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have hgt := hg1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have h1 := trb_forcedOutput_sub A B C ht.1 hut hgt
        have h2 := trb_forcedOutput_sub A' B' C' ht.1 hut hgt
        simp only [e, hE, hw]
        rw [← h1, ← h2]
        abel
      have hW0 : 0 ≤ ∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t :=
        integral_nonneg fun t => trb_dot_self_nonneg _
      have hEw : ∀ t ∈ Set.Icc 0 T, E w t ⬝ᵥ E w t ≤ 2 * (K1 + K2) * (m * ε) := by
        intro t ht
        have h0 := trb_dot_sub_le (forcedOutput A B C 0 0 w t) (forcedOutput A' B' C' 0 0 w t)
        have h1 := hb1 w hwT t ht
        have h2 := hb2 w hwT t ht
        have h3 := mul_le_mul_of_nonneg_left hwε hK1
        have h4 := mul_le_mul_of_nonneg_left hwε hK2
        simp only [hE]
        nlinarith
      have hEwL := trb_memLp_of_continuousOn (hEc w (hwT.integrable one_le_two))
      have hEgL := trb_memLp_of_continuousOn (hEc g hg1)
      have hEwint : (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) ≤ T * (2 * (K1 + K2) * (m * ε)) := by
        calc (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) ≤
              ∫ _t in Set.Ioc 0 T, 2 * (K1 + K2) * (m * ε) :=
              setIntegral_mono_on (integrable_dotProduct_of_memLp_two hEwL hEwL)
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
                fun t ht => hEw t (Set.Ioc_subset_Icc_self ht)
          _ = T * (2 * (K1 + K2) * (m * ε)) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul, sub_zero]
      have hEgint : (∫ t in Set.Ioc 0 T, E g t ⬝ᵥ E g t) ≤
          γ ^ 2 * ∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t := by
        have h := H g hgc T hT
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT] at h
        exact h
      have hgg : Real.sqrt (∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) ≤
          Real.sqrt U + Real.sqrt m * Real.sqrt ε := by
        have hm := trb_minkowski huT (hgT.sub huT)
        simp only [Pi.sub_apply, add_sub_cancel] at hm
        have e2 : (∫ t in Set.Ioc 0 T, (g t - u t) ⬝ᵥ (g t - u t)) =
            ∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t := by
          congr 1
          funext t
          rw [hw, Pi.sub_apply, ← neg_sub (u t) (g t), neg_dotProduct, dotProduct_neg, neg_neg]
        rw [e2] at hm
        refine hm.trans (add_le_add (Real.sqrt_le_sqrt hUT) ?_)
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt hwε
      have hee : ET = ∫ t in Set.Ioc 0 T, (E w t + E g t) ⬝ᵥ (E w t + E g t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          simp only [hlin t (Set.Ioc_subset_Icc_self ht)]
      have hm2 := trb_minkowski hEwL hEgL
      rw [← hee] at hm2
      have hK : 0 ≤ T * (2 * (K1 + K2)) * m := by positivity
      calc Real.sqrt ET ≤ Real.sqrt (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) +
            Real.sqrt (∫ t in Set.Ioc 0 T, E g t ⬝ᵥ E g t) := hm2
        _ ≤ Real.sqrt (T * (2 * (K1 + K2)) * m * ε) +
            Real.sqrt (γ ^ 2 * ∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) := by
            refine add_le_add (Real.sqrt_le_sqrt (hEwint.trans_eq (by ring)))
              (Real.sqrt_le_sqrt hEgint)
        _ = Real.sqrt (T * (2 * (K1 + K2)) * m) * Real.sqrt ε +
            γ * Real.sqrt (∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) := by
            rw [Real.sqrt_mul hK, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]
        _ ≤ Real.sqrt (T * (2 * (K1 + K2)) * m) * Real.sqrt ε +
            γ * (Real.sqrt U + Real.sqrt m * Real.sqrt ε) := by gcongr
        _ = γ * Real.sqrt U + D * Real.sqrt ε := by rw [hD]; ring
    have hs := trb_le_of_forall_sqrt hD0 key
    calc ET = Real.sqrt ET ^ 2 := (Real.sq_sqrt hET0).symm
      _ ≤ (γ * Real.sqrt U) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      _ = γ ^ 2 * U := by rw [mul_pow, Real.sq_sqrt hU0]
  -- the infinite horizon
  have hint : ∀ T, IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) := fun T => by
    rcases le_or_gt 0 T with hT | hT
    · exact (hfin T hT).1
    · rw [Set.Ioc_eq_empty (not_lt.2 hT.le)]
      exact integrableOn_empty
  have hpart : ∀ T, 0 ≤ T → (∫ t in (0)..T, e t ⬝ᵥ e t) ≤ γ ^ 2 * U := fun T hT => by
    rw [intervalIntegral.integral_of_le hT]
    exact (hfin T hT).2
  have hIoi : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (γ ^ 2 * U) 0 (b := id) hint
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hn : ∀ t ∈ Set.uIcc 0 T, ‖e t ⬝ᵥ e t‖ = e t ⬝ᵥ e t := fun t _ =>
      Real.norm_of_nonneg (trb_dot_self_nonneg _)
    rw [id_eq, intervalIntegral.integral_congr hn]
    exact hpart T hT
  have hlim : (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤ γ ^ 2 * U :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id)
      (by filter_upwards [eventually_ge_atTop 0] with T hT using hpart T hT)
  refine ⟨hIoi, ?_⟩
  calc Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤ Real.sqrt (γ ^ 2 * U) := Real.sqrt_le_sqrt hlim
    _ = γ * Real.sqrt U := by rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]

/-- Helper (l16:thm:errorbound): the balanced Lyapunov equations restrict to any set of
coordinates (`Σ` is diagonal). -/
theorem trb_lyap_trunc {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (ι : Fin k → Fin n)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C)) :
    A.submatrix ι ι * diagonal (σ ∘ ι) + diagonal (σ ∘ ι) * (A.submatrix ι ι)ᵀ =
        -(B.submatrix ι id * (B.submatrix ι id)ᵀ) ∧
      (A.submatrix ι ι)ᵀ * diagonal (σ ∘ ι) + diagonal (σ ∘ ι) * A.submatrix ι ι =
        -((C.submatrix id ι)ᵀ * C.submatrix id ι) := by
  constructor
  · ext i j
    have := congrFun (congrFun hc (ι i)) (ι j)
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this
  · ext i j
    have := congrFun (congrFun ho (ι i)) (ι j)
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this

/-- Helper (l16:thm:errorbound): a signal continuous on every `[0, T]` with `∫_0^∞ f ⬝ f < ∞` is
square-integrable on `(0, ∞)`. -/
theorem trb_memLp_Ioi {k : ℕ} {f : ℝ → Fin k → ℝ}
    (hc : ∀ T : ℝ, 0 ≤ T → ContinuousOn f (Set.Icc 0 T))
    (h : IntegrableOn (fun t => f t ⬝ᵥ f t) (Set.Ioi 0)) :
    MemLp f 2 (volume.restrict (Set.Ioi 0)) := by
  have hci : ContinuousOn f (Set.Ici 0) := by
    intro t ht
    have h1 : 0 ≤ t + 1 := by linarith [Set.mem_Ici.1 ht]
    refine (hc (t + 1) h1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
    (hci.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 (h.mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun t => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sq_le_dotProduct_self (f t)

/-- Helper (l16:thm:errorbound): one step. Removing one state `k` from the order-`(k+1)`
truncation of a balanced realization with positive Hankel singular values changes the output by
at most `2σ_{k+1}‖u‖_{L₂}`. -/
theorem trb_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C)) {k : ℕ} (hk : k + 1 ≤ n)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι₁ : Fin (k + 1) → Fin n := Fin.castLE hk
    let ι₀ : Fin k → Fin n := Fin.castLE (Nat.le_of_succ_le hk)
    let d : ℝ → Fin p → ℝ := fun t =>
      forcedOutput (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁) 0 0 u t -
        forcedOutput (A.submatrix ι₀ ι₀) (B.submatrix ι₀ id) (C.submatrix id ι₀) 0 0 u t
    IntegrableOn (fun t => d t ⬝ᵥ d t) (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, d t ⬝ᵥ d t) ≤
        2 * σ ⟨k, hk⟩ * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  intro ι₁ ι₀ d
  obtain ⟨hc', ho'⟩ := trb_lyap_trunc A B C σ ι₁ hc ho
  have htail : ∀ i : Fin (k + 1), k ≤ (i : ℕ) → (σ ∘ ι₁) i = σ ⟨k, hk⟩ := by
    intro i hi
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp only [ι₁, Fin.val_castLE]; omega)
  have H := trb_one_step_finite (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁)
    (σ ∘ ι₁) (Nat.le_succ k) (σ ⟨k, hk⟩) (hσ _) (fun i => hσ _) htail hc' ho'
  exact trb_extend (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁)
    (A.submatrix ι₀ ι₀) (B.submatrix ι₀ id) (C.submatrix id ι₀) (2 * σ ⟨k, hk⟩)
    (by linarith [hσ ⟨k, hk⟩]) (fun g hg T hT => H g hg T hT) u hu

/-- Helper (l16:thm:errorbound): adding the index `k` to the window `[r, k)`. -/
theorem trb_sum_succ (σ : Fin n → ℝ) {r k : ℕ} (hrk : r ≤ k) (hk : k + 1 ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k + 1), σ i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) + σ ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

end TruncErrorEx

open TruncErrorEx in
/-- `l16:thm:errorbound` (part: upper bound) For a balanced minimal realization with `Â`
Hurwitz and its balanced truncation of order `r`, `σ_r > σ_{r+1}`, driven from rest by the same
finite-energy input `u` on `[0, ∞)`: the output error `y - y_r` has finite energy and
`‖y - y_r‖_{L₂} ≤ 2(σ_{r+1} + ⋯ + σₙ)‖u‖_{L₂}`.
Proved, not just cited: the book states this bound without proof (Notes and References: Enns,
Glover); the Lean proof truncates one state at a time, bounding each step by
`2σ_k` with the bounded-real storage function, and extends from continuous to finite-energy inputs
by density.
DECISION: "finite energy" is square-integrable on `(0, ∞)`; `‖v‖_{L₂} = (∫_0^∞ v ⬝ v)^{1/2}`;
outputs by the variation-of-constants formula (`forcedOutput`, `D = 0`, `x(0) = 0`);
truncation and indexing as in `truncation_lyapunov`. -/
private theorem truncation_error_bound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) (r : ℕ)
        (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let e : ℝ → Fin p → ℝ := fun t =>
      forcedOutput A B C 0 0 u t -
        forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 u t
    IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∧
    Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i) *
        Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  -- the gap is not needed: the bound telescopes over one-state truncations, each of which
  -- satisfies the balanced Lyapunov equations (`r > 0` is not needed either)
  have _ := hr0
  have _ := hgap
  intro ι e
  obtain ⟨hA, -, -, hcg, hog⟩ := hbal
  have hLc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ) := by
    rw [← hcg]; exact (gramianInf_spec A B hA).2.1
  have hLo : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C) := by
    rw [← hog]; exact (obsGramianInf_spec A C hA).2.2.2.1
  have hσ : ∀ i, 0 < σ i := by
    have hctrl := ((minimal_iff _ A B C fun _ _ => rfl).1 hmin).1
    have hPD := ((gramianInf_spec A B hA).2.2.2).2 hctrl
    rw [hcg] at hPD
    exact Matrix.posDef_diagonal_iff.1 hPD
  have hu1 : ∀ T : ℝ, IntegrableOn u (Set.Ioc 0 T) := fun T => by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact (hu.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)).integrable
      one_le_two
  set U := ∫ t in Set.Ioi 0, u t ⬝ᵥ u t with hU
  let Y : (k : ℕ) → k ≤ n → ℝ → Fin p → ℝ := fun k hk t =>
    forcedOutput (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) (B.submatrix (Fin.castLE hk) id)
      (C.submatrix id (Fin.castLE hk)) 0 0 u t
  have hYc : ∀ k (hk : k ≤ n) (T : ℝ), 0 ≤ T → ContinuousOn (Y k hk) (Set.Icc 0 T) :=
    fun _ _ _ hT => trb_continuousOn_forcedOutput _ _ _ hT (hu1 _)
  have main : ∀ k, r ≤ k → ∀ hk : k ≤ n,
      IntegrableOn (fun t => (Y k hk t - Y r hrn.le t) ⬝ᵥ (Y k hk t - Y r hrn.le t))
        (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, (Y k hk t - Y r hrn.le t) ⬝ᵥ (Y k hk t - Y r hrn.le t)) ≤
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) *
          Real.sqrt U := by
    intro k hrk
    induction k, hrk using Nat.le_induction with
    | base =>
      intro hk
      have hS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < r), σ i =
          0 := Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_filter] at hi
        omega
      have hd : ∀ t, Y r hk t - Y r hrn.le t = 0 := fun t => sub_self _
      simp only [hd, zero_dotProduct, integral_zero, Real.sqrt_zero, hS, mul_zero, zero_mul,
        le_refl, and_true]
      exact integrableOn_zero
    | succ k hrk ih =>
      intro hk
      have hk' : k ≤ n := by omega
      obtain ⟨hi1, hb1⟩ := trb_step A B C σ hσ hLc hLo hk u hu
      obtain ⟨hi2, hb2⟩ := ih hk'
      have hm1 : MemLp (fun t => Y (k + 1) hk t - Y k hk' t) 2 (volume.restrict (Set.Ioi 0)) :=
        trb_memLp_Ioi (fun T hT => (hYc (k + 1) hk T hT).sub (hYc k hk' T hT)) hi1
      have hm2 : MemLp (fun t => Y k hk' t - Y r hrn.le t) 2 (volume.restrict (Set.Ioi 0)) :=
        trb_memLp_Ioi (fun T hT => (hYc k hk' T hT).sub (hYc r hrn.le T hT)) hi2
      have hsum : (fun t => Y (k + 1) hk t - Y r hrn.le t) =
          fun t => (Y (k + 1) hk t - Y k hk' t) + (Y k hk' t - Y r hrn.le t) :=
        funext fun t => (sub_add_sub_cancel _ _ _).symm
      have hm : MemLp (fun t => Y (k + 1) hk t - Y r hrn.le t) 2 (volume.restrict (Set.Ioi 0)) :=
        by rw [hsum]; exact hm1.add hm2
      refine ⟨integrable_dotProduct_of_memLp_two hm hm, ?_⟩
      have hmink := trb_minkowski hm1 hm2
      rw [trb_sum_succ σ hrk hk]
      calc Real.sqrt (∫ t in Set.Ioi 0, (Y (k + 1) hk t - Y r hrn.le t) ⬝ᵥ
            (Y (k + 1) hk t - Y r hrn.le t))
          = Real.sqrt (∫ t in Set.Ioi 0, ((Y (k + 1) hk t - Y k hk' t) +
            (Y k hk' t - Y r hrn.le t)) ⬝ᵥ ((Y (k + 1) hk t - Y k hk' t) +
            (Y k hk' t - Y r hrn.le t))) := by simp only [sub_add_sub_cancel]
        _ ≤ _ := hmink
        _ ≤ 2 * σ ⟨k, hk⟩ * Real.sqrt U +
            2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) *
              Real.sqrt U := add_le_add hb1 hb2
        _ = _ := by ring
  obtain ⟨h1, h2⟩ := main n hrn.le le_rfl
  have hS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < n), σ i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i :=
    Finset.sum_congr (Finset.filter_congr fun i _ => by simp only [i.isLt, and_true]) fun _ _ => rfl
  rw [hS] at h2
  exact ⟨h1, h2⟩

/-- `l16:thm:errorbound` (part: lower bound) No model of order `r` does better than `σ_{r+1}`:
for every realization `(A', B', C')` of dimension `r` and every `ε > 0` there is a nonzero
finite-energy input `u` (`∫_0^∞ u ⬝ u > 0`) with `‖y - y_r‖_{L₂} ≥ (σ_{r+1} - ε)‖u‖_{L₂}`, `y_r`
the output of `(A', B', C')`.
Proved, not just cited: the book states this bound without proof (Notes and References: Enns,
Glover); the proof is the library's `exists_input_error_ge`, which needs neither `hr0` nor `hgap`.
DECISION: "an input `u`" is read as "a nonzero input `u`" (`u = 0`
satisfies the bound trivially).
DECISION: "nonzero" is positive energy `0 < ∫_0^∞ u ⬝ u`; an error of infinite energy
(`¬ IntegrableOn`) satisfies the bound (its `L₂` norm is `∞`), avoiding the junk value `0` of the
integral. -/
private theorem truncation_lower_bound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) (r : ℕ)
        (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (A' : Matrix (Fin r) (Fin r) ℝ) (B' : Matrix (Fin r) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin r) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → Fin m → ℝ, MemLp u 2 (volume.restrict (Set.Ioi 0)) ∧
      0 < (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ∧
      let e : ℝ → Fin p → ℝ := fun t =>
        forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
      (¬ IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∨
        (σ ⟨r, hrn⟩ - ε) * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ≤
          Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t)) := by
  -- the gap `hgap` is not needed (see the docstring); the approved statement keeps it
  have _ := hgap
  obtain ⟨hctrl, -⟩ := (minimal_iff _ A B C fun _ _ => rfl).1 hmin
  exact exists_input_error_ge A B C σ hbal hctrl hrn A' B' C' ε hε

end SChap

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 16 results, one theorem per part (realizations and Hankel matrices)

Each theorem below is one part of one of George's results above (equivalent realizations,
Definition 16.1; the Hankel factorization, Proposition 16.2; rank stabilization,
Proposition 16.3; the Hankel rank, Definition 16.4), stated as he states it and proved from it.
Parts that are the unfolding of a definition (`IsRealization`, `markov`, `hankel`,
`hankelShift`), and parts that ControlLib already states (`ker_obsMatrixN_eq_of_le`,
`range_ctrbMatrixN_eq_of_le`, and George's general helpers `rank_hankel_mono_left`,
`rank_hankel_mono_right`, `hasSum_mul_expm_mul`), get no theorem here. Proposition 16.1 is
`markov_determines` and `markov_determines_dt`, each a single statement.

Block conventions: the Hankel matrices `ℋ_{r,s}` and `ℋ^↑_{r,s}` (`hankel`, `hankelShift`) index
rows by `(i, a)`, row `a` of block row `i`, and columns by `(j, b)`, column `b` of block column
`j`, as `obsMatrixN` and `ctrbMatrixN` do. -/

/-! ### Equivalent realizations (Definition 16.1) -/

-- Two realizations are equivalent iff their impulse responses agree
/-- Two realizations `(A, B, C)` and `(A', B', C')`, of possibly different dimensions `n` and `k`,
are equivalent (both are realizations of a common `g`, `IsRealization`) iff
`Ce^{At}B = C'e^{A't}B'` for every `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.1. -/
@[blueprint "thm:exists-isRealization-and-isRealization-iff"
  (title := "Equivalent realizations have the same impulse response")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $A' \in \mathbb{R}^{k\times k}$,
    $B' \in \mathbb{R}^{k\times m}$, $C' \in \mathbb{R}^{p\times k}$. There is a $p\times m$
    matrix function $g$ on $\mathbb{R}$ such that both $(A, B, C)$ and $(A', B', C')$ are
    realizations of $g$ (\cref{def:isRealization}) if and only if
    \[
    Ce^{At}B = C'e^{A't}B' \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.1.
  -/)
  (proof := /-- If both are realizations of $g$, then for $t \ge 0$,
    $Ce^{At}B = g(t) = C'e^{A't}B'$. Conversely, if the two impulse responses agree on
    $t \ge 0$, both triples are realizations of $g(t) = Ce^{At}B$. -/)]
theorem exists_isRealization_and_isRealization_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ}
    (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∃ g : ℝ → Matrix (Fin p) (Fin m) ℝ, IsRealization A B C g ∧ IsRealization A' B' C' g) ↔
      ∀ t : ℝ, 0 ≤ t →
        C * NormedSpace.exp (t • A) * B = C' * NormedSpace.exp (t • A') * B' :=
  (realization_spec A B C (fun _ => 0) A' B' C').2

/-! ### The Hankel factorization (Proposition 16.2) -/

-- The Hankel matrix factors as 𝒪_r 𝒞_s
/-- The Hankel matrix `ℋ_{r,s}` of the Markov parameters `h_k = CA^kB` (`hankel`, `markov`) is
the product `𝒪_r 𝒞_s` of the `r`-step observability matrix and the `s`-step controllability
matrix (`obsMatrixN`, `ctrbMatrixN`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.2. -/
@[blueprint "thm:hankel-markov-eq-obsMatrixN-mul-ctrbMatrixN"
  (title := "The Hankel matrix factors as observability times controllability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}) and $r, s \in \mathbb{N}$. Then the Hankel matrix
    (\cref{def:hankel}) of $h_0, h_1, \dots$ is
    \[
    \mathcal{H}_{r,s} = \mathcal{O}_r\,\mathcal{C}_s ,
    \]
    where $\mathcal{O}_r$ is the $r$-step observability matrix (\cref{def:obsMatrixN}) and
    $\mathcal{C}_s$ the $s$-step controllability matrix (\cref{def:ctrbMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.2.
  -/)
  (proof := /-- The $(i, j)$ block of $\mathcal{O}_r\mathcal{C}_s$ is the product of the $i$-th
    block row $CA^i$ of $\mathcal{O}_r$ with the $j$-th block column $A^jB$ of
    $\mathcal{C}_s$, which is $CA^{i+j}B = h_{i+j}$, the $(i, j)$ block of
    $\mathcal{H}_{r,s}$. -/)]
theorem hankel_markov_eq_obsMatrixN_mul_ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s :=
  (hankel_factor A B C r s).1

-- The shifted Hankel matrix factors as 𝒪_r A 𝒞_s
/-- The shifted Hankel matrix `ℋ^↑_{r,s}` of the Markov parameters `h_k = CA^kB`
(`hankelShift`, `markov`) is `𝒪_r A 𝒞_s` (`obsMatrixN`, `ctrbMatrixN`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.2. -/
@[blueprint "thm:hankelShift-markov-eq-obsMatrixN-mul-mul-ctrbMatrixN"
  (title := "The shifted Hankel matrix factors through A")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}) and $r, s \in \mathbb{N}$. Then the shifted Hankel matrix
    (\cref{def:hankelShift}) of $h_0, h_1, \dots$ is
    \[
    \mathcal{H}^{\uparrow}_{r,s} = \mathcal{O}_r\,A\,\mathcal{C}_s ,
    \]
    where $\mathcal{O}_r$ is the $r$-step observability matrix (\cref{def:obsMatrixN}) and
    $\mathcal{C}_s$ the $s$-step controllability matrix (\cref{def:ctrbMatrixN}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.2.
  -/)
  (proof := /-- The $(i, j)$ block of $\mathcal{O}_rA\,\mathcal{C}_s$ is
    $CA^i\,A\,A^jB = CA^{i+j+1}B = h_{i+j+1}$, the $(i, j)$ block of
    $\mathcal{H}^{\uparrow}_{r,s}$. -/)]
theorem hankelShift_markov_eq_obsMatrixN_mul_mul_ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    hankelShift (markov A B C) r s = obsMatrixN A C r * A * ctrbMatrixN A B s :=
  (hankel_factor A B C r s).2.1

-- The rank of a Hankel matrix is at most the dimension
/-- For the Markov parameters `h_k = CA^kB` of a realization of dimension `n` (`markov`), every
Hankel matrix `ℋ_{r,s}` (`hankel`) has rank at most `n`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.2. -/
@[blueprint "thm:rank-hankel-markov-le"
  (title := "The rank of a Hankel matrix is at most the dimension")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}) and $r, s \in \mathbb{N}$. Then the Hankel matrix
    (\cref{def:hankel}) of $h_0, h_1, \dots$ satisfies
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} \le n .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.2.
  -/)
  (proof := /-- By \cref{thm:hankel-markov-eq-obsMatrixN-mul-ctrbMatrixN},
    $\mathcal{H}_{r,s} = \mathcal{O}_r\mathcal{C}_s$ with $\mathcal{C}_s$ having $n$ rows, so
    $\operatorname{rank}\,\mathcal{H}_{r,s} \le \operatorname{rank}\,\mathcal{C}_s \le n$. -/)]
theorem rank_hankel_markov_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    (hankel (markov A B C) r s).rank ≤ n :=
  (hankel_factor A B C r s).2.2

/-! ### Rank stabilization (Proposition 16.3) -/

-- The Hankel rank stabilizes at r, s ≥ n
/-- For the Markov parameters `h_k = CA^kB` of a realization of dimension `n` (`markov`),
`rank ℋ_{r,s} = rank ℋ_{n,n}` whenever `r ≥ n` and `s ≥ n` (`hankel`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.3. -/
@[blueprint "thm:rank-hankel-markov-eq-of-le"
  (title := "Rank stabilization of the Hankel matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}), and let $r \ge n$ and $s \ge n$. Then the Hankel matrices
    (\cref{def:hankel}) of $h_0, h_1, \dots$ satisfy
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} = \operatorname{rank}\,\mathcal{H}_{n,n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.3.
  -/)
  (proof := /-- By \cref{thm:hankel-markov-eq-obsMatrixN-mul-ctrbMatrixN},
    $\mathcal{H}_{r,s} = \mathcal{O}_r\mathcal{C}_s$. The range of $\mathcal{O}_r\mathcal{C}_s$
    is the image under $\mathcal{O}_r$ of $\mathcal{R}(\mathcal{C}_s)$, so by rank--nullity
    \[
    \operatorname{rank}(\mathcal{O}_r\mathcal{C}_s) = \dim\mathcal{R}(\mathcal{C}_s)
    - \dim\bigl(\mathcal{R}(\mathcal{C}_s) \cap \mathcal{N}(\mathcal{O}_r)\bigr) ,
    \]
    which depends only on $\mathcal{N}(\mathcal{O}_r)$ and $\mathcal{R}(\mathcal{C}_s)$. For
    $r, s \ge n$ these equal $\mathcal{N}(\mathcal{O}_n)$ and $\mathcal{R}(\mathcal{C}_n)$
    (\cref{thm:ker-obsMatrixN-eq-of-le}, \cref{thm:range-ctrbMatrixN-eq-of-le}), so the rank
    equals that of $\mathcal{O}_n\mathcal{C}_n = \mathcal{H}_{n,n}$. -/)]
theorem rank_hankel_markov_eq_of_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) (hr : n ≤ r)
    (hs : n ≤ s) :
    (hankel (markov A B C) r s).rank = (hankel (markov A B C) n n).rank :=
  (rank_stabilizes A B C).2.2.1 r s hr hs

/-! ### The Hankel rank (Definition 16.4) -/

-- The Hankel rank bounds every Hankel rank
/-- For the Markov parameters `h_k = CA^kB` of a realization (`markov`), the Hankel rank
`ρ(h)` (`hankelRank`) bounds the rank of every Hankel matrix `ℋ_{r,s}` (`hankel`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "thm:rank-hankel-markov-le-hankelRank"
  (title := "The Hankel rank bounds the rank of every Hankel matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}) and $r, s \in \mathbb{N}$. Then
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} \le \rho(h) ,
    \]
    where $\mathcal{H}_{r,s}$ is the Hankel matrix (\cref{def:hankel}) and $\rho(h)$ the
    Hankel rank (\cref{def:hankelRank}) of $h_0, h_1, \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)
  (proof := /-- The ranks are bounded by $n$ (\cref{thm:rank-hankel-markov-le}), so the
    supremum $\rho(h)$ is a genuine supremum of a bounded set of natural numbers and bounds
    each of them. -/)]
theorem rank_hankel_markov_le_hankelRank (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    (hankel (markov A B C) r s).rank ≤ hankelRank (markov A B C) :=
  (hankelRank_spec A B C).1 r s

-- The Hankel rank is attained
/-- For the Markov parameters `h_k = CA^kB` of a realization (`markov`), the Hankel rank `ρ(h)`
(`hankelRank`) is attained: some Hankel matrix `ℋ_{r,s}` (`hankel`) has rank `ρ(h)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "thm:exists-rank-hankel-markov-eq-hankelRank"
  (title := "The Hankel rank is attained")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}). There are $r, s \in \mathbb{N}$ with
    \[
    \operatorname{rank}\,\mathcal{H}_{r,s} = \rho(h) ,
    \]
    where $\mathcal{H}_{r,s}$ is the Hankel matrix (\cref{def:hankel}) and $\rho(h)$ the
    Hankel rank (\cref{def:hankelRank}) of $h_0, h_1, \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)
  (proof := /-- Take $r = s = n$: $\rho(h) = \operatorname{rank}\,\mathcal{H}_{n,n}$
    (\cref{thm:hankelRank-markov-eq-rank-hankel}). -/)]
theorem exists_rank_hankel_markov_eq_hankelRank (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∃ r s : ℕ, (hankel (markov A B C) r s).rank = hankelRank (markov A B C) :=
  (hankelRank_spec A B C).2.1

-- The Hankel rank is the rank of ℋ_{n,n}
/-- For the Markov parameters `h_k = CA^kB` of a realization of dimension `n` (`markov`), the
Hankel rank is `ρ(h) = rank ℋ_{n,n}` (`hankelRank`, `hankel`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "thm:hankelRank-markov-eq-rank-hankel"
  (title := "The Hankel rank is the rank of the n by n Hankel matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}). Then
    \[
    \rho(h) = \operatorname{rank}\,\mathcal{H}_{n,n} ,
    \]
    where $\rho(h)$ is the Hankel rank (\cref{def:hankelRank}) and $\mathcal{H}_{n,n}$ the
    Hankel matrix (\cref{def:hankel}) of $h_0, h_1, \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)
  (proof := /-- For any $r, s$, raising $r$ and $s$ to $\max(r, n)$ and $\max(s, n)$ does not
    lower the rank (\cref{thm:rank-hankel-mono-left}, \cref{thm:rank-hankel-mono-right}), and
    then the rank is $\operatorname{rank}\,\mathcal{H}_{n,n}$
    (\cref{thm:rank-hankel-markov-eq-of-le}). So every
    $\operatorname{rank}\,\mathcal{H}_{r,s} \le \operatorname{rank}\,\mathcal{H}_{n,n}$, and the
    supremum is attained at $r = s = n$. -/)]
theorem hankelRank_markov_eq_rank_hankel (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    hankelRank (markov A B C) = (hankel (markov A B C) n n).rank :=
  (hankelRank_spec A B C).2.2.1

-- The Hankel rank is the rank of ℋ_{k,k} for any equivalent realization
/-- If `(A', B', C')`, of dimension `k`, has the same Markov parameters as `(A, B, C)`
(`markov`), then the Hankel rank of these Markov parameters is `ρ(h) = rank ℋ_{k,k}`
(`hankelRank`, `hankel`): the dimension in Definition 16.4 can be that of any realization.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 16.4. -/
@[blueprint "thm:hankelRank-markov-eq-rank-hankel-of-markov-eq"
  (title := "The Hankel rank is computed from any realization")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$ and $A' \in \mathbb{R}^{k\times k}$,
    $B' \in \mathbb{R}^{k\times m}$, $C' \in \mathbb{R}^{p\times k}$, and suppose
    $C'A'^jB' = CA^jB$ for every $j \in \mathbb{N}$ (\cref{def:markov}). With
    $h_j = CA^jB$,
    \[
    \rho(h) = \operatorname{rank}\,\mathcal{H}_{k,k} ,
    \]
    where $\rho(h)$ is the Hankel rank (\cref{def:hankelRank}) and $\mathcal{H}_{k,k}$ the
    Hankel matrix (\cref{def:hankel}) of $h_0, h_1, \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~16.4.
  -/)
  (proof := /-- The sequence $h_0, h_1, \dots$ is also the sequence of Markov parameters of the
    $k$-dimensional realization $(A', B', C')$, so
    \cref{thm:hankelRank-markov-eq-rank-hankel} applied to it gives
    $\rho(h) = \operatorname{rank}\,\mathcal{H}_{k,k}$. -/)]
theorem hankelRank_markov_eq_rank_hankel_of_markov_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ}
    (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) (hmarkov : ∀ j : ℕ, markov A' B' C' j = markov A B C j) :
    hankelRank (markov A B C) = (hankel (markov A B C) k k).rank :=
  (hankelRank_spec A B C).2.2.2.1 k A' B' C' hmarkov

end PartsA

end PartsA

section PartsB

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of

/-! ## The chapter 16 results, one theorem per part (minimal realizations)

Each theorem below is one part of one of George's results above (Hankel rank and the Kalman
decomposition, Theorem 16.1; minimal realizations are similar, Theorem 16.3; invariants of the
impulse response, Corollary 16.1), stated as he states it and proved from it. -/

section PartsB

open Matrix
open scoped Matrix
variable {n m p : ℕ}

/-! ### Hankel rank and the Kalman decomposition (Theorem 16.1) -/

-- The Hankel matrix has the rank of 𝒪𝒞
/-- For the Markov parameters `h_k = CAᵏB` (`markov`), the Hankel matrix `ℋ_{n,n}` (`hankel`)
has the rank of the product `𝒪𝒞` of the observability matrix `𝒪 = observabilityMatrix A C` and
the controllability matrix `𝒞 = controllabilityMatrix A B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.1. -/
@[blueprint "thm:rank-hankel-markov-eq-rank-observabilityMatrix-mul-controllabilityMatrix"
  (title := "The Hankel matrix has the rank of the observability-controllability product")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $h_k = CA^kB$ be the Markov parameters
    (\cref{def:markov}) and $\mathcal{H}_{n,n}$ their Hankel matrix (\cref{def:hankel}). With
    $\mathcal{O} = \mathcal{O}(A, C)$ (\cref{def:observabilityMatrix}) and
    $\mathcal{C} = \mathcal{C}(A, B)$ (\cref{def:controllabilityMatrix}),
    \[
    \operatorname{rank}\,\mathcal{H}_{n,n} = \operatorname{rank}\,(\mathcal{O}\,\mathcal{C}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.1.
  -/)
  (proof := /-- By Proposition~16.2, $\mathcal{H}_{n,n} = \mathcal{O}\,\mathcal{C}$: the
    $(i, j)$ block of both sides is $CA^iA^jB = h_{i+j}$. -/)]
theorem rank_hankel_markov_eq_rank_observabilityMatrix_mul_controllabilityMatrix
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (hankel (markov A B C) n n).rank =
      (observabilityMatrix A C * controllabilityMatrix A B).rank :=
  (hankelRank_kalman A B C).1

-- The rank of 𝒪𝒞 is the dimension of the controllable and observable part
/-- `rank (𝒪𝒞) = n₁`, where `𝒪 = observabilityMatrix A C`, `𝒞 = controllabilityMatrix A B` and
`n₁ = dim Z₁` (`kalZ A B C 0`) is the dimension of the controllable and observable part of the
Kalman decomposition.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.1. -/
@[blueprint "thm:rank-observabilityMatrix-mul-controllabilityMatrix-eq-finrank-kalZ"
  (title := "The rank of the observability-controllability product is the dimension of Z1")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $\mathcal{O} = \mathcal{O}(A, C)$
    (\cref{def:observabilityMatrix}) and $\mathcal{C} = \mathcal{C}(A, B)$
    (\cref{def:controllabilityMatrix}), and let $Z_1$ be the first Kalman subspace
    (\cref{def:kalZ}), the controllable and observable part. Then
    \[
    \operatorname{rank}\,(\mathcal{O}\,\mathcal{C}) = n_1 = \dim Z_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.1.
  -/)
  (proof := /-- For matrices $X$, $Y$ of compatible sizes,
    $\operatorname{rank}(XY) + \dim(\mathcal{R}(Y) \cap \mathcal{N}(X)) = \operatorname{rank} Y$:
    the map $X$ restricted to $\mathcal{R}(Y)$ has image $\mathcal{R}(XY)$ and kernel
    $\mathcal{R}(Y) \cap \mathcal{N}(X)$. With $Y = \mathcal{C}$ and $X = \mathcal{O}$,
    $\mathcal{R}(\mathcal{C})$ is the reachable subspace (\cref{def:reachableSubspace}) and
    $\mathcal{N}(\mathcal{O})$ the unobservable subspace (\cref{def:unobsSub}), whose
    intersection is $Z_2$. So
    $\operatorname{rank}(\mathcal{O}\,\mathcal{C}) = \operatorname{rank}\mathcal{C} - n_2 = n_1$
    (\cref{thm:finrank-kalZ-zero}). -/)]
theorem rank_observabilityMatrix_mul_controllabilityMatrix_eq_finrank_kalZ
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (observabilityMatrix A C * controllabilityMatrix A B).rank =
      Module.finrank ℝ (kalZ A B C 0) :=
  (hankelRank_kalman A B C).2.1

-- Full Hankel rank means controllable and observable
/-- The Hankel rank `ρ` (`hankelRank`) of the Markov parameters `h_k = CAᵏB` equals the dimension
`n` iff `(A, B)` is controllable and `(A, C)` is observable (on every `[0, T]`, `T > 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.1. -/
@[blueprint "thm:hankelRank-markov-eq-iff-controllableOn-and-observableOn"
  (title := "Full Hankel rank means controllable and observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $\rho$ be the Hankel rank (\cref{def:hankelRank}) of
    the Markov parameters $h_k = CA^kB$ (\cref{def:markov}). Then $\rho = n$ if and only if
    $(A, B)$ is controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}) and
    $(A, C)$ is observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.1.
  -/)
  (proof := /-- By Definition~16.4 and Proposition~16.3,
    $\rho = \operatorname{rank}\,\mathcal{H}_{n,n}$, which is $n_1 = \dim Z_1$ by
    \cref{thm:rank-hankel-markov-eq-rank-observabilityMatrix-mul-controllabilityMatrix} and
    \cref{thm:rank-observabilityMatrix-mul-controllabilityMatrix-eq-finrank-kalZ}. With
    $n_i = \dim Z_i$ we have $n_1 + n_2 + n_3 + n_4 = n$,
    $\operatorname{rank}\mathcal{C} = n_1 + n_2$ and $\operatorname{rank}\mathcal{O} = n_1 + n_3$
    (Theorem~15.3). So $n_1 = n$ if and only if $\operatorname{rank}\mathcal{C} = n$ and
    $\operatorname{rank}\mathcal{O} = n$, which are the Kalman rank tests
    (\cref{thm:controllableOn-iff-rank-ctrb}, \cref{thm:observableOn-iff-rank}). -/)]
theorem hankelRank_markov_eq_iff_controllableOn_and_observableOn
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    hankelRank (markov A B C) = n ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T :=
  (hankelRank_kalman A B C).2.2

/-! ### Minimal realizations are similar (Theorem 16.3) -/

-- The similarity between two minimal realizations is invertible
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, with controllability matrices `𝒞 = controllabilityMatrix A B`
and `𝒞' = controllabilityMatrix A' B'`. Then `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:isUnit-det-similarity-of-isMinimalRealization"
  (title := "The similarity between two minimal realizations is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    and let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}). Then
    \[
    T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
      (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}
    \]
    is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- By \cref{thm:minimal-iff} both realizations are controllable and observable,
    so $\mathcal{C}$, $\tilde{\mathcal{C}}$ have full row rank $n$ and
    $\mathcal{O} = \mathcal{O}(A, C)$, $\tilde{\mathcal{O}} = \mathcal{O}(\tilde A, \tilde C)$
    have full column rank $n$ (\cref{thm:controllableOn-iff-rank-ctrb},
    \cref{thm:observableOn-iff-rank}). In particular
    $\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}}$ and
    $\tilde{\mathcal{O}}^{\mathsf{T}}\tilde{\mathcal{O}}$ are invertible, and
    $\tilde{\mathcal{C}}^+ = \tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$ and
    $\tilde{\mathcal{O}}^+ = (\tilde{\mathcal{O}}^{\mathsf{T}}\tilde{\mathcal{O}})^{-1}
    \tilde{\mathcal{O}}^{\mathsf{T}}$ are a right inverse of $\tilde{\mathcal{C}}$ and a left
    inverse of $\tilde{\mathcal{O}}$. The Markov parameters of the two realizations agree
    (Proposition~16.1), so $\mathcal{O}\,\mathcal{C} = \tilde{\mathcal{O}}\tilde{\mathcal{C}}
    = \mathcal{H}_{n,n}$ (Proposition~16.2). Hence with $S = \tilde{\mathcal{O}}^+\mathcal{O}$,
    $ST = \tilde{\mathcal{O}}^+\mathcal{O}\,\mathcal{C}\tilde{\mathcal{C}}^+
    = \tilde{\mathcal{O}}^+\tilde{\mathcal{O}}\tilde{\mathcal{C}}\tilde{\mathcal{C}}^+ = I_n$,
    and the square matrix $T$ is invertible (Lemma~16.1). -/)]
theorem isUnit_det_similarity_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    IsUnit T.det :=
  (minimal_similar h A B C A' B' C' hmin hmin').1

-- Minimal realizations are similar: the state matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, and `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`. Then `A' = T⁻¹AT`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:eq-similarity-conj-of-isMinimalRealization"
  (title := "Minimal realizations are similar: the state matrices")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    \tilde A = T^{-1}AT .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- $T$ is invertible
    (\cref{thm:isUnit-det-similarity-of-isMinimalRealization}),
    $\tilde{\mathcal{O}} = \mathcal{O}T$
    (\cref{thm:observabilityMatrix-eq-mul-similarity-of-isMinimalRealization}) and
    $\tilde{\mathcal{C}} = T^{-1}\mathcal{C}$
    (\cref{thm:controllabilityMatrix-eq-inv-similarity-mul-of-isMinimalRealization}). The
    Markov parameters agree (Proposition~16.1), so by Proposition~16.2
    $\mathcal{O}A\,\mathcal{C} = \tilde{\mathcal{O}}\tilde A\tilde{\mathcal{C}} =
    \mathcal{H}^{\uparrow}_{n,n}$, that is,
    $\mathcal{O}A\,\mathcal{C} = \mathcal{O}\,(T\tilde AT^{-1})\,\mathcal{C}$. Multiplying by a
    left inverse of $\mathcal{O}$ and a right inverse of $\mathcal{C}$ (both have rank $n$ by
    \cref{thm:minimal-iff}) gives $A = T\tilde AT^{-1}$, that is, $\tilde A = T^{-1}AT$. -/)]
theorem eq_similarity_conj_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    A' = T⁻¹ * A * T :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.1

-- Minimal realizations are similar: the input matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, and `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`. Then `B' = T⁻¹B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:eq-inv-similarity-mul-of-isMinimalRealization"
  (title := "Minimal realizations are similar: the input matrices")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    \tilde B = T^{-1}B .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- The first block column of $\tilde{\mathcal{C}} = T^{-1}\mathcal{C}$
    (\cref{thm:controllabilityMatrix-eq-inv-similarity-mul-of-isMinimalRealization}) reads
    $\tilde B = T^{-1}B$. -/)]
theorem eq_inv_similarity_mul_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    B' = T⁻¹ * B :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.1

-- Minimal realizations are similar: the output matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, and `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`. Then `C' = CT`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:eq-mul-similarity-of-isMinimalRealization"
  (title := "Minimal realizations are similar: the output matrices")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    \tilde C = CT .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- The first block row of $\tilde{\mathcal{O}} = \mathcal{O}T$
    (\cref{thm:observabilityMatrix-eq-mul-similarity-of-isMinimalRealization}) reads
    $\tilde C = CT$. -/)]
theorem eq_mul_similarity_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    C' = C * T :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.2.1

-- The inverse similarity from the observability matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, with observability matrices `𝒪 = observabilityMatrix A C`,
`𝒪' = observabilityMatrix A' C'` and controllability matrices `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`, and let `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹`. Then
`T⁻¹ = (𝒪'ᵀ𝒪')⁻¹𝒪'ᵀ𝒪`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:inv-similarity-eq-of-isMinimalRealization"
  (title := "The inverse similarity from the observability matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{O} = \mathcal{O}(A, C)$ and $\tilde{\mathcal{O}} = \mathcal{O}(\tilde A,
    \tilde C)$ (\cref{def:observabilityMatrix}), let $\mathcal{C} = \mathcal{C}(A, B)$ and
    $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A, \tilde B)$
    (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    T^{-1} = (\tilde{\mathcal{O}}^{\mathsf{T}}\tilde{\mathcal{O}})^{-1}
      \tilde{\mathcal{O}}^{\mathsf{T}}\mathcal{O} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- With $S = (\tilde{\mathcal{O}}^{\mathsf{T}}\tilde{\mathcal{O}})^{-1}
    \tilde{\mathcal{O}}^{\mathsf{T}}\mathcal{O}$, the proof of
    \cref{thm:isUnit-det-similarity-of-isMinimalRealization} gives $ST = I_n$; multiplying on the
    right by $T^{-1}$ gives $S = T^{-1}$. -/)]
theorem inv_similarity_eq_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let O := observabilityMatrix A C
    let K := controllabilityMatrix A B
    let O' := observabilityMatrix A' C'
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    T⁻¹ = (O'ᵀ * O')⁻¹ * O'ᵀ * O :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.2.2.1

-- Minimal realizations are similar: the observability matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, with observability matrices `𝒪 = observabilityMatrix A C`,
`𝒪' = observabilityMatrix A' C'`, and let `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with
`𝒞 = controllabilityMatrix A B`, `𝒞' = controllabilityMatrix A' B'`. Then `𝒪' = 𝒪T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:observabilityMatrix-eq-mul-similarity-of-isMinimalRealization"
  (title := "Minimal realizations are similar: the observability matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{O} = \mathcal{O}(A, C)$ and $\tilde{\mathcal{O}} = \mathcal{O}(\tilde A,
    \tilde C)$ (\cref{def:observabilityMatrix}), let $\mathcal{C} = \mathcal{C}(A, B)$ and
    $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A, \tilde B)$
    (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    \tilde{\mathcal{O}} = \mathcal{O}\,T .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- As in \cref{thm:isUnit-det-similarity-of-isMinimalRealization},
    $\mathcal{O}\,\mathcal{C} = \tilde{\mathcal{O}}\tilde{\mathcal{C}}$ and
    $\tilde{\mathcal{C}}^+ = \tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$ is a right inverse of
    $\tilde{\mathcal{C}}$. Multiplying the first identity on the right by
    $\tilde{\mathcal{C}}^+$ gives
    $\mathcal{O}T = \tilde{\mathcal{O}}\tilde{\mathcal{C}}\tilde{\mathcal{C}}^+
    = \tilde{\mathcal{O}}$. -/)]
theorem observabilityMatrix_eq_mul_similarity_of_isMinimalRealization
    (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let O := observabilityMatrix A C
    let K := controllabilityMatrix A B
    let O' := observabilityMatrix A' C'
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    O' = O * T :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.2.2.2.1

-- Minimal realizations are similar: the controllability matrices
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, and `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`. Then `𝒞' = T⁻¹𝒞`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:controllabilityMatrix-eq-inv-similarity-mul-of-isMinimalRealization"
  (title := "Minimal realizations are similar: the controllability matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. Then
    \[
    \tilde{\mathcal{C}} = T^{-1}\mathcal{C} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- As in \cref{thm:isUnit-det-similarity-of-isMinimalRealization},
    $\mathcal{O}\,\mathcal{C} = \tilde{\mathcal{O}}\tilde{\mathcal{C}}$ and
    $\tilde{\mathcal{O}}^+ = (\tilde{\mathcal{O}}^{\mathsf{T}}\tilde{\mathcal{O}})^{-1}
    \tilde{\mathcal{O}}^{\mathsf{T}}$ is a left inverse of $\tilde{\mathcal{O}}$. Multiplying
    the identity on the left by $\tilde{\mathcal{O}}^+$ and using
    $\tilde{\mathcal{O}}^+\mathcal{O} = T^{-1}$
    (\cref{thm:inv-similarity-eq-of-isMinimalRealization}) gives
    $T^{-1}\mathcal{C} = \tilde{\mathcal{O}}^+\tilde{\mathcal{O}}\tilde{\mathcal{C}}
    = \tilde{\mathcal{C}}$. -/)]
theorem controllabilityMatrix_eq_inv_similarity_mul_of_isMinimalRealization
    (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    K' = T⁻¹ * K :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.2.2.2.2.1

-- The similarity between two minimal realizations is unique
/-- Let `(A, B, C)` and `(A', B', C')` be minimal realizations (`IsMinimalRealization`) of the
same `h`, of common dimension `n`, and `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` with `𝒞 = controllabilityMatrix A B`,
`𝒞' = controllabilityMatrix A' B'`. Any invertible `T'` with `A' = T'⁻¹AT'`, `B' = T'⁻¹B` and
`C' = CT'` is `T`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.3. -/
@[blueprint "thm:eq-similarity-of-isMinimalRealization"
  (title := "The similarity between two minimal realizations is unique")
  (statement := /-- Let $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$, with
    $A, \tilde A \in \mathbb{R}^{n\times n}$, be minimal realizations
    (\cref{def:isMinimalRealization}) of the same $h : \mathbb{R} \to \mathbb{R}^{p\times m}$,
    let $\mathcal{C} = \mathcal{C}(A, B)$ and $\tilde{\mathcal{C}} = \mathcal{C}(\tilde A,
    \tilde B)$ (\cref{def:controllabilityMatrix}), and let
    $T = \mathcal{C}\,\tilde{\mathcal{C}}^{\mathsf{T}}
    (\tilde{\mathcal{C}}\tilde{\mathcal{C}}^{\mathsf{T}})^{-1}$. If
    $S \in \mathbb{R}^{n\times n}$ is invertible and
    \[
    \tilde A = S^{-1}AS, \qquad \tilde B = S^{-1}B, \qquad \tilde C = CS ,
    \]
    then $S = T$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.3.
  -/)
  (proof := /-- $\tilde C\tilde A^k = CS(S^{-1}AS)^k = CA^kS$ for every $k$, so
    $\tilde{\mathcal{O}} = \mathcal{O}S$ (\cref{thm:observabilityMatrix-similarity}), and also
    $\tilde{\mathcal{O}} = \mathcal{O}T$
    (\cref{thm:observabilityMatrix-eq-mul-similarity-of-isMinimalRealization}). Hence
    $\mathcal{O}(T - S) = 0$, and since $\mathcal{O}$ has full column rank $n$
    (\cref{thm:minimal-iff}, \cref{thm:observableOn-iff-rank}), $S = T$. -/)]
theorem eq_similarity_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) (T' : Matrix (Fin n) (Fin n) ℝ)
    (hT' : IsUnit T'.det) (hA : A' = T'⁻¹ * A * T') (hB : B' = T'⁻¹ * B) (hC : C' = C * T') :
    let K := controllabilityMatrix A B
    let K' := controllabilityMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    T' = T :=
  (minimal_similar h A B C A' B' C' hmin hmin').2.2.2.2.2.2.2 T' hT' hA hB hC

/-! ### Invariants of the impulse response (Corollary 16.1) -/

-- Minimal realizations have the same characteristic polynomial
/-- Let `h` have a realization `(A₀, B₀, C₀)` whose Markov parameters have Hankel rank `n`
(`hankelRank`). Any two minimal realizations `(A, B, C)` and `(A', B', C')` of `h`
(`IsMinimalRealization`), of dimensions `k` and `k'`, have the same characteristic polynomial:
`χ_A = χ_{A'}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:charpoly-eq-of-isMinimalRealization"
  (title := "Minimal realizations have the same characteristic polynomial")
  (latexEnv := "corollary")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}) whose Markov parameters (\cref{def:markov}) have
    Hankel rank $n$ (\cref{def:hankelRank}). If $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$,
    with $A \in \mathbb{R}^{k\times k}$ and $\tilde A \in \mathbb{R}^{\tilde k\times\tilde k}$,
    are minimal realizations of $h$ (\cref{def:isMinimalRealization}), then
    \[
    \chi_A = \chi_{\tilde A} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- Both $k$ and $\tilde k$ equal the Hankel rank of the Markov parameters of
    $(A_0, B_0, C_0)$ (\cref{thm:minimal-dim}), so $k = \tilde k$, and
    $\tilde A = T^{-1}AT$ with $T$ invertible
    (\cref{thm:isUnit-det-similarity-of-isMinimalRealization},
    \cref{thm:eq-similarity-conj-of-isMinimalRealization}). Similar matrices have the same
    characteristic polynomial: $\chi_{T^{-1}AT} = \chi_{ATT^{-1}} = \chi_A$, since
    $\chi_{XY} = \chi_{YX}$. -/)]
theorem charpoly_eq_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    A.charpoly = A'.charpoly :=
  (minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin').1

-- Minimal realizations have the same eigenvalues
/-- Let `h` have a realization `(A₀, B₀, C₀)` whose Markov parameters have Hankel rank `n`
(`hankelRank`). Any two minimal realizations `(A, B, C)` and `(A', B', C')` of `h`
(`IsMinimalRealization`) have the same eigenvalues: `σ(A) = σ(A')`, as complex matrices
(`complexify`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:spectrum-complexify-eq-of-isMinimalRealization"
  (title := "Minimal realizations have the same eigenvalues")
  (latexEnv := "corollary")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}) whose Markov parameters (\cref{def:markov}) have
    Hankel rank $n$ (\cref{def:hankelRank}). If $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$,
    with $A \in \mathbb{R}^{k\times k}$ and $\tilde A \in \mathbb{R}^{\tilde k\times\tilde k}$,
    are minimal realizations of $h$ (\cref{def:isMinimalRealization}), then the
    complexifications (\cref{def:matrix-complexify}) have the same spectrum,
    \[
    \sigma(A_{\mathbb C}) = \sigma(\tilde A_{\mathbb C}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- As in \cref{thm:charpoly-eq-of-isMinimalRealization}, $k = \tilde k$ and
    $\tilde A = T^{-1}AT$ with $T$ invertible; similar matrices have the same eigenvalues
    (\cref{thm:spectrum-complexify-conj}). -/)]
theorem spectrum_complexify_eq_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    {n₀ : ℕ} (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    spectrum ℂ (complexify A) = spectrum ℂ (complexify A') :=
  (minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin').2.1

-- Minimal realizations have the same algebraic multiplicities
/-- Let `h` have a realization `(A₀, B₀, C₀)` whose Markov parameters have Hankel rank `n`
(`hankelRank`). In any two minimal realizations `(A, B, C)` and `(A', B', C')` of `h`
(`IsMinimalRealization`), every `μ ∈ ℂ` has the same algebraic multiplicity (`algMult`) as an
eigenvalue of `A` and of `A'`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:algMult-complexify-eq-of-isMinimalRealization"
  (title := "Minimal realizations have the same algebraic multiplicities")
  (latexEnv := "corollary")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}) whose Markov parameters (\cref{def:markov}) have
    Hankel rank $n$ (\cref{def:hankelRank}). If $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$,
    with $A \in \mathbb{R}^{k\times k}$ and $\tilde A \in \mathbb{R}^{\tilde k\times\tilde k}$,
    are minimal realizations of $h$ (\cref{def:isMinimalRealization}), then for every
    $\mu \in \mathbb{C}$ the algebraic multiplicities (\cref{def:algMult}) of $\mu$ for the
    complexifications $A_{\mathbb C}$ and $\tilde A_{\mathbb C}$
    (\cref{def:matrix-complexify}) are equal.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- As in \cref{thm:charpoly-eq-of-isMinimalRealization}, $k = \tilde k$ and
    $\tilde A = T^{-1}AT$ with $T$ invertible, so
    $\tilde A_{\mathbb C} = T_{\mathbb C}^{-1}A_{\mathbb C}T_{\mathbb C}$ and the two complex
    characteristic polynomials are equal; the algebraic multiplicity is the root multiplicity in
    it. -/)]
theorem algMult_complexify_eq_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    {n₀ : ℕ} (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) (μ : ℂ) :
    algMult (complexify A) μ = algMult (complexify A') μ :=
  (minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin').2.2.1 μ

-- Minimal realizations have the same geometric multiplicities
/-- Let `h` have a realization `(A₀, B₀, C₀)` whose Markov parameters have Hankel rank `n`
(`hankelRank`). In any two minimal realizations `(A, B, C)` and `(A', B', C')` of `h`
(`IsMinimalRealization`), every `μ ∈ ℂ` has the same geometric multiplicity (`geoMult`),
`dim 𝓝(A - μI)` over `ℂ`, for `A` and for `A'`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:geoMult-complexify-eq-of-isMinimalRealization"
  (title := "Minimal realizations have the same geometric multiplicities")
  (latexEnv := "corollary")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}) whose Markov parameters (\cref{def:markov}) have
    Hankel rank $n$ (\cref{def:hankelRank}). If $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$,
    with $A \in \mathbb{R}^{k\times k}$ and $\tilde A \in \mathbb{R}^{\tilde k\times\tilde k}$,
    are minimal realizations of $h$ (\cref{def:isMinimalRealization}), then for every
    $\mu \in \mathbb{C}$ the geometric multiplicities (\cref{def:geoMult}) of $\mu$ for the
    complexifications $A_{\mathbb C}$ and $\tilde A_{\mathbb C}$
    (\cref{def:matrix-complexify}) are equal:
    \[
    \dim \mathcal{N}(A_{\mathbb C} - \mu I) = \dim \mathcal{N}(\tilde A_{\mathbb C} - \mu I) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- As in \cref{thm:charpoly-eq-of-isMinimalRealization}, $k = \tilde k$ and
    $\tilde A = T^{-1}AT$ with $T$ invertible, so
    $\tilde A_{\mathbb C} - \mu I = T_{\mathbb C}^{-1}(A_{\mathbb C} - \mu I)T_{\mathbb C}$.
    Multiplying by invertible matrices does not change the rank, so by rank--nullity the two
    null spaces have the same dimension. -/)]
theorem geoMult_complexify_eq_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ)
    {n₀ : ℕ} (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) (μ : ℂ) :
    geoMult (complexify A) μ = geoMult (complexify A') μ :=
  (minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin').2.2.2.1 μ

-- Minimal realizations have the same Jordan structure
/-- Let `h` have a realization `(A₀, B₀, C₀)` whose Markov parameters have Hankel rank `n`
(`hankelRank`). In any two minimal realizations `(A, B, C)` and `(A', B', C')` of `h`
(`IsMinimalRealization`), `dim 𝓝((A - μI)ʲ) = dim 𝓝((A' - μI)ʲ)` over `ℂ` for every `μ ∈ ℂ` and
every `j`. These dimensions determine the number and sizes of the Jordan blocks of each
eigenvalue, so `A` and `A'` have the same Jordan structure.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 16.1. -/
@[blueprint "thm:finrank-ker-pow-complexify-sub-smul-eq-of-isMinimalRealization"
  (title := "Minimal realizations have the same Jordan structure")
  (latexEnv := "corollary")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$ have a realization
    $(A_0, B_0, C_0)$ (\cref{def:isRealization}) whose Markov parameters (\cref{def:markov}) have
    Hankel rank $n$ (\cref{def:hankelRank}). If $(A, B, C)$ and $(\tilde A, \tilde B, \tilde C)$,
    with $A \in \mathbb{R}^{k\times k}$ and $\tilde A \in \mathbb{R}^{\tilde k\times\tilde k}$,
    are minimal realizations of $h$ (\cref{def:isMinimalRealization}), then for every
    $\mu \in \mathbb{C}$ and every $j \in \mathbb{N}$, with $A_{\mathbb C}$ and
    $\tilde A_{\mathbb C}$ the complexifications (\cref{def:matrix-complexify}),
    \[
    \dim \mathcal{N}\bigl((A_{\mathbb C} - \mu I)^j\bigr)
      = \dim \mathcal{N}\bigl((\tilde A_{\mathbb C} - \mu I)^j\bigr) .
    \]
    These dimensions determine the number and sizes of the Jordan blocks of each eigenvalue,
    so $A$ and $\tilde A$ have the same Jordan structure.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~16.1.
  -/)
  (proof := /-- As in \cref{thm:charpoly-eq-of-isMinimalRealization}, $k = \tilde k$ and
    $\tilde A = T^{-1}AT$ with $T$ invertible, so
    $(\tilde A_{\mathbb C} - \mu I)^j = T_{\mathbb C}^{-1}(A_{\mathbb C} - \mu I)^jT_{\mathbb C}$,
    the inner factors $T_{\mathbb C}T_{\mathbb C}^{-1}$ cancelling. Multiplying by invertible
    matrices does not change the rank, so by rank--nullity the two null spaces have the same
    dimension. -/)]
theorem finrank_ker_pow_complexify_sub_smul_eq_of_isMinimalRealization
    (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) (μ : ℂ) (j : ℕ) :
    Module.finrank ℂ
        (LinearMap.ker ((complexify A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ j).mulVecLin) =
      Module.finrank ℂ
        (LinearMap.ker ((complexify A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)) ^ j).mulVecLin) :=
  (minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin').2.2.2.2 μ j

end PartsB

end PartsB

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of

section PartsC

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 16 results, one theorem per part

Each theorem below is one part of one of George's results above (full-rank factorizations,
Lemma 16.1; the Ho–Kalman algorithm, Theorem 16.4; Gramians under a change of coordinates,
Proposition 16.4; the eigenvalues of `XY` and `YX`, Lemma 16.2; the eigenvalues of the Gramian
product, Proposition 16.5), stated as he states it and proved from it. -/

-- Full-rank factorizations differ by a unique invertible matrix
/-- If `ℋ ∈ ℝ^{q×ℓ}` has rank `n` and `ℋ = 𝒪𝒞 = 𝒪'𝒞'` with `𝒪, 𝒪' ∈ ℝ^{q×n}` and
`𝒞, 𝒞' ∈ ℝ^{n×ℓ}` all of rank `n`, there is exactly one invertible `T ∈ ℝ^{n×n}` with
`𝒪' = 𝒪T` and `𝒞' = T⁻¹𝒞`. The two equations are written as one equation of pairs.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 16.1. -/
@[blueprint "thm:existsUnique-eq-mul-of-fullRank-factorizations"
  (title := "Full-rank factorizations differ by a unique invertible matrix")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{H} \in \mathbb{R}^{q\times\ell}$ have rank $n$, and let
    $\mathcal{H} = \mathcal{O}\mathcal{C} = \mathcal{O}'\mathcal{C}'$ with
    $\mathcal{O}, \mathcal{O}' \in \mathbb{R}^{q\times n}$ and
    $\mathcal{C}, \mathcal{C}' \in \mathbb{R}^{n\times\ell}$, all four of rank $n$. Then there is
    exactly one invertible $T \in \mathbb{R}^{n\times n}$ with
    \[
    \mathcal{O}' = \mathcal{O}T, \qquad \mathcal{C}' = T^{-1}\mathcal{C} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~16.1.
  -/)
  (proof := /-- Full column rank gives left inverses and full row rank gives right inverses;
    fix a left inverse $\mathcal{O}^{\prime\sharp}$ of $\mathcal{O}'$ and a right inverse
    $\mathcal{C}^{\prime\sharp}$ of $\mathcal{C}'$, and put
    $T = \mathcal{C}\mathcal{C}^{\prime\sharp}$, $S = \mathcal{O}^{\prime\sharp}\mathcal{O}$.
    Multiplying $\mathcal{O}\mathcal{C} = \mathcal{O}'\mathcal{C}'$ on the right by
    $\mathcal{C}^{\prime\sharp}$ gives $\mathcal{O}T = \mathcal{O}'$, and on the left by
    $\mathcal{O}^{\prime\sharp}$ gives $S\mathcal{C} = \mathcal{C}'$. Then
    $ST = \mathcal{O}^{\prime\sharp}\mathcal{O}\mathcal{C}\mathcal{C}^{\prime\sharp}
    = \mathcal{O}^{\prime\sharp}\mathcal{O}'\mathcal{C}'\mathcal{C}^{\prime\sharp} = I_n$, so
    $T$ is invertible and $S = T^{-1}$. If $T'$ also satisfies $\mathcal{O}' = \mathcal{O}T'$,
    then $\mathcal{O}(T - T') = 0$, and $T' = T$ because $\mathcal{O}$ has a left inverse. -/)]
theorem existsUnique_eq_mul_of_fullRank_factorizations {q l : ℕ} (H : Matrix (Fin q) (Fin l) ℝ)
    (hH : H.rank = n) (O O' : Matrix (Fin q) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin l) ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : H = O * K) (hf' : H = O' * K') :
    ∃! T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ (O', K') = (O * T, T⁻¹ * K) := by
  obtain ⟨T, ⟨hT, hOT, hKT⟩, hu⟩ := (fullRank_factorization H hH O O' K K' hO hO' hK hK' hf hf').1
  refine ⟨T, ⟨hT, Prod.ext hOT hKT⟩, fun T₁ hT₁ => ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hT₁.2
  exact hu T₁ ⟨hT₁.1, h₁, h₂⟩

-- The change of factorization through a right inverse
/-- In the setting of `existsUnique_eq_mul_of_fullRank_factorizations`, if `T` is invertible with
`𝒪' = 𝒪T` and `𝒞' = T⁻¹𝒞`, then `T = 𝒞𝒞'^♯` for every right inverse `𝒞'^♯` of `𝒞'`
(`𝒞'𝒞'^♯ = I`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 16.1. -/
@[blueprint "thm:eq-mul-of-fullRank-factorizations"
  (title := "Full-rank factorizations: the change through a right inverse")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{H} \in \mathbb{R}^{q\times\ell}$ have rank $n$, and let
    $\mathcal{H} = \mathcal{O}\mathcal{C} = \mathcal{O}'\mathcal{C}'$ with
    $\mathcal{O}, \mathcal{O}' \in \mathbb{R}^{q\times n}$ and
    $\mathcal{C}, \mathcal{C}' \in \mathbb{R}^{n\times\ell}$, all four of rank $n$. Let
    $T \in \mathbb{R}^{n\times n}$ be invertible with $\mathcal{O}' = \mathcal{O}T$ and
    $\mathcal{C}' = T^{-1}\mathcal{C}$, and let $\mathcal{C}^{\prime\sharp} \in
    \mathbb{R}^{\ell\times n}$ satisfy $\mathcal{C}'\mathcal{C}^{\prime\sharp} = I_n$. Then
    $T = \mathcal{C}\,\mathcal{C}^{\prime\sharp}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~16.1.
  -/)
  (proof := /-- From $\mathcal{C}' = T^{-1}\mathcal{C}$, $\mathcal{C} = T\mathcal{C}'$; multiply
    on the right by $\mathcal{C}^{\prime\sharp}$. -/)]
theorem eq_mul_of_fullRank_factorizations {q l : ℕ} (H : Matrix (Fin q) (Fin l) ℝ)
    (hH : H.rank = n) (O O' : Matrix (Fin q) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin l) ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : H = O * K) (hf' : H = O' * K') (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T.det)
    (hOT : O' = O * T) (hKT : K' = T⁻¹ * K) (R : Matrix (Fin l) (Fin n) ℝ) (hR : K' * R = 1) :
    T = K * R :=
  ((fullRank_factorization H hH O O' K K' hO hO' hK hK' hf hf').2 T hT hOT hKT).1 R hR

-- The inverse change of factorization through a left inverse
/-- In the setting of `existsUnique_eq_mul_of_fullRank_factorizations`, if `T` is invertible with
`𝒪' = 𝒪T` and `𝒞' = T⁻¹𝒞`, then `T⁻¹ = 𝒪'^♯𝒪` for every left inverse `𝒪'^♯` of `𝒪'`
(`𝒪'^♯𝒪' = I`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 16.1. -/
@[blueprint "thm:inv-eq-mul-of-fullRank-factorizations"
  (title := "Full-rank factorizations: the inverse change through a left inverse")
  (latexEnv := "lemma")
  (statement := /-- Let $\mathcal{H} \in \mathbb{R}^{q\times\ell}$ have rank $n$, and let
    $\mathcal{H} = \mathcal{O}\mathcal{C} = \mathcal{O}'\mathcal{C}'$ with
    $\mathcal{O}, \mathcal{O}' \in \mathbb{R}^{q\times n}$ and
    $\mathcal{C}, \mathcal{C}' \in \mathbb{R}^{n\times\ell}$, all four of rank $n$. Let
    $T \in \mathbb{R}^{n\times n}$ be invertible with $\mathcal{O}' = \mathcal{O}T$ and
    $\mathcal{C}' = T^{-1}\mathcal{C}$, and let $\mathcal{O}^{\prime\sharp} \in
    \mathbb{R}^{n\times q}$ satisfy $\mathcal{O}^{\prime\sharp}\mathcal{O}' = I_n$. Then
    $T^{-1} = \mathcal{O}^{\prime\sharp}\,\mathcal{O}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~16.1.
  -/)
  (proof := /-- From $\mathcal{O}' = \mathcal{O}T$, $\mathcal{O} = \mathcal{O}'T^{-1}$; multiply
    on the left by $\mathcal{O}^{\prime\sharp}$. -/)]
theorem inv_eq_mul_of_fullRank_factorizations {q l : ℕ} (H : Matrix (Fin q) (Fin l) ℝ)
    (hH : H.rank = n) (O O' : Matrix (Fin q) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin l) ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : H = O * K) (hf' : H = O' * K') (T : Matrix (Fin n) (Fin n) ℝ) (hT : IsUnit T.det)
    (hOT : O' = O * T) (hKT : K' = T⁻¹ * K) (L : Matrix (Fin n) (Fin q) ℝ) (hL : L * O' = 1) :
    T⁻¹ = L * O :=
  ((fullRank_factorization H hH O O' K K' hO hO' hK hK' hf hf').2 T hT hOT hKT).2 L hL

-- The Hankel matrix uses only the first 2N parameters
/-- `ℋ_{N,N}` depends only on `h₀, …, h_{2N-1}`: two sequences that agree there have the same
Hankel matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.4. -/
@[blueprint "thm:hankel-eq-of-forall-lt-two-mul"
  (title := "The Hankel matrix uses only the first 2N parameters")
  (latexEnv := "lemma")
  (statement := /-- Let $N \in \mathbb{N}$ and let $(h_j)$, $(h'_j)$ be sequences in
    $\mathbb{R}^{p\times m}$ with $h_j = h'_j$ for every $j < 2N$. Then their Hankel matrices
    (\cref{def:hankel}) agree: $\mathcal{H}_{N,N}(h) = \mathcal{H}_{N,N}(h')$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.4.
  -/)
  (proof := /-- The $(i, j)$ block of $\mathcal{H}_{N,N}$ is $h_{i+j}$ with
    $0 \le i, j \le N - 1$, and $i + j \le 2N - 2 < 2N$. -/)]
theorem hankel_eq_of_forall_lt_two_mul (N : ℕ) (h h' : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (hh : ∀ j : ℕ, j < 2 * N → h j = h' j) :
    hankel h N N = hankel h' N N :=
  (hankel_uses_first N h h' hh).1

-- The shifted Hankel matrix uses only the first 2N parameters
/-- `ℋ^↑_{N,N}` depends only on `h₁, …, h_{2N-1}`: two sequences that agree on `h₀, …, h_{2N-1}`
have the same shifted Hankel matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.4. -/
@[blueprint "thm:hankelShift-eq-of-forall-lt-two-mul"
  (title := "The shifted Hankel matrix uses only the first 2N parameters")
  (latexEnv := "lemma")
  (statement := /-- Let $N \in \mathbb{N}$ and let $(h_j)$, $(h'_j)$ be sequences in
    $\mathbb{R}^{p\times m}$ with $h_j = h'_j$ for every $j < 2N$. Then their shifted Hankel
    matrices (\cref{def:hankelShift}) agree:
    $\mathcal{H}^{\uparrow}_{N,N}(h) = \mathcal{H}^{\uparrow}_{N,N}(h')$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.4.
  -/)
  (proof := /-- The $(i, j)$ block of $\mathcal{H}^{\uparrow}_{N,N}$ is $h_{i+j+1}$ with
    $0 \le i, j \le N - 1$, and $i + j + 1 \le 2N - 1 < 2N$. -/)]
theorem hankelShift_eq_of_forall_lt_two_mul (N : ℕ) (h h' : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (hh : ∀ j : ℕ, j < 2 * N → h j = h' j) :
    hankelShift h N N = hankelShift h' N N :=
  (hankel_uses_first N h h' hh).2

-- Ho–Kalman: different factorizations give similar realizations
/-- In the setting of the Ho–Kalman algorithm (`ho_kalman`), two choices of full-rank
factorization `ℋ_{N,N} = 𝒪𝒞 = 𝒪₂𝒞₂` and of one-sided inverses give triples `(A, B, C)` and
`(A₂, B₂, C₂)` related by a change of coordinates: `A₂ = T⁻¹AT`, `B₂ = T⁻¹B`, `C₂ = CT` for an
invertible `T`. The three equations are written as one equation of triples.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.4. -/
@[blueprint "thm:exists-conj-of-hoKalman"
  (title := "Ho–Kalman: different factorizations give similar realizations")
  (statement := /-- Let $h : \mathbb{R} \to \mathbb{R}^{p\times m}$, let $N > 0$, and let
    $(A_0, B_0, C_0)$ be a realization of $h$ (\cref{def:isRealization}) of dimension
    $k \le N$, with Markov parameters $h_j = C_0A_0^jB_0$ (\cref{def:markov}). Let
    $n = \operatorname{rank}\mathcal{H}_{N,N}$ (\cref{def:hankel}). Suppose
    $\mathcal{H}_{N,N} = \mathcal{O}\mathcal{C} = \mathcal{O}_2\mathcal{C}_2$ with
    $\mathcal{O}, \mathcal{O}_2 \in \mathbb{R}^{Np\times n}$ and
    $\mathcal{C}, \mathcal{C}_2 \in \mathbb{R}^{n\times Nm}$, all four of rank $n$, and let
    $\mathcal{O}^\sharp\mathcal{O} = \mathcal{O}_2^\sharp\mathcal{O}_2 = I_n$ and
    $\mathcal{C}\mathcal{C}^\sharp = \mathcal{C}_2\mathcal{C}_2^\sharp = I_n$. Set
    $A = \mathcal{O}^\sharp\mathcal{H}^{\uparrow}_{N,N}\mathcal{C}^\sharp$
    (\cref{def:hankelShift}), $B$ the first $m$ columns of $\mathcal{C}$ and $C$ the first $p$
    rows of $\mathcal{O}$, and define $(A_2, B_2, C_2)$ in the same way from
    $\mathcal{O}_2, \mathcal{C}_2, \mathcal{O}_2^\sharp, \mathcal{C}_2^\sharp$. Then there is an
    invertible $T \in \mathbb{R}^{n\times n}$ with
    \[
    A_2 = T^{-1}AT, \qquad B_2 = T^{-1}B, \qquad C_2 = CT .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.4.
  -/)
  (proof := /-- By the proof of \cref{thm:ho-kalman}, there is a controllable and observable
    $(A_1, B_1, C_1)$ of dimension $n$ with the same Markov parameters, and invertible $T_1$,
    $T_2$ with $(A, B, C) = (T_1^{-1}A_1T_1, T_1^{-1}B_1, C_1T_1)$ and
    $(A_2, B_2, C_2) = (T_2^{-1}A_1T_2, T_2^{-1}B_1, C_1T_2)$: both factorizations are compared
    with $\mathcal{H}_{N,N} = \mathcal{O}_N(A_1, C_1)\,\mathcal{C}_N(A_1, B_1)$ by
    \cref{thm:existsUnique-eq-mul-of-fullRank-factorizations}. Take $T = T_1^{-1}T_2$. -/)]
theorem exists_conj_of_hoKalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n)
    (O O₂ : Matrix (Fin N × Fin p) (Fin n) ℝ) (K K₂ : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (hf₂ : hankel (markov A₀ B₀ C₀) N N = O₂ * K₂) (hO₂ : O₂.rank = n) (hK₂ : K₂.rank = n)
    (L L₂ : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1) (hL₂ : L₂ * O₂ = 1)
    (R R₂ : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) (hR₂ : K₂ * R₂ = 1) :
    let A := L * hankelShift (markov A₀ B₀ C₀) N N * R
    let B := K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C := O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    let A₂ := L₂ * hankelShift (markov A₀ B₀ C₀) N N * R₂
    let B₂ := K₂.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C₂ := O₂.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧
      (A₂, B₂, C₂) = (T⁻¹ * A * T, T⁻¹ * B, C * T) := by
  intro A B C A₂ B₂ C₂
  obtain ⟨T, hT, hA, hB, hC⟩ := ho_kalman_similar h N hN A₀ B₀ C₀ hk h₀ hn O O₂ K K₂ hf hO hK
    hf₂ hO₂ hK₂ L L₂ hL hL₂ R R₂ hR hR₂
  exact ⟨T, hT, Prod.ext hA (Prod.ext hB hC)⟩

-- The controllability Gramian under a change of coordinates
/-- For `A` Hurwitz and `x = Pz`, the infinite-horizon controllability Gramian of
`(P⁻¹AP, P⁻¹B)` is `Ŵ_c = P⁻¹W_cP⁻ᵀ`. The finite-horizon version is `gramian_similarity`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.4. -/
@[blueprint "thm:gramianInf-similarity"
  (title := "The controllability Gramian under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$, and
    $P \in \mathbb{R}^{n\times n}$ invertible. Then the infinite-horizon controllability
    Gramians (\cref{def:gramianInf}) satisfy
    \[
    W_{c,\infty}(P^{-1}AP,\, P^{-1}B) = P^{-1}\,W_{c,\infty}(A, B)\,P^{-\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.4.
  -/)
  (proof := /-- Write $\hat A = P^{-1}AP$, $\hat B = P^{-1}B$ and $W_c = W_{c,\infty}(A, B)$.
    Multiplying $AW_c + W_cA^{\mathsf{T}} = -BB^{\mathsf{T}}$ on the left by $P^{-1}$ and on the
    right by $P^{-\mathsf{T}}$ gives
    $\hat A(P^{-1}W_cP^{-\mathsf{T}}) + (P^{-1}W_cP^{-\mathsf{T}})\hat A^{\mathsf{T}}
    = -\hat B\hat B^{\mathsf{T}}$. Since $\hat A$ is Hurwitz (it has the eigenvalues of $A$),
    \cref{thm:eq-gramianInf-of-lyapunov} identifies $P^{-1}W_cP^{-\mathsf{T}}$ with
    $W_{c,\infty}(\hat A, \hat B)$. -/)]
theorem gramianInf_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    gramianInf (P⁻¹ * A * P) (P⁻¹ * B) = P⁻¹ * gramianInf A B * (P⁻¹)ᵀ :=
  (gramians_transform A B (0 : Matrix (Fin 0) (Fin n) ℝ) hA P hP).1

-- The observability Gramian under a change of coordinates
/-- For `A` Hurwitz and `x = Pz`, the infinite-horizon observability Gramian of `(P⁻¹AP, CP)` is
`Ŵ_o = PᵀW_oP`. The finite-horizon version is `obsGramian_similarity`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.4. -/
@[blueprint "thm:obsGramianInf-similarity"
  (title := "The observability Gramian under a change of coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $C \in \mathbb{R}^{p\times n}$, and
    $P \in \mathbb{R}^{n\times n}$ invertible. Then the infinite-horizon observability
    Gramians (\cref{def:obsGramianInf}) satisfy
    \[
    W_{o,\infty}(P^{-1}AP,\, CP) = P^{\mathsf{T}}\,W_{o,\infty}(A, C)\,P .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.4.
  -/)
  (proof := /-- Write $\hat A = P^{-1}AP$, $\hat C = CP$ and $W_o = W_{o,\infty}(A, C)$.
    Multiplying $A^{\mathsf{T}}W_o + W_oA = -C^{\mathsf{T}}C$ on the left by $P^{\mathsf{T}}$ and
    on the right by $P$ gives
    $\hat A^{\mathsf{T}}(P^{\mathsf{T}}W_oP) + (P^{\mathsf{T}}W_oP)\hat A
    = -\hat C^{\mathsf{T}}\hat C$. Since $\hat A$ is Hurwitz (it has the eigenvalues of $A$),
    \cref{thm:eq-obsGramianInf-of-lyapunov} identifies $P^{\mathsf{T}}W_oP$ with
    $W_{o,\infty}(\hat A, \hat C)$. -/)]
theorem obsGramianInf_similarity (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    obsGramianInf (P⁻¹ * A * P) (C * P) = Pᵀ * obsGramianInf A C * P :=
  (gramians_transform A (0 : Matrix (Fin n) (Fin 0) ℝ) C hA P hP).2.1

-- The Gramian product transforms by similarity
/-- For `A` Hurwitz and `x = Pz`, the product of the infinite-horizon Gramians transforms by
similarity: `Ŵ_cŴ_o = P⁻¹W_cW_oP`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.4. -/
@[blueprint "thm:gramianInf-mul-obsGramianInf-similarity"
  (title := "The Gramian product transforms by similarity")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, and $P \in \mathbb{R}^{n\times n}$ invertible. With
    $W_c = W_{c,\infty}(A, B)$, $W_o = W_{o,\infty}(A, C)$ (\cref{def:gramianInf},
    \cref{def:obsGramianInf}) and $\hat W_c$, $\hat W_o$ the Gramians of
    $(P^{-1}AP, P^{-1}B, CP)$,
    \[
    \hat W_c\hat W_o = P^{-1}\,W_cW_o\,P .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.4.
  -/)
  (proof := /-- By \cref{thm:gramianInf-similarity} and \cref{thm:obsGramianInf-similarity},
    $\hat W_c\hat W_o = P^{-1}W_cP^{-\mathsf{T}}P^{\mathsf{T}}W_oP = P^{-1}W_cW_oP$. -/)]
theorem gramianInf_mul_obsGramianInf_similarity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    gramianInf (P⁻¹ * A * P) (P⁻¹ * B) * obsGramianInf (P⁻¹ * A * P) (C * P) =
      P⁻¹ * (gramianInf A B * obsGramianInf A C) * P :=
  (gramians_transform A B C hA P hP).2.2.1

-- The eigenvalues of the Gramian product do not depend on coordinates
/-- For `A` Hurwitz and `x = Pz`, the Gramian products `Ŵ_cŴ_o` and `W_cW_o` have the same
characteristic polynomial: their eigenvalues, with multiplicities, do not depend on the
coordinates.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.4. -/
@[blueprint "thm:charpoly-gramianInf-mul-obsGramianInf-similarity"
  (title := "The eigenvalues of the Gramian product do not depend on coordinates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, and $P \in \mathbb{R}^{n\times n}$ invertible. With
    $W_c = W_{c,\infty}(A, B)$, $W_o = W_{o,\infty}(A, C)$ (\cref{def:gramianInf},
    \cref{def:obsGramianInf}) and $\hat W_c$, $\hat W_o$ the Gramians of
    $(P^{-1}AP, P^{-1}B, CP)$,
    \[
    \det(sI - \hat W_c\hat W_o) = \det(sI - W_cW_o) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.4.
  -/)
  (proof := /-- By \cref{thm:gramianInf-mul-obsGramianInf-similarity}
    $\hat W_c\hat W_o = P^{-1}(W_cW_o)P$, and similar matrices have the same characteristic
    polynomial. -/)]
theorem charpoly_gramianInf_mul_obsGramianInf_similarity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (gramianInf (P⁻¹ * A * P) (P⁻¹ * B) * obsGramianInf (P⁻¹ * A * P) (C * P)).charpoly =
      (gramianInf A B * obsGramianInf A C).charpoly :=
  (gramians_transform A B C hA P hP).2.2.2

-- XY and YX have the same eigenvalues
/-- For real `X, Y ∈ ℝ^{n×n}`, `XY` and `YX` have the same complex eigenvalues:
`σ(XY) = σ(YX)`, spectra taken over `ℂ`. The equality of characteristic polynomials is Mathlib's
`Matrix.charpoly_mul_comm`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 16.2. -/
@[blueprint "thm:spectrum-complexify-mul-comm"
  (title := "XY and YX have the same eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- For $X, Y \in \mathbb{R}^{n\times n}$, the products $XY$ and $YX$ have the
    same complex eigenvalues: $\sigma(XY) = \sigma(YX)$, the spectra of their complexifications
    (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~16.2.
  -/)
  (proof := /-- Complexification is multiplicative, so the complexifications of $XY$ and $YX$
    are $X_{\mathbb C}Y_{\mathbb C}$ and $Y_{\mathbb C}X_{\mathbb C}$, which have the same
    characteristic polynomial, $\det(sI - XY) = \det(sI - YX)$ (block elimination on
    $\left[\begin{smallmatrix} sI & X \\ Y & I \end{smallmatrix}\right]$). The spectrum is the
    set of roots of the characteristic polynomial. -/)]
theorem spectrum_complexify_mul_comm (X Y : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (complexify (X * Y)) = spectrum ℂ (complexify (Y * X)) :=
  (xy_yx_charpoly X Y).2.1

-- XY and YX have the same algebraic multiplicities
/-- For real `X, Y ∈ ℝ^{n×n}`, every complex `μ` has the same algebraic multiplicity
(`algMult`) as an eigenvalue of `XY` and of `YX`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 16.2. -/
@[blueprint "thm:algMult-complexify-mul-comm"
  (title := "XY and YX have the same algebraic multiplicities")
  (latexEnv := "lemma")
  (statement := /-- Let $X, Y \in \mathbb{R}^{n\times n}$ and $\mu \in \mathbb{C}$. The
    algebraic multiplicity of $\mu$ (\cref{def:algMult}) as an eigenvalue of the
    complexification of $XY$ equals its algebraic multiplicity as an eigenvalue of the
    complexification of $YX$ (\cref{def:matrix-complexify}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~16.2.
  -/)
  (proof := /-- The two complexifications are $X_{\mathbb C}Y_{\mathbb C}$ and
    $Y_{\mathbb C}X_{\mathbb C}$, which have the same characteristic polynomial; the algebraic
    multiplicity is the multiplicity of $\mu$ as a root of it. -/)]
theorem algMult_complexify_mul_comm (X Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) :
    algMult (complexify (X * Y)) μ = algMult (complexify (Y * X)) μ :=
  (xy_yx_charpoly X Y).2.2 μ

-- The Gramian product and the symmetric product have the same eigenvalues
/-- For `A` Hurwitz and a positive semidefinite square root `S` of `W_c` (`S ⪰ 0`, `S² = W_c`),
`W_cW_o` and `SW_oS` have the same characteristic polynomial.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.5. -/
@[blueprint "thm:charpoly-gramianInf-mul-obsGramianInf-eq-of-mul-self-eq"
  (title := "The Gramian product and its symmetric form have the same eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W_c = W_{c,\infty}(A, B)$ and $W_o = W_{o,\infty}(A, C)$
    (\cref{def:gramianInf}, \cref{def:obsGramianInf}). If $S \in \mathbb{R}^{n\times n}$ is
    positive semidefinite with $S^2 = W_c$, then
    \[
    \det(sI - W_cW_o) = \det(sI - SW_oS) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.5.
  -/)
  (proof := /-- $W_cW_o = S(SW_o)$, and $XY$ and $YX$ have the same characteristic polynomial
    (Lemma~16.2), so $W_cW_o$ has that of $(SW_o)S$. -/)]
theorem charpoly_gramianInf_mul_obsGramianInf_eq_of_mul_self_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hS2 : S * S = gramianInf A B) :
    (gramianInf A B * obsGramianInf A C).charpoly = (S * obsGramianInf A C * S).charpoly :=
  (gramian_product_eigs A B C hA S hS hS2).1

-- The symmetric form of the Gramian product is positive semidefinite
/-- For `A` Hurwitz and a positive semidefinite square root `S` of `W_c`, `SW_oS` is positive
semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.5. -/
@[blueprint "thm:posSemidef-mul-obsGramianInf-mul"
  (title := "The symmetric form of the Gramian product is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W_c = W_{c,\infty}(A, B)$ and $W_o = W_{o,\infty}(A, C)$
    (\cref{def:gramianInf}, \cref{def:obsGramianInf}). If $S \in \mathbb{R}^{n\times n}$ is
    positive semidefinite with $S^2 = W_c$, then $SW_oS$ is positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.5.
  -/)
  (proof := /-- $W_o$ is positive semidefinite (\cref{thm:obsGramianInf-posSemidef}) and $S$ is
    symmetric, so $SW_oS$ is symmetric and
    $x^{\mathsf{T}}SW_oSx = (Sx)^{\mathsf{T}}W_o(Sx) \ge 0$. -/)]
theorem posSemidef_mul_obsGramianInf_mul (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hS2 : S * S = gramianInf A B) :
    (S * obsGramianInf A C * S).PosSemidef :=
  (gramian_product_eigs A B C hA S hS hS2).2.1

-- The eigenvalues of the Gramian product are real and nonnegative
/-- For `A` Hurwitz, every eigenvalue `μ` of `W_cW_o` (over `ℂ`) is real and nonnegative:
`Im μ = 0` and `Re μ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.5. -/
@[blueprint "thm:spectrum-gramianInf-mul-obsGramianInf-real-nonneg"
  (title := "The eigenvalues of the Gramian product are real and nonnegative")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $W_c = W_{c,\infty}(A, B)$,
    $W_o = W_{o,\infty}(A, C)$ (\cref{def:gramianInf}, \cref{def:obsGramianInf}). Every
    eigenvalue $\mu$ of $W_cW_o$ (an element of the spectrum of its complexification,
    \cref{def:matrix-complexify}) satisfies $\operatorname{Im}\mu = 0$ and
    $\operatorname{Re}\mu \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.5.
  -/)
  (proof := /-- $W_c$ is positive semidefinite (\cref{thm:gramianInf-posSemidef}); let $S$ be its
    positive semidefinite square root. By
    \cref{thm:charpoly-gramianInf-mul-obsGramianInf-eq-of-mul-self-eq} $W_cW_o$ has the
    eigenvalues of $SW_oS$, which is symmetric positive semidefinite
    (\cref{thm:posSemidef-mul-obsGramianInf-mul}), so its eigenvalues are real and
    nonnegative. -/)]
theorem spectrum_gramianInf_mul_obsGramianInf_real_nonneg (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∀ μ ∈ spectrum ℂ (complexify (gramianInf A B * obsGramianInf A C)),
      μ.im = 0 ∧ 0 ≤ μ.re := by
  obtain ⟨S, hS, hS2⟩ := exists_psd_sqrt (gramianInf_posSemidef A B hA)
  exact (gramian_product_eigs A B C hA S hS hS2).2.2.1

-- The number of nonzero eigenvalues of the Gramian product is n₁
/-- For `A` Hurwitz, the number of nonzero eigenvalues of `W_cW_o`, counted with algebraic
multiplicity (`n` minus the multiplicity of `0`), is `n₁ = dim Z₁`, the dimension of the
controllable and observable part (`kalZ A B C 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.5. -/
@[blueprint "thm:sub-algMult-zero-gramianInf-mul-obsGramianInf"
  (title := "The number of nonzero eigenvalues of the Gramian product")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $W_c = W_{c,\infty}(A, B)$,
    $W_o = W_{o,\infty}(A, C)$ (\cref{def:gramianInf}, \cref{def:obsGramianInf}), let $m_0$ be
    the algebraic multiplicity of $0$ as an eigenvalue of $W_cW_o$ (\cref{def:algMult}), and let
    $Z_1$ be the first Kalman subspace of $(A, B, C)$ (\cref{def:kalZ}). Then
    \[
    n - m_0 = \dim Z_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.5.
  -/)
  (proof := /-- With $S$ the positive semidefinite square root of $W_c$, $W_cW_o$ has the
    eigenvalues of the symmetric positive semidefinite $SW_oS$
    (\cref{thm:charpoly-gramianInf-mul-obsGramianInf-eq-of-mul-self-eq}), so $n - m_0$ is the
    number of its nonzero eigenvalues, its rank, which is
    $\operatorname{rank}(W_o^{1/2}S)$. A positive semidefinite matrix and its square root have the
    same range and null space; $\mathcal{R}(W_c) = \mathcal{R}(\mathcal{C})$ is the reachable
    subspace $\mathcal{V}_{\mathrm r}$ and $\mathcal{N}(W_o) = \mathcal{N}(\mathcal{O})$ is the
    unobservable subspace $\mathcal{V}_{\mathrm{uo}}$. By rank--nullity for $W_o^{1/2}$ restricted
    to $\mathcal{V}_{\mathrm r}$ the rank is
    $\dim\mathcal{V}_{\mathrm r} - \dim(\mathcal{V}_{\mathrm r} \cap \mathcal{V}_{\mathrm{uo}})
    = (n_1 + n_2) - n_2 = n_1$ (\cref{thm:finrank-kalZ-zero}). -/)]
theorem sub_algMult_zero_gramianInf_mul_obsGramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    n - algMult (gramianInf A B * obsGramianInf A C) 0 = Module.finrank ℝ (kalZ A B C 0) := by
  obtain ⟨S, hS, hS2⟩ := exists_psd_sqrt (gramianInf_posSemidef A B hA)
  exact (gramian_product_eigs A B C hA S hS hS2).2.2.2.1

-- All eigenvalues of the Gramian product are positive iff the realization is minimal
/-- For `A` Hurwitz, all eigenvalues of `W_cW_o` are positive iff `(A, B, C)` is a minimal
realization of its own impulse response `t ↦ Ce^{At}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 16.5. -/
@[blueprint "thm:forall-re-pos-spectrum-gramianInf-mul-obsGramianInf-iff"
  (title := "The Gramian product is nonsingular iff the realization is minimal")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $W_c = W_{c,\infty}(A, B)$,
    $W_o = W_{o,\infty}(A, C)$ (\cref{def:gramianInf}, \cref{def:obsGramianInf}). Every
    eigenvalue $\mu$ of $W_cW_o$ (\cref{def:matrix-complexify}) has $\operatorname{Re}\mu > 0$ if
    and only if $(A, B, C)$ is a minimal realization (\cref{def:isMinimalRealization}) of
    $t \mapsto Ce^{At}B$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~16.5.
  -/)
  (proof := /-- The eigenvalues are real and nonnegative
    (\cref{thm:spectrum-gramianInf-mul-obsGramianInf-real-nonneg}), so all are positive if and
    only if $0$ is not one, that is, by
    \cref{thm:sub-algMult-zero-gramianInf-mul-obsGramianInf}, if and only if $\dim Z_1 = n$.
    That holds if and only if $(A, B)$ is controllable and $(A, C)$ is observable
    (Theorem~15.3), which by Theorem~16.2(ii) is minimality. -/)]
theorem forall_re_pos_spectrum_gramianInf_mul_obsGramianInf_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    (∀ μ ∈ spectrum ℂ (complexify (gramianInf A B * obsGramianInf A C)), 0 < μ.re) ↔
      IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B) := by
  obtain ⟨S, hS, hS2⟩ := exists_psd_sqrt (gramianInf_posSemidef A B hA)
  exact (gramian_product_eigs A B C hA S hS hS2).2.2.2.2

end PartsC

end PartsC

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of

section PartsD

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 16 results, one theorem per part (the Hankel operator and balanced truncation)

Each theorem below is one part of one of George's results above (the Hankel operator,
Theorem 16.5; the balancing transformation, Theorem 16.6; balanced truncation, Theorem 16.7; the
error bounds, Theorem 16.8), stated as he states it and proved from it. Parts that are the
unfolding of a definition (`IsBalanced`; the two Gramian equations of Theorem 16.6, which are
the last two clauses of `IsBalanced`), parts that ControlLib already states (`continuous_obsOp`),
and parts that George's helpers already state in the same or greater generality
(`pastInput_pastReachAdj`, `pastReachOp_dot`, `pastReachOp_pastReachAdj`, `integral_obsOp_dot`,
`obsInfAdj_obsOp`, `obsOp_pastReachOp_eq_integral`) get no theorem here. `A₁₁` Hurwitz
(Theorem 16.7 (ii)) is `truncation_hurwitz`, a single statement.

Conventions: the Hankel singular values `σ₁ ≥ ⋯ ≥ σₙ` of the book are `σ 0, …, σ (n - 1)`. The
truncation of order `r` keeps the first `r` coordinates (`Fin.castLE`): `A₁₁`, `B₁`, `C₁` are the
leading `r × r` block of `A`, the first `r` rows of `B` and the first `r` columns of `C`, and
`Σ₁ = diag(σ₁, …, σ_r)`. The book's gap `σ_r > σ_{r+1}` is `σ r < σ (r - 1)`. -/

/-! ### The Hankel operator (Theorem 16.5) -/

-- The observability operator has finite output energy
/-- If `A` is Hurwitz, the output `𝓛_{o,∞} x = (t ↦ Ce^{At}x)` of the observability operator
(`obsOp`) has finite energy on `(0, ∞)`: it is square integrable there. That it is continuous is
`continuous_obsOp`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:memLp-obsOp"
  (title := "The observability operator maps into the finite-energy outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}) and $C \in \mathbb{R}^{p\times n}$. For every
    $x \in \mathbb{R}^n$ the output $\mathcal L_{o,\infty}x$, $t \mapsto Ce^{At}x$
    (\cref{def:obsOp}), has finite energy on $(0, \infty)$:
    \[
    \int_0^\infty \lVert Ce^{At}x\rVert_2^2\,dt < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- The signal is continuous, and its energy is
    $\int_0^\infty x^{\mathsf T} e^{A^{\mathsf T} t}C^{\mathsf T} Ce^{At}x\,dt
    = x^{\mathsf T} W_o x$, finite because the integral defining the infinite-horizon
    observability Gramian $W_o$ (\cref{def:obsGramianInf}) converges for $A$ Hurwitz
    (Theorem~14.4). -/)]
theorem memLp_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0)) :=
  (continuousOn_and_memLp_obsOp A C hA x).2

-- The eigenspaces of Γ*Γ for nonzero eigenvalues are finite-dimensional
/-- If `A` is Hurwitz, let `Γ = 𝓛_{o,∞}𝓛_{r,∞}` be the Hankel operator (`obsOp`, `pastReachOp`)
and `Γ^*Γ = 𝓛_{r,∞}^*𝓛_{o,∞}^*Γ` (`pastReachAdj`, `obsInfAdj`). For every real `μ ≠ 0`, the
span of the finite-energy past inputs `u` (`PastInput`) with `Γ^*Γu = μu` is finite-dimensional.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:finiteDimensional-span-hankel-eigenvectors"
  (title := "The Hankel operator has finite-dimensional nonzero eigenspaces")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$. Let $\Gamma = \mathcal L_{o,\infty}\mathcal L_{r,\infty}$
    be the Hankel operator, with $\mathcal L_{r,\infty}$ the past reachability operator
    (\cref{def:pastReachOp}) and $\mathcal L_{o,\infty}$ the observability operator
    (\cref{def:obsOp}), and let
    $\Gamma^*\Gamma = \mathcal L_{r,\infty}^*\mathcal L_{o,\infty}^*\Gamma$
    (\cref{def:pastReachAdj}, \cref{def:obsInfAdj}). For every real $\mu \ne 0$, the span of
    the finite-energy past inputs $u$ (\cref{def:pastInput}) with $\Gamma^*\Gamma u = \mu u$ is
    finite-dimensional.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- Let $E = \mathcal N(W_cW_o - \mu I) \subseteq \mathbb{R}^n$. The linear map
    $v \mapsto \mathcal L_{r,\infty}^*W_ov$ carries $E$ onto the span: an eigenvector $u$ is the
    image of $\mu^{-1}\mathcal L_{r,\infty}u \in E$, using
    $\mathcal L_{o,\infty}^*\mathcal L_{o,\infty} = W_o$ and
    $\mathcal L_{r,\infty}\mathcal L_{r,\infty}^* = W_c$
    (\cref{thm:obsInfAdj-obsOp}, \cref{thm:pastReachOp-pastReachAdj}), and conversely the image
    of each $v \in E$ is an eigenvector. So the span is the image of the finite-dimensional
    space $E$. -/)]
theorem finiteDimensional_span_hankel_eigenvectors (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (μ : ℝ) (hμ : μ ≠ 0) :
    let Γ : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun u => obsOp A C (pastReachOp A B u)
    let ΓsΓ : (ℝ → Fin m → ℝ) → ℝ → Fin m → ℝ :=
      fun u => pastReachAdj A B (obsInfAdj A C (Γ u))
    FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) :=
  ((hankel_operator A B C hA).2.2.2.2.2.2.2 μ hμ).1

-- The singular values of the Hankel operator are the Hankel singular values
/-- If `A` is Hurwitz, with `Γ` and `Γ^*Γ` as in `finiteDimensional_span_hankel_eigenvectors`:
for every real `μ ≠ 0`, the dimension of the span of the finite-energy past inputs `u` with
`Γ^*Γu = μu` equals the multiplicity of `μ` as a root of the characteristic polynomial of
`W_cW_o` (`0` when `μ` is not an eigenvalue). So the nonzero eigenvalues of `Γ^*Γ`, with
multiplicity, are those of `W_cW_o`: the singular values of the Hankel operator are the Hankel
singular values.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.5. -/
@[blueprint "thm:finrank-span-hankel-eigenvectors-eq-rootMultiplicity"
  (title := "The singular values of the Hankel operator")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, with infinite-horizon Gramians $W_c$ and $W_o$
    (\cref{def:gramianInf}, \cref{def:obsGramianInf}). Let
    $\Gamma = \mathcal L_{o,\infty}\mathcal L_{r,\infty}$ be the Hankel operator
    (\cref{def:pastReachOp}, \cref{def:obsOp}) and
    $\Gamma^*\Gamma = \mathcal L_{r,\infty}^*\mathcal L_{o,\infty}^*\Gamma$
    (\cref{def:pastReachAdj}, \cref{def:obsInfAdj}). For every real $\mu \ne 0$, the dimension
    of the span of the finite-energy past inputs $u$ (\cref{def:pastInput}) with
    $\Gamma^*\Gamma u = \mu u$ equals the multiplicity of $\mu$ as a root of
    $\det(sI - W_cW_o)$. Hence the nonzero eigenvalues of $\Gamma^*\Gamma$, with multiplicity,
    are the nonzero eigenvalues of $W_cW_o$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.5.
  -/)
  (proof := /-- The maps $v \mapsto \mathcal L_{r,\infty}^*W_ov$ and
    $u \mapsto W_o\mathcal L_{r,\infty}u$ carry $\mathcal N(W_cW_o - \mu I)$ onto the span and
    back, with composites multiplication by $\mu \ne 0$
    (\cref{thm:finiteDimensional-span-hankel-eigenvectors}); so the span has dimension
    $\dim\mathcal N(W_cW_o - \mu I)$. Write $W_c = S^2$ with $S \succeq 0$. Then $W_cW_o$ and
    the symmetric matrix $SW_oS$ have the same characteristic polynomial, and
    $\mathcal N(S \cdot SW_o - \mu I)$ and $\mathcal N(SW_o \cdot S - \mu I)$ have the same
    dimension for $\mu \ne 0$. For the symmetric matrix $SW_oS$ the dimension of the eigenspace
    is the multiplicity of $\mu$ as a root of its characteristic polynomial. -/)]
theorem finrank_span_hankel_eigenvectors_eq_rootMultiplicity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (μ : ℝ) (hμ : μ ≠ 0) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Γ : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun u => obsOp A C (pastReachOp A B u)
    let ΓsΓ : (ℝ → Fin m → ℝ) → ℝ → Fin m → ℝ :=
      fun u => pastReachAdj A B (obsInfAdj A C (Γ u))
    Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) =
      (Wc * Wo).charpoly.rootMultiplicity μ :=
  ((hankel_operator A B C hA).2.2.2.2.2.2.2 μ hμ).2

/-! ### The balancing transformation (Theorem 16.6) -/

-- A minimal Hurwitz realization has a positive definite controllability Gramian
/-- If `(A, B, C)` is a minimal realization of its own impulse response `Ce^{At}B`
(`IsMinimalRealization`) and `A` is Hurwitz, then the infinite-horizon controllability Gramian
`W_c` (`gramianInf`) is positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.6. -/
@[blueprint "thm:gramianInf-posDef-of-isMinimalRealization"
  (title := "A minimal realization has a positive definite controllability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a minimal realization of
    $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}). Then the infinite-horizon
    controllability Gramian is positive definite: $W_c \succ 0$ (\cref{def:gramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.6.
  -/)
  (proof := /-- A minimal realization is controllable (Theorem~16.2), and for $A$ Hurwitz,
    $W_c \succ 0$ if and only if $(A, B)$ is controllable
    (\cref{thm:gramianInf-posDef-iff-controllableOn}). -/)]
theorem gramianInf_posDef_of_isMinimalRealization (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) :
    (gramianInf A B).PosDef := by
  obtain ⟨hctrl, -⟩ := (minimal_iff _ A B C fun _ _ => rfl).1 hmin
  exact (gramianInf_spec A B hA).2.2.2.2 hctrl

-- A minimal Hurwitz realization has a positive definite observability Gramian
/-- If `(A, B, C)` is a minimal realization of its own impulse response `Ce^{At}B`
(`IsMinimalRealization`) and `A` is Hurwitz, then the infinite-horizon observability Gramian
`W_o` (`obsGramianInf`) is positive definite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.6. -/
@[blueprint "thm:obsGramianInf-posDef-of-isMinimalRealization"
  (title := "A minimal realization has a positive definite observability Gramian")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a minimal realization of
    $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}). Then the infinite-horizon
    observability Gramian is positive definite: $W_o \succ 0$ (\cref{def:obsGramianInf}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.6.
  -/)
  (proof := /-- A minimal realization is observable (Theorem~16.2). By duality $(A^{\mathsf T},
    C^{\mathsf T})$ is controllable, and $W_o$ is the infinite-horizon controllability Gramian
    of $(A^{\mathsf T}, C^{\mathsf T})$ with $A^{\mathsf T}$ Hurwitz, so it is positive definite
    (\cref{thm:gramianInf-posDef-iff-controllableOn}). -/)]
theorem obsGramianInf_posDef_of_isMinimalRealization (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B)) :
    (obsGramianInf A C).PosDef := by
  obtain ⟨-, hobs⟩ := (minimal_iff _ A B C fun _ _ => rfl).1 hmin
  rw [obsGramianInf_eq_gramianInf]
  exact (gramianInf_spec _ _ (isHurwitz_transpose A hA)).2.2.2.2
    fun t ht => ((duality A C).2.2.2 t ht).1 (hobs t ht)

-- The balancing transformation is invertible
/-- Let `(A, B, C)` be a minimal realization of `Ce^{At}B` with `A` Hurwitz, let `W_c = RᵀR`,
and let `RW_oRᵀ = UΣ²Uᵀ` with `UᵀU = I` and `Σ = diag(σ₁, …, σₙ)`, `σ₁ ≥ ⋯ ≥ σₙ > 0`. Then
`T = RᵀUΣ^{-1/2}` is invertible.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.6. -/
@[blueprint "thm:isUnit-det-balancingTransform"
  (title := "The balancing transformation is invertible")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a minimal realization of
    $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}). Let $R \in \mathbb{R}^{n\times n}$
    with $W_c = R^{\mathsf T} R$ (\cref{def:gramianInf}), let $U \in \mathbb{R}^{n\times n}$ with
    $U^{\mathsf T} U = I$, and let $\sigma_1 \ge \dots \ge \sigma_n > 0$ with
    \[
    RW_oR^{\mathsf T} = U\Sigma^2U^{\mathsf T}, \qquad
    \Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)
    \]
    (\cref{def:obsGramianInf}). Then $T = R^{\mathsf T} U\Sigma^{-1/2}$ is invertible.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.6.
  -/)
  (proof := /-- $\det R \ne 0$, since $(\det R)^2 = \det W_c > 0$
    (\cref{thm:gramianInf-posDef-of-isMinimalRealization}); $\det U \ne 0$, since
    $(\det U)^2 = \det(U^{\mathsf T} U) = 1$; and $\Sigma^{-1/2}$ is diagonal with nonzero
    entries $1/\sqrt{\sigma_i}$. So $\det T$ is a product of nonzero factors. -/)]
theorem isUnit_det_balancingTransform (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    let T := Rᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i))
    IsUnit T.det :=
  (balancing A B C hA hmin R hR U hU σ hσ hσpos hspec).2.2.1

-- The balancing transformation balances the realization
/-- In the setting of `isUnit_det_balancingTransform`, the realization `(T⁻¹AT, T⁻¹B, CT)` is
balanced with Gramians `Σ` (`IsBalanced`): `Ŵ_c = Ŵ_o = Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.6. -/
@[blueprint "thm:isBalanced-balancingTransform"
  (title := "Balancing transformation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a minimal realization of
    $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}). Let $R \in \mathbb{R}^{n\times n}$
    with $W_c = R^{\mathsf T} R$ (\cref{def:gramianInf}), let $U \in \mathbb{R}^{n\times n}$ with
    $U^{\mathsf T} U = I$, and let $\sigma_1 \ge \dots \ge \sigma_n > 0$ with
    $RW_oR^{\mathsf T} = U\Sigma^2U^{\mathsf T}$, where
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:obsGramianInf}). Let
    $T = R^{\mathsf T} U\Sigma^{-1/2}$. Then $(T^{-1}AT, T^{-1}B, CT)$ is balanced with Gramians
    $\hat W_c = \hat W_o = \Sigma$ (\cref{def:isBalanced}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.6.
  -/)
  (proof := /-- $T$ is invertible (\cref{thm:isUnit-det-balancingTransform}), so
    $T^{-1}AT$ is Hurwitz. By Proposition~16.4,
    \[
    \hat W_c = T^{-1}W_cT^{-\mathsf T}, \qquad \hat W_o = T^{\mathsf T} W_oT .
    \]
    Now $T\Sigma T^{\mathsf T} = R^{\mathsf T} U\Sigma^{-1/2}\Sigma\Sigma^{-1/2}U^{\mathsf T} R
    = R^{\mathsf T} R = W_c$, using $UU^{\mathsf T} = I$, so $\hat W_c = \Sigma$; and
    $T^{\mathsf T} W_oT = \Sigma^{-1/2}U^{\mathsf T}(RW_oR^{\mathsf T})U\Sigma^{-1/2}
    = \Sigma^{-1/2}\Sigma^2\Sigma^{-1/2} = \Sigma$. -/)]
theorem isBalanced_balancingTransform (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    let T := Rᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i))
    IsBalanced (T⁻¹ * A * T) (T⁻¹ * B) (C * T) σ :=
  (balancing A B C hA hmin R hR U hU σ hσ hσpos hspec).2.2.2.1

-- The balanced Gramian lists the Hankel singular values
/-- In the setting of `isUnit_det_balancingTransform`, the `σᵢ` are the Hankel singular values
of `(A, B, C)` (`IsHSV`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.6. -/
@[blueprint "thm:isHSV-of-balancingTransform"
  (title := "The balanced Gramian lists the Hankel singular values")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz
    (\cref{def:stability-isHurwitz}), $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, and let $(A, B, C)$ be a minimal realization of
    $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}). Let $R \in \mathbb{R}^{n\times n}$
    with $W_c = R^{\mathsf T} R$ (\cref{def:gramianInf}), let $U \in \mathbb{R}^{n\times n}$ with
    $U^{\mathsf T} U = I$, and let $\sigma_1 \ge \dots \ge \sigma_n > 0$ with
    $RW_oR^{\mathsf T} = U\Sigma^2U^{\mathsf T}$, where
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:obsGramianInf}). Then
    $\sigma_1, \dots, \sigma_n$ are the Hankel singular values of $(A, B, C)$
    (\cref{def:isHSV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.6.
  -/)
  (proof := /-- With $T = R^{\mathsf T} U\Sigma^{-1/2}$, the realization
    $(T^{-1}AT, T^{-1}B, CT)$ has $\hat W_c = \hat W_o = \Sigma$
    (\cref{thm:isBalanced-balancingTransform}), so $\hat W_c\hat W_o = \Sigma^2$ has
    characteristic polynomial $\prod_i (s - \sigma_i^2)$. By Proposition~16.4 this is also the
    characteristic polynomial of $W_cW_o$. -/)]
theorem isHSV_of_balancingTransform (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    IsHSV A B C σ :=
  (balancing A B C hA hmin R hR U hU σ hσ hσpos hspec).2.2.2.2.2.2

/-! ### Balanced truncation (Theorem 16.7) -/

-- Balanced truncation: the controllability Lyapunov equation
/-- Let `(A, B, C)` be balanced with Gramian `Σ = diag σ` (`IsBalanced`) and a minimal
realization of `Ce^{At}B`, and let `0 < r < n` with `σ_r > σ_{r+1}`. The truncated model
`(A₁₁, B₁, C₁)` (the first `r` coordinates) satisfies `A₁₁Σ₁ + Σ₁A₁₁ᵀ = -B₁B₁ᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:lyapunov-ctrb-truncation"
  (title := "Balanced truncation: the controllability Lyapunov equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$, $B_1$ the first $r$ rows of $B$, and
    $\Sigma_1 = \operatorname{Diag}(\sigma_1, \dots, \sigma_r)$. Then
    \[
    A_{11}\Sigma_1 + \Sigma_1A_{11}^{\mathsf T} = -B_1B_1^{\mathsf T} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $A$ is Hurwitz and $W_c = \Sigma$, so $A\Sigma + \Sigma A^{\mathsf T}
    = -BB^{\mathsf T}$ (Theorem~13.4). Since $\Sigma$ is diagonal, the leading $r\times r$
    block of this equation is the displayed one. -/)]
theorem lyapunov_ctrb_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let S₁ := diagonal (σ ∘ ι)
    A₁₁ * S₁ + S₁ * A₁₁ᵀ = -(B₁ * B₁ᵀ) :=
  (truncation_lyapunov A B C σ hbal hmin r hr0 hrn hgap).1

-- Balanced truncation: the observability Lyapunov equation
/-- In the setting of `lyapunov_ctrb_truncation`, with `C₁` the first `r` columns of `C`:
`A₁₁ᵀΣ₁ + Σ₁A₁₁ = -C₁ᵀC₁`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:lyapunov-obs-truncation"
  (title := "Balanced truncation: the observability Lyapunov equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$, $C_1$ the first $r$ columns of $C$, and
    $\Sigma_1 = \operatorname{Diag}(\sigma_1, \dots, \sigma_r)$. Then
    \[
    A_{11}^{\mathsf T}\Sigma_1 + \Sigma_1A_{11} = -C_1^{\mathsf T} C_1 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $A$ is Hurwitz and $W_o = \Sigma$, so $A^{\mathsf T}\Sigma + \Sigma A
    = -C^{\mathsf T} C$ (Theorem~14.4). Since $\Sigma$ is diagonal, the leading $r\times r$
    block of this equation is the displayed one. -/)]
theorem lyapunov_obs_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let C₁ := C.submatrix id ι
    let S₁ := diagonal (σ ∘ ι)
    A₁₁ᵀ * S₁ + S₁ * A₁₁ = -(C₁ᵀ * C₁) :=
  (truncation_lyapunov A B C σ hbal hmin r hr0 hrn hgap).2

-- Balanced truncation: the truncated model is controllable
/-- In the setting of `lyapunov_ctrb_truncation`, the pair `(A₁₁, B₁)` is controllable on
`[0, T]` for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:controllableOn-truncation"
  (title := "Balanced truncation: the truncated model is controllable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$ and $B_1$ the first $r$ rows of $B$. Then $(A_{11}, B_1)$ is
    controllable on $[0, T]$ for every $T > 0$ (\cref{def:controllableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $A_{11}$ is Hurwitz (\cref{thm:truncation-hurwitz}), so the solution
    $\Sigma_1$ of the Lyapunov equation of \cref{thm:lyapunov-ctrb-truncation} is the
    infinite-horizon controllability Gramian of $(A_{11}, B_1)$
    (\cref{thm:eq-gramianInf-of-lyapunov}). It is positive definite: $\sigma_i \ge \sigma_r >
    \sigma_{r+1} \ge 0$ for $i \le r$. Hence $(A_{11}, B_1)$ is controllable
    (\cref{thm:gramianInf-posDef-iff-controllableOn}). -/)]
theorem controllableOn_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T :=
  (truncation_minimal A B C σ hbal hmin r hr0 hrn hgap).1

-- Balanced truncation: the truncated model is observable
/-- In the setting of `lyapunov_obs_truncation`, the pair `(A₁₁, C₁)` is observable on `[0, T]`
for every `T > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:observableOn-truncation"
  (title := "Balanced truncation: the truncated model is observable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$ and $C_1$ the first $r$ columns of $C$. Then
    $(A_{11}, C_1)$ is observable on $[0, T]$ for every $T > 0$ (\cref{def:observableOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $A_{11}$ is Hurwitz (\cref{thm:truncation-hurwitz}), so the solution
    $\Sigma_1$ of the Lyapunov equation of \cref{thm:lyapunov-obs-truncation} is the
    infinite-horizon observability Gramian of $(A_{11}, C_1)$
    (\cref{thm:eq-obsGramianInf-of-lyapunov}). It is positive definite, since $\sigma_i \ge
    \sigma_r > \sigma_{r+1} \ge 0$ for $i \le r$; by duality with the controllable case,
    $(A_{11}, C_1)$ is observable. -/)]
theorem observableOn_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let C₁ := C.submatrix id ι
    ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T :=
  (truncation_minimal A B C σ hbal hmin r hr0 hrn hgap).2.1

-- Balanced truncation: the truncated model is minimal
/-- In the setting of `lyapunov_ctrb_truncation`, the truncated model `(A₁₁, B₁, C₁)` is a
minimal realization of its own impulse response `C₁e^{A₁₁t}B₁` (`IsMinimalRealization`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:isMinimalRealization-truncation"
  (title := "Balanced truncation: the truncated model is minimal")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$, $B_1$ the first $r$ rows of $B$ and $C_1$ the first $r$
    columns of $C$. Then $(A_{11}, B_1, C_1)$ is a minimal realization of
    $t \mapsto C_1e^{A_{11}t}B_1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $(A_{11}, B_1)$ is controllable and $(A_{11}, C_1)$ is observable
    (\cref{thm:controllableOn-truncation}, \cref{thm:observableOn-truncation}), and a
    controllable and observable realization is minimal (Theorem~16.2). -/)]
theorem isMinimalRealization_truncation (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    IsMinimalRealization A₁₁ B₁ C₁ (fun t => C₁ * NormedSpace.exp ((t : ℝ) • A₁₁) * B₁) :=
  (truncation_minimal A B C σ hbal hmin r hr0 hrn hgap).2.2.1

-- Balanced truncation: the truncated model is balanced
/-- In the setting of `lyapunov_ctrb_truncation`, the truncated model `(A₁₁, B₁, C₁)` is
balanced with Gramians `Σ₁ = diag(σ₁, …, σ_r)` (`IsBalanced`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:isBalanced-truncation"
  (title := "Balanced truncation: the truncated model is balanced")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$, $B_1$ the first $r$ rows of $B$ and $C_1$ the first $r$
    columns of $C$. Then $(A_{11}, B_1, C_1)$ is balanced with Gramians
    $\Sigma_1 = \operatorname{Diag}(\sigma_1, \dots, \sigma_r)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- $A_{11}$ is Hurwitz (\cref{thm:truncation-hurwitz}), and $\Sigma_1$ solves both
    Lyapunov equations of the truncated model (\cref{thm:lyapunov-ctrb-truncation},
    \cref{thm:lyapunov-obs-truncation}), so by uniqueness
    (\cref{thm:eq-gramianInf-of-lyapunov}, \cref{thm:eq-obsGramianInf-of-lyapunov}) both of its
    Gramians equal $\Sigma_1$. The entries $\sigma_1 \ge \dots \ge \sigma_r$ are nonincreasing
    and positive. -/)]
theorem isBalanced_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    IsBalanced A₁₁ B₁ C₁ (σ ∘ ι) :=
  (truncation_minimal A B C σ hbal hmin r hr0 hrn hgap).2.2.2.1

-- Balanced truncation: the Hankel singular values of the truncated model
/-- In the setting of `lyapunov_ctrb_truncation`, the Hankel singular values of the truncated
model `(A₁₁, B₁, C₁)` are `σ₁, …, σ_r` (`IsHSV`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.7. -/
@[blueprint "thm:isHSV-truncation"
  (title := "Balanced truncation keeps the leading Hankel singular values")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A_{11} \in \mathbb{R}^{r\times r}$ be the
    leading $r\times r$ block of $A$, $B_1$ the first $r$ rows of $B$ and $C_1$ the first $r$
    columns of $C$. Then the Hankel singular values of $(A_{11}, B_1, C_1)$ are
    $\sigma_1, \dots, \sigma_r$ (\cref{def:isHSV}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.7.
  -/)
  (proof := /-- Both Gramians of the truncated model equal $\Sigma_1$
    (\cref{thm:isBalanced-truncation}), so their product $\Sigma_1^2$ has characteristic
    polynomial $\prod_{i \le r}(s - \sigma_i^2)$, and $A_{11}$ is Hurwitz
    (\cref{thm:truncation-hurwitz}). -/)]
theorem isHSV_truncation (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    IsHSV A₁₁ B₁ C₁ (σ ∘ ι) :=
  (truncation_minimal A B C σ hbal hmin r hr0 hrn hgap).2.2.2.2

/-! ### Error bounds for balanced truncation (Theorem 16.8) -/

-- Balanced truncation: the output error has finite energy
/-- In the setting of `lyapunov_ctrb_truncation`, drive `(A, B, C)` and its truncation
`(A₁₁, B₁, C₁)` from rest by the same input `u`, square integrable on `(0, ∞)`, and let
`e = y - y_r` be the difference of their outputs (`forcedOutput`). Then `e` has finite energy:
`t ↦ e(t)ᵀe(t)` is integrable on `(0, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.8. -/
@[blueprint "thm:integrableOn-truncation-error"
  (title := "Balanced truncation: the output error has finite energy")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $(A_{11}, B_1, C_1)$ be the truncation of
    order $r$ (the leading $r\times r$ block of $A$, the first $r$ rows of $B$, the first $r$
    columns of $C$). Let $u : \mathbb{R} \to \mathbb{R}^m$ be square integrable on
    $(0, \infty)$, and let $y$ and $y_r$ be the outputs of $(A, B, C)$ and
    $(A_{11}, B_1, C_1)$ from rest driven by $u$ (\cref{def:forcedOutput}, with $D = 0$ and
    $x(0) = 0$). Then $e = y - y_r$ has finite energy:
    \[
    \int_0^\infty e(t)^{\mathsf T} e(t)\,dt < \infty .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.8.
  -/)
  (proof := /-- For $r \le k \le n$ let $y_k$ be the output of the truncation of order $k$, so
    that $y_n = y$ and $e = \sum_{k=r}^{n-1}(y_{k+1} - y_k)$. Each truncation of order $k + 1$
    satisfies the two Lyapunov equations with
    $\operatorname{Diag}(\sigma_1, \dots, \sigma_{k+1})$, and removing its last state changes
    the output by a signal of finite energy: the bounded-real storage function of the error
    system bounds its energy on $[0, T]$ by $(2\sigma_{k+1})^2\int_0^T u^{\mathsf T} u\,dt$,
    first for continuous $u$ and then, by density, for every square integrable $u$. A finite
    sum of finite-energy signals has finite energy. -/)]
theorem integrableOn_truncation_error (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let e : ℝ → Fin p → ℝ := fun t =>
      forcedOutput A B C 0 0 u t -
        forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 u t
    IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) :=
  (truncation_error_bound A B C σ hbal hmin r hr0 hrn hgap u hu).1

-- Error bound for balanced truncation
/-- In the setting of `integrableOn_truncation_error`:
`‖y - y_r‖_{L₂} ≤ 2(σ_{r+1} + ⋯ + σₙ)‖u‖_{L₂}`, with `‖v‖_{L₂} = (∫_0^∞ vᵀv dt)^{1/2}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.8. -/
@[blueprint "thm:sqrt-integral-truncation-error-le"
  (title := "Error bound for balanced truncation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $(A_{11}, B_1, C_1)$ be the truncation of
    order $r$ (the leading $r\times r$ block of $A$, the first $r$ rows of $B$, the first $r$
    columns of $C$). Let $u : \mathbb{R} \to \mathbb{R}^m$ be square integrable on
    $(0, \infty)$, and let $y$ and $y_r$ be the outputs of $(A, B, C)$ and
    $(A_{11}, B_1, C_1)$ from rest driven by $u$ (\cref{def:forcedOutput}, with $D = 0$ and
    $x(0) = 0$). Then
    \[
    \lVert y - y_r\rVert_{L_2} \le 2\,(\sigma_{r+1} + \sigma_{r+2} + \dots + \sigma_n)\,
    \lVert u\rVert_{L_2},
    \qquad \lVert v\rVert_{L_2} = \Bigl(\int_0^\infty v(t)^{\mathsf T} v(t)\,dt\Bigr)^{1/2} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.8.
  -/)
  (proof := /-- The book states the bound without proof (Enns, Glover). Here the truncation is
    done one state at a time. For $r \le k < n$ let $y_k$ be the output of the truncation of
    order $k$. The truncation of order $k + 1$ satisfies both Lyapunov equations with
    $\operatorname{Diag}(\sigma_1, \dots, \sigma_{k+1})$; for the error system of removing its
    last state the storage function
    $V(x, z) = (x - Ez)^{\mathsf T}\Sigma_{k+1}(x - Ez)
    + \sigma_{k+1}^2(x + Ez)^{\mathsf T}\Sigma_{k+1}^{-1}(x + Ez)$, with $E$ embedding the first
    $k$ coordinates, satisfies $\dot V \le -\lVert y_{k+1} - y_k\rVert_2^2
    + (2\sigma_{k+1})^2\lVert u\rVert_2^2$. Integrating from rest gives
    $\lVert y_{k+1} - y_k\rVert_{L_2} \le 2\sigma_{k+1}\lVert u\rVert_{L_2}$, first for
    continuous $u$ and then, by density, for every square integrable $u$. Summing over $k$ with
    the triangle inequality in $L_2$ (\cref{thm:integrableOn-truncation-error}) gives the
    bound. -/)]
theorem sqrt_integral_truncation_error_le (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let e : ℝ → Fin p → ℝ := fun t =>
      forcedOutput A B C 0 0 u t -
        forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 u t
    Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i) *
        Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) :=
  (truncation_error_bound A B C σ hbal hmin r hr0 hrn hgap u hu).2

-- No model of order r beats the (r+1)st Hankel singular value
/-- In the setting of `lyapunov_ctrb_truncation`, no model of order `r` does better than
`σ_{r+1}`: for every `(A', B', C')` with `A' ∈ ℝ^{r×r}` and every `ε > 0` there is an input `u`,
square integrable on `(0, ∞)` with `∫_0^∞ uᵀu dt > 0`, such that the difference `e` of the
outputs of `(A, B, C)` and `(A', B', C')` from rest (`forcedOutput`) either has infinite energy
or satisfies `‖e‖_{L₂} ≥ (σ_{r+1} - ε)‖u‖_{L₂}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 16.8. -/
@[blueprint "thm:exists-input-error-ge-of-isBalanced"
  (title := "Lower error bound for models of order r")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$ and
    $C \in \mathbb{R}^{p\times n}$, let $(A, B, C)$ be balanced with Gramians
    $\Sigma = \operatorname{Diag}(\sigma_1, \dots, \sigma_n)$ (\cref{def:isBalanced}) and a
    minimal realization of $t \mapsto Ce^{At}B$ (\cref{def:isMinimalRealization}), and let
    $0 < r < n$ with $\sigma_r > \sigma_{r+1}$. Let $A' \in \mathbb{R}^{r\times r}$,
    $B' \in \mathbb{R}^{r\times m}$, $C' \in \mathbb{R}^{p\times r}$ and $\varepsilon > 0$.
    Then there is an input $u : \mathbb{R} \to \mathbb{R}^m$, square integrable on
    $(0, \infty)$ with $\int_0^\infty u(t)^{\mathsf T} u(t)\,dt > 0$, such that the difference
    $e = y - y'$ of the outputs of $(A, B, C)$ and $(A', B', C')$ from rest driven by $u$
    (\cref{def:forcedOutput}, with $D = 0$ and $x(0) = 0$) either has infinite energy or
    satisfies
    \[
    \lVert e\rVert_{L_2} \ge (\sigma_{r+1} - \varepsilon)\,\lVert u\rVert_{L_2},
    \qquad \lVert v\rVert_{L_2} = \Bigl(\int_0^\infty v(t)^{\mathsf T} v(t)\,dt\Bigr)^{1/2} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~16.8.
  -/)
  (proof := /-- The book states the bound without proof (Enns, Glover). The Hankel singular
    values are positive, since $(A, B)$ is controllable (Theorem~16.2) and $W_c = \Sigma$. Choose
    $T > 0$ large and $y \ne 0$ in $\mathbb{R}^n$, supported on the first $r + 1$ coordinates,
    such that the input $u(t) = B^{\mathsf T} e^{A^{\mathsf T}(T - t)}y$ on $[0, T]$, zero
    afterwards, drives $(A', B')$ from rest to $0$ at time $T$; this is $r$ linear conditions on
    $r + 1$ unknowns. After time $T$ the reduced model is at rest, while $(A, B, C)$ starts from
    $x(T) = W_c(0, T)y$ and emits $Ce^{A(t-T)}x(T)$, of energy $x(T)^{\mathsf T} W_ox(T)$. With
    $W_c = W_o = \Sigma$, $W_c(0, T) \to \Sigma$ and $u$ of energy $y^{\mathsf T} W_c(0, T)y$,
    the ratio of the two energies tends to at least $\sigma_{r+1}^2$ as $T \to \infty$. -/)]
theorem exists_input_error_ge_of_isBalanced (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * NormedSpace.exp ((t : ℝ) • A) * B))
    (r : ℕ) (hr0 : 0 < r) (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (A' : Matrix (Fin r) (Fin r) ℝ) (B' : Matrix (Fin r) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin r) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ {u : ℝ → Fin m → ℝ | MemLp u 2 (volume.restrict (Set.Ioi 0))},
      0 < (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ∧
      let e : ℝ → Fin p → ℝ := fun t =>
        forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
      (¬ IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∨
        (σ ⟨r, hrn⟩ - ε) * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ≤
          Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t)) := by
  obtain ⟨u, hu, hpos, he⟩ :=
    truncation_lower_bound A B C σ hbal hmin r hr0 hrn hgap A' B' C' ε hε
  exact ⟨u, hu, hpos, he⟩

end PartsD

end PartsD

end LinearSystems
