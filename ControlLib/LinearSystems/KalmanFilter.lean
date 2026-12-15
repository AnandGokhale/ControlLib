/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LinearEstimation
public import Architect

/-!
# The Kalman filter

Chapter 25 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
linear systems driven by random inputs and their mean and covariance; the Gauss–Markov model and
its joint Gaussian law; conditioning of (possibly degenerate) jointly Gaussian vectors; batch,
measurement and time updates; the Kalman filter and its Riccati recursion; the Joseph form; the
observer form and the innovations; the filter algebraic Riccati equation, the steady-state
filter and its error.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Probability.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, Ch. 23 moment results):
`Cov(x, y)ᵢⱼ = E[xᵢyⱼ] - μ_{x,i}μ_{y,j}`. -/
lemma crossCovMat_apply_eq_sub [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin p → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (i : Fin n) (j : Fin p) :
    crossCovMat x y i j = (∫ ω, x ω i * y ω j) - meanVec x i * meanVec y j :=
  covariance_eq_sub (hx i) (hy j)

/-- Helper (no book label, Ch. 23 moment results):
`E[xxᵀ] = Σ_x + μμᵀ`. -/
lemma secondMomentMat_eq_covMat_add [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) :
    secondMomentMat x = covMat x + vecMulVec (meanVec x) (meanVec x) := by
  ext i j
  rw [Matrix.add_apply, covMat_eq_crossCovMat, crossCovMat_apply_eq_sub hx hx]
  simp [secondMomentMat, vecMulVec_apply]

/-- `l23:def:randomvector` A random vector in `ℝⁿ` has finite second moments if
`E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`; then its mean, covariance and second-moment matrix are
`μ = E[x]`, `Σ = E[(x - μ)(x - μ)ᵀ]`, `M = E[xxᵀ]`, entry by entry.
DECISION: a random vector is a measurable `x : Ω → ℝⁿ`; "finite second moments" is the
`HasFiniteSecondMoments` (each component in `L²`), stated equivalent to integrability of `‖x‖₂²`
with `E‖x‖₂² = ∑ᵢ E[xᵢ²]`; `μ`, `Σ`, `M` are the `meanVec`, `covMat`, `secondMomentMat`,
stated as their entrywise unfoldings. -/
private theorem hasFiniteSecondMoments_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω →
    Fin n → ℝ)
    (_hx : Measurable x) :
    (HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω)) ∧
    (HasFiniteSecondMoments x → ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2) ∧
    (∀ i, meanVec x i = ∫ ω, x ω i) ∧
    (∀ i j, covMat x i j = ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) ∧
    (∀ i j, secondMomentMat x i j = ∫ ω, x ω i * x ω j) := by
  have hdot : ∀ ω, x ω ⬝ᵥ x ω = ∑ i, x ω i ^ 2 := fun ω => by
    simp [dotProduct, sq]
  have hmi : ∀ i, Measurable fun ω => x ω i := fun i => (measurable_pi_apply i).comp _hx
  refine ⟨⟨fun h => ?_, fun h i => ?_⟩, fun h => ?_, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩
  · simp_rw [hdot]
    exact integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)
  · rw [memLp_two_iff_integrable_sq (hmi i).aestronglyMeasurable]
    refine h.mono' ((hmi i).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdot]
    exact Finset.single_le_sum (f := fun j => x ω j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  · simp_rw [hdot]
    exact MeasureTheory.integral_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)

/-- `l23:pro:covariance` For a random vector with finite second moments, mean `μ`, covariance `Σ`
and second-moment matrix `M`: (i) `M = Σ + μμᵀ`, so `M = Σ` when `μ = 0`; (ii) `Σ`, `M` are
symmetric and positive semidefinite, and `vᵀΣv = var(vᵀx)` for every `v`; (iii) `Σ = 0` iff
`x = μ` with probability one. -/
private theorem covMat_eq_secondMoment_sub [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin
    n → ℝ)
    (_hx : HasFiniteSecondMoments x) :
    let μ := meanVec x
    let S := covMat x
    let M := secondMomentMat x
    M = S + vecMulVec μ μ ∧ (μ = 0 → M = S) ∧
    Sᵀ = S ∧ Mᵀ = M ∧ S.PosSemidef ∧ M.PosSemidef ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume) ∧
    (S = 0 ↔ ∀ᵐ ω, x ω = μ) := by
  intro μ S M
  have hMS : M = S + vecMulVec μ μ := by
    ext i j
    change ∫ ω, x ω i * x ω j = (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
      meanVec x i * meanVec x j
    rw [integral_centered_mul (_hx i) (_hx j)]
    simp only [meanVec]; ring
  have hSt : Sᵀ = S := by
    ext i j; simp only [S, covMat, transpose_apply, of_apply]; simp_rw [mul_comm]
  have hSpsd : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian] using hSt) fun v => ?_
    simp only [star_trivial]
    rw [dot_covMat_mulVec _hx]; exact MeasureTheory.integral_nonneg fun ω => sq_nonneg _
  have hvar : ∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume := by
    intro v
    have hmeas : AEMeasurable (fun ω => v ⬝ᵥ x ω) := by
      simp only [dotProduct]
      exact Finset.aemeasurable_fun_sum _ fun i _ =>
        ((_hx i).aestronglyMeasurable.aemeasurable.const_mul (v i))
    rw [variance_eq_integral hmeas, meanVec_dot _hx, dot_covMat_mulVec _hx]
    congr 1; funext ω
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  refine ⟨hMS, fun h => by rw [hMS, h]; simp, hSt, ?_, hSpsd, ?_, hvar, ?_⟩
  · rw [hMS, transpose_add, hSt]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  · rw [hMS]; exact hSpsd.add (by simpa using posSemidef_vecMulVec_self_star μ)
  · constructor
    · intro h0
      have hi : ∀ i, ∀ᵐ ω, x ω i = μ i := by
        intro i
        have hz : ∫ ω, (x ω i - μ i) ^ 2 = 0 := by
          have := congrFun (congrFun h0 i) i
          simpa [S, covMat, sq] using this
        have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (x ω i - μ i))
          ((memLp_two_iff_integrable_sq (_hx.centered i _).aestronglyMeasurable).1
            (_hx.centered i _))).1 hz
        filter_upwards [this] with ω hω
        simpa [sub_eq_zero] using hω
      filter_upwards [ae_all_iff.2 hi] with ω hω
      funext i; exact hω i
    · intro h
      ext i j
      change ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j) = 0
      rw [integral_eq_zero_of_ae]
      filter_upwards [h] with ω hω
      simp [hω, μ]

/-- `l23:pro:affine` If `x` has finite second moments, mean `μ` and covariance `Σ`, and
`y = Fx + c` with deterministic `F ∈ ℝ^{p×n}`, `c ∈ ℝᵖ`, then `y` has finite second moments, mean
`Fμ + c` and covariance `FΣFᵀ`. -/
private theorem meanVec_covMat_affine [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    let y : Ω → Fin p → ℝ := fun ω => F *ᵥ x ω + c
    HasFiniteSecondMoments y ∧ meanVec y = F *ᵥ meanVec x + c ∧
      covMat y = F * covMat x * Fᵀ := by
  intro y
  have hyi : ∀ ω i, y ω i = (∑ k, F i k * x ω k) + c i := fun ω i => by
    simp [y, mulVec, dotProduct]
  have hy : HasFiniteSecondMoments y := fun i => by
    simp_rw [hyi]; exact (_hx.dot (F i)).add (memLp_const _)
  have hmean : meanVec y = F *ᵥ meanVec x + c := by
    funext i
    simp only [meanVec, hyi]
    rw [MeasureTheory.integral_add ((_hx.dot (F i)).integrable one_le_two) (integrable_const _),
      MeasureTheory.integral_finsetSum _ fun k _ => (_hx.integrable k).const_mul _]
    simp [mulVec, dotProduct, MeasureTheory.integral_const_mul, meanVec]
  refine ⟨hy, hmean, ?_⟩
  ext i j
  have hc : ∀ ω i, y ω i - meanVec y i = ∑ k, F i k * (x ω k - meanVec x k) := fun ω i => by
    rw [hyi, hmean]; simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  change ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j) = _
  simp_rw [hc]
  rw [integral_dot_centered_mul _hx _hx]
  simp only [dotProduct, mulVec, crossCovMat, of_apply, mul_comm, Finset.mul_sum, covMat,
    Matrix.mul_apply, transpose_apply, mul_left_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 3; funext ω; ring

/-- `l23:pro:trace` For `x` with finite second moments, mean `μ`, covariance `Σ`, second-moment
matrix `M`, and `P = Pᵀ`: `E[xᵀPx] = Tr(PM) = Tr(PΣ) + μᵀPμ`; in particular `E[xᵀPx] = Tr(PΣ)` when
`μ = 0`. -/
private theorem expectation_quadratic_trace [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω →
    Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) ∧
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) ∧
    (meanVec x = 0 → ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x)) := by
  have hI : ∀ i j, Integrable fun ω => x ω i * (P i j * x ω j) := fun i j =>
    by simpa [mul_left_comm] using ((_hx i).integrable_mul (_hx j)).const_mul (P i j)
  have h1 : ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
  have h2 : trace (P * secondMomentMat x) =
      trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) := by
    rw [(covMat_eq_secondMoment_sub x _hx).1, Matrix.mul_add, trace_add]
    congr 1
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun _hP j) i
    simp only [transpose_apply] at this
    rw [← this]; ring
  exact ⟨h1, h2, fun h => by rw [h1, h2, h]; simp⟩

/-- `l24:lem:standard` (i) `w ~ 𝒩(0, Iₙ)` iff its components are independent `𝒩(0, 1)`; (ii) for
invertible `G` and `μ`, `x ~ 𝒩(μ, GGᵀ)` iff `w = G⁻¹(x - μ) ~ 𝒩(0, I)`; in particular
`x ~ 𝒩(μ, Σ)` iff `Σ^{-1/2}(x - μ)` is standard.
DECISION: `w`, `x` measurable; `𝒩(0, 1)` is Mathlib's `gaussianReal 0 1`; `Σ^{-1/2}` is `R⁻¹` for
the symmetric positive definite square root `R` of `Σ` (`R * R = Σ`), quantified over such `R`. -/
private theorem isGaussianVec_standard [IsProbabilityMeasure (volume : Measure Ω)] :
    (∀ w : Ω → Fin n → ℝ, Measurable w →
      (IsGaussianVec w 0 1 ↔ iIndepFun (fun i ω => w ω i) ∧
        ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1)) ∧
    (∀ (G : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), IsUnit G.det →
      Measurable x →
      (IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1)) ∧
    ∀ (S R : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), Rᵀ = R → R.PosDef →
      R * R = S → Measurable x →
      (IsGaussianVec x μ S ↔ IsGaussianVec (fun ω => R⁻¹ *ᵥ (x ω - μ)) 0 1) := by
  refine ⟨fun w hw => ?_, fun G μ x hG hx => isGaussianVec_affine_iff G hG μ x hx,
    fun S R μ x hRt hR hRS hx => ?_⟩
  · have hwi : ∀ i, Measurable fun ω => w ω i := fun i => (measurable_pi_apply i).comp hw
    have hev : ∀ i, (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (Function.eval i) =
        gaussianReal 0 1 := by
      intro i; rw [Measure.pi_map_eval]; simp
    simp only [IsGaussianVec, transpose_one, PosDef.one, hw, true_and, gaussianMeasure_zero_one]
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hwi i).aemeasurable]
    have hmw : ∀ i, volume.map (fun ω => w ω i) = (volume.map w).map (Function.eval i) := by
      intro i; rw [Measure.map_map (measurable_pi_apply i) hw]; rfl
    constructor
    · intro h
      have hm : ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1 := fun i => by
        rw [hmw, h, hev]
      refine ⟨?_, hm⟩
      simp only [hm]; exact h
    · rintro ⟨h, hm⟩
      simp only [hm] at h; exact h
  · have hu : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
    have : S = R * Rᵀ := by rw [hRt, hRS]
    rw [this]; exact isGaussianVec_affine_iff R hu μ x hx

/-- `l24:pro:moments` If `x ~ 𝒩(μ, Σ)` then `x` has finite second moments, mean `μ` and
covariance `Σ`. -/
private theorem isGaussianVec_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n →
    ℝ)
    (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S := by
  have hS := _hx.2.1
  have hxm := _hx.2.2.1
  obtain ⟨R, hRt, hu, hRS⟩ := exists_sqrt_of_posDef hS
  set w : Ω → Fin n → ℝ := fun ω => R⁻¹ *ᵥ (x ω - μ) with hw
  have hstd : IsGaussianVec w 0 1 := by
    have := (isGaussianVec_affine_iff R hu μ x hxm).mp (by rw [hRS]; exact _hx)
    exact this
  have hwm : Measurable w := hstd.2.2.1
  obtain ⟨hind, hlaw⟩ := (isGaussianVec_standard.1 w hwm).mp hstd
  have hwi : ∀ i, Measurable fun ω => w ω i := fun i => (measurable_pi_apply i).comp hwm
  have hw2 : HasFiniteSecondMoments w := fun i => by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hlaw i] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hwi i).aemeasurable).mp h
  have hmw : meanVec w = 0 := by
    funext i
    simp only [meanVec, Pi.zero_apply]
    have := integral_map (hwi i).aemeasurable (aestronglyMeasurable_id (μ := volume.map _))
    rw [hlaw i] at this
    simp only [id] at this
    rw [integral_id_gaussianReal] at this
    exact this.symm
  have hcw : covMat w = 1 := by
    ext i j
    rw [covMat_eq_crossCovMat]
    change covariance (fun ω => w ω i) (fun ω => w ω j) volume = _
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hwi i).aemeasurable, one_apply_eq]
      have := variance_map (X := id) (μ := volume) aemeasurable_id (hwi i).aemeasurable
      rw [hlaw i, variance_id_gaussianReal] at this
      exact_mod_cast this.symm
    · rw [one_apply_ne hij]
      exact (hind.indepFun hij).covariance_eq_zero (hw2 i) (hw2 j)
  have hxw : x = fun ω => R *ᵥ w ω + μ := by
    funext ω; simp [w, mulVec_mulVec, mul_nonsing_inv _ hu]
  rw [hxw]
  refine ⟨hw2.affine R μ, by rw [meanVec_affine hw2, hmw, mulVec_zero, zero_add], ?_⟩
  rw [covMat_eq_crossCovMat, crossCovMat_affine hw2 hw2, ← covMat_eq_crossCovMat, hcw,
    Matrix.mul_one, hRS]

/-- `l24:def:gaussian` (part: degenerate law, the remark after `l24:thm:affine`) The convention is
well posed: if `x = μ + Gw` with `GGᵀ = Σ ≥ 0` and `w` standard, the
law of `x` is `𝒩(μ, Σ)` (`gaussianMeasurePSD μ Σ`), whatever `G`; for `Σ > 0` this law is the one
of Definition `l24:def:gaussian` (density `p_x`).
DECISION: the possibly degenerate law is Mathlib's `multivariateGaussian` (`gaussianMeasurePSD`);
"depends on `G` only through `Σ`" is stated as: the law is `gaussianMeasurePSD μ Σ` for every
admissible `G`, `w`. -/
private theorem isGaussianVecPSD_law [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVecPSD x μ S → Measurable x ∧ volume.map x = gaussianMeasurePSD μ S) ∧
    (S.PosDef → gaussianMeasurePSD μ S = gaussianMeasure μ S) := by
  refine ⟨?_, gaussianMeasurePSD_eq_gaussianMeasure μ S⟩
  rintro ⟨-, -, k, G, w, hGG, hw, hx⟩
  have hxe : x = fun ω => μ + G *ᵥ w ω := funext hx
  have hlin : Measurable fun v : Fin k → ℝ => μ + G *ᵥ v :=
    measurable_const.add (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin G)).measurable
  have hwm := hw.2.2.1
  refine ⟨hxe ▸ hlin.comp hwm, ?_⟩
  rw [hxe, show (fun ω => μ + G *ᵥ w ω) = (fun v => μ + G *ᵥ v) ∘ w from rfl,
    ← Measure.map_map hlin hwm, hw.2.2.2,
    ← gaussianMeasurePSD_eq_gaussianMeasure 0 1 PosDef.one, gaussianMeasurePSD, gaussianMeasurePSD,
    ← hGG, ← map_affine_multivariateGaussian_zero_one,
    Measure.map_map hlin (WithLp.measurable_ofLp _ _),
    Measure.map_map (WithLp.measurable_ofLp _ _) (by fun_prop)]
  congr 1

end S7

/-! ## From `Structure/Controllability.lean` -/

section S20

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

end S20

/-! ## From `Structure/Observability.lean` -/

section S21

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

end S21

/-! ## From `Structure/Kalman.lean` -/

section S24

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

end S24

/-! ## From `Structure/Stabilizability.lean` -/

section S26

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

end S26

/-! ## From `Feedback/StateFeedback.lean` -/

section S29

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

end S29

/-! ## From `Estimation/LinearEstimation.lean` -/

section S33

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l24:thm:condmean` The MMSE estimator is `φ⋆(y) = E[x | y]`: for every estimator `φ`,
`J(φ) = E[‖φ(y) - E[x | y]‖₂²] + E[‖E[x | y] - x‖₂²] ≥ J(φ⋆)`, with equality iff
`φ(y) = E[x | y]` with probability one.
DECISION: `x`, `y` measurable with finite second moments; `E[x | y]` is `condExp` given `σ(y)`;
`φ⋆` is a Borel function with `φ⋆(y) = E[x | y]` a.s. (Doob–Dynkin), asserted to exist and to be an
MMSE estimator; "every estimator" ranges over Borel `φ` with finite `J(φ)`. -/
private theorem condExp_isMMSEEstimator [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n
    → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hxm : Measurable x) (_hym : Measurable y) :
    let ce := condExp (MeasurableSpace.comap y inferInstance) volume x
    ∃ φs : (Fin m → ℝ) → Fin n → ℝ, Measurable φs ∧ (fun ω => φs (y ω)) =ᵐ[volume] ce ∧
      IsMMSEEstimator φs x y ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) →
        mse φ x y = (∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) +
          (∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) ∧
        mse φs x y ≤ mse φ x y ∧
        (mse φ x y = mse φs x y ↔ (fun ω => φ (y ω)) =ᵐ[volume] ce) := by
  intro ce
  have hm : MeasurableSpace.comap y inferInstance ≤ ‹MeasureSpace Ω›.toMeasurableSpace :=
    _hym.comap_le
  have hxi : Integrable x := integrable_pi_iff.mpr fun i => (_hx i).integrable one_le_two
  have hx2 : MemLp x 2 := memLp_pi_iff.mpr _hx
  -- components of `ce`
  have hcomp : ∀ i, (fun ω => ce ω i) =ᵐ[volume]
      condExp (MeasurableSpace.comap y inferInstance) volume (fun ω => x ω i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp_condExp_comm hxi
  have hce2 : HasFiniteSecondMoments ce := memLp_pi_iff.mp (hx2.condExp one_le_two)
  have hcesm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] ce :=
    stronglyMeasurable_condExp
  obtain ⟨φs, hφsm, hceφ⟩ := hcesm.exists_eq_measurable_comp
  have hφs : Measurable φs := hφsm.measurable
  -- `b = ce - x`
  have hb2 : HasFiniteSecondMoments (fun ω => ce ω - x ω) := fun i => (hce2 i).sub (_hx i)
  have hbb : Integrable (fun ω => (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) :=
    integrable_finsetSum _ fun i _ => (hb2 i).integrable_mul (hb2 i)
  -- Pythagoras
  have hpyth : ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) →
      Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) ∧
      mse φ x y = (∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) +
        (∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := by
    intro φ hφ hint
    have hφym : Measurable fun ω => φ (y ω) - x ω := (hφ.comp _hym).sub _hxm
    have he2 : HasFiniteSecondMoments fun ω => φ (y ω) - x ω :=
      ((hasFiniteSecondMoments_spec _ hφym).1).mpr hint
    have ha2 : HasFiniteSecondMoments fun ω => φ (y ω) - ce ω := fun i => by
      convert (he2 i).sub (hb2 i) using 1; funext ω; simp
    have haa : Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) :=
      integrable_finsetSum _ fun i _ => (ha2 i).integrable_mul (ha2 i)
    have hab : Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) :=
      integrable_finsetSum _ fun i _ => (ha2 i).integrable_mul (hb2 i)
    have hab0 : ∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω) = 0 := by
      have hint' : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun ω => (φ (y ω) - ce ω) i * (ce ω - x ω) i) :=
        fun i _ => (ha2 i).integrable_mul (hb2 i)
      simp only [dotProduct]
      rw [integral_finsetSum _ hint']
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsm : StronglyMeasurable[MeasurableSpace.comap y inferInstance]
          (fun ω => (φ (y ω) - ce ω) i) := by
        have h1 : Measurable[MeasurableSpace.comap y inferInstance] (fun ω => φ (y ω) i) :=
          (measurable_pi_apply i).comp (hφ.comp (comap_measurable y))
        exact h1.stronglyMeasurable.sub
          ((continuous_apply i).comp_stronglyMeasurable hcesm)
      have hz := integral_mul_sub_condExp_eq_zero hm hsm (ha2 i) (_hx i)
      calc ∫ ω, (φ (y ω) - ce ω) i * (ce ω - x ω) i
          = ∫ ω, -((φ (y ω) - ce ω) i * (x ω i -
              condExp (MeasurableSpace.comap y inferInstance) volume (fun ω => x ω i) ω)) := by
            refine integral_congr_ae ?_
            filter_upwards [hcomp i] with ω hω
            simp only [Pi.sub_apply] at hω ⊢
            rw [hω]; ring
        _ = 0 := by rw [MeasureTheory.integral_neg, hz, neg_zero]
    have hexp : (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) = fun ω =>
        (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω) +
          (2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) + (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := by
      funext ω
      have e : φ (y ω) - x ω = (φ (y ω) - ce ω) + (ce ω - x ω) := by abel
      rw [e, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (ce ω - x ω)]
      ring
    refine ⟨haa, ?_⟩
    change ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω) = _
    have h2 : Integrable (fun ω => 2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω))) := hab.const_mul 2
    have h2b : Integrable (fun ω => 2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) +
        (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := h2.add hbb
    rw [hexp, integral_add haa h2b, integral_add h2 hbb,
      MeasureTheory.integral_const_mul, hab0]
    ring
  have hφce : ∀ ω, φs (y ω) = ce ω := fun ω => (congrFun hceφ ω).symm
  have hmseφs : mse φs x y = ∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω) := by
    simp only [mse, hφce]
  have hle : ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y := by
    intro φ hφ hint
    rw [(hpyth φ hφ hint).2, hmseφs]
    have : 0 ≤ ∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω) :=
      integral_nonneg fun ω => dotProduct_self_nonneg' _
    linarith
  refine ⟨φs, hφs, Filter.Eventually.of_forall hφce, ⟨hφs, ?_, hle⟩,
    fun φ hφ hint => ⟨(hpyth φ hφ hint).2, hle φ hφ hint, ?_⟩⟩
  · simp only [hφce]; exact hbb
  · rw [(hpyth φ hφ hint).2, hmseφs, add_eq_right,
      integral_eq_zero_iff_of_nonneg
        (f := fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω))
        (fun ω => dotProduct_self_nonneg' _) (hpyth φ hφ hint).1]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hω)
    · intro h
      filter_upwards [h] with ω hω
      simp [hω]

end S33

/-! ## From `OptimalControl/ScalarMatrix.lean` -/

section S35

open Matrix

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): a `1 × 1` matrix is `!![M 0 0]`. -/
lemma eta_one_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M = !![M 0 0] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] * !![b] = !![ab]`. -/
lemma mul_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![b] = !![a * b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] + !![b] = !![a + b]`. -/
lemma add_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) + !![b] = !![a + b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] - !![b] = !![a - b]`. -/
lemma sub_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) - !![b] = !![a - b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a]ᵀ = !![a]`. -/
lemma transpose_one_one (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![a] := by
  ext i j; fin_cases i; fin_cases j; simp

end S35

/-! ## From `OptimalControl/LQRInfinite.lean` -/

section S37

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l21:ex:cart): `(A, C)` is detectable iff `(Aᵀ, Cᵀ)` is stabilizable
(discrete time). -/
lemma isDetectableDT_iff_transpose {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : IsDetectableDT A C ↔ IsStabilizableDT Aᵀ Cᵀ := by
  rw [(dt_pbh A (0 : Matrix (Fin n) (Fin 1) ℝ) C).2,
      (dt_pbh Aᵀ Cᵀ (0 : Matrix (Fin 1) (Fin n) ℝ)).1]
  exact forall_congr' fun s => imp_congr_right fun _ => by rw [rank_fromRows_eq]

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

end S37

/-! ## From `Estimation/KalmanFilter.lean` -/

section S40

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsGaussMarkov W V μ₀ Σ₀ x₀ w v`: the random data of a linear Gauss–Markov model. The
measurement noise covariance is `V = Vᵀ > 0`; every process noise `w(t) ~ 𝒩(0, W)` and the
initial state `x(0) = x₀ ~ 𝒩(μ₀, Σ₀)` are Gaussian, possibly degenerate (`IsGaussianVecPSD`);
every measurement noise `v(t) ~ 𝒩(0, V)` (`IsGaussianVec`); `x(0)`, every `w(t)` and every `v(t)`
are measurable; and the family `x(0), w(0), w(1), …, v(0), v(1), …` is independent (the
σ-algebras they generate, indexed by `none`, `some (inl t)`, `some (inr t)`, are independent).
`W = Wᵀ ≥ 0` and `Σ₀ = Σ₀ᵀ ≥ 0` follow
(`IsGaussMarkov.processNoiseCov_posSemidef`, `IsGaussMarkov.initialCov_posSemidef`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "def:isGaussMarkov"
  (title := "Linear Gauss–Markov model")
  (statement := /-- Let $\Omega$ be a measure space, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$ and
    $\Sigma_0 \in \mathbb{R}^{n\times n}$. Random vectors $x(0) : \Omega \to \mathbb{R}^n$,
    $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $v(0), v(1), \ldots : \Omega \to \mathbb{R}^p$ are the random data of a \emph{linear
    Gauss--Markov model} with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ if
    \begin{enumerate}[label=(\roman*)]
    \item $V = V^{\mathsf{T}} > 0$;
    \item every process noise $w(t) \sim \mathcal{N}(0, W)$, in the extended (possibly
      degenerate) sense (\cref{def:isGaussianVecPSD});
    \item every measurement noise $v(t) \sim \mathcal{N}(0, V)$ (\cref{def:isGaussianVec});
    \item the initial state $x(0) \sim \mathcal{N}(\mu_0, \Sigma_0)$, in the extended sense;
    \item $x(0)$, every $w(t)$ and every $v(t)$ are measurable, and the family
      $x(0), w(0), w(1), \dots, v(0), v(1), \dots$ is independent: the $\sigma$-algebras they
      generate are independent.
    \end{enumerate}
    With a deterministic input $u : \mathbb{N} \to \mathbb{R}^m$ and matrices
    $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    the model is
    \[
    x(t+1) = Ax(t) + Bu(t) + w(t), \qquad y(t) = Cx(t) + v(t), \qquad t \ge 0,
    \]
    with states as in \cref{def:gmState} and outputs as in \cref{def:gmOutput}. Conditions (ii)
    and (iv) force $W = W^{\mathsf{T}} \ge 0$ and $\Sigma_0 = \Sigma_0^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)]
def IsGaussMarkov (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) : Prop :=
  V.PosDef ∧ (∀ t, IsGaussianVecPSD (w t) 0 W) ∧ (∀ t, IsGaussianVec (v t) 0 V) ∧
  IsGaussianVecPSD x₀ μ₀ S₀ ∧ Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (v t)) ∧
  iIndep (fun i : Option (ℕ ⊕ ℕ) => match i with
    | none => MeasurableSpace.comap x₀ inferInstance
    | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
    | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance) volume

/-- `gmState A B u x₀ w`: the states `x(t)` of the linear Gauss–Markov model
`x(t+1) = Ax(t) + Bu(t) + w(t)` from `x(0) = x₀`, under the known deterministic input `u`: the
chapter 23 `stochTraj` started at time `0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "def:gmState"
  (title := "States of the linear Gauss–Markov model")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $u : \mathbb{N} \to \mathbb{R}^m$ a deterministic input,
    $x_0 : \Omega \to \mathbb{R}^n$ and $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$. The
    \emph{states} of the linear Gauss--Markov model are the random vectors $x(t)$ of
    \[
    x(0) = x_0, \qquad x(t+1) = Ax(t) + Bu(t) + w(t) \quad (t \ge 0),
    \]
    that is, the states of the linear stochastic system started at time $0$ from $x_0$
    (\cref{def:stochTraj}) under the input $u$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)]
noncomputable def gmState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) : ℕ → Ω → Fin n → ℝ :=
  stochTraj A B 0 x₀ w (fun t _ => u t)

/-- `gmOutput C x v`: the measured outputs `y(t) = Cx(t) + v(t)` of a state sequence `x` under
the measurement noise `v`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "def:gmOutput"
  (title := "Outputs of the linear Gauss–Markov model")
  (statement := /-- Let $\Omega$ be a set, $C \in \mathbb{R}^{p\times n}$, and let
    $x(0), x(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $v(0), v(1), \ldots : \Omega \to \mathbb{R}^p$. The \emph{measured outputs} are
    \[
    y(t)(\omega) = Cx(t)(\omega) + v(t)(\omega) \qquad (t \ge 0,\ \omega \in \Omega) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)]
def gmOutput (C : Matrix (Fin p) (Fin n) ℝ) (x : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    ℕ → Ω → Fin p → ℝ :=
  fun t ω => C *ᵥ x t ω + v t ω

/-- `outSigma y k`: the σ-algebra generated by the first `k` outputs `y(0), …, y(k-1)`, that is
by `Y_{k-1}`; `k = 0` is the trivial σ-algebra (no data, `Y_{-1}`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.2. -/
@[blueprint "def:outSigma"
  (title := "The information in the first outputs")
  (statement := /-- Let $\Omega$ be a set, $y(0), y(1), \ldots : \Omega \to \mathbb{R}^p$ and
    $k \ge 0$. The $\sigma$-algebra of the first $k$ outputs is the $\sigma$-algebra on
    $\Omega$ generated by the map $\omega \mapsto (y(0)(\omega), \dots, y(k-1)(\omega))$, that
    is, by $Y_{k-1} = (y(0), \dots, y(k-1))$. For $k = 0$ it is the trivial $\sigma$-algebra
    $\{\emptyset, \Omega\}$ (no data, $Y_{-1}$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.2.
  -/)]
abbrev outSigma (y : ℕ → Ω → Fin p → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (i : Fin k) => y i ω) inferInstance

/-- `outStack y k`: the first `k` outputs stacked into one vector of `ℝ^{kp}`, `y(0)` on top:
entry `i·p + j` is `y(i)_j` (`finProdFinEquiv`). The book's `Y_s` as one vector is
`outStack y (s + 1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "def:outStack"
  (title := "The stacked outputs")
  (statement := /-- Let $\Omega$ be a set, $y(0), y(1), \ldots : \Omega \to \mathbb{R}^p$ and
    $k \ge 0$. The \emph{stacked outputs} are the map $\Omega \to \mathbb{R}^{kp}$,
    \[
    \omega \mapsto \begin{bmatrix} y(0)(\omega) \\ \vdots \\ y(k-1)(\omega) \end{bmatrix} ,
    \]
    whose entry $ip + j$ is $y(i)_j(\omega)$ ($0 \le i < k$, $0 \le j < p$). The vector
    $Y_s = (y(0), \dots, y(s))$ is the case $k = s + 1$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)]
def outStack (y : ℕ → Ω → Fin p → ℝ) (k : ℕ) : Ω → Fin (k * p) → ℝ :=
  fun ω j => y (finProdFinEquiv.symm j).1 ω (finProdFinEquiv.symm j).2

/-- `condEst x y t k`: the estimate `x̂(t | k-1) = E[x(t) | Y_{k-1}]` of `x(t)` from the first `k`
outputs, Mathlib's conditional expectation given `outSigma y k` (defined up to almost-everywhere
equality); `k = 0` (no data) gives the mean. The book's `x̂(t | s)` is `condEst x y t (s + 1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.2. -/
@[blueprint "def:condEst"
  (title := "Conditional estimate")
  (statement := /-- Let $(\Omega, P)$ be a measure space, $x(0), x(1), \ldots :
    \Omega \to \mathbb{R}^n$, $y(0), y(1), \ldots : \Omega \to \mathbb{R}^p$, and $t, k \ge 0$.
    The \emph{estimate of $x(t)$ given the first $k$ outputs} is the conditional expectation
    \[
    \hat x(t\mid k-1) = \mathbb{E}\bigl[x(t) \bigm| Y_{k-1}\bigr]
    \]
    of $x(t)$ given the $\sigma$-algebra of $y(0), \dots, y(k-1)$ (\cref{def:outSigma}),
    defined up to almost-sure equality. So $\hat x(t\mid s) = \mathbb{E}[x(t)\mid Y_s]$ for
    $s \ge -1$, and for $s = -1$ (no data) it is the mean of $x(t)$
    (\cref{thm:gaussMarkov-condEst-zero-ae-eq-meanVec}). The \emph{estimation error} is
    $\tilde x(t\mid s) = x(t) - \hat x(t\mid s)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.2.
  -/)]
noncomputable def condEst (x : ℕ → Ω → Fin n → ℝ) (y : ℕ → Ω → Fin p → ℝ) (t k : ℕ) :
    Ω → Fin n → ℝ :=
  volume[x t | outSigma y k]

/-- `condErrCov x y t k`: the error covariance
`Σ(t | k-1) = E[(x(t) - x̂(t | k-1))(x(t) - x̂(t | k-1))ᵀ]` of the estimate `condEst x y t k`
(chapter 23's `secondMomentMat` of the error). The book's `Σ(t | s)` is
`condErrCov x y t (s + 1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.2. -/
@[blueprint "def:condErrCov"
  (title := "Error covariance of the conditional estimate")
  (statement := /-- Let $(\Omega, P)$ be a measure space, $x(0), x(1), \ldots :
    \Omega \to \mathbb{R}^n$, $y(0), y(1), \ldots : \Omega \to \mathbb{R}^p$, and $t, k \ge 0$.
    The \emph{error covariance} of the estimate $\hat x(t\mid k-1)$ of $x(t)$ from the first $k$
    outputs (\cref{def:condEst}) is the second-moment matrix (\cref{def:secondMomentMat}) of
    the error,
    \[
    \Sigma(t\mid k-1) = \mathbb{E}\Bigl[\bigl(x(t) - \hat x(t\mid k-1)\bigr)\bigl(x(t) -
    \hat x(t\mid k-1)\bigr)^{\mathsf{T}}\Bigr] .
    \]
    So $\Sigma(t\mid s)$ is the case $k = s + 1$, and for $s = -1$ (no data) it is the covariance
    of $x(t)$ (\cref{thm:gaussMarkov-condErrCov-zero-eq-covMat}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.2.
  -/)]
noncomputable def condErrCov (x : ℕ → Ω → Fin n → ℝ) (y : ℕ → Ω → Fin p → ℝ) (t k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  secondMomentMat (fun ω => x t ω - condEst x y t k ω)

/-- `kfGain C V Σ`: the gain `M = ΣCᵀ(CΣCᵀ + V)⁻¹` of the measurement update; with
`Σ = Σ(t | t-1)` it is the book's `M_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.1. -/
@[blueprint "def:kfGain"
  (title := "Kalman gain")
  (statement := /-- Let $C \in \mathbb{R}^{p\times n}$, $V \in \mathbb{R}^{p\times p}$ and
    $\Sigma \in \mathbb{R}^{n\times n}$. The \emph{gain} of the measurement update is
    \[
    M = \Sigma C^{\mathsf{T}}\bigl(C\Sigma C^{\mathsf{T}} + V\bigr)^{-1}
    \in \mathbb{R}^{n\times p} .
    \]
    With $\Sigma = \Sigma(t\mid t-1)$ (\cref{def:condErrCov}) it is the matrix $M_t$ of the
    measurement update (\cref{thm:gaussMarkov-condEst-measurementUpdate}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.1.
  -/)]
noncomputable def kfGain (C : Matrix (Fin p) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  S * Cᵀ * (C * S * Cᵀ + V)⁻¹

/-- `kfRic A C W V Σ`: the filter Riccati map
`Ric_f(Σ) = AΣAᵀ + W - AΣCᵀ(CΣCᵀ + V)⁻¹CΣAᵀ`. The inverse is Mathlib's `Matrix` inverse, the zero
matrix when `CΣCᵀ + V` is singular; the results use the map when `V > 0` and `Σ ≥ 0`. It is the
control Riccati step of the dual data, `riccatiStep Aᵀ Cᵀ W V` (`kfRic_eq_riccatiStep`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 25.7, after Proposition 25.6. -/
@[blueprint "def:kfRic"
  (title := "Filter Riccati map")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$ and $V \in \mathbb{R}^{p\times p}$. The \emph{filter Riccati
    map} sends $\Sigma \in \mathbb{R}^{n\times n}$ to
    \[
    \operatorname{Ric}_f(\Sigma) = A\Sigma A^{\mathsf{T}} + W -
    A\Sigma C^{\mathsf{T}}\bigl(C\Sigma C^{\mathsf{T}} + V\bigr)^{-1}C\Sigma A^{\mathsf{T}}
    \in \mathbb{R}^{n\times n} .
    \]
    The inverse is taken to be $0$ when $C\Sigma C^{\mathsf{T}} + V$ is singular; the results
    only use the map when $V > 0$ and $\Sigma \ge 0$. It is the Riccati step
    (\cref{def:riccatiStep}) of the data $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~25.7, after Proposition~25.6.
  -/)]
noncomputable def kfRic (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A * S * Aᵀ + W - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C * S * Aᵀ

/-- `kfLyap A C W V L Σ`: the covariance map of the observer with gain `L`,
`𝒯_L(Σ) = (A - LC)Σ(A - LC)ᵀ + W + LVLᵀ`, the error covariance after one step of the observer
`x̂⁺ = Ax̂ + Bu + L(y - Cx̂)` when the error before it has covariance `Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Section 25.7, after Proposition 25.6. -/
@[blueprint "def:kfLyap"
  (title := "Observer covariance map")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$ and
    $L \in \mathbb{R}^{n\times p}$. The \emph{covariance map of the observer with gain} $L$
    sends $\Sigma \in \mathbb{R}^{n\times n}$ to
    \[
    \mathcal{T}_L(\Sigma) = (A - LC)\Sigma(A - LC)^{\mathsf{T}} + W + LVL^{\mathsf{T}}
    \in \mathbb{R}^{n\times n} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Section~25.7, after Proposition~25.6.
  -/)]
noncomputable def kfLyap (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (A - L * C) * S * (A - L * C)ᵀ + W + L * V * Lᵀ

/-- `kfPred A B C W V u μ₀ Σ₀ y t`: the Kalman filter recursion run on observed values
`y(0), y(1), …` (a deterministic sequence): the predicted pair `(x̂_{t|t-1}, Σ_{t|t-1})`, from
`(μ₀, Σ₀)`; with `M_t = kfGain C V Σ_{t|t-1}`, the next pair is
`(A(x̂_{t|t-1} + M_t(y(t) - Cx̂_{t|t-1})) + Bu(t), A(Σ_{t|t-1} - M_tCΣ_{t|t-1})Aᵀ + W)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "def:kfPred"
  (title := "Kalman filter: the predictions")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$,
    $u(0), u(1), \ldots \in \mathbb{R}^m$, $\mu_0 \in \mathbb{R}^n$,
    $\Sigma_0 \in \mathbb{R}^{n\times n}$, and let $y(0), y(1), \ldots \in \mathbb{R}^p$ be
    observed values. The \emph{Kalman filter predictions} are the pairs
    $(\hat x_{t\mid t-1}, \Sigma_{t\mid t-1}) \in \mathbb{R}^n \times \mathbb{R}^{n\times n}$,
    $t \ge 0$, defined by $(\hat x_{0\mid -1}, \Sigma_{0\mid -1}) = (\mu_0, \Sigma_0)$ and, with
    $M_t = \Sigma_{t\mid t-1}C^{\mathsf{T}}(C\Sigma_{t\mid t-1}C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}),
    \[
    \begin{aligned}
    \hat x_{t+1\mid t} &= A\bigl(\hat x_{t\mid t-1} + M_t(y(t) - C\hat x_{t\mid t-1})\bigr)
    + Bu(t) ,\\
    \Sigma_{t+1\mid t} &= A\bigl(\Sigma_{t\mid t-1} - M_tC\Sigma_{t\mid t-1}\bigr)A^{\mathsf{T}}
    + W .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)]
noncomputable def kfPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) :
    ℕ → (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ
  | 0 => (μ₀, S₀)
  | t + 1 =>
    let xp := (kfPred A B C W V u μ₀ S₀ y t).1
    let S := (kfPred A B C W V u μ₀ S₀ y t).2
    (A *ᵥ (xp + kfGain C V S *ᵥ (y t - C *ᵥ xp)) + B *ᵥ u t,
      A * (S - kfGain C V S * C * S) * Aᵀ + W)

/-- `kfFilt A B C W V u μ₀ Σ₀ y t`: the filtered pair
`(x̂_{t|t}, Σ_{t|t}) = (x̂ + M_t(y(t) - Cx̂), Σ - M_tCΣ)` computed from the prediction
`(x̂, Σ) = kfPred … t`, with `M_t = kfGain C V Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "def:kfFilt"
  (title := "Kalman filter: the filtered estimates")
  (statement := /-- Let $A, B, C, W, V$, $u(0), u(1), \ldots$, $\mu_0$, $\Sigma_0$ and observed
    values $y(0), y(1), \ldots \in \mathbb{R}^p$ be as in \cref{def:kfPred}, with predictions
    $(\hat x_{t\mid t-1}, \Sigma_{t\mid t-1})$ and
    $M_t = \Sigma_{t\mid t-1}C^{\mathsf{T}}(C\Sigma_{t\mid t-1}C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}). The \emph{filtered estimates} are the pairs
    \[
    \hat x_{t\mid t} = \hat x_{t\mid t-1} + M_t\bigl(y(t) - C\hat x_{t\mid t-1}\bigr), \qquad
    \Sigma_{t\mid t} = \Sigma_{t\mid t-1} - M_tC\Sigma_{t\mid t-1} , \qquad t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)]
noncomputable def kfFilt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ)
    (t : ℕ) : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ :=
  let xp := (kfPred A B C W V u μ₀ S₀ y t).1
  let S := (kfPred A B C W V u μ₀ S₀ y t).2
  (xp + kfGain C V S *ᵥ (y t - C *ᵥ xp), S - kfGain C V S * C * S)

/-- `IsFilterARESolution A C W V Σ`: `Σ` solves the algebraic Riccati equation of the filter for
`(A, C, W, V)`: `Σ = Σᵀ ≥ 0` (`PosSemidef`) and `Σ` is a fixed point of the filter Riccati map
(`kfRic`), `Σ = AΣAᵀ + W - AΣCᵀ(CΣCᵀ + V)⁻¹CΣAᵀ`. The inverse is Mathlib's (`0` for a singular
matrix); no hypothesis on `V` is part of the definition (with `V > 0`, `CΣCᵀ + V > 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.3. -/
@[blueprint "def:isFilterARESolution"
  (title := "Filter algebraic Riccati equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$ and $V \in \mathbb{R}^{p\times p}$. The \emph{algebraic
    Riccati equation} of the filter for $(A, C, W, V)$ is the matrix equation
    \[
    \Sigma = A\Sigma A^{\mathsf{T}} + W - A\Sigma C^{\mathsf{T}}\bigl(C\Sigma C^{\mathsf{T}} +
    V\bigr)^{-1}C\Sigma A^{\mathsf{T}}
    \]
    in the unknown $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$; that is,
    $\Sigma$ is a fixed point of the filter Riccati map $\operatorname{Ric}_f$
    (\cref{def:kfRic}). A \emph{solution} is a $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ satisfying
    it. The inverse is taken to be $0$ when $C\Sigma C^{\mathsf{T}} + V$ is singular; the
    results assume $V > 0$, under which $C\Sigma C^{\mathsf{T}} + V > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.3.
  -/)]
def IsFilterARESolution (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  S.PosSemidef ∧ S = kfRic A C W V S

/-- `IsStabilizingFilterARE A C W V Σ`: `Σ` is a stabilizing solution of the filter algebraic
Riccati equation: it is a solution (`IsFilterARESolution`) and its error matrix `A - LC` is
Schur, where `L = AM` with `M = ΣCᵀ(CΣCᵀ + V)⁻¹` the Kalman gain (`kfGain`), that is,
`L = AΣCᵀ(CΣCᵀ + V)⁻¹` (`isStabilizingFilterARE_iff`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.3. -/
@[blueprint "def:isStabilizingFilterARE"
  (title := "Stabilizing solution of the filter Riccati equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$ and $V \in \mathbb{R}^{p\times p}$. To a solution $\Sigma$ of
    the filter algebraic Riccati equation (\cref{def:isFilterARESolution}) we associate the
    \emph{gain} $L = AM$, where $M = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}), so that
    $L = A\Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$, and the \emph{error matrix}
    $A - LC$. The solution $\Sigma$ is \emph{stabilizing} if $A - LC$ is Schur
    (\cref{def:stability-isSchur}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.3.
  -/)]
def IsStabilizingFilterARE (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsFilterARESolution A C W V S ∧ IsSchur (A - A * kfGain C V S * C)

/-- `observerPred A B C L u ξ y`: the predictions of the time-invariant observer
`x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L(y(t) - Cx̂(t | t-1))` from `x̂(0 | -1) = ξ`, run on the
data sequence `y`; with the steady-state gain it is the steady-state Kalman filter.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "def:observerPred"
  (title := "Predictions of a time-invariant observer")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $L \in \mathbb{R}^{n\times p}$, an input
    $u : \mathbb{N} \to \mathbb{R}^m$, an initial estimate $\xi \in \mathbb{R}^n$ and a data
    sequence $\eta : \mathbb{N} \to \mathbb{R}^p$. The \emph{predictions of the time-invariant
    observer} with gain $L$ run on $\eta$ are defined recursively by
    \[
    \hat x(0 \mid -1) = \xi, \qquad
    \hat x(t+1 \mid t) = A\hat x(t \mid t-1) + Bu(t) + L\bigl(\eta(t) - C\hat x(t \mid t-1)\bigr) .
    \]
    With the steady-state gain $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} +
    V)^{-1}$ it is the \emph{steady-state Kalman filter}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)]
def observerPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (u : ℕ → Fin m → ℝ)
    (ξ : Fin n → ℝ) (y : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => ξ
  | t + 1 => A *ᵥ observerPred A B C L u ξ y t + B *ᵥ u t +
      L *ᵥ (y t - C *ᵥ observerPred A B C L u ξ y t)

/-- Helper (no book label, l25:lem:joseph): `XΣ_eXᵀ = 0` with `Σ_e > 0` forces `X = 0`. -/
lemma eq_zero_of_mul_posDef_mul_transpose_eq_zero {k : ℕ} {Se : Matrix (Fin p) (Fin p) ℝ}
    (hSe : Se.PosDef) (X : Matrix (Fin k) (Fin p) ℝ) (h : X * Se * Xᵀ = 0) : X = 0 := by
  ext i j
  by_contra hne
  have hr : (fun l => X i l) ≠ 0 := fun h0 => hne (by simpa using congrFun h0 j)
  have hpos := hSe.dotProduct_mulVec_pos hr
  have hii := congrFun (congrFun h i) i
  have : (X * Se * Xᵀ) i i = star (fun l => X i l) ⬝ᵥ (Se *ᵥ fun l => X i l) := by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, star_trivial,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this] at hii
  rw [show (0 : Matrix (Fin k) (Fin k) ℝ) i i = 0 from rfl] at hii
  exact (lt_irrefl _ (hii ▸ hpos))

/-- Helper (no book label, l25:thm:steady): the filter Riccati map is the control Riccati map
of the dual system `(Aᵀ, Cᵀ)` (duality with Ch. 21). -/
lemma kfRic_eq_riccatiStep (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    kfRic A C W V = riccatiStep Aᵀ Cᵀ W V := by
  funext S
  simp only [kfRic, riccatiStep, transpose_transpose, add_comm V]
  abel

/-- Helper (no book label, l25:thm:steady): `Mᵀ` Schur implies `M` Schur. -/
lemma isSchur_of_transpose {M : Matrix (Fin n) (Fin n) ℝ} (h : IsSchur Mᵀ) : IsSchur M := by
  rw [isSchur_iff_forall_mem_spectrum] at h ⊢; rwa [spectrum_complexify_transpose] at h

/-- Helper (no book label, l25:pro:random): states of `x(t+1) = Ax(t) + Bu(t)` have finite second
moments. -/
lemma stochSystem_random_input_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t)) :
    ∀ t, HasFiniteSecondMoments (x t) := by
  intro t
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    have h := (by simpa using ih.affine A 0 : HasFiniteSecondMoments fun ω => A *ᵥ x t ω).add'
      (by simpa using (hu t).affine B 0 : HasFiniteSecondMoments fun ω => B *ᵥ u t ω)
    have : x (t + 1) = fun ω => A *ᵥ x t ω + B *ᵥ u t ω := funext (hx t)
    rw [this]; exact h

/-- `l25:pro:random` For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and inputs `u(t)`, the means
satisfy `μ_x(t+1) = Aμ_x(t) + Bμ_u(t)` and the covariances
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ + AΣ_{xu}(t)Bᵀ + BΣ_{ux}(t)Aᵀ`.
DECISION: `x(0)` and every `u(t)` have finite second moments (so that the means and covariances
exist); the states are any sequence of random vectors satisfying the recursion for every outcome;
`Σ_{xu}(t)` is the cross-covariance `crossCovMat (x t) (u t)`. -/
private theorem stochSystem_random_input_moments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t)) (t : ℕ) :
    meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ meanVec (u t) ∧
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ +
      A * crossCovMat (x t) (u t) * Bᵀ + B * crossCovMat (u t) (x t) * Aᵀ := by
  have hxt := stochSystem_random_input_hasFiniteSecondMoments A B x u _hx _hx₀ _hu t
  have hut := _hu t
  have hAx : HasFiniteSecondMoments fun ω => A *ᵥ x t ω := by simpa using hxt.affine A 0
  have hBu : HasFiniteSecondMoments fun ω => B *ᵥ u t ω := by simpa using hut.affine B 0
  have hfun : x (t + 1) = fun ω => A *ᵥ x t ω + B *ᵥ u t ω := funext (_hx t)
  have cc : ∀ {k l : ℕ} {y : Ω → Fin k → ℝ} {z : Ω → Fin l → ℝ}, HasFiniteSecondMoments y →
      HasFiniteSecondMoments z → ∀ (F : Matrix (Fin n) (Fin k) ℝ) (G : Matrix (Fin n) (Fin l) ℝ),
      crossCovMat (fun ω => F *ᵥ y ω) (fun ω => G *ᵥ z ω) = F * crossCovMat y z * Gᵀ := by
    intro k l y z hy hz F G
    simpa using crossCovMat_affine hy hz F 0 G 0
  rw [hfun]
  refine ⟨?_, ?_⟩
  · rw [meanVec_add' hAx hBu]
    rw [show meanVec (fun ω => A *ᵥ x t ω) = A *ᵥ meanVec (x t) by
        simpa using meanVec_affine hxt A 0,
      show meanVec (fun ω => B *ᵥ u t ω) = B *ᵥ meanVec (u t) by
        simpa using meanVec_affine hut B 0]
  · rw [covMat_add' hAx hBu, covMat_eq_crossCovMat, covMat_eq_crossCovMat (fun ω => B *ᵥ u t ω),
      cc hxt hxt, cc hxt hut, cc hut hxt, cc hut hut]
    simp only [covMat_eq_crossCovMat]
    abel

/-- `l25:cor:uncorrelated` If `Σ_{xu}(t) = 0` for every `t`, then
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ`. If moreover `Σ_u(t) = Σ_u` is constant and `A` is Schur, then
`Σ_x(t)` converges, for every `Σ_x(0)`, to the unique solution `Σ_x` of the Stein equation
`Σ_x = AΣ_xAᵀ + BΣ_uBᵀ`.
DECISION: the setting of `random`; "for every `Σ_x(0)`" is the quantification over every system
(every `x(0)`); "the unique solution" is: exactly one solution exists, and the covariances converge
to it. -/
private theorem stochSystem_uncorrelated_input_moments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t))
    (_hxu : ∀ t, crossCovMat (x t) (u t) = 0) :
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ) ∧
    ∀ Su : Matrix (Fin m) (Fin m) ℝ, (∀ t, covMat (u t) = Su) → IsSchur A →
      (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S) := by
  have h1 : ∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ := by
    intro t
    rw [(stochSystem_random_input_moments A B x u _hx _hx₀ _hu t).2,
      crossCovMat_comm (x t) (u t), _hxu]
    simp
  refine ⟨h1, fun Su hSu hA => ?_⟩
  have hpsd : (B * Su * Bᵀ).PosSemidef := by
    rw [← hSu 0]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (covMat_posSemidef (_hu 0)).mul_mul_conjTranspose_same B
  obtain ⟨-, hS, huniq, -⟩ := stein_series hA hpsd
  refine ⟨⟨_, hS, fun S hS' => huniq S hS'⟩, fun S hS' => ?_⟩
  have hD : ∀ t, covMat (x t) - S = A ^ t * (covMat (x 0) - S) * Aᵀ ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc covMat (x (t + 1)) - S = A * (covMat (x t) - S) * Aᵀ := by
            rw [h1, hSu]
            conv_lhs => rw [hS']
            simp only [Matrix.mul_sub, Matrix.sub_mul]
            abel
        _ = A ^ (t + 1) * (covMat (x 0) - S) * Aᵀ ^ (t + 1) := by
            rw [ih, pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
  have := (tendsto_pow_conj_zero hA (covMat (x 0) - S)).add_const S
  simp only [zero_add, ← hD, sub_add_cancel] at this
  exact this

/-- `l25:def:model` A linear Gauss–Markov model: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`y(t) = Cx(t) + v(t)`, `t ≥ 0`, with (i) the deterministic known input `u`; (ii) `w(t) ~ 𝒩(0, W)`,
`W = Wᵀ ≥ 0`; (iii) `v(t) ~ 𝒩(0, V)`, `V = Vᵀ > 0`; (iv) `x(0) ~ 𝒩(μ₀, Σ₀)`, `Σ₀ ≥ 0`;
(v) `x(0), w(0), w(1), …, v(0), v(1), …` independent.
DECISION: the `IsGaussMarkov` (`w(t)`, `x(0)` possibly degenerate: Ch. 24's
`IsGaussianVecPSD`; `v(t)` with `V > 0`: `IsGaussianVec`; all noises measurable; independence of
the generated σ-algebras),
`gmState` (Ch. 23 `stochTraj` from time 0) and `gmOutput`; state and output are stated by their
recursion. -/
private theorem isGaussMarkov_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    (IsGaussMarkov W V μ₀ S₀ x₀ w v ↔
      V.PosDef ∧ (∀ t, IsGaussianVecPSD (w t) 0 W) ∧ (∀ t, IsGaussianVec (v t) 0 V) ∧
      IsGaussianVecPSD x₀ μ₀ S₀ ∧ Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧
      (∀ t, Measurable (v t)) ∧
      iIndep (fun i : Option (ℕ ⊕ ℕ) => i.elim (MeasurableSpace.comap x₀ inferInstance)
        (Sum.elim (fun t => MeasurableSpace.comap (w t) inferInstance)
          (fun t => MeasurableSpace.comap (v t) inferInstance))) volume) ∧
    gmState A B u x₀ w 0 = x₀ ∧
    (∀ t ω, gmState A B u x₀ w (t + 1) ω =
      A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t + w t ω) ∧
    (∀ t ω, gmOutput C (gmState A B u x₀ w) v t ω = C *ᵥ gmState A B u x₀ w t ω + v t ω) ∧
    (IsGaussMarkov W V μ₀ S₀ x₀ w v → W.PosSemidef ∧ S₀.PosSemidef) := by
  have hfun : (fun i : Option (ℕ ⊕ ℕ) => match i with
      | none => MeasurableSpace.comap x₀ inferInstance
      | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
      | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance) =
      fun i : Option (ℕ ⊕ ℕ) => i.elim (MeasurableSpace.comap x₀ inferInstance)
        (Sum.elim (fun t => MeasurableSpace.comap (w t) inferInstance)
          (fun t => MeasurableSpace.comap (v t) inferInstance)) := by
    funext i; rcases i with _ | _ | _ <;> rfl
  refine ⟨?_, rfl, fun t ω => ?_, fun t ω => rfl,
    fun h => ⟨(h.2.1 0).2.1, h.2.2.2.1.2.1⟩⟩
  · unfold IsGaussMarkov
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, by convert h8 using 2; exact congrFun hfun.symm _⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, by convert h8 using 2⟩
  exact stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω

/-- Helper (no book label, l25:pro:moments): a possibly degenerate Gaussian `x ~ 𝒩(μ, Σ)` has
finite second moments, mean `μ` and covariance `Σ`. -/
lemma IsGaussianVecPSD.moments [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hx : IsGaussianVecPSD x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S := by
  obtain ⟨-, -, k, G, w, hG, hw, hxw⟩ := hx
  obtain ⟨hwF, hwm, hwc⟩ := isGaussianVec_moments w 0 1 hw
  have hx' : x = fun ω => G *ᵥ w ω + μ := funext fun ω => by rw [hxw, add_comm]
  subst hx'
  refine ⟨hwF.affine G μ, by rw [meanVec_affine hwF, hwm, mulVec_zero, zero_add], ?_⟩
  rw [covMat_eq_crossCovMat, crossCovMat_affine hwF hwF, ← covMat_eq_crossCovMat, hwc,
    Matrix.mul_one, hG]

/-- Helper (no book label, l25:pro:properties): the `n × r` factor `diag(√λ)` restricted to the
columns with `λᵢ ≠ 0`. -/
noncomputable def facQ (ev : Fin n → ℝ) : Matrix (Fin n) {i // ev i ≠ 0} ℝ :=
  Matrix.of fun l t => if l = t.1 then √(ev l) else 0

/-- Helper (no book label, l25:pro:properties): the left inverse of `facQ`. -/
noncomputable def facQ' (ev : Fin n → ℝ) : Matrix {i // ev i ≠ 0} (Fin n) ℝ :=
  Matrix.of fun t l => if l = t.1 then 1 / √(ev l) else 0

/-- Helper (no book label, l25:pro:properties): for `λ ≥ 0`, `QQᵀ = diag λ` and `Q'Q = 1`. -/
lemma facQ_spec (ev : Fin n → ℝ) (hev : ∀ i, 0 ≤ ev i) :
    facQ ev * (facQ ev)ᵀ = diagonal ev ∧ facQ' ev * facQ ev = 1 := by
  constructor
  · ext l l'
    rw [Matrix.mul_apply, diagonal_apply]
    simp only [transpose_apply, facQ, of_apply]
    by_cases hl : ev l = 0
    · simp [hl]
    · rw [Fintype.sum_eq_single ⟨l, hl⟩]
      · by_cases h : l = l'
        · subst h; simp [Real.mul_self_sqrt (hev l)]
        · simp [h, Ne.symm h]
      · intro t ht
        have : l ≠ t.1 := fun h => ht (Subtype.ext h.symm)
        simp [this]
  · ext t t'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [facQ, facQ', of_apply]
    rw [Fintype.sum_eq_single t.1]
    · by_cases h : t = t'
      · subst h
        have := Real.sqrt_pos.mpr (lt_of_le_of_ne (hev t.1) (Ne.symm t.2))
        simp [this.ne']
      · have : t.1 ≠ t'.1 := fun h' => h (Subtype.ext h')
        simp [h, this]
    · intro l hl; simp [hl]

/-- Helper (no book label, l25:pro:properties): `Σ ≥ 0` factors as `Σ = GGᵀ` with `G` having a
left inverse `M` (`MG = 1`), over some finite index type. -/
lemma exists_factor_leftInv_aux {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (G : Matrix (Fin n) T ℝ)
      (M : Matrix T (Fin n) ℝ), G * Gᵀ = S ∧ M * G = 1 := by
  set hA := hS.1
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hSU : S = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  obtain ⟨h1, h2⟩ := facQ_spec hA.eigenvalues hS.eigenvalues_nonneg
  refine ⟨_, inferInstance, inferInstance, U * facQ hA.eigenvalues, facQ' hA.eigenvalues * Uᵀ,
    ?_, ?_⟩
  · refine Eq.trans ?_ hSU.symm
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul, h2]

/-- Helper (no book label, l25:pro:properties): `Σ ≥ 0` factors as `Σ = GGᵀ` with
`G ∈ ℝ^{n×r}` having a left inverse `M ∈ ℝ^{r×n}` (`MG = I_r`). -/
lemma exists_factor_leftInv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ∃ (r : ℕ) (G : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin n) ℝ),
      G * Gᵀ = S ∧ M * G = 1 := by
  obtain ⟨T, _, _, G, M, hGG, hMG⟩ := exists_factor_leftInv_aux hS
  set e := Fintype.equivFin T
  refine ⟨Fintype.card T, G.submatrix id e.symm, M.submatrix e.symm id, ?_, ?_⟩
  · rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id, hGG]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hMG, submatrix_one_equiv]

/-- Helper (no book label, l25:pro:properties): if `GGᵀ = Σ = G₀G₀ᵀ` and `MG = 1`, then
`GMG₀ = G₀` (`GM` is the identity on the range of `G₀`). -/
lemma mul_leftInv_mul_eq {k r : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin n) (Fin r) ℝ}
    {M : Matrix (Fin r) (Fin n) ℝ} {G₀ : Matrix (Fin n) (Fin k) ℝ} (hGG : G * Gᵀ = S)
    (hMG : M * G = 1) (hG₀ : G₀ * G₀ᵀ = S) : G * M * G₀ = G₀ := by
  set P := G * M
  have hPS : P * S = S := by
    rw [← hGG, ← Matrix.mul_assoc, Matrix.mul_assoc G M G, hMG, Matrix.mul_one]
  have hSt : Sᵀ = S := by rw [← hGG, transpose_mul, transpose_transpose]
  have hSP : S * Pᵀ = S := by
    have := congrArg transpose hPS; rwa [transpose_mul, hSt] at this
  set A := (1 - P) * G₀
  have hA : A * Aᵀ = 0 := by
    have : A * Aᵀ = (1 - P) * S * (1 - Pᵀ) := by
      simp only [A, transpose_mul, transpose_sub, transpose_one, ← hG₀, Matrix.mul_assoc]
    rw [this]
    have e1 : (1 - P) * S * (1 - Pᵀ) = S - P * S - S * Pᵀ + P * S * Pᵀ := by noncomm_ring
    rw [e1, hPS, hSP]; abel
  have hA0 : A = 0 := by
    have := (Matrix.conjTranspose_mul_self_eq_zero (A := Aᵀ)).mp (by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]; exact hA)
    rw [← transpose_transpose A, this, transpose_zero]
  have : G₀ - P * G₀ = 0 := by rw [← hA0]; simp only [A, Matrix.sub_mul, Matrix.one_mul]
  exact (sub_eq_zero.mp this).symm

/-- Helper (no book label, l25:pro:properties): a standard Gaussian vector has a Gaussian law in
Mathlib's sense. -/
lemma IsGaussianVec.hasGaussianLaw_std {k : ℕ} {w : Ω → Fin k → ℝ} (hw : IsGaussianVec w 0 1) :
    HasGaussianLaw w volume := by
  have : IsGaussian (volume.map w) := hw.2.2.2 ▸ isGaussian_gaussianMeasure 0 1 PosDef.one
  exact IsGaussian.hasGaussianLaw hw.2.2.1.aemeasurable

/-- Helper (no book label, l25:pro:properties): σ(x)-measurable standardization of a possibly
degenerate Gaussian `x ~ 𝒩(μ, Σ)`: `x = μ + Gξ` with `GGᵀ = Σ` and `ξ = M(x - μ)` standard. -/
theorem IsGaussianVecPSD.exists_std [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hx : IsGaussianVecPSD x μ S) :
    ∃ (r : ℕ) (G : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin r) (Fin n) ℝ),
      G * Gᵀ = S ∧ IsGaussianVec (fun ω => M *ᵥ (x ω - μ)) 0 1 ∧
      ∀ ω, x ω = μ + G *ᵥ (M *ᵥ (x ω - μ)) := by
  obtain ⟨-, hSpsd, k, G₀, w, hGG0, hw, hxw⟩ := hx
  obtain ⟨r, G, M, hGG, hMG⟩ := exists_factor_leftInv hSpsd
  have hxi : ∀ ω, x ω - μ = G₀ *ᵥ w ω := fun ω => by rw [hxw, add_sub_cancel_left]
  have hξ : (fun ω => M *ᵥ (x ω - μ)) = fun ω => (M * G₀) *ᵥ w ω := by
    funext ω; rw [hxi, mulVec_mulVec]
  refine ⟨r, G, M, hGG, ?_, fun ω => ?_⟩
  · rw [hξ]
    obtain ⟨hfm, hmw, hcw⟩ := isGaussianVec_moments w 0 1 hw
    obtain ⟨-, hm, hc⟩ := meanVec_covMat_affine w hfm (M * G₀) 0
    simp only [add_zero] at hm hc
    let L : (Fin k → ℝ) →L[ℝ] (Fin r → ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (M * G₀))
    have hmeas : Measurable fun ω => (M * G₀) *ᵥ w ω := L.continuous.measurable.comp hw.2.2.1
    have hgl : HasGaussianLaw (fun ω => (M * G₀) *ᵥ w ω) volume :=
      hw.hasGaussianLaw_std.map_fun L
    refine ⟨transpose_one, PosDef.one, hmeas,
      map_eq_gaussianMeasure_of_hasGaussianLaw hgl hmeas 0 1 PosDef.one ?_ ?_⟩
    · rw [hm, hmw, mulVec_zero]
    · rw [hc, hcw, Matrix.mul_one, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G₀,
        hGG0, ← hGG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMG, Matrix.one_mul,
        ← transpose_mul, hMG, transpose_one]
  · rw [hxi ω, mulVec_mulVec, mulVec_mulVec,
      mul_leftInv_mul_eq hGG hMG hGG0, ← hxi ω, add_sub_cancel]

/-- Helper (no book label, l25:pro:properties): the concatenation of independent standard Gaussian
vectors `ξ₀, …, ξ_{N-1}` (indexed through `finSigmaFinEquiv`) is a standard Gaussian vector. -/
theorem isGaussianVec_sigma_std [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {r : Fin N → ℕ} (ξ : (i : Fin N) → Ω → Fin (r i) → ℝ)
    (hξ : ∀ i, IsGaussianVec (ξ i) 0 1) (hind : iIndepFun ξ volume) :
    IsGaussianVec (fun ω (j : Fin (∑ i, r i)) =>
      ξ (finSigmaFinEquiv.symm j).1 ω (finSigmaFinEquiv.symm j).2) 0 1 := by
  set e : (i : Fin N) × Fin (r i) ≃ Fin (∑ i, r i) := finSigmaFinEquiv
  set z : Ω → Fin (∑ i, r i) → ℝ := fun ω j => ξ (e.symm j).1 ω (e.symm j).2 with hz
  let L : ((i : Fin N) → Fin (r i) → ℝ) →L[ℝ] (Fin (∑ i, r i) → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (r (e.symm j).1) => ℝ)
        (e.symm j).2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin N => Fin (r i) → ℝ) (e.symm j).1)
  have hjoint : HasGaussianLaw (fun ω => (ξ · ω)) volume :=
    iIndepFun.hasGaussianLaw (fun i => (hξ i).hasGaussianLaw_std) hind
  have hgl : HasGaussianLaw z volume := hjoint.map_fun L
  have hmeas : Measurable z :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp (hξ (e.symm j).1).2.2.1
  have hmom := fun i => isGaussianVec_moments (ξ i) 0 1 (hξ i)
  have hzi : ∀ ω i k, z ω (e ⟨i, k⟩) = ξ i ω k := by
    intro ω i k
    change ξ (e.symm (e ⟨i, k⟩)).1 ω (e.symm (e ⟨i, k⟩)).2 = ξ i ω k
    rw [Equiv.symm_apply_apply]
  have hmean : meanVec z = 0 := by
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
    have := congrFun (hmom i).2.1 k
    simp only [meanVec, hzi, Pi.zero_apply] at this ⊢
    exact this
  have hcov : covMat z = 1 := by
    ext j j'
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective j
    obtain ⟨⟨i', k'⟩, rfl⟩ := e.surjective j'
    have hmz : ∀ i k, meanVec z (e ⟨i, k⟩) = meanVec (ξ i) k := by
      intro i k; simp only [meanVec, hzi]
    simp only [covMat, of_apply, hmz, hzi]
    simp only [Matrix.one_apply, e.injective.eq_iff]
    by_cases h : i = i'
    · subst h
      have := congrFun (congrFun (hmom i).2.2 k) k'
      simp only [covMat, of_apply] at this
      rw [this, Matrix.one_apply]
      simp
    · have := congrFun (congrFun (crossCovMat_eq_zero_of_indepFun (hmom i).1 (hmom i').1
        (hind.indepFun h)) k) k'
      simp only [crossCovMat, of_apply, Matrix.zero_apply] at this
      rw [this]; simp [h]
  exact ⟨transpose_one, PosDef.one, hmeas,
    map_eq_gaussianMeasure_of_hasGaussianLaw hgl hmeas 0 1 PosDef.one hmean hcov⟩

/-- Helper (no book label, l25:lem:conditioning): translating `𝒩(0, Σ)` by `m` gives `𝒩(m, Σ)`. -/
lemma gaussianMeasurePSD_map_add {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (S : Matrix ι ι ℝ) :
    (gaussianMeasurePSD 0 S).map (fun u => m + u) = gaussianMeasurePSD m S := by
  simp only [gaussianMeasurePSD, multivariateGaussian]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp

/-- Helper (no book label, l25:def:hat): in the linear Gauss–Markov model every state has finite
second moments. -/
lemma gmState_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    HasFiniteSecondMoments (gmState A B u x₀ w t) := by
  have hw : ∀ t, HasFiniteSecondMoments (fun ω => B *ᵥ u t + w t ω) := by
    intro t
    have := ((hgm.2.1 t).moments.1).affine 1 (B *ᵥ u t)
    simpa [one_mulVec, add_comm] using this
  refine stochSystem_random_input_hasFiniteSecondMoments A 1 (gmState A B u x₀ w)
    (fun t ω => B *ᵥ u t + w t ω) (fun t ω => ?_) hgm.2.2.2.1.moments.1 hw t
  rw [gmState, stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω, one_mulVec, add_assoc]

/-- Helper (no book label, l25:pro:properties): `f` is an affine function `c + LΞ` of the
stack `Ξ`, outcome by outcome. -/
def IsAffineIn {K : ℕ} {ι : Type*} [Fintype ι] (Ξ : Ω → Fin K → ℝ) (f : Ω → ι → ℝ) : Prop :=
  ∃ (c : ι → ℝ) (L : Matrix ι (Fin K) ℝ), ∀ ω, f ω = c + L *ᵥ Ξ ω

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

/-- Helper (no book label, l25:pro:properties): an affine function of a standard Gaussian stack
is a (possibly degenerate) Gaussian vector. -/
theorem IsAffineIn.isGaussianVecPSD [DecidableEq ι] {f : Ω → ι → ℝ}
    (hΞ : IsGaussianVec Ξ 0 1) (hf : IsAffineIn Ξ f) : ∃ μ S, IsGaussianVecPSD f μ S := by
  obtain ⟨c, L, hL⟩ := hf
  refine ⟨c, L * Lᵀ, by rw [transpose_mul, transpose_transpose], ?_, K, L, Ξ, rfl, hΞ, hL⟩
  simpa using posSemidef_self_mul_conjTranspose L
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

/-- Helper (no book label, l25:pro:properties): an affine function of a standard Gaussian stack
is Gaussian with its own mean and covariance. -/
theorem IsAffineIn.isGaussianVecPSD_moments [IsProbabilityMeasure (volume : Measure Ω)]
    {f : Ω → Fin n → ℝ} (hΞ : IsGaussianVec Ξ 0 1) (hf : IsAffineIn Ξ f) :
    IsGaussianVecPSD f (meanVec f) (covMat f) := by
  obtain ⟨μ, S, h⟩ := hf.isGaussianVecPSD hΞ
  obtain ⟨-, hm, hc⟩ := h.moments
  rwa [hm, hc]
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): constants are affine in any stack. -/
theorem isAffineIn_const (c : ι → ℝ) : IsAffineIn Ξ (fun _ => c) :=
  ⟨c, 0, fun ω => by rw [zero_mulVec, add_zero]⟩
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): coordinates of the stack are affine in it. -/
theorem isAffineIn_proj (π : ι → Fin K) : IsAffineIn Ξ (fun ω k => Ξ ω (π k)) := by
  classical
  refine ⟨0, Matrix.of fun k j => if j = π k then 1 else 0, fun ω => ?_⟩
  funext k
  simp [mulVec, dotProduct]
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): concatenation preserves affinity. -/
theorem IsAffineIn.sumElim {f : Ω → ι → ℝ} {g : Ω → κ → ℝ} (hf : IsAffineIn Ξ f)
    (hg : IsAffineIn Ξ g) : IsAffineIn Ξ (fun ω => Sum.elim (f ω) (g ω)) := by
  obtain ⟨c, L, hL⟩ := hf
  obtain ⟨d, M, hM⟩ := hg
  refine ⟨Sum.elim c d, Matrix.fromRows L M, fun ω => ?_⟩
  funext k
  rcases k with k | k <;> simp [hL, hM, fromRows_mulVec]
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): a linear image plus a constant of an affine
function is affine. -/
theorem IsAffineIn.mulVec_add {f : Ω → ι → ℝ} (hf : IsAffineIn Ξ f) (F : Matrix κ ι ℝ)
    (d : κ → ℝ) : IsAffineIn Ξ (fun ω => F *ᵥ f ω + d) := by
  obtain ⟨c, L, hL⟩ := hf
  refine ⟨F *ᵥ c + d, F * L, fun ω => ?_⟩
  beta_reduce
  rw [hL, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
  abel
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): a linear image of an affine function is
affine. -/
theorem IsAffineIn.mulVec {f : Ω → ι → ℝ} (hf : IsAffineIn Ξ f) (F : Matrix κ ι ℝ) :
    IsAffineIn Ξ (fun ω => F *ᵥ f ω) := by
  simpa using hf.mulVec_add F 0
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): sums of affine functions are affine. -/
theorem IsAffineIn.add {f g : Ω → ι → ℝ} (hf : IsAffineIn Ξ f) (hg : IsAffineIn Ξ g) :
    IsAffineIn Ξ (fun ω => f ω + g ω) := by
  obtain ⟨c, L, hL⟩ := hf
  obtain ⟨d, M, hM⟩ := hg
  refine ⟨c + d, L + M, fun ω => ?_⟩
  beta_reduce
  rw [hL, hM, add_mulVec]
  abel
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): adding a constant preserves affinity. -/
theorem IsAffineIn.add_const {f : Ω → ι → ℝ} (hf : IsAffineIn Ξ f) (d : ι → ℝ) :
    IsAffineIn Ξ (fun ω => f ω + d) :=
  hf.add (isAffineIn_const d)
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): selecting coordinates of an affine function is
affine. -/
theorem IsAffineIn.comp {f : Ω → ι → ℝ} (hf : IsAffineIn Ξ f) (τ : κ → ι) :
    IsAffineIn Ξ (fun ω j => f ω (τ j)) := by
  obtain ⟨c, L, hL⟩ := hf
  refine ⟨fun j => c (τ j), Matrix.of fun j k => L (τ j) k, fun ω => ?_⟩
  funext j
  simp only [hL, Pi.add_apply]
  rfl
end

section
variable {K : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {Ξ : Ω → Fin K → ℝ}

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): stacking finitely many members of a family of
affine functions (times `σ j < T`, coordinates `τ j`) is affine. -/
theorem isAffineIn_select {d : ℕ} {T : ℕ} (f : ℕ → Ω → Fin d → ℝ)
    (hf : ∀ s, s < T → IsAffineIn Ξ (f s)) (σ : κ → ℕ) (hσ : ∀ j, σ j < T) (τ : κ → Fin d) :
    IsAffineIn Ξ (fun ω j => f (σ j) ω (τ j)) := by
  choose c L hL using hf
  refine ⟨fun j => c (σ j) (hσ j) (τ j), Matrix.of fun j k => L (σ j) (hσ j) (τ j) k,
    fun ω => ?_⟩
  funext j
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, of_apply]
  rw [hL (σ j) (hσ j) ω]
  simp [Matrix.mulVec, dotProduct]
end

/-- Helper (no book label, l25:pro:properties): a possibly degenerate Gaussian `X` is `μ + Gξ`
for a standard `ξ` that is a function of `X` (`σ(ξ) ≤ σ(X)`). -/
theorem IsGaussianVecPSD.exists_std_le [IsProbabilityMeasure (volume : Measure Ω)] {d : ℕ}
    {X : Ω → Fin d → ℝ} {μ : Fin d → ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hX : IsGaussianVecPSD X μ S) :
    ∃ (r : ℕ) (ξ : Ω → Fin r → ℝ) (G : Matrix (Fin d) (Fin r) ℝ), IsGaussianVec ξ 0 1 ∧
      MeasurableSpace.comap ξ inferInstance ≤ MeasurableSpace.comap X inferInstance ∧
      ∀ ω, X ω = μ + G *ᵥ ξ ω := by
  obtain ⟨r, G, M, -, hstd, hrec⟩ := hX.exists_std
  refine ⟨r, _, G, hstd, ?_, hrec⟩
  have hh : Measurable fun z : Fin d → ℝ => M *ᵥ (z - μ) :=
    (Continuous.matrix_mulVec continuous_const (continuous_id.sub continuous_const)).measurable
  exact (hh.comp (comap_measurable X)).comap_le

/-- Helper (no book label, l25:pro:properties): in the linear Gauss–Markov model, the initial
state, the noises up to time `T`, the states and the outputs up to time `T` are all affine in one
standard Gaussian stack `Ξ`. -/
theorem gm_affine_stack [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (T : ℕ) :
    ∃ (K : ℕ) (Ξ : Ω → Fin K → ℝ), IsGaussianVec Ξ 0 1 ∧
      (∀ s, s ≤ T → IsAffineIn Ξ (gmState A B u x₀ w s)) ∧
      (∀ s, s ≤ T → IsAffineIn Ξ (gmOutput C (gmState A B u x₀ w) v s)) ∧
      (∀ s, s ≤ T → IsAffineIn Ξ (w s)) ∧ (∀ s, s ≤ T → IsAffineIn Ξ (v s)) := by
  obtain ⟨hV, hw, hv, hx₀, hx₀m, hwm, hvm, hind⟩ := hgm
  obtain ⟨r0, ξ0, G0, hξ0, hle0, hrec0⟩ := hx₀.exists_std_le
  have hw' := fun t => (hw t).exists_std_le
  have hv' := fun t => ((isGaussianVecPSD_iff_isGaussianVec (v t) 0 V hV (hv t).1).2
    (hv t)).exists_std_le
  choose rw ξw Gw hξw hlew hrecw using hw'
  choose rv ξv Gv hξv hlev hrecv using hv'
  let rr : Option (ℕ ⊕ ℕ) → ℕ := fun j => match j with
    | none => r0
    | some (Sum.inl t) => rw t
    | some (Sum.inr t) => rv t
  let ξξ : (j : Option (ℕ ⊕ ℕ)) → Ω → Fin (rr j) → ℝ := fun j => match j with
    | none => ξ0
    | some (Sum.inl t) => ξw t
    | some (Sum.inr t) => ξv t
  have hξξ : ∀ j, IsGaussianVec (ξξ j) 0 1 := by
    rintro (_ | t | t)
    exacts [hξ0, hξw t, hξv t]
  have hindξ : iIndepFun ξξ volume := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le hind ?_
    rintro (_ | t | t)
    exacts [hle0, hlew t, hlev t]
  -- restrict to the finitely many pieces up to time `T`
  let ι := Option (Fin (T + 1) ⊕ Fin (T + 1))
  let e₀ : ι → Option (ℕ ⊕ ℕ) := Option.map (Sum.map Fin.val Fin.val)
  have he₀ : Function.Injective e₀ :=
    Option.map_injective (Sum.map_injective.2 ⟨Fin.val_injective, Fin.val_injective⟩)
  let N := Fintype.card ι
  let eN : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin N → Option (ℕ ⊕ ℕ) := fun i => e₀ (eN i)
  have he : Function.Injective e := he₀.comp eN.injective
  let ξ : (i : Fin N) → Ω → Fin (rr (e i)) → ℝ := fun i => ξξ (e i)
  have hind' : iIndepFun ξ volume := hindξ.precomp he
  have hstd := isGaussianVec_sigma_std ξ (fun i => hξξ (e i)) hind'
  set Ξ : Ω → Fin (∑ i, rr (e i)) → ℝ := fun ω j =>
    ξ (finSigmaFinEquiv.symm j).1 ω (finSigmaFinEquiv.symm j).2 with hΞ
  have hpiece : ∀ i, IsAffineIn Ξ (ξ i) := by
    intro i
    have := isAffineIn_proj (Ξ := Ξ) (fun k : Fin (rr (e i)) => finSigmaFinEquiv ⟨i, k⟩)
    convert this using 2 with ω
    funext k
    simp only [hΞ]
    rw [Equiv.symm_apply_apply]
  have hrange : ∀ j : ι, IsAffineIn Ξ (ξξ (e₀ j)) := by
    intro j
    obtain ⟨i, rfl⟩ := eN.surjective j
    exact hpiece i
  have hX0 : IsAffineIn Ξ x₀ := by
    have h := (hrange none).mulVec_add G0 μ₀
    convert h using 2 with ω
    rw [hrec0 ω, add_comm]
    rfl
  have hW : ∀ s, s ≤ T → IsAffineIn Ξ (w s) := by
    intro s hs
    have h := (hrange (some (Sum.inl ⟨s, by omega⟩))).mulVec (Gw s)
    convert h using 2 with ω
    rw [hrecw s ω, zero_add]
    rfl
  have hVv : ∀ s, s ≤ T → IsAffineIn Ξ (v s) := by
    intro s hs
    have h := (hrange (some (Sum.inr ⟨s, by omega⟩))).mulVec (Gv s)
    convert h using 2 with ω
    rw [hrecv s ω, zero_add]
    rfl
  have hX : ∀ s, s ≤ T → IsAffineIn Ξ (gmState A B u x₀ w s) := by
    intro s
    induction s with
    | zero => intro _; exact hX0
    | succ s ih =>
      intro hs
      have h := ((ih (by omega)).mulVec_add A (B *ᵥ u s)).add (hW s (by omega))
      convert h using 2 with ω
      rw [gmState, stochTraj_succ A B x₀ w _ (Nat.zero_le s) ω]
  refine ⟨_, Ξ, hstd, hX, fun s hs => ?_, hW, hVv⟩
  exact ((hX s hs).mulVec C).add (hVv s hs)

/-- Helper (no book label, l25:pro:properties): the σ-algebras of the model's independent
primitives `x(0)`, `w(t)`, `v(t)`. -/
abbrev gmSigma (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    Option (ℕ ⊕ ℕ) → MeasurableSpace Ω :=
  fun i => i.elim (MeasurableSpace.comap x₀ inferInstance)
    (Sum.elim (fun t => MeasurableSpace.comap (w t) inferInstance)
      (fun t => MeasurableSpace.comap (v t) inferInstance))

/-- Helper (no book label, l25:pro:properties): the primitives `x(0)`, `w(j)` for `j < t` and
`v(j)` for `j < k`. -/
def gmIdx (t k : ℕ) : Set (Option (ℕ ⊕ ℕ)) :=
  {i | i.elim True (Sum.elim (fun j => j < t) (fun j => j < k))}

/-- Helper (no book label, l25:pro:properties): the σ-algebra generated by `x(0)`, `w(j)`, `j < t`
and `v(j)`, `j < k`. -/
abbrev gmPast (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (t k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ i ∈ gmIdx t k, gmSigma x₀ w v i

/-- Helper (no book label, l25:pro:properties): the model's independence, as `iIndep` of
`gmSigma`. -/
lemma IsGaussMarkov.iIndep_gmSigma {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    iIndep (gmSigma x₀ w v) volume := by
  convert hgm.2.2.2.2.2.2.2 using 1
  funext i; rcases i with _ | _ | _ <;> rfl

/-- Helper (no book label, l25:pro:properties): each primitive σ-algebra is a sub-σ-algebra. -/
lemma IsGaussMarkov.gmSigma_le {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (i : Option (ℕ ⊕ ℕ)) : gmSigma x₀ w v i ≤ (inferInstance : MeasurableSpace Ω) := by
  rcases i with _ | t | t
  · exact hgm.2.2.2.2.1.comap_le
  · exact (hgm.2.2.2.2.2.1 t).comap_le
  · exact (hgm.2.2.2.2.2.2.1 t).comap_le

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): a primitive in the index set lies below the
past. -/
lemma gmSigma_le_gmPast {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ}
    {t k : ℕ} {i : Option (ℕ ⊕ ℕ)} (hi : i ∈ gmIdx t k) :
    gmSigma x₀ w v i ≤ gmPast x₀ w v t k :=
  le_iSup₂ (f := fun i (_ : i ∈ gmIdx t k) => gmSigma x₀ w v i) i hi

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): `x(s)` is measurable with respect to the
σ-algebra of `x(0)` and `w(j)`, `j < t`, for `s ≤ t`. -/
lemma gmState_measurable_past (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    {s t : ℕ} (k : ℕ) (hst : s ≤ t) :
    Measurable[gmPast x₀ w v t k] (gmState A B u x₀ w s) := by
  induction s with
  | zero =>
    exact (comap_measurable x₀).mono (gmSigma_le_gmPast (show none ∈ gmIdx t k from trivial))
      le_rfl
  | succ s ih =>
    have hw : Measurable[gmPast x₀ w v t k] (w s) :=
      (comap_measurable (w s)).mono
        (gmSigma_le_gmPast (show some (Sum.inl s) ∈ gmIdx t k from (show s < t by omega)))
        le_rfl
    have heq : gmState A B u x₀ w (s + 1) =
        fun ω => A *ᵥ gmState A B u x₀ w s ω + B *ᵥ u s + w s ω := by
      funext ω; exact stochTraj_succ A B x₀ w _ (Nat.zero_le s) ω
    rw [heq]
    have hl : Measurable fun z : Fin n → ℝ => A *ᵥ z :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
    exact ((hl.comp (ih (by omega))).add_const _).add hw

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): `y(s)` is measurable with respect to
`gmPast t k` for `s ≤ t`, `s < k`. -/
lemma gmOutput_measurable_past (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) {s t k : ℕ} (hst : s ≤ t) (hsk : s < k) :
    Measurable[gmPast x₀ w v t k] (gmOutput C (gmState A B u x₀ w) v s) := by
  have hv : Measurable[gmPast x₀ w v t k] (v s) :=
    (comap_measurable (v s)).mono
      (gmSigma_le_gmPast (show some (Sum.inr s) ∈ gmIdx t k from hsk)) le_rfl
  have hl : Measurable fun z : Fin n → ℝ => C *ᵥ z :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin C)).measurable
  exact (hl.comp (gmState_measurable_past A B u x₀ w v k hst)).add hv

/-- Helper (no book label, l25:pro:properties): `w(t)` is independent of `gmPast t k`. -/
lemma IsGaussMarkov.indep_w_past {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    Indep (MeasurableSpace.comap (w t) inferInstance) (gmPast x₀ w v t k) volume := by
  have h := indep_iSup_of_disjoint hgm.gmSigma_le hgm.iIndep_gmSigma
    (S := {some (Sum.inl t)}) (T := gmIdx t k) (by
      rw [Set.disjoint_singleton_left]; exact fun h => lt_irrefl t h)
  simpa [iSup_singleton, gmSigma, gmPast] using h

/-- Helper (no book label, l25:pro:properties): `v(k)` is independent of `gmPast t k`. -/
lemma IsGaussMarkov.indep_v_past {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    Indep (MeasurableSpace.comap (v k) inferInstance) (gmPast x₀ w v t k) volume := by
  have h := indep_iSup_of_disjoint hgm.gmSigma_le hgm.iIndep_gmSigma
    (S := {some (Sum.inr k)}) (T := gmIdx t k) (by
      rw [Set.disjoint_singleton_left]; exact fun h => lt_irrefl k h)
  simpa [iSup_singleton, gmSigma, gmPast] using h

/-- Helper (no book label, l25:pro:properties): an independent `IndepFun` from measurability with
respect to independent σ-algebras. -/
lemma indepFun_of_measurable_indep {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {m₁ m₂ : MeasurableSpace Ω} (h : Indep m₁ m₂ volume) {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) : IndepFun f g volume := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h hf.comap_le) hg.comap_le

/-- Helper (no book label, l25:pro:properties): if `r` is independent of `e` and `z = g(e) + r`,
the conditional distribution of `z` given `e = c` is the law of `g(c) + r` (any measurable
`e`). -/
lemma condDistrib_comp_add_indep [IsProbabilityMeasure (volume : Measure Ω)] {a : ℕ}
    {β : Type*} [MeasurableSpace β]
    (e : Ω → β) (r : Ω → Fin a → ℝ) (he : Measurable e) (hr : Measurable r)
    (hind : IndepFun e r) (g : β → Fin a → ℝ) (hg : Measurable g) :
    condDistrib (fun ω => g (e ω) + r ω) e volume =ᵐ[volume.map e]
      fun c => (volume.map r).map (fun u => g c + u) := by
  set νr : Measure (Fin a → ℝ) := volume.map r with hνr
  let κ : ProbabilityTheory.Kernel β (Fin a → ℝ) :=
    Kernel.map (Kernel.deterministic g hg ×ₖ Kernel.const _ νr) (fun p => p.1 + p.2)
  have hκ : ∀ η, κ η = νr.map (fun u => g η + u) := by
    intro η
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
    rfl
  have : IsProbabilityMeasure νr :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hxm : Measurable fun ω => g (e ω) + r ω := (hg.comp he).add hr
  have hjoint : volume.map (fun ω => (e ω, g (e ω) + r ω)) = volume.map e ⊗ₘ κ := by
    have hh : Measurable fun p : β × (Fin a → ℝ) => (p.1, g p.1 + p.2) :=
      measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
    have e1 : (fun ω => (e ω, g (e ω) + r ω)) =
        (fun p : β × (Fin a → ℝ) => (p.1, g p.1 + p.2)) ∘ fun ω => (e ω, r ω) := rfl
    rw [e1, ← Measure.map_map hh (he.prodMk hr),
      (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable).mp hind]
    ext s hs
    rw [Measure.map_apply hh hs, Measure.prod_apply (hh hs), Measure.compProd_apply hs]
    refine lintegral_congr fun η => ?_
    rw [hκ, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
    rfl
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd he.aemeasurable hxm.aemeasurable hjoint
  filter_upwards [hcd] with η hη
  rw [hη, hκ]

/-- Helper (no book label, l25:pro:properties): if `r` is integrable and independent of `e`,
`E[g(e) + r | e] = g(e) + E[r]`. -/
lemma condExp_comp_add_indep [IsProbabilityMeasure (volume : Measure Ω)] {a : ℕ}
    {β : Type*} [MeasurableSpace β]
    (e : Ω → β) (r : Ω → Fin a → ℝ) (he : Measurable e) (hr : Measurable r)
    (hind : IndepFun r e) (g : β → Fin a → ℝ) (hg : Measurable g)
    (hgi : Integrable (fun ω => g (e ω))) (hri : Integrable r) :
    volume[fun ω => g (e ω) + r ω | MeasurableSpace.comap e inferInstance] =ᵐ[volume]
      fun ω => g (e ω) + ∫ ω', r ω' := by
  have hle : MeasurableSpace.comap e inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    he.comap_le
  have h1 : volume[fun ω => g (e ω) | MeasurableSpace.comap e inferInstance] =
      fun ω => g (e ω) :=
    condExp_of_stronglyMeasurable hle ((hg.comp (comap_measurable e)).stronglyMeasurable) hgi
  have h2 : volume[r | MeasurableSpace.comap e inferInstance] =ᵐ[volume] fun _ => ∫ ω', r ω' :=
    condExp_indep_eq hr.comap_le hle (comap_measurable r).stronglyMeasurable
      ((IndepFun_iff_Indep _ _ _).1 hind)
  have hadd := condExp_add hgi hri (MeasurableSpace.comap e inferInstance) (μ := volume)
  filter_upwards [hadd, h2] with ω h h'
  rw [show (fun ω => g (e ω) + r ω) = (fun ω => g (e ω)) + r from rfl, h, Pi.add_apply, h', h1]

/-- Helper (no book label, l25:pro:properties): the past lies below the ambient σ-algebra. -/
lemma IsGaussMarkov.gmPast_le {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) : gmPast x₀ w v t k ≤ (inferInstance : MeasurableSpace Ω) :=
  iSup₂_le fun i _ => hgm.gmSigma_le i

omit [MeasureSpace Ω] in
/-- The states `x = gmState A B u x₀ w` of the linear Gauss–Markov model follow the recursion
`x(t+1) = Ax(t) + Bu(t) + w(t)` at every sample point, for every `t`. No probability structure
is needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "thm:gmState-succ"
  (title := "The state recursion of the Gauss–Markov model")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $u : \mathbb{N} \to \mathbb{R}^m$ a deterministic input,
    $x_0 : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$, and let
    $x(t)$ be the states of the linear Gauss--Markov model from $x_0$ (\cref{def:gmState}). Then
    for every $t$ and every $\omega \in \Omega$,
    \[
    x(t+1)(\omega) = Ax(t)(\omega) + Bu(t) + w(t)(\omega) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)
  (proof := /-- The states are those of the linear stochastic system started at time $0$
    (\cref{def:stochTraj}); since $t \ge 0$, the definition of $x(t+1)$ takes its recursive
    case. -/)]
lemma gmState_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (t : ℕ) :
    gmState A B u x₀ w (t + 1) = fun ω => A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t + w t ω := by
  funext ω; exact stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω

omit [MeasureSpace Ω] in
/-- Each state `x(t)` of the linear Gauss–Markov model is a measurable function of
`(x(0), W_{t-1})`, `W_{t-1} = (w(0), …, w(t-1))`: there is a measurable
`f : ℝⁿ × (ℝⁿ)ᵗ → ℝⁿ` with `x(t)(ω) = f(x(0)(ω), (w(0)(ω), …, w(t-1)(ω)))` for every `ω` (the
known inputs enter `f`). No probability structure is needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gmState-eq-comp"
  (title := "The state is a function of the initial state and the past noise")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $u : \mathbb{N} \to \mathbb{R}^m$ a deterministic input,
    $x_0 : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$, and let
    $x(t)$ be the states of the linear Gauss--Markov model from $x_0$ (\cref{def:gmState}). Then
    for every $t$ there is a measurable
    $f : \mathbb{R}^n \times (\mathbb{R}^n)^t \to \mathbb{R}^n$ with
    \[
    x(t)(\omega) = f\bigl(x_0(\omega), (w(0)(\omega), \dots, w(t-1)(\omega))\bigr)
    \qquad \text{for every } \omega \in \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- Induction on $t$. For $t = 0$ take the first projection. If $x(t) = f(x_0, W_{t-1})$
    with $f$ measurable, then $x(t+1) = Af(x_0, W_{t-1}) + Bu(t) + w(t)$
    (\cref{thm:gmState-succ}) is
    $g(x_0, W_t)$ for $g(z, (\eta_0, \dots, \eta_t)) = Af(z, (\eta_0, \dots, \eta_{t-1})) + Bu(t)
    + \eta_t$, a composition of measurable maps with continuous linear and affine ones. -/)]
lemma gmState_eq_comp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (t : ℕ) :
    ∃ f : (Fin n → ℝ) × (Fin t → Fin n → ℝ) → Fin n → ℝ, Measurable f ∧
      ∀ ω, gmState A B u x₀ w t ω = f (x₀ ω, fun i => w i ω) := by
  induction t with
  | zero => exact ⟨fun q => q.1, measurable_fst, fun ω => rfl⟩
  | succ t ih =>
    obtain ⟨f, hf, hfx⟩ := ih
    have hl : Measurable fun z : Fin n → ℝ => A *ᵥ z :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
    have hcast : Measurable fun q : (Fin n → ℝ) × (Fin (t + 1) → Fin n → ℝ) =>
        (q.1, fun i : Fin t => q.2 (Fin.castSucc i)) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply (Fin.castSucc i)).comp measurable_snd)
    refine ⟨fun q => A *ᵥ f (q.1, fun i => q.2 (Fin.castSucc i)) + B *ᵥ u t + q.2 (Fin.last t),
      ((hl.comp (hf.comp hcast)).add_const _).add
        ((measurable_pi_apply (Fin.last t)).comp measurable_snd), fun ω => ?_⟩
    rw [gmState_succ]
    dsimp only
    rw [hfx ω]
    rfl

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): `measurable_pi_iff` for a non-instance
σ-algebra on the domain. -/
lemma measurable_pi_of_eval [m : MeasurableSpace Ω] {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {f : Ω → ∀ i, β i} (h : ∀ i, Measurable fun ω => f ω i) :
    Measurable f :=
  measurable_pi_iff.2 h

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:properties): the pairing of two maps measurable for a
non-instance σ-algebra. -/
lemma measurable_prodMk_of [m : MeasurableSpace Ω] {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => (f ω, g ω) :=
  hf.prodMk hg

/-- In the linear Gauss–Markov model, the measurement noise sequence `(v(t))_t` is independent
of the state sequence `(x(t))_t`, as random elements of `(ℝᵖ)^ℕ` and `(ℝⁿ)^ℕ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gm-indep-v-x"
  (title := "The measurement noise is independent of the states")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then the measurement
    noise sequence $(v(t))_{t \ge 0}$ is independent of the state sequence $(x(t))_{t \ge 0}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- Each $x(t)$ is a measurable function of $x(0)$ and the $w(j)$
    (\cref{thm:gmState-eq-comp}), none of which is a $v(j)$. The family of the model is
    independent, so the $\sigma$-algebra generated by all the $v(j)$ is independent of the one
    generated by $x(0)$ and all the $w(j)$; the state sequence is measurable for the latter. -/)]
lemma gm_indep_v_x [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    IndepFun (fun ω t => v t ω) (fun ω t => gmState A B u x₀ w t ω) := by
  set Sv : Set (Option (ℕ ⊕ ℕ)) := {i | ∃ j, i = some (Sum.inr j)}
  set Sx : Set (Option (ℕ ⊕ ℕ)) := {i | ∀ j, i ≠ some (Sum.inr j)}
  have hd : Disjoint Sv Sx := by
    rw [Set.disjoint_left]; rintro i ⟨j, rfl⟩ h; exact h j rfl
  have hind := indep_iSup_of_disjoint hgm.gmSigma_le hgm.iIndep_gmSigma hd
  refine indepFun_of_measurable_indep hind ?_ ?_
  · refine measurable_pi_of_eval (m := _) fun t => (comap_measurable (v t)).mono ?_ le_rfl
    exact le_iSup₂ (f := fun i (_ : i ∈ Sv) => gmSigma x₀ w v i) (some (Sum.inr t)) ⟨t, rfl⟩
  · refine measurable_pi_of_eval (m := _) fun t =>
      (gmState_measurable_past A B u x₀ w v 0 le_rfl).mono ?_ le_rfl
    refine iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ∈ Sx) => gmSigma x₀ w v i) i ?_
    rintro j rfl
    exact Nat.not_lt_zero j hi

/-- Helper (no book label, l25:pro:properties): part (iii), `w(t)` is independent of
`(X_t, Y_t)` and `v(t)` of `(X_t, Y_{t-1})`. -/
lemma gm_indep_noise [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    IndepFun (w t) (fun ω => (fun i : Fin (t + 1) => gmState A B u x₀ w i ω,
      fun i : Fin (t + 1) => gmOutput C (gmState A B u x₀ w) v i ω)) ∧
    IndepFun (v t) (fun ω => (fun i : Fin (t + 1) => gmState A B u x₀ w i ω,
      fun i : Fin t => gmOutput C (gmState A B u x₀ w) v i ω)) := by
  constructor
  · refine indepFun_of_measurable_indep (hgm.indep_w_past t (t + 1)) (comap_measurable _) ?_
    exact measurable_prodMk_of (m := _) (measurable_pi_of_eval (m := _) fun i =>
        gmState_measurable_past A B u x₀ w v (t + 1) (Nat.lt_succ_iff.1 i.2))
      (measurable_pi_of_eval (m := _) fun i =>
        gmOutput_measurable_past A B C u x₀ w v (Nat.lt_succ_iff.1 i.2) i.2)
  · refine indepFun_of_measurable_indep (hgm.indep_v_past t t) (comap_measurable _) ?_
    exact measurable_prodMk_of (m := _) (measurable_pi_of_eval (m := _) fun i =>
        gmState_measurable_past A B u x₀ w v t (Nat.lt_succ_iff.1 i.2))
      (measurable_pi_of_eval (m := _) fun i =>
        gmOutput_measurable_past A B C u x₀ w v i.2.le i.2)

/-- Helper (no book label, l25:pro:properties): part (iv), the Markov property: the conditional
distributions and expectations of `x(t+1)` given `x(t)` and given `X_t`. -/
lemma gm_markov [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    condDistrib (gmState A B u x₀ w (t + 1)) (gmState A B u x₀ w t) volume
        =ᵐ[volume.map (gmState A B u x₀ w t)]
          (fun z => gaussianMeasurePSD (A *ᵥ z + B *ᵥ u t) W) ∧
    condDistrib (gmState A B u x₀ w (t + 1)) (fun ω (i : Fin (t + 1)) => gmState A B u x₀ w i ω)
        volume =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => gmState A B u x₀ w i ω)]
          (fun X => gaussianMeasurePSD (A *ᵥ X (Fin.last t) + B *ᵥ u t) W) ∧
    volume[gmState A B u x₀ w (t + 1) | MeasurableSpace.comap
        (fun ω (i : Fin (t + 1)) => gmState A B u x₀ w i ω) inferInstance]
        =ᵐ[volume] (fun ω => A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t) ∧
    volume[gmState A B u x₀ w (t + 1) | MeasurableSpace.comap (gmState A B u x₀ w t)
        inferInstance] =ᵐ[volume] (fun ω => A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t) := by
  set x := gmState A B u x₀ w
  have hl : Measurable fun z : Fin n → ℝ => A *ᵥ z :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
  have hxm : ∀ s, s ≤ t → Measurable[gmPast x₀ w v t 0] (x s) := fun s hs =>
    gmState_measurable_past A B u x₀ w v 0 hs
  have hxa : ∀ s, s ≤ t → Measurable (x s) := fun s hs => (hxm s hs).mono (hgm.gmPast_le t 0) le_rfl
  have hXm : Measurable[gmPast x₀ w v t 0] (fun ω (i : Fin (t + 1)) => x i ω) :=
    measurable_pi_of_eval (m := _) fun i => hxm i (Nat.lt_succ_iff.1 i.2)
  have hXa : Measurable (fun ω (i : Fin (t + 1)) => x i ω) := hXm.mono (hgm.gmPast_le t 0) le_rfl
  have hwm : Measurable (w t) := hgm.2.2.2.2.2.1 t
  have hindx : IndepFun (x t) (w t) :=
    (indepFun_of_measurable_indep (hgm.indep_w_past t 0) (comap_measurable (w t))
      (hxm t le_rfl)).symm
  have hindX : IndepFun (fun ω (i : Fin (t + 1)) => x i ω) (w t) :=
    (indepFun_of_measurable_indep (hgm.indep_w_past t 0) (comap_measurable (w t)) hXm).symm
  have hlaw : volume.map (w t) = gaussianMeasurePSD 0 W :=
    ((isGaussianVecPSD_law (w t) 0 W).1 (hgm.2.1 t)).2
  have hwmom := (hgm.2.1 t).moments
  have hwint : Integrable (w t) := integrable_pi_iff.2 fun i => hwmom.1.integrable_apply i
  have hw0 : ∫ ω, w t ω = 0 := by
    funext i
    rw [eval_integral (fun j => hwmom.1.integrable_apply j)]
    exact congrFun hwmom.2.1 i
  have hfm := gmState_hasFiniteSecondMoments A B W V μ₀ S₀ u x₀ w v hgm t
  have hgint : Integrable (fun ω => A *ᵥ x t ω + B *ᵥ u t) :=
    integrable_pi_iff.2 fun i => (hfm.affine A (B *ᵥ u t)).integrable_apply i
  set g : (Fin n → ℝ) → Fin n → ℝ := fun z => A *ᵥ z + B *ᵥ u t
  have hg : Measurable g := hl.add_const _
  set g' : (Fin (t + 1) → Fin n → ℝ) → Fin n → ℝ := fun X => A *ᵥ X (Fin.last t) + B *ᵥ u t
  have hg' : Measurable g' := (hl.comp (measurable_pi_apply _)).add_const _
  have hs1 : x (t + 1) = fun ω => g (x t ω) + w t ω := gmState_succ A B u x₀ w t
  have hs2 : x (t + 1) = fun ω => g' (fun i : Fin (t + 1) => x i ω) + w t ω :=
    gmState_succ A B u x₀ w t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs1]
    filter_upwards [condDistrib_comp_add_indep (x t) (w t) (hxa t le_rfl) hwm hindx g hg]
      with z hz
    rw [hz, hlaw, gaussianMeasurePSD_map_add]
  · rw [hs2]
    filter_upwards [condDistrib_comp_add_indep _ (w t) hXa hwm hindX g' hg'] with X hX
    rw [hX, hlaw, gaussianMeasurePSD_map_add]
  · rw [hs2]
    filter_upwards [condExp_comp_add_indep _ (w t) hXa hwm hindX.symm g' hg' hgint hwint]
      with ω h
    rw [h, hw0, add_zero]
    rfl
  · rw [hs1]
    filter_upwards [condExp_comp_add_indep _ (w t) (hxa t le_rfl) hwm hindx.symm g hg hgint
      hwint] with ω h
    rw [h, hw0, add_zero]

/-- `l25:pro:properties` In the linear Gauss–Markov model, for every `t ≥ 0`: (i) `x(t)` is a
function of `x(0)`, `W_{t-1} = (w(0), …, w(t-1))` (and the known inputs), and every finite
collection of states, outputs and noises is jointly Gaussian; (ii) the measurement noise sequence
is independent of the state sequence; (iii) `w(t)` is independent of `(X_t, Y_t)` and `v(t)` of
`(X_t, Y_{t-1})`; (iv) (Markov) conditionally on `x(t)`, `x(t+1) ~ 𝒩(Ax(t) + Bu(t), W)` whatever
`x(0), …, x(t-1)`, and `E[x(t+1) | x(0), …, x(t)] = E[x(t+1) | x(t)] = Ax(t) + Bu(t)`.
DECISION: "a function of" is a measurable function of `(x(0), W_{t-1})` (the known inputs enter
the function); a finite collection is any finite lists of times of states, outputs, process and
measurement noises (repetitions allowed), stacked; `X_t = (x(0), …, x(t))`; the conditional
distributions are Mathlib's `condDistrib`, equal `volume.map`-a.e. to the Gaussian kernel, and the
conditional expectations hold a.e. -/
private theorem gaussMarkov_jointly_gaussian [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, ∃ f : (Fin n → ℝ) × (Fin t → Fin n → ℝ) → Fin n → ℝ, Measurable f ∧
      ∀ ω, x t ω = f (x₀ ω, fun i => w i ω)) ∧
    (∀ (a b c d : ℕ) (ta : Fin a → ℕ) (tb : Fin b → ℕ) (tc : Fin c → ℕ) (td : Fin d → ℕ),
      ∃ μ S, IsGaussianVecPSD (fun ω =>
        Sum.elim (Sum.elim (fun ij : Fin a × Fin n => x (ta ij.1) ω ij.2)
            (fun ij : Fin b × Fin p => y (tb ij.1) ω ij.2))
          (Sum.elim (fun ij : Fin c × Fin n => w (tc ij.1) ω ij.2)
            (fun ij : Fin d × Fin p => v (td ij.1) ω ij.2))) μ S) ∧
    IndepFun (fun ω t => v t ω) (fun ω t => x t ω) ∧
    (∀ t, IndepFun (w t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω))
      ∧ IndepFun (v t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω))) ∧
    (∀ t, condDistrib (x (t + 1)) (x t) volume
        =ᵐ[volume.map (x t)] fun z => gaussianMeasurePSD (A *ᵥ z + B *ᵥ u t) W) ∧
    (∀ t, condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => x i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => x i ω)]
          fun X => gaussianMeasurePSD (A *ᵥ X (Fin.last t) + B *ᵥ u t) W) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (fun ω (i : Fin (t + 1)) => x i ω)
        inferInstance] =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (x t) inferInstance]
        =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) := by
  intro x y
  refine ⟨gmState_eq_comp A B u x₀ w, ?_, gm_indep_v_x A B W V μ₀ S₀ u x₀ w v _hgm,
    gm_indep_noise A B C W V μ₀ S₀ u x₀ w v _hgm,
    fun t => (gm_markov A B W V μ₀ S₀ u x₀ w v _hgm t).1,
    fun t => (gm_markov A B W V μ₀ S₀ u x₀ w v _hgm t).2.1,
    fun t => (gm_markov A B W V μ₀ S₀ u x₀ w v _hgm t).2.2.1,
    fun t => (gm_markov A B W V μ₀ S₀ u x₀ w v _hgm t).2.2.2⟩
  intro a b c d ta tb tc td
  set T := ∑ i, ta i + ∑ i, tb i + ∑ i, tc i + ∑ i, td i with hT
  have hle : ∀ {k : ℕ} (f : Fin k → ℕ) (i : Fin k), f i ≤ ∑ j, f j := fun f i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_univ i)
  obtain ⟨K, Ξ, hΞ, hx, hy, hw, hv⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v _hgm T
  have hlt : ∀ (P : ℕ → Prop), (∀ s, s ≤ T → P s) → ∀ s, s < T + 1 → P s :=
    fun P h s hs => h s (Nat.lt_succ_iff.1 hs)
  have h1 := isAffineIn_select (Ξ := Ξ) (T := T + 1) x (hlt _ hx)
   (fun ij : Fin a × Fin n => ta ij.1)
    (fun ij => by have := hle ta ij.1; omega) Prod.snd
  have h2 := isAffineIn_select (Ξ := Ξ) (T := T + 1) y (hlt _ hy)
   (fun ij : Fin b × Fin p => tb ij.1)
    (fun ij => by have := hle tb ij.1; omega) Prod.snd
  have h3 := isAffineIn_select (Ξ := Ξ) (T := T + 1) w (hlt _ hw)
   (fun ij : Fin c × Fin n => tc ij.1)
    (fun ij => by have := hle tc ij.1; omega) Prod.snd
  have h4 := isAffineIn_select (Ξ := Ξ) (T := T + 1) v (hlt _ hv)
   (fun ij : Fin d × Fin p => td ij.1)
    (fun ij => by have := hle td ij.1; omega) Prod.snd
  exact ((h1.sumElim h2).sumElim (h3.sumElim h4)).isGaussianVecPSD hΞ

/-- `l25:pro:moments` In the linear Gauss–Markov model, `x(t) ~ 𝒩(μ_x(t), Σ_x(t))` with
`μ_x(t+1) = Aμ_x(t) + Bu(t)`, `Σ_x(t+1) = AΣ_x(t)Aᵀ + W`, `μ_x(0) = μ₀`, `Σ_x(0) = Σ₀`, and
`y(t) ~ 𝒩(Cμ_x(t), CΣ_x(t)Cᵀ + V)`. If `A` is Schur, `Σ_x(t)` converges to the solution of
`Σ_x = AΣ_xAᵀ + W`.
DECISION: `μ_x(t)`, `Σ_x(t)` are the mean and covariance of `x(t)`; "the solution" is: there is
exactly one, and `Σ_x(t)` converges to it. -/
private theorem gaussMarkov_state_moments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, IsGaussianVecPSD (x t) (meanVec (x t)) (covMat (x t))) ∧
    (∀ t, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t) ∧
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t, IsGaussianVec (y t) (C *ᵥ meanVec (x t)) (C * covMat (x t) * Cᵀ + V)) ∧
    (IsSchur A → (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S)) := by
  intro x y
  have hgm := _hgm
  have hfm := gmState_hasFiniteSecondMoments A B W V μ₀ S₀ u x₀ w v hgm
  have hwmom := fun t => (hgm.2.1 t).moments
  have hvmom := fun t => isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)
  have hx0 := hgm.2.2.2.1.moments
  have hxw : ∀ t, IndepFun (x t) (w t) := fun t =>
    (indepFun_of_measurable_indep (hgm.indep_w_past t 0) (comap_measurable (w t))
      (gmState_measurable_past A B u x₀ w v 0 le_rfl)).symm
  have hxv : ∀ t, IndepFun (x t) (v t) := fun t =>
    (indepFun_of_measurable_indep (hgm.indep_v_past t t) (comap_measurable (v t))
      (gmState_measurable_past A B u x₀ w v t le_rfl)).symm
  have hsucc : ∀ t, x (t + 1) = fun ω => (A *ᵥ x t ω + B *ᵥ u t) + w t ω :=
    gmState_succ A B u x₀ w
  have hlin : ∀ {k : ℕ} (F : Matrix (Fin k) (Fin n) ℝ), Measurable fun z : Fin n → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have hmean : ∀ t, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t := by
    intro t
    rw [hsucc, meanVec_add' ((hfm t).affine A _) (hwmom t).1, meanVec_affine (hfm t),
      (hwmom t).2.1, add_zero]
  have hcov : ∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W := by
    intro t
    have hind : IndepFun (fun ω => A *ᵥ x t ω + B *ᵥ u t) (w t) :=
      (hxw t).comp ((hlin A).add_const _) measurable_id
    rw [hsucc, covMat_add' ((hfm t).affine A _) (hwmom t).1,
      crossCovMat_eq_zero_of_indepFun ((hfm t).affine A _) (hwmom t).1 hind,
      crossCovMat_eq_zero_of_indepFun (hwmom t).1 ((hfm t).affine A _) hind.symm,
      (meanVec_covMat_affine (x t) (hfm t) A _).2.2, (hwmom t).2.2, add_zero, add_zero]
  refine ⟨fun t => ?_, hmean, hcov, hx0.2.1, hx0.2.2, fun t => ?_, fun hA => ?_⟩
  · obtain ⟨K, Ξ, hΞ, hx, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm t
    exact (hx t le_rfl).isGaussianVecPSD_moments hΞ
  · have hy : y t = fun ω => (C *ᵥ x t ω + 0) + v t ω := by
      funext ω; simp [y, gmOutput]
    have hind : IndepFun (fun ω => C *ᵥ x t ω + 0) (v t) :=
      (hxv t).comp ((hlin C).add_const _) measurable_id
    have hm : meanVec (y t) = C *ᵥ meanVec (x t) := by
      rw [hy, meanVec_add' ((hfm t).affine C _) (hvmom t).1, meanVec_affine (hfm t),
        (hvmom t).2.1, add_zero, add_zero]
    have hc : covMat (y t) = C * covMat (x t) * Cᵀ + V := by
      rw [hy, covMat_add' ((hfm t).affine C _) (hvmom t).1,
        crossCovMat_eq_zero_of_indepFun ((hfm t).affine C _) (hvmom t).1 hind,
        crossCovMat_eq_zero_of_indepFun (hvmom t).1 ((hfm t).affine C _) hind.symm,
        (meanVec_covMat_affine (x t) (hfm t) C _).2.2, (hvmom t).2.2, add_zero, add_zero]
    obtain ⟨K, Ξ, hΞ, -, hya, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm t
    have hpsd := (hya t le_rfl).isGaussianVecPSD_moments hΞ
    have hPSD : (C * covMat (x t) * Cᵀ).PosSemidef := by
      simpa using (covMat_posSemidef (hfm t)).mul_mul_conjTranspose_same C
    have hS : (C * covMat (x t) * Cᵀ + V).PosDef := Matrix.PosDef.posSemidef_add hPSD hgm.1
    have hSt : (C * covMat (x t) * Cᵀ + V)ᵀ = C * covMat (x t) * Cᵀ + V := by
      rw [transpose_add, transpose_mul, transpose_mul, covMat_transpose, transpose_transpose,
        (hgm.2.2.1 t).1, Matrix.mul_assoc]
    change IsGaussianVecPSD (y t) _ _ at hpsd
    rw [hm, hc] at hpsd
    exact (isGaussianVecPSD_iff_isGaussianVec _ _ _ hS hSt).1 hpsd
  · have hW : W.PosSemidef := ((isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v).2.2.2.2 hgm).1
    obtain ⟨hsum, hfix, huniq, -⟩ := stein_series hA hW
    refine ⟨⟨_, hfix, fun S hS => huniq S hS⟩, fun S hS => ?_⟩
    rw [huniq S hS]
    have hform : ∀ t, covMat (x t) =
        A ^ t * covMat (x 0) * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j :=
      fun t => stein_recursion_closed (X := fun t => covMat (x t)) (T := t)
        (fun s _ => hcov s) t le_rfl
    have := (tendsto_pow_conj_zero hA (covMat (x 0))).add hsum.tendsto_sum_nat
    rw [zero_add] at this
    exact this.congr fun t => (hform t).symm

/-- `l25:def:hat` For `t ≥ 0`, `s ≥ -1`: `x̂(t | s) = E[x(t) | Y_s]` and
`Σ(t | s) = E[(x(t) - x̂(t | s))(x(t) - x̂(t | s))ᵀ]`, with `x̂(t | -1) = μ_x(t)` and
`Σ(t | -1) = Σ_x(t)`; the estimation error is `x̃(t | s) = x(t) - x̂(t | s)`.
DECISION: the `condEst` / `condErrCov`, indexed by the number `k = s + 1` of outputs used;
for `k = 0` (no data) the σ-algebra is trivial, so `x̂(t | -1) = μ_x(t)` (a.e.) and
`Σ(t | -1) = Σ_x(t)` are stated as consequences, not conventions. -/
private theorem condEst_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t s, condEst x y t (s + 1) =
      volume[x t | MeasurableSpace.comap (fun ω (i : Fin (s + 1)) => y i ω) inferInstance]) ∧
    (∀ t k, condErrCov x y t k = Matrix.of fun i j =>
      ∫ ω, (x t ω i - condEst x y t k ω i) * (x t ω j - condEst x y t k ω j)) ∧
    (∀ t, condEst x y t 0 =ᵐ[volume] fun _ => meanVec (x t)) ∧
    (∀ t, condErrCov x y t 0 = covMat (x t)) := by
  intro x y
  have hfm := gmState_hasFiniteSecondMoments A B W V μ₀ S₀ u x₀ w v _hgm
  have hbot : outSigma y 0 = ⊥ := by
    have : (fun ω (i : Fin 0) => y i ω) = fun _ i => Fin.elim0 i :=
      funext fun _ => funext fun i => Fin.elim0 i
    simp only [outSigma, this, MeasurableSpace.comap_const]
  have h0 : ∀ t, condEst x y t 0 = fun _ => meanVec (x t) := by
    intro t
    simp only [condEst, hbot, condExp_bot]
    funext _ i
    rw [eval_integral (fun j => (hfm t).integrable_apply j)]
    rfl
  refine ⟨fun t s => rfl, fun t k => rfl, fun t => by rw [h0], fun t => ?_⟩
  simp only [condErrCov, h0]
  rfl

/-- Helper (no book label, l25:lem:conditioning): if `r` is independent of `e` and
`z = g(e) + r`, then the conditional distribution of `z` given `e = c` is the law of `g(c) + r`. -/
lemma condDistrib_add_indep [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (e : Ω → Fin b → ℝ) (r : Ω → Fin a → ℝ) (he : Measurable e) (hr : Measurable r)
    (hind : IndepFun e r) (g : (Fin b → ℝ) → Fin a → ℝ) (hg : Measurable g) :
    condDistrib (fun ω => g (e ω) + r ω) e volume =ᵐ[volume.map e]
      fun c => (volume.map r).map (fun u => g c + u) := by
  set νr : Measure (Fin a → ℝ) := volume.map r with hνr
  let κ : ProbabilityTheory.Kernel (Fin b → ℝ) (Fin a → ℝ) :=
    Kernel.map (Kernel.deterministic g hg ×ₖ Kernel.const _ νr) (fun p => p.1 + p.2)
  have hκ : ∀ η, κ η = νr.map (fun u => g η + u) := by
    intro η
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
    rfl
  have : IsProbabilityMeasure νr :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hxm : Measurable fun ω => g (e ω) + r ω := (hg.comp he).add hr
  have hjoint : volume.map (fun ω => (e ω, g (e ω) + r ω)) = volume.map e ⊗ₘ κ := by
    have hh : Measurable fun p : (Fin b → ℝ) × (Fin a → ℝ) => (p.1, g p.1 + p.2) :=
      measurable_fst.prodMk ((hg.comp measurable_fst).add measurable_snd)
    have e1 : (fun ω => (e ω, g (e ω) + r ω)) =
        (fun p : (Fin b → ℝ) × (Fin a → ℝ) => (p.1, g p.1 + p.2)) ∘ fun ω => (e ω, r ω) := rfl
    rw [e1, ← Measure.map_map hh (he.prodMk hr),
      (indepFun_iff_map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable).mp hind]
    ext s hs
    rw [Measure.map_apply hh hs, Measure.prod_apply (hh hs), Measure.compProd_apply hs]
    refine lintegral_congr fun η => ?_
    rw [hκ, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
    rfl
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd he.aemeasurable hxm.aemeasurable hjoint
  filter_upwards [hcd] with η hη
  rw [hη, hκ]

/-- `l25:lem:conditioning` Let `(z, e)` be jointly Gaussian, possibly degenerate, with mean
`(μ_z, μ_e)` and covariance blocks `Σ_z, Σ_{ze}, Σ_e`, `Σ_e > 0`. With
`ẑ = μ_z + Σ_{ze}Σ_e⁻¹(e - μ_e)` and `Λ = Σ_z - Σ_{ze}Σ_e⁻¹Σ_{ez}`: `z - ẑ ~ 𝒩(0, Λ)` is independent
of `e`, `E[z | e] = ẑ`, and the conditional distribution of `z` given `e` is `𝒩(ẑ, Λ)`.
DECISION: `z`, `e` measurable (so that `σ(e)` is a sub-σ-algebra); the means and blocks are those
of `z`, `e` (`meanVec`, `covMat`, `crossCovMat`; Gaussian vectors have finite second moments);
`E[z | e]` holds a.e.; the conditional distribution is `condDistrib`, `volume.map e`-a.e. -/
private theorem gaussian_conditioning_psd [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (_hz : Measurable z) (_he : Measurable e)
    (_hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (_hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    let Λ := covMat z - crossCovMat z e * (covMat e)⁻¹ * crossCovMat e z
    IsGaussianVecPSD (fun ω => z ω - zhat (e ω)) 0 Λ ∧
    IndepFun (fun ω => z ω - zhat (e ω)) e ∧
    volume[z | MeasurableSpace.comap e inferInstance] =ᵐ[volume] (fun ω => zhat (e ω)) ∧
    condDistrib z e volume =ᵐ[volume.map e] fun c => gaussianMeasurePSD (zhat c) Λ := by
  intro zhat Λ
  obtain ⟨μ, S, -, -, k, G, w, -, hw, hrep⟩ := _hze
  obtain ⟨hwf, hwm0, hwc⟩ := isGaussianVec_moments w 0 1 hw
  have hwm : Measurable w := hw.2.2.1
  set Gz : Matrix (Fin a) (Fin k) ℝ := Matrix.of fun i j => G (Sum.inl i) j with hGz
  set Ge : Matrix (Fin b) (Fin k) ℝ := Matrix.of fun i j => G (Sum.inr i) j with hGe
  set μz : Fin a → ℝ := fun i => μ (Sum.inl i) with hμz
  set μe : Fin b → ℝ := fun i => μ (Sum.inr i) with hμe
  have hz : z = fun ω => Gz *ᵥ w ω + μz := by
    funext ω i
    have := congrFun (hrep ω) (Sum.inl i)
    simp only [Sum.elim_inl, Pi.add_apply] at this
    rw [this]; simp only [Pi.add_apply, mulVec, dotProduct, Gz, μz, of_apply]; ring
  have he : e = fun ω => Ge *ᵥ w ω + μe := by
    funext ω i
    have := congrFun (hrep ω) (Sum.inr i)
    simp only [Sum.elim_inr, Pi.add_apply] at this
    rw [this]; simp only [Pi.add_apply, mulVec, dotProduct, Ge, μe, of_apply]; ring
  have hmz : meanVec z = μz := by rw [hz, meanVec_affine hwf, hwm0, mulVec_zero, zero_add]
  have hme : meanVec e = μe := by rw [he, meanVec_affine hwf, hwm0, mulVec_zero, zero_add]
  have hcc : ∀ {c d : ℕ} (F : Matrix (Fin c) (Fin k) ℝ) (H : Matrix (Fin d) (Fin k) ℝ)
      (f : Fin c → ℝ) (h : Fin d → ℝ),
      crossCovMat (fun ω => F *ᵥ w ω + f) (fun ω => H *ᵥ w ω + h) = F * Hᵀ := by
    intro c d F H f h
    rw [crossCovMat_affine hwf hwf, ← covMat_eq_crossCovMat, hwc, Matrix.mul_one]
  have hcz : covMat z = Gz * Gzᵀ := by rw [covMat_eq_crossCovMat, hz, hcc]
  have hce : covMat e = Ge * Geᵀ := by rw [covMat_eq_crossCovMat, he, hcc]
  have hcze : crossCovMat z e = Gz * Geᵀ := by rw [hz, he, hcc]
  have hcez : crossCovMat e z = Ge * Gzᵀ := by rw [hz, he, hcc]
  set P := Ge * Geᵀ with hP
  have hPd : P.PosDef := hce ▸ _hSe
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hPd.isUnit
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv _ hPu
  have hPP' : P⁻¹ * P = 1 := nonsing_inv_mul _ hPu
  have hPt : Pᵀ = P := by rw [hP, transpose_mul, transpose_transpose]
  have hPit : (P⁻¹)ᵀ = P⁻¹ := by rw [transpose_nonsing_inv, hPt]
  set K := Gz * Geᵀ * P⁻¹ with hK
  set H := Gz - K * Ge with hH
  have hr : ∀ ω, z ω - zhat (e ω) = H *ᵥ w ω := by
    intro ω
    simp only [zhat, hmz, hme, hcze, hce]
    rw [congrFun hz ω, congrFun he ω, hH, sub_mulVec, add_sub_cancel_right]
    simp only [hK, mulVec_mulVec, Matrix.mul_assoc]
    abel
  have hrfun : (fun ω => z ω - zhat (e ω)) = fun ω => H *ᵥ w ω := funext hr
  have hHGe : H * Geᵀ = 0 := by
    rw [hH, Matrix.sub_mul, hK, Matrix.mul_assoc, Matrix.mul_assoc, ← hP, hPP', Matrix.mul_one,
      sub_self]
  have hPPa : ∀ {c : ℕ} (X : Matrix (Fin b) (Fin c) ℝ), P⁻¹ * (Ge * (Geᵀ * X)) = X := by
    intro c X
    rw [← Matrix.mul_assoc Ge, ← hP, ← Matrix.mul_assoc, hPP', Matrix.one_mul]
  have hΛ : Λ = H * Hᵀ := by
    simp only [Λ, hcz, hcze, hcez, hce, hH, hK, transpose_sub, transpose_mul, transpose_transpose,
      hPit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPPa]
    abel
  -- (i) the error is `𝒩(0, Λ)`
  have hgauss : IsGaussianVecPSD (fun ω => z ω - zhat (e ω)) 0 Λ := by
    refine ⟨by rw [hΛ, transpose_mul, transpose_transpose], ?_, k, H, w, hΛ.symm, hw,
      fun ω => by change z ω - zhat (e ω) = _; rw [hr, zero_add]⟩
    rw [hΛ]; simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose H
  -- (ii) independence
  have hwG : HasGaussianLaw w volume := by
    have : IsGaussian (volume.map w) :=
      hw.2.2.2 ▸ isGaussian_gaussianMeasure 0 1 PosDef.one
    exact IsGaussian.hasGaussianLaw hwm.aemeasurable
  let Q : (Fin k → ℝ) →L[ℝ] (Fin a → ℝ) × (Fin b → ℝ) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)).prod
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Ge))
  have hpair : HasGaussianLaw (fun ω => (fun i => (H *ᵥ w ω) i, fun j => (Ge *ᵥ w ω) j)) volume :=
    hwG.map_fun Q
  have hcov0 : crossCovMat (fun ω => H *ᵥ w ω) (fun ω => Ge *ᵥ w ω) = 0 := by
    have := hcc H Ge 0 0
    simp only [add_zero] at this
    rw [this, hHGe]
  have hind0 : IndepFun (fun ω => H *ᵥ w ω) (fun ω => Ge *ᵥ w ω) :=
    hpair.indepFun_of_covariance_eval (X := fun i ω => (H *ᵥ w ω) i)
      (Y := fun j ω => (Ge *ᵥ w ω) j) fun i j => congrFun (congrFun hcov0 i) j
  have hind : IndepFun (fun ω => z ω - zhat (e ω)) e := by
    rw [hrfun, he]
    exact hind0.comp measurable_id (measurable_add_const μe)
  -- (iii) the conditional expectation
  have hzhatm : Measurable zhat := by
    change Measurable fun c => meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    exact Continuous.measurable (by fun_prop)
  have hrm : Measurable fun ω => z ω - zhat (e ω) := _hz.sub (hzhatm.comp _he)
  have hzdec : z = fun ω => zhat (e ω) + (z ω - zhat (e ω)) := by
    funext ω; abel
  have hint_w : ∀ (c : ℕ) (F : Matrix (Fin c) (Fin k) ℝ) (f : Fin c → ℝ),
      Integrable (fun ω => F *ᵥ w ω + f) := by
    intro c F f
    rw [integrable_pi_iff]
    exact fun i => (hwf.affine F f).integrable_apply i
  have hint_r : Integrable (fun ω => z ω - zhat (e ω)) := by
    rw [hrfun]; simpa using hint_w a H 0
  have hint_g : Integrable (fun ω => zhat (e ω)) := by
    have : (fun ω => zhat (e ω)) = fun ω => z ω - (z ω - zhat (e ω)) := by funext ω; abel
    rw [this]; exact (by rw [hz]; exact hint_w a Gz μz : Integrable z).sub hint_r
  have hle : MeasurableSpace.comap e inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    _he.comap_le
  have hrle : MeasurableSpace.comap (fun ω => z ω - zhat (e ω)) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := hrm.comap_le
  have hce1 : volume[fun ω => zhat (e ω) | MeasurableSpace.comap e inferInstance] =
      fun ω => zhat (e ω) :=
    condExp_of_stronglyMeasurable hle
      ((hzhatm.comp (comap_measurable e)).stronglyMeasurable) hint_g
  have hce2 : volume[fun ω => z ω - zhat (e ω) | MeasurableSpace.comap e inferInstance]
      =ᵐ[volume] fun _ => ∫ ω, (z ω - zhat (e ω)) :=
    condExp_indep_eq hrle hle (comap_measurable _).stronglyMeasurable hind
  have hmean0 : ∫ ω, (z ω - zhat (e ω)) = 0 := by
    funext i
    rw [eval_integral (fun j => (integrable_pi_iff.1 hint_r) j)]
    have := congrFun (meanVec_affine hwf H 0) i
    simp only [hwm0, mulVec_zero, add_zero, meanVec] at this
    simp only [hr, Pi.zero_apply]
    simpa using this
  refine ⟨hgauss, hind, ?_, ?_⟩
  · conv_lhs => rw [hzdec]
    have hadd := condExp_add hint_g hint_r (MeasurableSpace.comap e inferInstance) (μ := volume)
    filter_upwards [hadd, hce2] with ω h1 h2
    rw [show (fun ω => zhat (e ω) + (z ω - zhat (e ω))) =
      (fun ω => zhat (e ω)) + fun ω => z ω - zhat (e ω) from rfl, h1, Pi.add_apply, h2, hce1,
      hmean0, add_zero]
  · have hcd := condDistrib_add_indep e _ _he hrm hind.symm zhat hzhatm
    rw [← hzdec] at hcd
    have hlaw := ((isGaussianVecPSD_law _ 0 Λ).1 hgauss).2
    filter_upwards [hcd] with c hc
    rw [hc, hlaw, gaussianMeasurePSD_map_add]

/-- Helper (no book label, l25:pro:batch): the block-diagonal matrix `diag(V, …, V)` on
`Fin k × Fin p` is positive definite when `V` is. -/
lemma blockDiag_prod_posDef {k : ℕ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef) :
    (Matrix.of fun (a b : Fin k × Fin p) => if a.1 = b.1 then V a.2 b.2 else 0).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext a b
    simp only [conjTranspose_apply, of_apply, star_trivial]
    by_cases h : a.1 = b.1
    · simp only [h, ite_true]; exact congrFun (congrFun hV.1 a.2) b.2
    · simp [h, Ne.symm h]
  · have hq : star x ⬝ᵥ ((Matrix.of fun (a b : Fin k × Fin p) =>
        if a.1 = b.1 then V a.2 b.2 else 0) *ᵥ x) =
        ∑ i, (fun l => x (i, l)) ⬝ᵥ (V *ᵥ fun l => x (i, l)) := by
      simp only [star_trivial, dotProduct, mulVec, of_apply, Fintype.sum_prod_type, ite_mul,
        zero_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp
    rw [hq]
    obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨a.1, Finset.mem_univ _, ?_⟩
    · simpa using hV.posSemidef.dotProduct_mulVec_nonneg (fun l => x (i, l))
    · have hne : (fun l => x (a.1, l)) ≠ 0 := fun h => ha (congrFun h a.2)
      simpa using hV.dotProduct_mulVec_pos hne

/-- In the linear Gauss–Markov model, for every `k`, the first `k` outputs stacked into one
vector `Y` (`outStack`) have positive definite covariance: `Cov(Y) > 0`. The book's
`Cov(Y_s) > 0` is `k = s + 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gm-covMat-outStack-posDef"
  (title := "The stacked outputs have positive definite covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $k \ge 0$ the outputs
    $y(0), \dots, y(k-1)$ stacked into one vector $Y \in \mathbb{R}^{kp}$ (\cref{def:outStack})
    have positive definite covariance (\cref{def:covMat}):
    \[
    \operatorname{Cov}(Y) > 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- $Y$ is the sum of the stacked vector $(Cx(0), \dots, Cx(k-1))$, a function of
    $x(0), w(0), \dots, w(k-2)$, and the stacked noise $(v(0), \dots, v(k-1))$, and the two are
    independent. The covariance of a sum of independent vectors is the sum of the covariances
    (\cref{thm:covMat-add-of-crossCovMat-eq-zero}), so $\operatorname{Cov}(Y)$ is the covariance
    of $(Cx(0), \dots, Cx(k-1))$, which is positive semidefinite, plus the covariance of the
    independent noises, $\operatorname{Diag}(V, \dots, V) > 0$. Hence
    $\operatorname{Cov}(Y) > 0$. -/)]
theorem gm_covMat_outStack_posDef [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (k : ℕ) :
    (covMat (outStack (gmOutput C (gmState A B u x₀ w) v) k)).PosDef := by
  set x := gmState A B u x₀ w
  set Z : Ω → Fin (k * p) → ℝ := outStack (fun t ω => C *ᵥ x t ω) k with hZdef
  set N : Ω → Fin (k * p) → ℝ := outStack v k with hNdef
  have hY : outStack (gmOutput C x v) k = fun ω => Z ω + N ω := rfl
  have hvm : ∀ t, HasFiniteSecondMoments (v t) ∧ meanVec (v t) = 0 ∧ covMat (v t) = V :=
    fun t => isGaussianVec_moments _ _ _ (hgm.2.2.1 t)
  have hZ : HasFiniteSecondMoments Z := fun j => by
    have := ((gmState_hasFiniteSecondMoments A B W V μ₀ S₀ u x₀ w v hgm
      (finProdFinEquiv.symm j).1).affine C 0) (finProdFinEquiv.symm j).2
    simp only [Pi.add_apply, Pi.zero_apply, add_zero] at this
    exact this
  have hN : HasFiniteSecondMoments N := fun j => (hvm _).1 _
  have hl : Measurable fun z : Fin n → ℝ => C *ᵥ z :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin C)).measurable
  have hind : IndepFun Z N := by
    have h := (gm_indep_v_x A B W V μ₀ S₀ u x₀ w v hgm).symm
    refine h.comp (φ := fun X j => (C *ᵥ X (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2)
      (ψ := fun X j => X (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ?_ ?_
    · exact measurable_pi_iff.2 fun j =>
        (measurable_pi_apply _).comp (hl.comp (measurable_pi_apply _))
    · exact measurable_pi_iff.2 fun j =>
        (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hcov : covMat N = (Matrix.of fun (a b : Fin k × Fin p) =>
      if a.1 = b.1 then V a.2 b.2 else 0).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext j j'
    simp only [submatrix_apply, of_apply]
    change crossCovMat (v (finProdFinEquiv.symm j).1) (v (finProdFinEquiv.symm j').1)
      (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j').2 = _
    split_ifs with h
    · rw [h, ← covMat_eq_crossCovMat, (hvm _).2.2]
    · have hi := hgm.iIndep_gmSigma.indep
        (i := some (Sum.inr (finProdFinEquiv.symm j).1))
        (j := some (Sum.inr (finProdFinEquiv.symm j').1))
        (fun he => h (Fin.val_injective (Sum.inr_injective (Option.some_injective _ he))))
      have hf := indepFun_of_measurable_indep hi (comap_measurable _) (comap_measurable _)
      rw [crossCovMat_eq_zero_of_indepFun (hvm _).1 (hvm _).1 hf]; rfl
  rw [hY, covMat_add' hZ hN, crossCovMat_eq_zero_of_indepFun hZ hN hind,
    crossCovMat_eq_zero_of_indepFun hN hZ hind.symm, add_zero, add_zero, hcov]
  exact PosDef.posSemidef_add (covMat_posSemidef hZ)
    ((blockDiag_prod_posDef hgm.1).submatrix finProdFinEquiv.symm.injective)

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:batch): the σ-algebra of the first `k` outputs is that of
their stack `outStack y k`. -/
lemma outSigma_eq_comap_outStack (y : ℕ → Ω → Fin p → ℝ) (k : ℕ) :
    outSigma y k = MeasurableSpace.comap (outStack y k) inferInstance := by
  apply le_antisymm
  · have heq : (fun ω (i : Fin k) => y i ω) = (fun (F : Fin (k * p) → ℝ) (i : Fin k) (l : Fin p) =>
        F (finProdFinEquiv (i, l))) ∘ outStack y k := by
      funext ω i l; simp [outStack]
    have hg : Measurable fun (F : Fin (k * p) → ℝ) (i : Fin k) (l : Fin p) =>
        F (finProdFinEquiv (i, l)) :=
      Measurable.of_eval fun i => Measurable.of_eval fun l => measurable_pi_apply _
    simp only [outSigma, heq]
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · have heq : outStack y k = (fun (F : Fin k → Fin p → ℝ) (j : Fin (k * p)) =>
        F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ∘ fun ω (i : Fin k) => y i ω := by
      funext ω j; rfl
    have hg : Measurable fun (F : Fin k → Fin p → ℝ) (j : Fin (k * p)) =>
        F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 :=
      Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le

/-- Helper (no book label, l25:pro:batch): conditioning a vector `z` on the first `k` outputs
when `(z, Y)` is jointly Gaussian and `Cov(Y) > 0` (l25:lem:conditioning in terms of `outSigma`):
the estimate, its error second moment, the error law, independence and the conditional law. -/
lemma condExp_outSigma_spec [IsProbabilityMeasure (volume : Measure Ω)] {a k : ℕ}
    (z : Ω → Fin a → ℝ) (y : ℕ → Ω → Fin p → ℝ) (hz : Measurable z)
    (hY : Measurable (outStack y k))
    (hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (outStack y k ω)) μ S)
    (hSe : (covMat (outStack y k)).PosDef) :
    let Y := outStack y k
    let zhat : (Fin (k * p) → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z Y * (covMat Y)⁻¹) *ᵥ (c - meanVec Y)
    let Λ := covMat z - crossCovMat z Y * (covMat Y)⁻¹ * crossCovMat Y z
    volume[z | outSigma y k] =ᵐ[volume] (fun ω => zhat (Y ω)) ∧
    secondMomentMat (fun ω => z ω - volume[z | outSigma y k] ω) = Λ ∧
    HasLaw (fun ω => z ω - volume[z | outSigma y k] ω) (gaussianMeasurePSD 0 Λ) volume ∧
    IndepFun (fun ω => z ω - volume[z | outSigma y k] ω) Y ∧
    condDistrib z Y volume =ᵐ[volume.map Y] fun c => gaussianMeasurePSD (zhat c) Λ := by
  intro Y zhat Λ
  obtain ⟨h1, h2, h3, h4⟩ := gaussian_conditioning_psd z Y hz hY hze hSe
  have hce : volume[z | outSigma y k] =ᵐ[volume] fun ω => zhat (Y ω) := by
    rw [outSigma_eq_comap_outStack]; exact h3
  have herr : (fun ω => z ω - volume[z | outSigma y k] ω) =ᵐ[volume]
      fun ω => z ω - zhat (Y ω) := by
    filter_upwards [hce] with ω h; rw [h]
  have hmom := h1.moments
  have hlaw := (isGaussianVecPSD_law _ 0 Λ).1 h1
  refine ⟨hce, ?_, (HasLaw.mk hlaw.1.aemeasurable hlaw.2).congr herr,
    h2.congr herr.symm (ae_eq_refl _), h4⟩
  have : secondMomentMat (fun ω => z ω - volume[z | outSigma y k] ω) =
      secondMomentMat (fun ω => z ω - zhat (Y ω)) := by
    ext i j; simp only [secondMomentMat, of_apply]
    exact integral_congr_ae (by filter_upwards [herr] with ω h; rw [h])
  rw [this, secondMomentMat_eq_covMat_add hmom.1, hmom.2.1, hmom.2.2]; simp [Λ]

/-- `l25:pro:batch` In the linear Gauss–Markov model, for every `t ≥ 0`, `s ≥ 0`: `Cov(Y_s) > 0`,
`x̂(t | s) = μ_x(t) + Σ_{x(t)Y_s}Σ_{Y_s}⁻¹(Y_s - E[Y_s])`,
`Σ(t | s) = Σ_x(t) - Σ_{x(t)Y_s}Σ_{Y_s}⁻¹Σ_{Y_s x(t)}`; the error `x̃(t | s) ~ 𝒩(0, Σ(t | s))` is
independent of `Y_s`, and the conditional distribution of `x(t)` given `Y_s` is
`𝒩(x̂(t | s), Σ(t | s))`.
DECISION: `Y_s` is the stacked vector `outStack y (s + 1)` (for the covariances, the formula, the
independence and the conditional distribution); the estimate holds a.e. -/
private theorem gaussMarkov_batch_estimate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t s : ℕ,
      let Y := outStack y (s + 1)
      let G := crossCovMat (x t) Y * (covMat Y)⁻¹
      (covMat Y).PosDef ∧
      condEst x y t (s + 1) =ᵐ[volume] (fun ω => meanVec (x t) + G *ᵥ (Y ω - meanVec Y)) ∧
      condErrCov x y t (s + 1) = covMat (x t) - G * crossCovMat Y (x t) ∧
      HasLaw (fun ω => x t ω - condEst x y t (s + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (s + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (s + 1) ω) Y ∧
      condDistrib (x t) Y volume =ᵐ[volume.map Y]
        fun c => gaussianMeasurePSD (meanVec (x t) + G *ᵥ (c - meanVec Y))
          (condErrCov x y t (s + 1)) := by
  intro x y t s Y G
  have hgm := _hgm
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + s)
  have hYa : IsAffineIn Ξ Y :=
    isAffineIn_select y (T := s + 1) (fun r hr => hya r (by omega))
      (fun j => (finProdFinEquiv.symm j).1) (fun j => (finProdFinEquiv.symm j).1.2)
      (fun j => (finProdFinEquiv.symm j).2)
  have hjoint := ((hxa t (by omega)).sumElim hYa).isGaussianVecPSD hΞ
  have hxm : Measurable (x t) :=
    (gmState_measurable_past A B u x₀ w v 0 le_rfl).mono (hgm.gmPast_le t 0) le_rfl
  have hym : ∀ r, Measurable (y r) := fun r =>
    (gmOutput_measurable_past A B C u x₀ w v (le_refl r) (Nat.lt_succ_self r)).mono
      (hgm.gmPast_le _ _) le_rfl
  have hYm : Measurable Y := Measurable.of_eval fun j => (measurable_pi_apply _).comp (hym _)
  have hPD := gm_covMat_outStack_posDef A B C W V μ₀ S₀ u x₀ w v hgm (s + 1)
  obtain ⟨h1, h2, h3, h4, h5⟩ := condExp_outSigma_spec (x t) y hxm hYm hjoint hPD
  have hΛ : condErrCov x y t (s + 1) = covMat (x t) - G * crossCovMat Y (x t) := h2
  refine ⟨hPD, h1, hΛ, ?_, h4, ?_⟩
  · rw [hΛ]; exact h3
  · rw [hΛ]; exact h5

/-- Helper (no book label, l25:thm:measurement): an affine function `c + LY` of `Y` whose error
`z - (c + LY)` has mean zero and is uncorrelated with `Y` is the linear-Gaussian estimate
`μ_z + Σ_{zY}Σ_Y⁻¹(Y - μ_Y)` (when `Σ_Y > 0`). -/
lemma affine_eq_of_orth [IsProbabilityMeasure (volume : Measure Ω)] {a K : ℕ}
    {z : Ω → Fin a → ℝ} {Y : Ω → Fin K → ℝ} (hz : HasFiniteSecondMoments z)
    (hY : HasFiniteSecondMoments Y) (hPD : (covMat Y).PosDef) (c : Fin a → ℝ)
    (L : Matrix (Fin a) (Fin K) ℝ)
    (hcross : crossCovMat (fun ω => z ω - (c + L *ᵥ Y ω)) Y = 0)
    (hmean : meanVec (fun ω => z ω - (c + L *ᵥ Y ω)) = 0) (ω : Ω) :
    c + L *ᵥ Y ω = meanVec z + (crossCovMat z Y * (covMat Y)⁻¹) *ᵥ (Y ω - meanVec Y) := by
  have he : (fun ω => z ω - (c + L *ᵥ Y ω)) = fun ω => z ω + ((-L) *ᵥ Y ω + -c) := by
    funext ω; rw [neg_mulVec]; abel
  have hYa := hY.affine (-L) (-c)
  rw [he] at hcross hmean
  rw [crossCovMat_add_left' hz hYa hY, crossCovMat_affine_left hY hY, ← covMat_eq_crossCovMat,
    Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hcross
  rw [meanVec_add' hz hYa, meanVec_affine hY, neg_mulVec] at hmean
  have hL : L = crossCovMat z Y * (covMat Y)⁻¹ := by
    have hu : IsUnit (covMat Y).det := hPD.isUnit.map Matrix.detMonoidHom
    rw [hcross, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hc : c = meanVec z - L *ᵥ meanVec Y := by
    have h := congrArg Neg.neg hmean
    rw [neg_zero] at h
    rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h]; abel
  rw [hc, ← hL, mulVec_sub]; abel

/-- Helper (no book label, l25:thm:measurement): the second-moment matrix is unchanged by a.e.
equality. -/
lemma secondMomentMat_congr_ae {a : ℕ} {f f' : Ω → Fin a → ℝ} (h : f =ᵐ[volume] f') :
    secondMomentMat f = secondMomentMat f' := by
  ext i j; simp only [secondMomentMat, of_apply]
  exact integral_congr_ae (by filter_upwards [h] with ω hω; rw [hω])

/-- Helper (no book label, l25:pro:batch): a vector affine in a standard Gaussian stack has finite
second moments. -/
lemma IsAffineIn.hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)] {K a : ℕ}
    {Ξ : Ω → Fin K → ℝ} {f : Ω → Fin a → ℝ} (hΞ : IsGaussianVec Ξ 0 1) (hf : IsAffineIn Ξ f) :
    HasFiniteSecondMoments f :=
  (hf.isGaussianVecPSD_moments hΞ).moments.1

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:batch): the stack of the first `k` outputs is affine in the
model's standard stack. -/
lemma IsAffineIn.outStack {K k T : ℕ} {Ξ : Ω → Fin K → ℝ} {y : ℕ → Ω → Fin p → ℝ}
    (hy : ∀ s, s ≤ T → IsAffineIn Ξ (y s)) (hk : k ≤ T + 1) : IsAffineIn Ξ (outStack y k) :=
  isAffineIn_select y (T := k) (fun r hr => hy r (by omega))
    (fun j => (finProdFinEquiv.symm j).1) (fun j => (finProdFinEquiv.symm j).1.2)
    (fun j => (finProdFinEquiv.symm j).2)

/-- Helper (no book label, l25:pro:batch): measurability of the outputs and states. -/
lemma gm_measurable {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ}
    {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ}
    {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ} (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) :
    (∀ t, Measurable (gmState A B u x₀ w t)) ∧
    (∀ t, Measurable (gmOutput C (gmState A B u x₀ w) v t)) ∧
    (∀ k, Measurable (outStack (gmOutput C (gmState A B u x₀ w) v) k)) := by
  have hx : ∀ t, Measurable (gmState A B u x₀ w t) := fun t =>
    (gmState_measurable_past A B u x₀ w v 0 le_rfl).mono (hgm.gmPast_le t 0) le_rfl
  have hy : ∀ t, Measurable (gmOutput C (gmState A B u x₀ w) v t) := fun r =>
    (gmOutput_measurable_past A B C u x₀ w v (le_refl r) (Nat.lt_succ_self r)).mono
      (hgm.gmPast_le _ _) le_rfl
  exact ⟨hx, hy, fun k => Measurable.of_eval fun j => (measurable_pi_apply _).comp (hy _)⟩

/-- Helper (no book label, l25:pro:batch): conditioning `x(t)` on the first `k` outputs (any `k`,
including none). -/
private theorem gm_cond [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    let G := crossCovMat (x t) Y * (covMat Y)⁻¹
    (covMat Y).PosDef ∧
    condEst x y t k =ᵐ[volume] (fun ω => meanVec (x t) + G *ᵥ (Y ω - meanVec Y)) ∧
    condErrCov x y t k = covMat (x t) - G * crossCovMat Y (x t) ∧
    HasLaw (fun ω => x t ω - condEst x y t k ω)
      (gaussianMeasurePSD 0 (condErrCov x y t k)) volume ∧
    IndepFun (fun ω => x t ω - condEst x y t k ω) Y ∧
    condDistrib (x t) Y volume =ᵐ[volume.map Y]
      fun c => gaussianMeasurePSD (meanVec (x t) + G *ᵥ (c - meanVec Y)) (condErrCov x y t k) := by
  intro x y Y G
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + k)
  have hYa : IsAffineIn Ξ Y := IsAffineIn.outStack hya (by omega)
  have hjoint := ((hxa t (by omega)).sumElim hYa).isGaussianVecPSD hΞ
  obtain ⟨hxm, -, hYm⟩ := gm_measurable hgm A B C u
  have hPD := gm_covMat_outStack_posDef A B C W V μ₀ S₀ u x₀ w v hgm k
  obtain ⟨h1, h2, h3, h4, h5⟩ := condExp_outSigma_spec (x t) y (hxm t) (hYm k) hjoint hPD
  have hΛ : condErrCov x y t k = covMat (x t) - G * crossCovMat Y (x t) := h2
  refine ⟨hPD, h1, hΛ, ?_, h4, ?_⟩
  · rw [hΛ]; exact h3
  · rw [hΛ]; exact h5

/-- Helper (no book label, l25:pro:batch): the estimate `x̂(t | k-1)` is a.e. an affine function
`c + LY` of the output stack; its error has finite second moments, mean zero, is uncorrelated with
and independent of the stack, and has covariance `Σ(t | k-1)`. -/
theorem gm_err [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    ∃ (c : Fin n → ℝ) (L : Matrix (Fin n) (Fin (k * p)) ℝ),
      condEst x y t k =ᵐ[volume] (fun ω => c + L *ᵥ Y ω) ∧
      HasFiniteSecondMoments (fun ω => x t ω - (c + L *ᵥ Y ω)) ∧
      meanVec (fun ω => x t ω - (c + L *ᵥ Y ω)) = 0 ∧
      crossCovMat (fun ω => x t ω - (c + L *ᵥ Y ω)) Y = 0 ∧
      covMat (fun ω => x t ω - (c + L *ᵥ Y ω)) = condErrCov x y t k ∧
      IndepFun (fun ω => x t ω - (c + L *ᵥ Y ω)) Y := by
  intro x y Y
  obtain ⟨-, h1, -, -, h4, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k
  set G := crossCovMat (x t) Y * (covMat Y)⁻¹
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + k)
  have hx := (hxa t (by omega)).hasFiniteSecondMoments hΞ
  have hY := (IsAffineIn.outStack hya (k := k) (by omega)).hasFiniteSecondMoments hΞ
  refine ⟨meanVec (x t) - G *ᵥ meanVec Y, G, ?_⟩
  have hrep : ∀ ω, meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω =
      meanVec (x t) + G *ᵥ (Y ω - meanVec Y) := by
    intro ω; rw [mulVec_sub]; abel
  have hce : condEst x y t k =ᵐ[volume] fun ω => meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω := by
    filter_upwards [h1] with ω h; rw [h, hrep]
  have herr : (fun ω => x t ω - condEst x y t k ω) =ᵐ[volume]
      fun ω => x t ω - (meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω) := by
    filter_upwards [hce] with ω h; rw [h]
  have he : (fun ω => x t ω - (meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω)) =
      fun ω => x t ω + ((-G) *ᵥ Y ω + -(meanVec (x t) - G *ᵥ meanVec Y)) := by
    funext ω; rw [neg_mulVec]; abel
  have hYa := hY.affine (-G) (-(meanVec (x t) - G *ᵥ meanVec Y))
  have hfm : HasFiniteSecondMoments
      (fun ω => x t ω - (meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω)) := by
    rw [he]; exact hx.add' hYa
  have hmean : meanVec (fun ω => x t ω - (meanVec (x t) - G *ᵥ meanVec Y + G *ᵥ Y ω)) = 0 := by
    rw [he, meanVec_add' hx hYa, meanVec_affine hY, neg_mulVec]; abel
  have hind := h4.congr herr (ae_eq_refl _)
  refine ⟨hce, hfm, hmean, crossCovMat_eq_zero_of_indepFun hfm hY hind, ?_, hind⟩
  have := secondMomentMat_eq_covMat_add hfm
  rw [hmean] at this
  simp only [zero_vecMulVec, add_zero] at this
  rw [← this, condErrCov, secondMomentMat_congr_ae herr]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:measurement): the first `t` outputs and `y(t)` are coordinate
selections of the stack of the first `t + 1` outputs. -/
lemma outStack_succ_split (y : ℕ → Ω → Fin p → ℝ) (t : ℕ) :
    ∃ (P : Matrix (Fin (t * p)) (Fin ((t + 1) * p)) ℝ) (Q : Matrix (Fin p) (Fin ((t + 1) * p)) ℝ),
      ∀ ω, outStack y t ω = P *ᵥ outStack y (t + 1) ω ∧ y t ω = Q *ᵥ outStack y (t + 1) ω := by
  refine ⟨Matrix.of fun j j' => if j' = finProdFinEquiv
      ((finProdFinEquiv.symm j).1.castSucc, (finProdFinEquiv.symm j).2) then 1 else 0,
    Matrix.of fun l j' => if j' = finProdFinEquiv (Fin.last t, l) then 1 else 0, fun ω => ?_⟩
  constructor
  · funext j
    simp only [mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, outStack, Equiv.symm_apply_apply, Fin.val_castSucc]
  · funext l
    simp only [mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, outStack, Equiv.symm_apply_apply, Fin.val_last]

/-- Helper (no book label, l25:thm:measurement): a vector uncorrelated with the first `t` outputs
and with `y(t)` is uncorrelated with the first `t + 1`. -/
lemma crossCovMat_outStack_succ {a : ℕ} (f : Ω → Fin a → ℝ) (y : ℕ → Ω → Fin p → ℝ) (t : ℕ)
    (h1 : crossCovMat f (outStack y t) = 0) (h2 : crossCovMat f (y t) = 0) :
    crossCovMat f (outStack y (t + 1)) = 0 := by
  ext r j
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  induction i using Fin.lastCases with
  | last =>
    have := congrFun (congrFun h2 r) l
    simp only [crossCovMat, meanVec, of_apply, Matrix.zero_apply] at this
    simpa only [crossCovMat, meanVec, of_apply, outStack, Equiv.symm_apply_apply, Fin.val_last,
      Matrix.zero_apply] using this
  | cast i =>
    have := congrFun (congrFun h1 r) (finProdFinEquiv (i, l))
    simp only [crossCovMat, meanVec, of_apply, outStack, Equiv.symm_apply_apply,
      Matrix.zero_apply] at this
    simpa only [crossCovMat, meanVec, of_apply, outStack, Equiv.symm_apply_apply,
      Fin.val_castSucc, Matrix.zero_apply] using this

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:measurement): the tuple of the first `k` outputs is a
measurable function of their stack. -/
lemma outFun_eq_comp_outStack (y : ℕ → Ω → Fin p → ℝ) (k : ℕ) :
    (fun ω (i : Fin k) => y i ω) = (fun (F : Fin (k * p) → ℝ) (i : Fin k) (l : Fin p) =>
      F (finProdFinEquiv (i, l))) ∘ outStack y k ∧
    Measurable fun (F : Fin (k * p) → ℝ) (i : Fin k) (l : Fin p) => F (finProdFinEquiv (i, l)) :=
  ⟨by funext ω i l; simp [outStack],
    Measurable.of_eval fun i => Measurable.of_eval fun l => measurable_pi_apply _⟩

/-- Helper (no book label, l25:thm:measurement): independence of the output stack passes to the
tuple of outputs. -/
lemma IndepFun.outFun {β : Type*} [MeasurableSpace β] {f : Ω → β} {y : ℕ → Ω → Fin p → ℝ}
    {k : ℕ} (h : IndepFun f (outStack y k)) : IndepFun f (fun ω (i : Fin k) => y i ω) := by
  obtain ⟨he, hm⟩ := outFun_eq_comp_outStack y k
  rw [he]; exact h.comp measurable_id hm

/-- `l25:thm:measurement` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t | t) = x̂(t | t-1) + M_t(y(t) - Cx̂(t | t-1))`, `Σ(t | t) = Σ(t | t-1) - M_tCΣ(t | t-1)`,
`M_t = Σ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`, and `x̃(t | t) ~ 𝒩(0, Σ(t | t))` is independent of `Y_t`.
DECISION: `M_t` is `kfGain C V Σ(t | t-1)` (stated); `Y_t` is `(y(0), …, y(t))`; the estimate
identity holds a.e. -/
private theorem kalman_measurement_update [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let M := kfGain C V S
      M = S * Cᵀ * (C * S * Cᵀ + V)⁻¹ ∧
      condEst x y t (t + 1) =ᵐ[volume]
        (fun ω => condEst x y t t ω + M *ᵥ (y t ω - C *ᵥ condEst x y t t ω)) ∧
      condErrCov x y t (t + 1) = S - M * C * S ∧
      HasLaw (fun ω => x t ω - condEst x y t (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (t + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) := by
  intro x y t S M
  have hgm := _hgm
  obtain ⟨c₁, L₁, hce₁, hfmε, hmε, hcrε, hcovε, -⟩ := gm_err A B C W V μ₀ S₀ u x₀ w v hgm t t
  obtain ⟨hPD1, h1, -, h3, h4, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1)
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + 1)
  replace hcovε : covMat (fun ω => x t ω - (c₁ + L₁ *ᵥ outStack y t ω)) = S := hcovε
  have hx := (hxa t (by omega)).hasFiniteSecondMoments hΞ
  have hYt := (IsAffineIn.outStack hya (k := t) (by omega)).hasFiniteSecondMoments hΞ
  have hY1 := (IsAffineIn.outStack hya (k := t + 1) (by omega)).hasFiniteSecondMoments hΞ
  have hvm := isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)
  have hfv := hvm.1
  set Yt := outStack y t with hYtdef
  set Y1 := outStack y (t + 1) with hY1def
  set ε : Ω → Fin n → ℝ := fun ω => x t ω - (c₁ + L₁ *ᵥ Yt ω) with hεdef
  have hvpair := (gm_indep_noise A B C W V μ₀ S₀ u x₀ w v hgm t).2
  set stk : (Fin t → Fin p → ℝ) → Fin (t * p) → ℝ :=
    fun F j => F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have hstk : Measurable stk :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hlin : ∀ {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ), Measurable fun z : Fin b → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have hvε : IndepFun (v t) ε := by
    have : ε = (fun q : (Fin (t + 1) → Fin n → ℝ) × (Fin t → Fin p → ℝ) =>
        q.1 (Fin.last t) - (c₁ + L₁ *ᵥ stk q.2)) ∘
        (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω)) := rfl
    rw [this]
    exact hvpair.comp measurable_id (((measurable_pi_apply _).comp measurable_fst).sub
      (((hlin L₁).comp (hstk.comp measurable_snd)).const_add _))
  have hvY : IndepFun (v t) Yt := by
    have : Yt = (stk ∘ Prod.snd) ∘
        (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω)) := rfl
    rw [this]
    exact hvpair.comp measurable_id (hstk.comp measurable_snd)
  have hεv : crossCovMat ε (v t) = 0 := crossCovMat_eq_zero_of_indepFun hfmε hfv hvε.symm
  have hvε' : crossCovMat (v t) ε = 0 := crossCovMat_eq_zero_of_indepFun hfv hfmε hvε
  have hvYt : crossCovMat (v t) Yt = 0 := crossCovMat_eq_zero_of_indepFun hfv hYt hvY
  set nn : Ω → Fin p → ℝ := fun ω => (C *ᵥ ε ω + 0) + v t ω with hnndef
  have hfCε := hfmε.affine C 0
  have hfn : HasFiniteSecondMoments nn := hfCε.add' hfv
  have hnY : crossCovMat nn Yt = 0 := by
    rw [crossCovMat_add_left' hfCε hfv hYt, crossCovMat_affine_left hfmε hYt, hcrε, hvYt]
    simp
  have hcovn : covMat nn = C * S * Cᵀ + V := by
    rw [covMat_add' hfCε hfv, crossCovMat_affine_left hfmε hfv, hεv,
      crossCovMat_affine_right hfv hfmε, hvε', (meanVec_covMat_affine ε hfmε C 0).2.2, hcovε,
      hvm.2.2]
    simp
  have hεn : crossCovMat ε nn = S * Cᵀ := by
    rw [crossCovMat_add_right' hfmε hfCε hfv, crossCovMat_affine_right hfmε hfmε,
      ← covMat_eq_crossCovMat, hcovε, hεv, add_zero]
  have hSpsd : S.PosSemidef := hcovε ▸ covMat_posSemidef hfmε
  have hSe : (C * S * Cᵀ + V).PosDef := by
    refine Matrix.PosDef.posSemidef_add ?_ hgm.1
    simpa using hSpsd.mul_mul_conjTranspose_same C
  have hu : IsUnit (C * S * Cᵀ + V).det := hSe.isUnit.map Matrix.detMonoidHom
  have hMSe : M * (C * S * Cᵀ + V) = S * Cᵀ := by
    simp only [M, kfGain]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  set e : Ω → Fin n → ℝ := fun ω => ε ω + ((-M) *ᵥ nn ω + 0) with hedef
  have hfMn := hfn.affine (-M) 0
  have hfe : HasFiniteSecondMoments e := hfmε.add' hfMn
  have heY : crossCovMat e Yt = 0 := by
    rw [crossCovMat_add_left' hfmε hfMn hYt, crossCovMat_affine_left hfn hYt, hcrε, hnY]; simp
  have hen : crossCovMat e nn = 0 := by
    rw [crossCovMat_add_left' hfmε hfMn hfn, crossCovMat_affine_left hfn hfn,
      ← covMat_eq_crossCovMat, hεn, hcovn, Matrix.neg_mul, hMSe]
    simp
  have hyt : y t = fun ω => ((C * L₁) *ᵥ Yt ω + C *ᵥ c₁) + nn ω := by
    funext ω
    simp only [y, gmOutput, nn, ε, mulVec_sub, mulVec_add, ← mulVec_mulVec, add_zero]
    abel
  have hey : crossCovMat e (y t) = 0 := by
    rw [hyt, crossCovMat_add_right' hfe (hYt.affine _ _) hfn, crossCovMat_affine_right hfe hYt,
      heY, hen]
    simp
  have heY1 : crossCovMat e Y1 = 0 := crossCovMat_outStack_succ e y t heY hey
  have hme : meanVec e = 0 := by
    rw [meanVec_add' hfmε hfMn, meanVec_affine hfn, meanVec_add' hfCε hfv, meanVec_affine hfmε,
      hmε, hvm.2.1]
    simp
  obtain ⟨P, Q, hPQ⟩ := outStack_succ_split y t
  set c := c₁ - M *ᵥ (C *ᵥ c₁)
  set L := L₁ * P + M * Q - M * C * L₁ * P
  have hcand : ∀ ω, c + L *ᵥ Y1 ω =
      (c₁ + L₁ *ᵥ Yt ω) + M *ᵥ (y t ω - C *ᵥ (c₁ + L₁ *ᵥ Yt ω)) := by
    intro ω
    rw [show Yt ω = P *ᵥ Y1 ω from (hPQ ω).1, show y t ω = Q *ᵥ Y1 ω from (hPQ ω).2]
    simp only [c, L, Matrix.sub_mulVec, Matrix.add_mulVec, ← mulVec_mulVec, mulVec_sub,
      mulVec_add]
    abel
  have hxe : (fun ω => x t ω - (c + L *ᵥ Y1 ω)) = e := by
    funext ω
    rw [hcand ω]
    simp only [e, nn, ε, y, gmOutput, neg_mulVec, mulVec_add, mulVec_sub, add_zero]
    abel
  have hU := affine_eq_of_orth hx hY1 hPD1 c L (by rw [hxe]; exact heY1) (by rw [hxe]; exact hme)
  have herr : (fun ω => x t ω - condEst x y t (t + 1) ω) =ᵐ[volume] e := by
    filter_upwards [h1] with ω ha
    rw [ha, ← hU ω]
    exact congrFun hxe ω
  refine ⟨rfl, ?_, ?_, h3, IndepFun.outFun h4⟩
  · filter_upwards [h1, hce₁] with ω ha hb
    rw [ha, ← hU ω, hcand ω, hb]
  · have hsm := secondMomentMat_eq_covMat_add hfe
    rw [hme] at hsm
    simp only [zero_vecMulVec, add_zero] at hsm
    rw [condErrCov, secondMomentMat_congr_ae herr, hsm, covMat_eq_crossCovMat]
    conv_lhs => rw [show (crossCovMat e e) = crossCovMat e (fun ω => ε ω + ((-M) *ᵥ nn ω + 0))
      from rfl]
    rw [crossCovMat_add_right' hfe hfmε hfMn, crossCovMat_affine_right hfe hfn, hen,
      crossCovMat_add_left' hfmε hfMn hfmε, crossCovMat_affine_left hfn hfmε,
      ← covMat_eq_crossCovMat, hcovε, crossCovMat_comm, hεn, transpose_mul, transpose_transpose,
      show Sᵀ = S from hcovε ▸ covMat_transpose _]
    simp [Matrix.mul_assoc, sub_eq_add_neg]

/-- `l25:cor:measurement` With `Σ = Σ(t | t-1)` and `Λ = Σ(t | t)`: (i) `0 ≤ Λ ≤ Σ`; (ii) if
`Σ > 0`, then `Λ > 0`, `Λ⁻¹ = Σ⁻¹ + CᵀV⁻¹C` and `M_t = ΛCᵀV⁻¹`; (iii) `x̂(t | t)` is the
minimum-variance linear estimate of `x(t)` from `Y_t`, with mean-square error `Tr Σ(t | t)`.
DECISION: in the linear Gauss–Markov model; "linear estimate from `Y_t`" is `LY_t + b` (affine,
as l24:def:mse) with `Y_t = outStack y (t + 1)`; "minimum-variance" is: `x̂(t | t)` is such an
estimate (a.e.) and its error second-moment matrix is `≤` (Loewner) that of every other one; the
mean-square error is `E[(x - x̂)ᵀ(x - x̂)]`. -/
private theorem kalman_measurement_update_optimal [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let Λ := condErrCov x y t (t + 1)
      let Y := outStack y (t + 1)
      (Λ.PosSemidef ∧ (S - Λ).PosSemidef) ∧
      (S.PosDef → Λ.PosDef ∧ Λ⁻¹ = S⁻¹ + Cᵀ * V⁻¹ * C ∧ kfGain C V S = Λ * Cᵀ * V⁻¹) ∧
      ((∃ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          condEst x y t (t + 1) =ᵐ[volume] fun ω => L *ᵥ Y ω + b) ∧
        (∀ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          (secondMomentMat (fun ω => x t ω - (L *ᵥ Y ω + b)) - Λ).PosSemidef) ∧
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) =
          Λ.trace) := by
  intro x y t S Λ Y
  have hgm := _hgm
  obtain ⟨c₁, L₁, -, hfm₁, -, -, hcov₁, -⟩ := gm_err A B C W V μ₀ S₀ u x₀ w v hgm t t
  obtain ⟨c, L, hce, hfmε, hmε, hcrε, hcovε, -⟩ := gm_err A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1)
  obtain ⟨-, -, hΛeq, -, -⟩ := kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v hgm t
  replace hΛeq : Λ = S - kfGain C V S * C * S := hΛeq
  replace hcov₁ : covMat (fun ω => x t ω - (c₁ + L₁ *ᵥ outStack y t ω)) = S := hcov₁
  replace hcovε : covMat (fun ω => x t ω - (c + L *ᵥ Y ω)) = Λ := hcovε
  have hSpsd : S.PosSemidef := hcov₁ ▸ covMat_posSemidef hfm₁
  have hSt : Sᵀ = S := hcov₁ ▸ covMat_transpose _
  have hSe : (C * S * Cᵀ + V).PosDef := by
    refine Matrix.PosDef.posSemidef_add ?_ hgm.1
    simpa using hSpsd.mul_mul_conjTranspose_same C
  set M := kfGain C V S with hM
  refine ⟨⟨hcovε ▸ covMat_posSemidef hfmε, ?_⟩, fun hS => ?_, ?_⟩
  · rw [hΛeq, sub_sub_cancel]
    have h := hSe.inv.posSemidef.conjTranspose_mul_mul_same (C * S)
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hSt] at h
    convert h using 1
    simp only [M, kfGain, Matrix.mul_assoc]
  · obtain ⟨hpd, hinv, -⟩ := measurementUpdate_information_form S hS C V hgm.1 0 0
    have hL : S * Cᵀ * (C * S * Cᵀ + V)⁻¹ = M := rfl
    rw [hL, ← hΛeq] at hpd hinv
    refine ⟨hpd, hinv, ?_⟩
    have huS : IsUnit S.det := hS.isUnit.map Matrix.detMonoidHom
    have huV : IsUnit V.det := hgm.1.isUnit.map Matrix.detMonoidHom
    have huSe : IsUnit (C * S * Cᵀ + V).det := hSe.isUnit.map Matrix.detMonoidHom
    have huΛ : IsUnit Λ.det := hpd.isUnit.map Matrix.detMonoidHom
    have h1 : Λ⁻¹ * M = Cᵀ * V⁻¹ := by
      rw [hinv]
      calc (S⁻¹ + Cᵀ * V⁻¹ * C) * M
          = Cᵀ * V⁻¹ * (V + C * S * Cᵀ) * (C * S * Cᵀ + V)⁻¹ := by
            simp only [M, kfGain, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
            rw [Matrix.nonsing_inv_mul_cancel_left _ _ huS,
              Matrix.nonsing_inv_mul_cancel_left _ _ huV]
        _ = Cᵀ * V⁻¹ := by
            rw [add_comm V, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huSe, Matrix.mul_one]
    rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huΛ,
      Matrix.one_mul]
  · refine ⟨⟨L, c, by filter_upwards [hce] with ω h; rw [h, add_comm]⟩, fun L' b' => ?_, ?_⟩
    · obtain ⟨K, Ξ, hΞ, -, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + 1)
      have hY := (IsAffineIn.outStack hya (k := t + 1) (by omega)).hasFiniteSecondMoments hΞ
      set ε : Ω → Fin n → ℝ := fun ω => x t ω - (c + L *ᵥ Y ω) with hεdef
      set d : Ω → Fin n → ℝ := fun ω => (L - L') *ᵥ Y ω + (c - b') with hd
      have hfd : HasFiniteSecondMoments d := hY.affine _ _
      have hsplit : (fun ω => x t ω - (L' *ᵥ Y ω + b')) = fun ω => ε ω + d ω := by
        funext ω; simp only [ε, d, Matrix.sub_mulVec]; abel
      have hεd : crossCovMat ε d = 0 := by
        rw [crossCovMat_affine_right hfmε hY, hcrε, Matrix.zero_mul]
      have hdε : crossCovMat d ε = 0 := by
        rw [crossCovMat_affine_left hY hfmε, crossCovMat_comm, hcrε, transpose_zero,
          Matrix.mul_zero]
      have hsm := secondMomentMat_eq_covMat_add (hfmε.add' hfd)
      rw [hsplit, hsm, covMat_add' hfmε hfd, hεd, hdε, meanVec_add' hfmε hfd, hmε, zero_add,
        hcovε]
      have hpsd : (covMat d + vecMulVec (meanVec d) (meanVec d)).PosSemidef :=
        (covMat_posSemidef hfd).add (by simpa using posSemidef_vecMulVec_self_star (meanVec d))
      convert hpsd using 1
      abel
    · have herr : (fun ω => x t ω - condEst x y t (t + 1) ω) =ᵐ[volume]
          fun ω => x t ω - (c + L *ᵥ Y ω) := by
        filter_upwards [hce] with ω h; rw [h]
      have hfe : HasFiniteSecondMoments (fun ω => x t ω - condEst x y t (t + 1) ω) :=
        fun i => (hfmε i).ae_eq (by filter_upwards [herr] with ω h; rw [h])
      have hq := (expectation_quadratic_trace _ hfe 1 transpose_one).1
      simp only [one_mulVec, Matrix.one_mul] at hq
      rw [hq]
      rfl

/-- `l25:pro:time` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t+1 | t) = Ax̂(t | t) + Bu(t)`, `Σ(t+1 | t) = AΣ(t | t)Aᵀ + W`, and the error
`x̃(t+1 | t) = Ax̃(t | t) + w(t)` is `𝒩(0, Σ(t+1 | t))` and independent of `Y_t`.
DECISION: the estimate and error identities hold a.e.; `Y_t = (y(0), …, y(t))`. -/
private theorem kalman_time_update [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      condEst x y (t + 1) (t + 1) =ᵐ[volume]
        (fun ω => A *ᵥ condEst x y t (t + 1) ω + B *ᵥ u t) ∧
      condErrCov x y (t + 1) (t + 1) = A * condErrCov x y t (t + 1) * Aᵀ + W ∧
      (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) =ᵐ[volume]
        (fun ω => A *ᵥ (x t ω - condEst x y t (t + 1) ω) + w t ω) ∧
      HasLaw (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y (t + 1) (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) := by
  intro x y t
  have hgm := _hgm
  obtain ⟨c₂, L₂, hce₂, hfmε, hmε, hcrε, hcovε, -⟩ := gm_err A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1)
  obtain ⟨hPD1, h1, -, h3, h4, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm (t + 1) (t + 1)
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (t + 1)
  have hx1 := (hxa (t + 1) le_rfl).hasFiniteSecondMoments hΞ
  have hY1 := (IsAffineIn.outStack hya (k := t + 1) (by omega)).hasFiniteSecondMoments hΞ
  have hwm := (hgm.2.1 t).moments
  have hfw := hwm.1
  set Y1 := outStack y (t + 1) with hY1def
  set ε : Ω → Fin n → ℝ := fun ω => x t ω - (c₂ + L₂ *ᵥ Y1 ω) with hεdef
  have hwpair := (gm_indep_noise A B C W V μ₀ S₀ u x₀ w v hgm t).1
  set stk : (Fin (t + 1) → Fin p → ℝ) → Fin ((t + 1) * p) → ℝ :=
    fun F j => F (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have hstk : Measurable stk :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hlin : ∀ {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ), Measurable fun z : Fin b → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have hwε : IndepFun (w t) ε := by
    have : ε = (fun q : (Fin (t + 1) → Fin n → ℝ) × (Fin (t + 1) → Fin p → ℝ) =>
        q.1 (Fin.last t) - (c₂ + L₂ *ᵥ stk q.2)) ∘
        (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω)) := rfl
    rw [this]
    exact hwpair.comp measurable_id (((measurable_pi_apply _).comp measurable_fst).sub
      (((hlin L₂).comp (hstk.comp measurable_snd)).const_add _))
  have hwY : IndepFun (w t) Y1 := by
    have : Y1 = (stk ∘ Prod.snd) ∘
        (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω)) := rfl
    rw [this]
    exact hwpair.comp measurable_id (hstk.comp measurable_snd)
  have hεw : crossCovMat ε (w t) = 0 := crossCovMat_eq_zero_of_indepFun hfmε hfw hwε.symm
  have hwε' : crossCovMat (w t) ε = 0 := crossCovMat_eq_zero_of_indepFun hfw hfmε hwε
  have hwY1 : crossCovMat (w t) Y1 = 0 := crossCovMat_eq_zero_of_indepFun hfw hY1 hwY
  have hfAε := hfmε.affine A 0
  set e : Ω → Fin n → ℝ := fun ω => (A *ᵥ ε ω + 0) + w t ω with hedef
  have hfe : HasFiniteSecondMoments e := hfAε.add' hfw
  have heY : crossCovMat e Y1 = 0 := by
    rw [crossCovMat_add_left' hfAε hfw hY1, crossCovMat_affine_left hfmε hY1, hcrε, hwY1]; simp
  have hme : meanVec e = 0 := by
    rw [meanVec_add' hfAε hfw, meanVec_affine hfmε, hmε, hwm.2.1]; simp
  set c := A *ᵥ c₂ + B *ᵥ u t
  set L := A * L₂
  have hxs : ∀ ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t + w t ω := fun ω =>
    congrFun (gmState_succ A B u x₀ w t) ω
  have hxe : (fun ω => x (t + 1) ω - (c + L *ᵥ Y1 ω)) = e := by
    funext ω
    rw [hxs ω]
    simp only [e, ε, c, L, mulVec_sub, mulVec_add, ← mulVec_mulVec, add_zero]
    abel
  have hU := affine_eq_of_orth hx1 hY1 hPD1 c L (by rw [hxe]; exact heY) (by rw [hxe]; exact hme)
  have herr : (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) =ᵐ[volume] e := by
    filter_upwards [h1] with ω ha
    rw [ha, ← hU ω]
    exact congrFun hxe ω
  have hest : condEst x y (t + 1) (t + 1) =ᵐ[volume]
      fun ω => A *ᵥ condEst x y t (t + 1) ω + B *ᵥ u t := by
    filter_upwards [h1, hce₂] with ω ha hb
    rw [ha, ← hU ω, hb]
    simp only [c, L, mulVec_add, ← mulVec_mulVec]
    abel
  refine ⟨hest, ?_, ?_, h3, IndepFun.outFun h4⟩
  · have hsm := secondMomentMat_eq_covMat_add hfe
    rw [hme] at hsm
    simp only [zero_vecMulVec, add_zero] at hsm
    rw [condErrCov, secondMomentMat_congr_ae herr, hsm, covMat_add' hfAε hfw,
      crossCovMat_affine_left hfmε hfw, hεw, crossCovMat_affine_right hfw hfmε, hwε',
      (meanVec_covMat_affine ε hfmε A 0).2.2, hcovε, hwm.2.2]
    simp
    rfl
  · filter_upwards [herr, hce₂] with ω ha hb
    rw [ha, hb]
    simp only [e, ε, add_zero]

/-- Helper (no book label, l25:thm:filter): the conditional distribution of `x(s)` given the
tuple `(y(0), …, y(k-1))` is Gaussian with the batch mean and covariance `Σ(s | k-1)`. -/
theorem gm_condDistrib_outFun [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (s k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    let G := crossCovMat (x s) Y * (covMat Y)⁻¹
    let stk : (Fin k → Fin p → ℝ) → Fin (k * p) → ℝ :=
      fun c j => c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    condDistrib (x s) (fun ω (i : Fin k) => y i ω) volume
      =ᵐ[volume.map (fun ω (i : Fin k) => y i ω)]
      fun c => gaussianMeasurePSD (meanVec (x s) + G *ᵥ (stk c - meanVec Y))
        (condErrCov x y s k) := by
  intro x y Y G stk
  obtain ⟨-, h1, -, h3, h4, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm s k
  obtain ⟨hxm, hym, hYm⟩ := gm_measurable hgm A B C u
  set zhat : (Fin (k * p) → ℝ) → Fin n → ℝ := fun c' => meanVec (x s) + G *ᵥ (c' - meanVec Y)
  have hlin : Measurable fun z : Fin (k * p) → ℝ => G *ᵥ z :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin G)).measurable
  have hzm : Measurable zhat := (hlin.comp (measurable_id.sub_const _)).const_add _
  have hstk : Measurable stk :=
    Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  set Yf : Ω → Fin k → Fin p → ℝ := fun ω i => y i ω
  have hYf : Measurable Yf := measurable_pi_iff.2 fun i => hym i
  set r : Ω → Fin n → ℝ := fun ω => x s ω - zhat (Y ω)
  have hr : Measurable r := (hxm s).sub (hzm.comp (hYm k))
  have herr : (fun ω => x s ω - condEst x y s k ω) =ᵐ[volume] r := by
    filter_upwards [h1] with ω h; rw [h]
  have hind : IndepFun Yf r := (IndepFun.outFun (h4.congr herr (ae_eq_refl _))).symm
  have hlaw : volume.map r = gaussianMeasurePSD 0 (condErrCov x y s k) :=
    (h3.congr herr.symm).map_eq
  have hx : (fun ω => (zhat ∘ stk) (Yf ω) + r ω) = x s := by
    funext ω
    change zhat (Y ω) + (x s ω - zhat (Y ω)) = x s ω
    abel
  have h := condDistrib_comp_add_indep Yf r hYf hr hind (zhat ∘ stk) (hzm.comp hstk)
  rw [hx] at h
  filter_upwards [h] with c hc
  rw [hc, hlaw, gaussianMeasurePSD_map_add]
  rfl

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:filter): the filter covariances do not depend on the data. -/
lemma kfPred_snd_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (yv yv' : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ yv t).2 = (kfPred A B C W V u μ₀ S₀ yv' t).2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [kfPred, ih]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:filter): the prediction at `t` reads only `y(0), …, y(t-1)`. -/
lemma kfPred_congr (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    {yv yv' : ℕ → Fin p → ℝ} (t : ℕ) (h : ∀ s < t, yv s = yv' s) :
    kfPred A B C W V u μ₀ S₀ yv t = kfPred A B C W V u μ₀ S₀ yv' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [kfPred]
    rw [ih (fun s hs => h s (by omega)), h t (by omega)]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:filter): the filtered estimate at `t` reads only
`y(0), …, y(t)`. -/
lemma kfFilt_congr (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    {yv yv' : ℕ → Fin p → ℝ} (t : ℕ) (h : ∀ s ≤ t, yv s = yv' s) :
    kfFilt A B C W V u μ₀ S₀ yv t = kfFilt A B C W V u μ₀ S₀ yv' t := by
  simp only [kfFilt]
  rw [kfPred_congr A B C W V u μ₀ S₀ t (fun s hs => h s hs.le), h t le_rfl]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:thm:filter): the filter estimates are measurable functions of the
data `(y(0), …, y(t))` extended by `0`. -/
lemma kf_measurable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    (∀ s, Measurable fun c : Fin (t + 1) → Fin p → ℝ =>
      (kfPred A B C W V u μ₀ S₀ (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s).1) ∧
    (∀ s, Measurable fun c : Fin (t + 1) → Fin p → ℝ =>
      (kfFilt A B C W V u μ₀ S₀ (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s).1) := by
  have hlin : ∀ {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ), Measurable fun z : Fin b → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have hext : ∀ s, Measurable fun c : Fin (t + 1) → Fin p → ℝ =>
      (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s := by
    intro s
    by_cases h : s < t + 1
    · simp only [h, dite_true]; exact measurable_pi_apply _
    · simp only [h, dite_false]; exact measurable_const
  have hp : ∀ s, Measurable fun c : Fin (t + 1) → Fin p → ℝ =>
      (kfPred A B C W V u μ₀ S₀ (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s).1 := by
    intro s
    induction s with
    | zero => exact measurable_const
    | succ s ih =>
      simp only [kfPred]
      simp only [kfPred_snd_eq A B C W V u μ₀ S₀ _ 0]
      exact ((hlin A).comp (ih.add ((hlin _).comp ((hext s).sub ((hlin C).comp ih))))).add_const _
  refine ⟨hp, fun s => ?_⟩
  simp only [kfFilt]
  simp only [kfPred_snd_eq A B C W V u μ₀ S₀ _ 0]
  exact (hp s).add ((hlin _).comp ((hext s).sub ((hlin C).comp (hp s))))

/-- Helper (no book label, l25:thm:filter): `x̂(s | k-1) = E[x(s) | Y_{k-1}]` has the least
mean-square error among all measurable functions of `(y(0), …, y(k-1))`. -/
theorem condEst_mmse [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (s k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ g : (Fin k → Fin p → ℝ) → Fin n → ℝ, Measurable g →
      Integrable (fun ω => (x s ω - g (fun i => y i ω)) ⬝ᵥ (x s ω - g (fun i => y i ω))) →
      ∫ ω, (x s ω - condEst x y s k ω) ⬝ᵥ (x s ω - condEst x y s k ω) ≤
        ∫ ω, (x s ω - g (fun i => y i ω)) ⬝ᵥ (x s ω - g (fun i => y i ω)) := by
  intro x y g hg hint
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, -⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (s + k)
  have hx := (hxa s (by omega)).hasFiniteSecondMoments hΞ
  have hY := (IsAffineIn.outStack hya (k := k) (by omega)).hasFiniteSecondMoments hΞ
  obtain ⟨hxm, -, hYm⟩ := gm_measurable hgm A B C u
  obtain ⟨φs, -, hφce, hφ, -⟩ :=
    condExp_isMMSEEstimator (x s) (outStack y k) hx hY (hxm s) (hYm k)
  obtain ⟨hYf, hunm⟩ := outFun_eq_comp_outStack y k
  have hsym : ∀ a b : Fin n → ℝ, (a - b) ⬝ᵥ (a - b) = (b - a) ⬝ᵥ (b - a) := by
    intro a b; rw [← neg_sub, neg_dotProduct, dotProduct_neg, neg_neg]
  have hgy : ∀ ω, g (fun i => y i ω) =
      (g ∘ fun F (i : Fin k) (l : Fin p) => F (finProdFinEquiv (i, l))) (outStack y k ω) :=
    fun ω => congrArg g (congrFun hYf ω)
  have hce : condEst x y s k =
      volume[x s | MeasurableSpace.comap (outStack y k) inferInstance] := by
    simp only [condEst]; rw [outSigma_eq_comap_outStack]
  have h1 : mse (g ∘ fun F (i : Fin k) (l : Fin p) => F (finProdFinEquiv (i, l))) (x s)
      (outStack y k) = ∫ ω, (x s ω - g (fun i => y i ω)) ⬝ᵥ (x s ω - g (fun i => y i ω)) := by
    unfold mse; congr 1; funext ω; rw [hsym, hgy]
  have h2 : mse φs (x s) (outStack y k) =
      ∫ ω, (x s ω - condEst x y s k ω) ⬝ᵥ (x s ω - condEst x y s k ω) := by
    unfold mse
    refine integral_congr_ae ?_
    filter_upwards [hφce] with ω h
    rw [h, hsym, hce]
  have hint' : Integrable fun ω =>
      ((g ∘ fun F (i : Fin k) (l : Fin p) => F (finProdFinEquiv (i, l))) (outStack y k ω) - x s ω)
        ⬝ᵥ ((g ∘ fun F (i : Fin k) (l : Fin p) => F (finProdFinEquiv (i, l))) (outStack y k ω)
          - x s ω) := by
    refine hint.congr (ae_of_all _ fun ω => ?_)
    simp only; rw [hsym, hgy]
  rw [← h1, ← h2]
  exact hφ.2.2 _ (hg.comp hunm) hint'

/-- `l25:thm:filter` In the linear Gauss–Markov model the estimates `x̂(t | t)`, `x̂(t+1 | t)` and
their error covariances are generated by the Kalman filter recursion (initialized at
`x̂(0 | -1) = μ₀`, `Σ(0 | -1) = Σ₀`; `M_t`, the innovation `e(t) = y(t) - Cx̂(t | t-1)`, the
measurement update and the time update). At every `t`, `x̂(t | t) = E[x(t) | Y_t]` and
`x̂(t+1 | t) = E[x(t+1) | Y_t]` are the minimum mean-square error estimates over all functions of
`Y_t`, and the conditional distributions are `𝒩(x̂(t | t), Σ(t | t))` and
`𝒩(x̂(t+1 | t), Σ(t+1 | t))`.
DECISION: the recursion is the `kfPred` / `kfFilt` run on the observed values (the
covariances do not depend on them); "generated by" is: the recursion's estimates equal the
conditional expectations a.e. and its covariances equal the error covariances; "over all
functions of `Y_t`" is over measurable `g` with `E‖x - g(Y_t)‖² < ∞`; the conditional distributions
are `condDistrib` given `Y_t = (y(0), …, y(t))`, with the recursion run on data extended by `0`
after `t` (it reads only `y(0), …, y(t)`). -/
private theorem kalman_filter [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let kf := kfFilt A B C W V u μ₀ S₀
    let ext : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
      fun t c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
    (∀ yv : ℕ → Fin p → ℝ, kp yv 0 = (μ₀, S₀)) ∧
    ∀ t : ℕ,
      (condEst x y t t =ᵐ[volume] fun ω => (kp (fun s => y s ω) t).1) ∧
      (∀ yv, (kp yv t).2 = condErrCov x y t t) ∧
      (condEst x y t (t + 1) =ᵐ[volume] fun ω => (kf (fun s => y s ω) t).1) ∧
      (∀ yv, (kf yv t).2 = condErrCov x y t (t + 1)) ∧
      (condEst x y (t + 1) (t + 1) =ᵐ[volume] fun ω => (kp (fun s => y s ω) (t + 1)).1) ∧
      (∀ yv, (kp yv (t + 1)).2 = condErrCov x y (t + 1) (t + 1)) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) →
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) ≤
          ∫ ω, (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ
          (x (t + 1) ω - g (fun i => y i ω))) →
        ∫ ω, (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ⬝ᵥ
            (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ≤
          ∫ ω, (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ (x (t + 1) ω - g (fun i => y i ω))) ∧
      condDistrib (x t) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kf (ext t c) t).1 (kf (ext t c) t).2) ∧
      condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kp (ext t c) (t + 1)).1 (kp (ext t c) (t + 1)).2) := by
  intro x y kp kf ext
  have hgm := _hgm
  have hlinG : ∀ {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ), Measurable fun z : Fin b → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have spec := condEst_spec A B C W V μ₀ S₀ u x₀ w v hgm
  have mom := gaussMarkov_state_moments A B C W V μ₀ S₀ u x₀ w v hgm
  have key : ∀ t, (condEst x y t t =ᵐ[volume] fun ω => (kp (fun s => y s ω) t).1) ∧
      (∀ yv, (kp yv t).2 = condErrCov x y t t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, fun yv => ?_⟩
      · filter_upwards [spec.2.2.1 0] with ω h
        rw [h, mom.2.2.2.1]; rfl
      · rw [spec.2.2.2 0, mom.2.2.2.2.1]; rfl
    | succ t ih =>
      obtain ⟨-, hest, hcov, -, -⟩ := kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v hgm t
      obtain ⟨hest', hcov', -, -, -⟩ := kalman_time_update A B C W V μ₀ S₀ u x₀ w v hgm t
      refine ⟨?_, fun yv => ?_⟩
      · filter_upwards [hest', hest, ih.1] with ω h1 h2 h3
        rw [h1, h2, h3, ← ih.2 (fun s => y s ω)]
        rfl
      · rw [hcov', hcov, ← ih.2 yv]; rfl
  have keyf : ∀ t, (condEst x y t (t + 1) =ᵐ[volume] fun ω => (kf (fun s => y s ω) t).1) ∧
      (∀ yv, (kf yv t).2 = condErrCov x y t (t + 1)) := by
    intro t
    obtain ⟨-, hest, hcov, -, -⟩ := kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v hgm t
    refine ⟨?_, fun yv => ?_⟩
    · filter_upwards [hest, (key t).1] with ω h2 h3
      rw [h2, h3, ← (key t).2 (fun s => y s ω)]
      rfl
    · rw [hcov, ← (key t).2 yv]; rfl
  have hmp := fun t => (kf_measurable A B C W V u μ₀ S₀ t).1
  have hmf := fun t => (kf_measurable A B C W V u μ₀ S₀ t).2
  obtain ⟨hxm, hym, hYm⟩ := gm_measurable hgm A B C u
  have hYf : ∀ t, Measurable fun ω (i : Fin (t + 1)) => y i ω := fun t =>
    measurable_pi_iff.2 fun i => hym i
  refine ⟨fun yv => rfl, fun t => ⟨(key t).1, (key t).2, (keyf t).1, (keyf t).2,
    (key (t + 1)).1, (key (t + 1)).2, condEst_mmse A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1),
    condEst_mmse A B C W V μ₀ S₀ u x₀ w v hgm (t + 1) (t + 1), ?_, ?_⟩⟩
  · obtain ⟨-, h1, -, -, -, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1)
    have hcd := gm_condDistrib_outFun A B C W V μ₀ S₀ u x₀ w v hgm t (t + 1)
    have hae : ∀ᵐ ω ∂volume, (fun ω (i : Fin (t + 1)) => y i ω) ω ∈
        {c | meanVec (x t) + (crossCovMat (x t) (outStack y (t + 1)) *
          (covMat (outStack y (t + 1)))⁻¹) *ᵥ ((fun j => c (finProdFinEquiv.symm j).1
            (finProdFinEquiv.symm j).2) - meanVec (outStack y (t + 1))) =
          (kf (ext t c) t).1} := by
      filter_upwards [h1, (keyf t).1] with ω ha hb
      refine ha.symm.trans (hb.trans (congrArg Prod.fst
        (kfFilt_congr A B C W V u μ₀ S₀ t fun s hs => by
          change y s ω = if h : s < t + 1 then y s ω else 0
          rw [dite_eq_left_of_eq_true (eq_true (by omega))])))
    have hmeas : MeasurableSet {c : Fin (t + 1) → Fin p → ℝ | meanVec (x t) +
        (crossCovMat (x t) (outStack y (t + 1)) * (covMat (outStack y (t + 1)))⁻¹) *ᵥ
          ((fun j => c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) -
            meanVec (outStack y (t + 1))) = (kf (ext t c) t).1} := by
      refine measurableSet_eq_fun ?_ (hmf t t)
      have hlin : Measurable fun z : Fin ((t + 1) * p) → ℝ =>
          (crossCovMat (x t) (outStack y (t + 1)) * (covMat (outStack y (t + 1)))⁻¹) *ᵥ z :=
        hlinG _
      exact (hlin.comp ((Measurable.of_eval fun j =>
        (measurable_pi_apply _).comp (measurable_pi_apply _)).sub_const _)).const_add _
    have hae' := (ae_map_iff (hYf t).aemeasurable hmeas).2 hae
    filter_upwards [hcd, hae'] with c hc hc'
    rw [hc, hc', (keyf t).2]
  · obtain ⟨-, h1, -, -, -, -⟩ := gm_cond A B C W V μ₀ S₀ u x₀ w v hgm (t + 1) (t + 1)
    have hcd := gm_condDistrib_outFun A B C W V μ₀ S₀ u x₀ w v hgm (t + 1) (t + 1)
    have hae : ∀ᵐ ω ∂volume, (fun ω (i : Fin (t + 1)) => y i ω) ω ∈
        {c | meanVec (x (t + 1)) + (crossCovMat (x (t + 1)) (outStack y (t + 1)) *
          (covMat (outStack y (t + 1)))⁻¹) *ᵥ ((fun j => c (finProdFinEquiv.symm j).1
            (finProdFinEquiv.symm j).2) - meanVec (outStack y (t + 1))) =
          (kp (ext t c) (t + 1)).1} := by
      filter_upwards [h1, (key (t + 1)).1] with ω ha hb
      refine ha.symm.trans (hb.trans (congrArg Prod.fst
        (kfPred_congr A B C W V u μ₀ S₀ (t + 1) fun s hs => by
          change y s ω = if h : s < t + 1 then y s ω else 0
          rw [dite_eq_left_of_eq_true (eq_true hs)])))
    have hmeas : MeasurableSet {c : Fin (t + 1) → Fin p → ℝ | meanVec (x (t + 1)) +
        (crossCovMat (x (t + 1)) (outStack y (t + 1)) * (covMat (outStack y (t + 1)))⁻¹) *ᵥ
          ((fun j => c (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) -
            meanVec (outStack y (t + 1))) = (kp (ext t c) (t + 1)).1} := by
      refine measurableSet_eq_fun ?_ (hmp t (t + 1))
      have hlin : Measurable fun z : Fin ((t + 1) * p) → ℝ =>
          (crossCovMat (x (t + 1)) (outStack y (t + 1)) * (covMat (outStack y (t + 1)))⁻¹) *ᵥ z :=
        hlinG _
      exact (hlin.comp ((Measurable.of_eval fun j =>
        (measurable_pi_apply _).comp (measurable_pi_apply _)).sub_const _)).const_add _
    have hae' := (ae_map_iff (hYf t).aemeasurable hmeas).2 hae
    filter_upwards [hcd, hae'] with c hc hc'
    rw [hc, hc', (key (t + 1)).2]

/-- `l25:pro:riccati` The prediction error covariances `Σ_t = Σ(t | t-1)` of the Kalman filter
satisfy `Σ_{t+1} = AΣ_tAᵀ + W - AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_tAᵀ` (`= Ric_f(Σ_t)`), with `Σ₀` the prior
covariance, and `Σ(t | t) = Σ_t - Σ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_t`.
DECISION: the covariances of the filter recursion `kfPred` / `kfFilt` (they equal the error
covariances by l25:thm:filter), for every data sequence; no hypotheses are needed for the
algebra. -/
private theorem kalman_riccati_recursion (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (yv : ℕ → Fin p → ℝ) :
    let S := fun t => (kfPred A B C W V u μ₀ S₀ yv t).2
    S 0 = S₀ ∧
    (∀ t, S (t + 1) = A * S t * Aᵀ + W - A * S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t * Aᵀ) ∧
    (∀ t, S (t + 1) = kfRic A C W V (S t)) ∧ (∀ t, S t = (kfRic A C W V)^[t] S₀) ∧
    ∀ t, (kfFilt A B C W V u μ₀ S₀ yv t).2 = S t - S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t := by
  intro S
  have h1 : ∀ t, S (t + 1) =
      A * S t * Aᵀ + W - A * S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t * Aᵀ := by
    intro t
    change A * (S t - kfGain C V (S t) * C * S t) * Aᵀ + W = _
    simp only [kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h2 : ∀ t, S (t + 1) = kfRic A C W V (S t) := fun t => h1 t
  refine ⟨rfl, h1, h2, fun t => ?_, fun t => rfl⟩
  induction t with
  | zero => rfl
  | succ t ih => rw [h2, ih, Function.iterate_succ_apply']

/-- `l25:lem:joseph` For every symmetric `Σ ≥ 0` and every `L ∈ ℝ^{n×p}`, with `Σ_e = CΣCᵀ + V`
and `L⋆ = AΣCᵀΣ_e⁻¹`: `𝒯_L(Σ) = Ric_f(Σ) + (L - L⋆)Σ_e(L - L⋆)ᵀ`. Consequently
`Ric_f(Σ) = 𝒯_{L⋆}(Σ) ≤ 𝒯_L(Σ)` for every `L`, with equality iff `L = L⋆`; and `Ric_f` is
monotone: `0 ≤ Σ ≤ Σ'` implies `Ric_f(Σ) ≤ Ric_f(Σ')`.
DECISION: `V = Vᵀ > 0` (the model's measurement noise covariance, needed for `Σ_e⁻¹`); `W` is
arbitrary (it cancels). -/
private theorem kfRic_joseph_form (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosSemidef) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    (∀ L : Matrix (Fin n) (Fin p) ℝ,
      kfLyap A C W V L S = kfRic A C W V S + (L - Ls) * Se * (L - Ls)ᵀ) ∧
    kfRic A C W V S = kfLyap A C W V Ls S ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, (kfLyap A C W V L S - kfRic A C W V S).PosSemidef) ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, kfLyap A C W V L S = kfRic A C W V S ↔ L = Ls) ∧
    ∀ S' : Matrix (Fin n) (Fin n) ℝ, (S' - S).PosSemidef →
      (kfRic A C W V S' - kfRic A C W V S).PosSemidef := by
  -- the identity, for any `S ≥ 0`
  have key : ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → ∀ L : Matrix (Fin n) (Fin p) ℝ,
      kfLyap A C W V L S = kfRic A C W V S + (L - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹) *
        (C * S * Cᵀ + V) * (L - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹)ᵀ := by
    intro S hS L
    have hSe : (C * S * Cᵀ + V).PosDef := by
      have := _hV.add_posSemidef (lqr_psd_conj hS Cᵀ)
      rwa [transpose_transpose, add_comm] at this
    have hU : IsUnit (C * S * Cᵀ + V).det := (Matrix.isUnit_iff_isUnit_det _).1 hSe.isUnit
    have hSt : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hS.1.eq
    have hVt : Vᵀ = V := by simpa [conjTranspose_eq_transpose_of_trivial] using _hV.1.eq
    have hSeT : (C * S * Cᵀ + V)ᵀ = C * S * Cᵀ + V := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hSt, hVt,
        Matrix.mul_assoc]
    have hinvT : ((C * S * Cᵀ + V)⁻¹)ᵀ = (C * S * Cᵀ + V)⁻¹ := by
      rw [transpose_nonsing_inv, hSeT]
    have h1 : (C * S * Cᵀ + V)⁻¹ * (C * S * Cᵀ + V) = 1 := nonsing_inv_mul _ hU
    have h2 : (C * S * Cᵀ + V) * (C * S * Cᵀ + V)⁻¹ = 1 := mul_nonsing_inv _ hU
    set Se := C * S * Cᵀ + V with hSedef
    have hLsT : (A * S * Cᵀ * Se⁻¹)ᵀ = Se⁻¹ * C * S * Aᵀ := by
      rw [transpose_mul, transpose_mul, transpose_mul, hinvT, transpose_transpose, hSt]
      simp only [Matrix.mul_assoc]
    rw [transpose_sub, hLsT]
    have e1 : A * S * Cᵀ * Se⁻¹ * Se = A * S * Cᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    have e2 : Se * (Se⁻¹ * C * S * Aᵀ) = C * S * Aᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
        Matrix.mul_assoc]
    have expand : (L - A * S * Cᵀ * Se⁻¹) * Se * (Lᵀ - Se⁻¹ * C * S * Aᵀ) =
        L * Se * Lᵀ - L * (C * S * Aᵀ) - A * S * Cᵀ * Lᵀ +
          A * S * Cᵀ * (Se⁻¹ * C * S * Aᵀ) := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1,
        Matrix.mul_assoc L Se (Se⁻¹ * C * S * Aᵀ), e2]
      abel
    rw [expand]
    simp only [kfLyap, kfRic, hSedef, transpose_sub, transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  intro Se Ls
  have hSe : Se.PosDef := by
    have := _hV.add_posSemidef (lqr_psd_conj _hS Cᵀ)
    rwa [transpose_transpose, add_comm] at this
  have hk := key S _hS
  have hpsd : ∀ L : Matrix (Fin n) (Fin p) ℝ, ((L - Ls) * Se * (L - Ls)ᵀ).PosSemidef := by
    intro L
    have := hSe.posSemidef.mul_mul_conjTranspose_same (L - Ls)
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨hk, ?_, fun L => ?_, fun L => ?_, fun S' hS' => ?_⟩
  · rw [hk Ls, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  · rw [hk L, add_sub_cancel_left]; exact hpsd L
  · rw [hk L]
    constructor
    · intro h
      have h0 : (L - Ls) * Se * (L - Ls)ᵀ = 0 := add_eq_left.1 h
      exact sub_eq_zero.1 (eq_zero_of_mul_posDef_mul_transpose_eq_zero hSe _ h0)
    · intro h; rw [h, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  · -- `Ric(S') = 𝒯_{L'}(S') ≥ 𝒯_{L'}(S) ≥ Ric(S)`
    have hS'p : S'.PosSemidef := by simpa using hS'.add _hS
    set L' := A * S' * Cᵀ * (C * S' * Cᵀ + V)⁻¹
    have hR' : kfRic A C W V S' = kfLyap A C W V L' S' := by
      rw [key S' hS'p L', sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    have hdiff : kfLyap A C W V L' S' - kfLyap A C W V L' S =
        (A - L' * C) * (S' - S) * (A - L' * C)ᵀ := by
      simp only [kfLyap, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hm : ((A - L' * C) * (S' - S) * (A - L' * C)ᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hS'.mul_mul_conjTranspose_same (A - L' * C)
    have : kfRic A C W V S' - kfRic A C W V S =
        (A - L' * C) * (S' - S) * (A - L' * C)ᵀ + (kfLyap A C W V L' S - kfRic A C W V S) := by
      rw [hR', ← hdiff]; abel
    rw [this]
    exact hm.add (by rw [hk L', add_sub_cancel_left]; exact hpsd L')

/-- Helper (no book label, l25:thm:filter): the covariances of the filter recursion do not depend
on the data. -/
lemma kfPred_snd_indep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (yv yv' : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ yv t).2 = (kfPred A B C W V u μ₀ S₀ yv' t).2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [kfPred, ih]

/-- Helper (no book label, l25:thm:filter): the filter covariances stay positive semidefinite. -/
lemma kfPred_snd_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hW : W.PosSemidef) (hV : V.PosDef)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS₀ : S₀.PosSemidef)
    (yv : ℕ → Fin p → ℝ) (t : ℕ) : (kfPred A B C W V u μ₀ S₀ yv t).2.PosSemidef := by
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    have hr := (kalman_riccati_recursion A B C W V u μ₀ S₀ yv).2.2.1 t
    simp only at hr
    rw [hr, (kfRic_joseph_form A C W V hV _ ih).2.1, kfLyap]
    exact ((lqr_psd_conj ih _).add hW).add (lqr_psd_conj hV.posSemidef _)

/-- `l25:pro:observer` The predictions of the Kalman filter satisfy
`x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L_t(y(t) - ŷ(t | t-1))`, `ŷ(t | t-1) = Cx̂(t | t-1)`, with
`L_t = AM_t = AΣ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`; the prediction error obeys
`x̃(t+1 | t) = (A - L_tC)x̃(t | t-1) + w(t) - L_tv(t)`, so `Σ(t+1 | t) = 𝒯_{L_t}(Σ(t | t-1))`.
DECISION: in the linear Gauss–Markov model; the predictions are the filter recursion `kfPred` on
the observed outputs (equal a.e. to `x̂(t | t-1)`, l25:thm:filter), so the error identity holds for
every outcome. -/
private theorem kalman_filter_observer_form [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    ∀ t : ℕ,
      let Lt := A * kfGain C V (kp 0 t).2
      Lt = A * (kp 0 t).2 * Cᵀ * (C * (kp 0 t).2 * Cᵀ + V)⁻¹ ∧
      (∀ yv : ℕ → Fin p → ℝ, (kp yv (t + 1)).1 =
        A *ᵥ (kp yv t).1 + B *ᵥ u t + Lt *ᵥ (yv t - C *ᵥ (kp yv t).1)) ∧
      (∀ ω, x (t + 1) ω - (kp (fun s => y s ω) (t + 1)).1 =
        (A - Lt * C) *ᵥ (x t ω - (kp (fun s => y s ω) t).1) + w t ω - Lt *ᵥ v t ω) ∧
      (kp 0 (t + 1)).2 = kfLyap A C W V Lt (kp 0 t).2 := by
  intro x y kp t Lt
  have hW : W.PosSemidef := ((isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v).2.2.2.2 _hgm).1
  have hS₀ : S₀.PosSemidef := ((isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v).2.2.2.2 _hgm).2
  have hV : V.PosDef := _hgm.1
  have hpred : ∀ yv : ℕ → Fin p → ℝ, (kp yv (t + 1)).1 =
      A *ᵥ (kp yv t).1 + B *ᵥ u t + Lt *ᵥ (yv t - C *ᵥ (kp yv t).1) := by
    intro yv
    change A *ᵥ ((kp yv t).1 + kfGain C V (kp yv t).2 *ᵥ (yv t - C *ᵥ (kp yv t).1)) + B *ᵥ u t = _
    rw [kfPred_snd_indep A B C W V u μ₀ S₀ yv 0 t, mulVec_add, ← mulVec_mulVec]
    abel
  refine ⟨by simp only [Lt, kfGain, Matrix.mul_assoc], hpred, fun ω => ?_, ?_⟩
  · change gmState A B u x₀ w (t + 1) ω - _ = _
    rw [hpred, (isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v).2.2.1 t ω]
    simp only [y, gmOutput, sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
    abel
  · have hr := (kalman_riccati_recursion A B C W V u μ₀ S₀ 0).2.2.1 t
    simp only at hr
    rw [hr,
      (kfRic_joseph_form A C W V hV _ (kfPred_snd_posSemidef A B C W V hW hV u μ₀ S₀ hS₀ 0 t)).2.1]
    simp only [Lt, kfGain, Matrix.mul_assoc]
    rfl

/-- Helper (no book label, l25:pro:innovations): vectors affine in one standard Gaussian stack are
mutually independent once they are pairwise uncorrelated. -/
lemma IsAffineIn.iIndepFun_of_crossCovMat [IsProbabilityMeasure (volume : Measure Ω)]
    {ι : Type*} [Finite ι] {K a : ℕ} {Ξ : Ω → Fin K → ℝ} (hΞ : IsGaussianVec Ξ 0 1)
    (f : ι → Ω → Fin a → ℝ)
    (hf : ∀ i, IsAffineIn Ξ (f i)) (h : ∀ i j, i ≠ j → crossCovMat (f i) (f j) = 0) :
    iIndepFun f volume := by
  have := Fintype.ofFinite ι
  choose c L hL using hf
  have hfm : HasFiniteSecondMoments Ξ := (isGaussianVec_moments Ξ 0 1 hΞ).1
  let Q : (Fin K → ℝ) →L[ℝ] (ι → Fin a → ℝ) :=
    LinearMap.toContinuousLinearMap (LinearMap.pi fun i => Matrix.mulVecLin (L i))
  have hgl : HasGaussianLaw (fun ω i j => (L i *ᵥ Ξ ω) j) volume :=
    hΞ.hasGaussianLaw_std.map_fun Q
  have hind := hgl.iIndepFun_of_covariance_eval (X := fun i j ω => (L i *ᵥ Ξ ω) j)
    fun i j hij k l => by
      have h1 := crossCovMat_affine hfm hfm (L i) (c i) (L j) (c j)
      have h0 := crossCovMat_affine hfm hfm (L i) 0 (L j) 0
      simp only [add_zero] at h0
      have hfi : f i = fun ω => L i *ᵥ Ξ ω + c i := funext fun ω => by rw [hL i ω, add_comm]
      have hfj : f j = fun ω => L j *ᵥ Ξ ω + c j := funext fun ω => by rw [hL j ω, add_comm]
      have := h i j hij
      rw [hfi, hfj, h1, ← h0] at this
      exact congrFun (congrFun this k) l
  have hcomp := hind.comp (fun i z => z + c i) fun i => measurable_add_const _
  convert hcomp using 1
  funext i ω
  simp only [Function.comp_apply]
  rw [hL i ω, add_comm]

/-- Helper (no book label, l25:pro:innovations): two vectors affine in one standard Gaussian
stack are independent once they are uncorrelated. -/
lemma IsAffineIn.indepFun_of_crossCovMat [IsProbabilityMeasure (volume : Measure Ω)]
    {K a b : ℕ} {Ξ : Ω → Fin K → ℝ} (hΞ : IsGaussianVec Ξ 0 1) {f : Ω → Fin a → ℝ}
    {g : Ω → Fin b → ℝ} (hf : IsAffineIn Ξ f) (hg : IsAffineIn Ξ g) (h : crossCovMat f g = 0) :
    IndepFun f g volume := by
  obtain ⟨c, L, hL⟩ := hf
  obtain ⟨d, M, hM⟩ := hg
  have hfm : HasFiniteSecondMoments Ξ := (isGaussianVec_moments Ξ 0 1 hΞ).1
  let Q : (Fin K → ℝ) →L[ℝ] (Fin a → ℝ) × (Fin b → ℝ) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)).prod
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M))
  have hpair : HasGaussianLaw (fun ω => (fun i => (L *ᵥ Ξ ω) i, fun j => (M *ᵥ Ξ ω) j))
      volume := hΞ.hasGaussianLaw_std.map_fun Q
  have hfe : f = fun ω => L *ᵥ Ξ ω + c := funext fun ω => by rw [hL ω, add_comm]
  have hge : g = fun ω => M *ᵥ Ξ ω + d := funext fun ω => by rw [hM ω, add_comm]
  have h1 := crossCovMat_affine hfm hfm L c M d
  have h0 := crossCovMat_affine hfm hfm L 0 M 0
  simp only [add_zero] at h0
  rw [hfe, hge, h1, ← h0] at h
  have hind := hpair.indepFun_of_covariance_eval (X := fun i ω => (L *ᵥ Ξ ω) i)
    (Y := fun j ω => (M *ᵥ Ξ ω) j) fun i j => congrFun (congrFun h i) j
  rw [hfe, hge]
  exact hind.comp (measurable_add_const c) (measurable_add_const d)

/-- Helper (no book label, l25:pro:innovations): a vector uncorrelated with the first `k` outputs
is uncorrelated with each `y(i)`, `i < k`, and with the first `j ≤ k` outputs. -/
lemma crossCovMat_outStack_block {a : ℕ} (f : Ω → Fin a → ℝ) (y : ℕ → Ω → Fin p → ℝ) {k : ℕ}
    (h : crossCovMat f (outStack y k) = 0) :
    (∀ i, i < k → crossCovMat f (y i) = 0) ∧ (∀ j, j ≤ k → crossCovMat f (outStack y j) = 0) := by
  have hi : ∀ i, i < k → crossCovMat f (y i) = 0 := by
    intro i hik
    ext r l
    have := congrFun (congrFun h r) (finProdFinEquiv (⟨i, hik⟩, l))
    simp only [crossCovMat, meanVec, of_apply, outStack, Equiv.symm_apply_apply,
      Matrix.zero_apply] at this
    simpa only [crossCovMat, meanVec, of_apply, Matrix.zero_apply] using this
  refine ⟨hi, fun j hj => ?_⟩
  ext r q
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective q
  have := congrFun (congrFun (hi i (by omega)) r) l
  simpa only [crossCovMat, meanVec, of_apply, outStack, Equiv.symm_apply_apply,
    Matrix.zero_apply] using this

omit [MeasureSpace Ω] in
/-- Helper (no book label, l25:pro:innovations): the prediction `x̂(s | s-1)`, as a function of
the data `(y(0), …, y(t))` extended by `0`, is affine: `x̂(s | s-1) = L_s c + b_s`. -/
lemma kfPred_fst_affine (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (t s : ℕ) :
    ∃ (L : (Fin (t + 1) → Fin p → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ),
      ∀ c : Fin (t + 1) → Fin p → ℝ,
        (kfPred A B C W V u μ₀ S₀ (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s).1 =
          L c + b := by
  induction s with
  | zero => exact ⟨0, μ₀, fun c => by simp [kfPred]⟩
  | succ s ih =>
    obtain ⟨L, b, hL⟩ := ih
    let K := kfGain C V (kfPred A B C W V u μ₀ S₀ (fun _ => 0) s).2
    let es : (Fin (t + 1) → Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
      if h : s < t + 1 then LinearMap.proj ⟨s, h⟩ else 0
    have hes : ∀ c : Fin (t + 1) → Fin p → ℝ,
        es c = (fun s => if h : s < t + 1 then c ⟨s, h⟩ else 0) s := by
      intro c
      by_cases h : s < t + 1 <;> simp [es, h]
    refine ⟨(Matrix.mulVecLin A) ∘ₗ (L + (Matrix.mulVecLin K) ∘ₗ
      (es - (Matrix.mulVecLin C) ∘ₗ L)), A *ᵥ (b + K *ᵥ (-(C *ᵥ b))) + B *ᵥ u s, fun c => ?_⟩
    simp only [kfPred]
    rw [kfPred_snd_eq A B C W V u μ₀ S₀ _ (fun _ => 0) s, hL c]
    simp only [LinearMap.comp_apply, hes, LinearMap.add_apply, LinearMap.sub_apply,
      Matrix.mulVecLin_apply, mulVec_add, mulVec_sub, mulVec_neg]
    abel

omit [MeasureSpace Ω] in
/-- For every `t` there is an invertible affine map `F` of `(ℝᵖ)^{t+1}` such that, for every data
sequence `y`, `(y(0), …, y(t)) = F(e(0), …, e(t))`, where `e(s) = y(s) - Cx̂(s | s-1)` are the
innovations of the Kalman filter recursion `kfPred` run on `y`. No hypothesis is needed: the map
from the data to the innovations is block lower triangular with identity diagonal blocks.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.8. -/
@[blueprint "thm:kfPred-innovations-affineEquiv"
  (title := "The outputs are an invertible affine function of the innovations")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $u : \mathbb{N} \to \mathbb{R}^m$, $\mu_0 \in \mathbb{R}^n$
    and $\Sigma_0 \in \mathbb{R}^{n\times n}$. For a data sequence
    $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\hat x_s[\eta]$ be the prediction at time $s$ of
    the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}) and
    $e_s[\eta] = \eta(s) - C\hat x_s[\eta]$ its innovations. Then for every $t \in \mathbb{N}$
    there is an invertible affine map $F$ of $(\mathbb{R}^p)^{t+1}$ onto itself such that for
    every data sequence $\eta$,
    \[
    \bigl(\eta(0), \dots, \eta(t)\bigr) = F\bigl(e_0[\eta], \dots, e_t[\eta]\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.8.
  -/)
  (proof := /-- The covariances of the recursion do not depend on the data, so by induction on
    $s$ the prediction $\hat x_s[\eta]$ is an affine function of $\eta(0), \dots, \eta(s-1)$;
    in particular it depends only on $(\eta(0), \dots, \eta(t))$ for $s \le t$. Hence
    $(\eta(0), \dots, \eta(t)) \mapsto (e_0[\eta], \dots, e_t[\eta])$ is an affine map $T$ of
    $(\mathbb{R}^p)^{t+1}$ whose linear part is block lower triangular with identity diagonal
    blocks. That linear part is injective: if two data vectors have the same image, they agree
    in block $0$, and, by strong induction, in every block $s$, since the predictions at $s$
    read only the earlier blocks. An injective linear map of a finite-dimensional space onto
    itself is bijective, so $T$ is an affine equivalence; take $F = T^{-1}$. -/)]
theorem kfPred_innovations_affineEquiv (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    ∃ F : (Fin (t + 1) → Fin p → ℝ) ≃ᵃ[ℝ] (Fin (t + 1) → Fin p → ℝ),
      ∀ yv : ℕ → Fin p → ℝ, (fun i : Fin (t + 1) => yv i) =
        F (fun i : Fin (t + 1) => yv i - C *ᵥ (kfPred A B C W V u μ₀ S₀ yv i).1) := by
  let ext : (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
    fun c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
  choose L b hLb using fun i : Fin (t + 1) => kfPred_fst_affine A B C W V u μ₀ S₀ t i
  let Tl : (Fin (t + 1) → Fin p → ℝ) →ₗ[ℝ] (Fin (t + 1) → Fin p → ℝ) :=
    LinearMap.id - LinearMap.pi fun i => (Matrix.mulVecLin C) ∘ₗ L i
  let k : Fin (t + 1) → Fin p → ℝ := fun i => -(C *ᵥ b i)
  have hT : ∀ c, Tl c + k = fun i => c i - C *ᵥ (kfPred A B C W V u μ₀ S₀ (ext c) i).1 := by
    intro c; funext i
    simp only [Tl, k, ext, hLb, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.pi_apply,
      LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.add_apply, Pi.sub_apply, mulVec_add]
    abel
  have hinj : Function.Injective Tl := by
    intro c c' hcc
    have key : ∀ j : ℕ, ∀ hj : j < t + 1, c ⟨j, hj⟩ = c' ⟨j, hj⟩ := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        intro hj
        have hk : kfPred A B C W V u μ₀ S₀ (ext c) j = kfPred A B C W V u μ₀ S₀ (ext c') j := by
          refine kfPred_congr A B C W V u μ₀ S₀ j fun s hs => ?_
          simp only [ext, show s < t + 1 by omega, dite_true]
          exact ih s hs _
        have h1 := congrFun (congrArg (· + k) hcc) ⟨j, hj⟩
        simp only [hT] at h1
        rw [hk] at h1
        simpa using h1
    funext i
    exact key i.1 i.2
  have hsurj : Function.Surjective Tl := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective Tl ⟨hinj, hsurj⟩
  refine ⟨(AffineEquiv.constVAdd ℝ (Fin (t + 1) → Fin p → ℝ) (-k)).trans
    e.symm.toAffineEquiv, fun yv => ?_⟩
  set c : Fin (t + 1) → Fin p → ℝ := fun i => yv i
  have hy : (fun i : Fin (t + 1) => yv i - C *ᵥ (kfPred A B C W V u μ₀ S₀ yv i).1) =
      Tl c + k := by
    rw [hT]; funext i
    rw [kfPred_congr A B C W V u μ₀ S₀ i fun s hs => ?_]
    simp only [ext, c, show s < t + 1 by omega, dite_true]
  rw [hy]
  simp only [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    LinearEquiv.coe_toAffineEquiv]
  rw [show -k + (Tl c + k) = e c by simp [e]; abel]
  exact (e.symm_apply_apply c).symm

/-- `l25:pro:innovations` The innovations `e(t) = y(t) - Cx̂(t | t-1)` satisfy, for every `t`:
(i) `e(t) ~ 𝒩(0, CΣ(t | t-1)Cᵀ + V)`, independent of `Y_{t-1}`; (ii) `e(0), …, e(t)` are
independent, and `Y_t` is an invertible affine function of `(e(0), …, e(t))`.
DECISION: in the linear Gauss–Markov model; `x̂(t | t-1)` is the filter prediction `kfPred` on the
observed outputs; `Y_{t-1} = (y(0), …, y(t-1))` (empty for `t = 0`); "invertible affine function"
is a Mathlib affine equivalence of `(ℝᵖ)^{t+1}`. -/
private theorem kalman_innovations [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    ∀ t : ℕ,
      IsGaussianVec (e t) 0 (C * (kp 0 t).2 * Cᵀ + V) ∧
      IndepFun (e t) (fun ω (i : Fin t) => y i ω) ∧
      iIndepFun (fun i : Fin (t + 1) => e i) ∧
      ∃ F : (Fin (t + 1) → Fin p → ℝ) ≃ᵃ[ℝ] (Fin (t + 1) → Fin p → ℝ),
        ∀ ω, (fun i : Fin (t + 1) => y i ω) = F (fun i => e i ω) := by
  intro x y kp e t
  have hgm := _hgm
  have hlin : ∀ {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ), Measurable fun z : Fin b → ℝ => F *ᵥ z :=
    fun F => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin F)).measurable
  have hkf := kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm
  choose c L hce hfmε hmε hcrε hcovε hindε using fun s => gm_err A B C W V μ₀ S₀ u x₀ w v hgm s s
  obtain ⟨K, Ξ, hΞ, hxa, hya, -, hva⟩ := gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm t
  obtain ⟨hxm, hym, hYm⟩ := gm_measurable hgm A B C u
  set et : ℕ → Ω → Fin p → ℝ :=
    fun s ω => y s ω + ((-(C * L s)) *ᵥ outStack y s ω + -(C *ᵥ c s)) with het
  have hetA : ∀ s, s ≤ t → IsAffineIn Ξ (et s) := fun s hs =>
    (hya s hs).add ((IsAffineIn.outStack hya (k := s) (by omega)).mulVec_add _ _)
  have hetfm : ∀ s, s ≤ t → HasFiniteSecondMoments (et s) := fun s hs =>
    (hetA s hs).hasFiniteSecondMoments hΞ
  have hYfm : ∀ s, s ≤ t + 1 → HasFiniteSecondMoments (outStack y s) := fun s hs =>
    (IsAffineIn.outStack hya (k := s) hs).hasFiniteSecondMoments hΞ
  have hyfm : ∀ s, s ≤ t → HasFiniteSecondMoments (y s) := fun s hs =>
    (hya s hs).hasFiniteSecondMoments hΞ
  -- `e s = et s` a.e.
  have hee : ∀ s, e s =ᵐ[volume] et s := by
    intro s
    filter_upwards [(hkf.2 s).1, hce s] with ω h1 h2
    simp only [e, et]
    rw [← h1, h2, mulVec_add, mulVec_mulVec, neg_mulVec]
    abel
  -- `et s = Cε + v(s)`, uncorrelated with the first `s` outputs
  have hsplit : ∀ s, et s = fun ω =>
      (C *ᵥ (x s ω - (c s + L s *ᵥ outStack y s ω)) + 0) + v s ω := by
    intro s
    funext ω
    simp only [et, y, gmOutput, mulVec_sub, mulVec_add, ← mulVec_mulVec, neg_mulVec, add_zero]
    abel
  have hvfm := fun s => (isGaussianVec_moments (v s) 0 V (hgm.2.2.1 s))
  have hYpast : ∀ s, Measurable[gmPast x₀ w v s s] (outStack y s) := fun s =>
    measurable_pi_of_eval (m := _) fun j =>
      (measurable_pi_apply (finProdFinEquiv.symm j).2).comp
        (gmOutput_measurable_past A B C u x₀ w v (t := s) (k := s)
          (finProdFinEquiv.symm j).1.2.le (finProdFinEquiv.symm j).1.2)
  have hvY : ∀ s, IndepFun (v s) (outStack y s) := fun s =>
    indepFun_of_measurable_indep (hgm.indep_v_past s s) (comap_measurable _) (hYpast s)
  have hvε : ∀ s, IndepFun (v s) (fun ω => x s ω - (c s + L s *ᵥ outStack y s ω)) := fun s =>
    indepFun_of_measurable_indep (hgm.indep_v_past s s) (comap_measurable _)
      ((gmState_measurable_past A B u x₀ w v s le_rfl).sub
        (((hlin (L s)).comp (hYpast s)).const_add _))
  have hetY : ∀ s, s ≤ t → crossCovMat (et s) (outStack y s) = 0 := by
    intro s hs
    rw [hsplit, crossCovMat_add_left' ((hfmε s).affine C 0) (hvfm s).1 (hYfm s (by omega)),
      crossCovMat_affine_left (hfmε s) (hYfm s (by omega)), hcrε s,
      crossCovMat_eq_zero_of_indepFun (hvfm s).1 (hYfm s (by omega)) (hvY s)]
    simp
  have hlt : ∀ r s, r < s → s ≤ t → crossCovMat (et s) (et r) = 0 := by
    intro r s hrs hs
    obtain ⟨hb1, hb2⟩ := crossCovMat_outStack_block (et s) y (hetY s hs)
    change crossCovMat (et s) (fun ω => y r ω + ((-(C * L r)) *ᵥ outStack y r ω + -(C *ᵥ c r)))
      = 0
    rw [crossCovMat_add_right' (hetfm s hs) (hyfm r (by omega))
        ((hYfm r (by omega)).affine _ _),
      crossCovMat_affine_right (hetfm s hs) (hYfm r (by omega)), hb1 r hrs, hb2 r hrs.le]
    simp
  refine ⟨?_, (IndepFun.outFun (IsAffineIn.indepFun_of_crossCovMat hΞ (hetA t le_rfl)
      (IsAffineIn.outStack hya (k := t) (by omega)) (hetY t le_rfl))).congr (hee t).symm
      (ae_eq_refl _), ?_, ?_⟩
  · have hS : (kp 0 t).2 = condErrCov x y t t := (hkf.2 t).2.1 0
    have hSc : covMat (fun ω => x t ω - (c t + L t *ᵥ outStack y t ω)) = (kp 0 t).2 := by
      rw [hS]; exact hcovε t
    have hpsd := (hetA t le_rfl).isGaussianVecPSD_moments hΞ
    have hfCε := (hfmε t).affine C 0
    have hεv : crossCovMat (fun ω => x t ω - (c t + L t *ᵥ outStack y t ω)) (v t) = 0 :=
      crossCovMat_eq_zero_of_indepFun (hfmε t) (hvfm t).1 (hvε t).symm
    have hvε' : crossCovMat (v t) (fun ω => x t ω - (c t + L t *ᵥ outStack y t ω)) = 0 :=
      crossCovMat_eq_zero_of_indepFun (hvfm t).1 (hfmε t) (hvε t)
    have hm : meanVec (et t) = 0 := by
      rw [hsplit, meanVec_add' hfCε (hvfm t).1, meanVec_affine (hfmε t), hmε t, (hvfm t).2.1]
      simp
    have hc : covMat (et t) = C * (kp 0 t).2 * Cᵀ + V := by
      rw [hsplit, covMat_add' hfCε (hvfm t).1, crossCovMat_affine_left (hfmε t) (hvfm t).1, hεv,
        crossCovMat_affine_right (hvfm t).1 (hfmε t), hvε',
        (meanVec_covMat_affine _ (hfmε t) C 0).2.2, hSc, (hvfm t).2.2]
      simp
    have hSpsd : (kp 0 t).2.PosSemidef := hSc ▸ covMat_posSemidef (hfmε t)
    have hPD : (C * (kp 0 t).2 * Cᵀ + V).PosDef := by
      refine Matrix.PosDef.posSemidef_add ?_ hgm.1
      simpa using hSpsd.mul_mul_conjTranspose_same C
    have hSt : (C * (kp 0 t).2 * Cᵀ + V)ᵀ = C * (kp 0 t).2 * Cᵀ + V := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
        show (kp 0 t).2ᵀ = (kp 0 t).2 from hSc ▸ covMat_transpose _, (hgm.2.2.1 t).1,
        Matrix.mul_assoc]
    rw [hm, hc] at hpsd
    have hg := (isGaussianVecPSD_iff_isGaussianVec _ _ _ hPD hSt).1 hpsd
    have hmp := (kf_measurable A B C W V u μ₀ S₀ t).1 t
    have hYf : Measurable fun ω (i : Fin (t + 1)) => y i ω := measurable_pi_iff.2 fun i => hym i
    have hfe : e t = fun ω => y t ω - C *ᵥ (kfPred A B C W V u μ₀ S₀
        (fun s => if h : s < t + 1 then (fun i : Fin (t + 1) => y i ω) ⟨s, h⟩ else 0) t).1 := by
      funext ω
      exact congrArg (fun z : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ => y t ω - C *ᵥ z.1)
        (kfPred_congr A B C W V u μ₀ S₀ t (yv := fun s => y s ω) (yv' := fun s =>
        if h : s < t + 1 then (fun i : Fin (t + 1) => y i ω) ⟨s, h⟩ else 0) fun s hs => by
          change y s ω = if h : s < t + 1 then y s ω else 0
          rw [dite_eq_left_of_eq_true (eq_true (by omega))])
    have hem : Measurable (e t) := by
      rw [hfe]; exact (hym t).sub ((hlin C).comp (hmp.comp hYf))
    exact ⟨hg.1, hg.2.1, hem, (Measure.map_congr (hee t)).trans hg.2.2.2⟩
  · refine (iIndepFun_congr (f := fun i : Fin (t + 1) => e i)
      (g := fun i : Fin (t + 1) => et i) fun i => hee i).2
      (IsAffineIn.iIndepFun_of_crossCovMat hΞ (fun i : Fin (t + 1) => et i)
        (fun i => hetA i (by omega)) fun i j hij => ?_)
    rcases lt_or_gt_of_ne hij with h | h
    · rw [crossCovMat_comm, hlt i j h (by omega), transpose_zero]
    · exact hlt j i h (by omega)
  · obtain ⟨F, hF⟩ := kfPred_innovations_affineEquiv A B C W V u μ₀ S₀ t
    exact ⟨F, fun ω => hF (fun s => y s ω)⟩

/-- `l25:def:are` The algebraic Riccati equation of the filter for `(A, C, W, V)` is
`Σ = AΣAᵀ + W - AΣCᵀ(CΣCᵀ + V)⁻¹CΣAᵀ` in the unknown `Σ = Σᵀ ≥ 0`; a solution's gain is
`L = AΣCᵀ(CΣCᵀ + V)⁻¹`, its error matrix `A - LC`, and it is stabilizing if `A - LC` is Schur.
DECISION: the `IsFilterARESolution` / `IsStabilizingFilterARE`. -/
private theorem isFilterARESolution_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsFilterARESolution A C W V S ↔ S.PosSemidef ∧
      S = A * S * Aᵀ + W - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C * S * Aᵀ) ∧
    (IsStabilizingFilterARE A C W V S ↔ IsFilterARESolution A C W V S ∧
      IsSchur (A - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C)) := by
  refine ⟨Iff.rfl, ?_⟩
  simp only [IsStabilizingFilterARE, kfGain, Matrix.mul_assoc]

/-- `l25:thm:steady` Let `W = GGᵀ`, `(A, C)` detectable and `(A, G)` stabilizable. Then (i) the
Riccati iterates from `Σ₀ = 0` satisfy `0 = Σ(0 | -1) ≤ Σ(1 | 0) ≤ Σ(2 | 1) ≤ ⋯` and converge to a
matrix `Σ̂ = Σ̂ᵀ ≥ 0` solving the algebraic Riccati equation; (ii) `Σ̂` is stabilizing:
`A - LC` is Schur, `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`; (iii) `Σ̂` is the only positive semidefinite solution,
and the only stabilizing solution; (iv) `Σ̂ > 0` iff `(A, G)` is controllable; (v) the iterates
from any `Σ₀ ≥ 0` converge to `Σ̂`.
DECISION: `V = Vᵀ > 0` (the model); detectability / stabilizability are the approved discrete-time
`IsDetectableDT` / `IsStabilizableDT`; "only stabilizing solution" is among the solutions of
l25:def:are (which are `≥ 0` by definition); controllable is `∃ N, ControllableIn A G N`. -/
private theorem kalman_steady_state {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin
    n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) :
    let W := G * Gᵀ
    let Ric := fun (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) => (kfRic A C W V)^[t] S₀
    (∀ t, (Ric 0 (t + 1) - Ric 0 t).PosSemidef) ∧
    ∃ Sh : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (Ric 0) atTop (𝓝 Sh) ∧ IsFilterARESolution A C W V Sh ∧
      IsSchur (A - A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * C) ∧
      IsStabilizingFilterARE A C W V Sh ∧
      (∀ S, IsFilterARESolution A C W V S → S = Sh) ∧
      (∀ S, IsStabilizingFilterARE A C W V S → S = Sh) ∧
      (Sh.PosDef ↔ ∃ N, ControllableIn A G N) ∧
      ∀ S₀ : Matrix (Fin n) (Fin n) ℝ, S₀.PosSemidef → Tendsto (Ric S₀) atTop (𝓝 Sh) := by
  intro W Ric
  have hRic : ∀ S₀, Ric S₀ = fun t => (riccatiStep Aᵀ Cᵀ W V)^[t] S₀ := fun S₀ => by
    simp only [Ric, kfRic_eq_riccatiStep]
  have hW : W.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  have hQC : W = Gᵀᵀ * Gᵀ := by rw [transpose_transpose]
  have hAB : IsStabilizableDT Aᵀ Cᵀ := (isDetectableDT_iff_transpose A C).1 _hdet
  have hAC : IsDetectableDT Aᵀ Gᵀ :=
    (isDetectableDT_iff_transpose Aᵀ Gᵀ).2 (by simpa only [transpose_transpose] using _hstab)
  obtain ⟨-, -, hmono, -, P, hP, hPpsd, hdare, -⟩ := riccatiSeq_tendsto_dare Aᵀ Cᵀ W V hW _hV hAB
  obtain ⟨⟨hstabsol, -⟩, huniq, -, hpd⟩ :=
    ihlqr_stabilizing_solution Aᵀ Cᵀ W V Gᵀ _hV hQC hAB hAC P hP
  have hARE : IsFilterARESolution A C W V P :=
    ⟨hPpsd, by rw [kfRic_eq_riccatiStep]; exact hdare.2.2⟩
  have hPt : Pᵀ = P := by simpa [conjTranspose_eq_transpose_of_trivial] using hPpsd.1.eq
  have hVt : Vᵀ = V := by simpa [conjTranspose_eq_transpose_of_trivial] using _hV.1.eq
  have hschur : IsSchur (A - A * P * Cᵀ * (C * P * Cᵀ + V)⁻¹ * C) := by
    apply isSchur_of_transpose
    have hSeT : (V + C * P * Cᵀ)ᵀ = V + C * P * Cᵀ := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hPt, hVt,
        Matrix.mul_assoc]
    have hinv : ((C * P * Cᵀ + V)⁻¹)ᵀ = (V + C * P * Cᵀ)⁻¹ := by
      rw [transpose_nonsing_inv, add_comm, hSeT]
    replace hinv : ((C * (P * Cᵀ) + V)⁻¹)ᵀ = (V + C * (P * Cᵀ))⁻¹ := by
      simpa only [Matrix.mul_assoc] using hinv
    have : (A - A * P * Cᵀ * (C * P * Cᵀ + V)⁻¹ * C)ᵀ = Aᵀ + Cᵀ * lqrGain Aᵀ Cᵀ V P := by
      rw [transpose_sub]
      simp only [lqrGain, transpose_transpose, transpose_mul, hPt, hinv, Matrix.mul_neg,
        Matrix.mul_assoc, sub_eq_add_neg]
    rw [this]; exact hstabsol.2
  have huniq' : ∀ S, IsFilterARESolution A C W V S → S = P := by
    intro S hS
    refine huniq S ⟨by simpa [conjTranspose_eq_transpose_of_trivial] using hS.1.1.eq, ?_,
      by rw [← kfRic_eq_riccatiStep]; exact hS.2⟩ hS.1
    simpa only [transpose_transpose] using _hV.add_posSemidef (lqr_psd_conj hS.1 Cᵀ)
  refine ⟨fun t => by rw [hRic]; exact hmono t, P, by rw [hRic]; exact hP, hARE, hschur,
    (isFilterARESolution_spec A C W V P).2.2 ⟨hARE, hschur⟩, huniq',
    fun S hS => huniq' S hS.1, ?_, fun S₀ hS₀ => ?_⟩
  · rw [hpd, ← rank_transpose, obsMatrix_transpose, transpose_transpose, transpose_transpose]
    exact (dt_reachable_iff_rank_ctrb A G).1.symm
  · rw [hRic]
    exact (riccatiSeq_tendsto_of_terminal Aᵀ Cᵀ W V Gᵀ _hV hQC hAB hAC P hP S₀ hS₀).1

/-- `l25:pro:ssfilter` Under the hypotheses of l25:thm:steady, the steady-state Kalman filter is
the time-invariant observer `x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L(y(t) - Cx̂(t | t-1))` with
`L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. Whatever `x̂(0 | -1)` and `Σ₀`, its error obeys
`x̃(t+1 | t) = (A - LC)x̃(t | t-1) + w(t) - Lv(t)`, a stable linear system driven by the white noise
`w(t) - Lv(t)` of covariance `W + LVLᵀ`; its covariance converges to `Σ̂`, the unique solution of
`Σ̂ = (A - LC)Σ̂(A - LC)ᵀ + W + LVLᵀ`. The error covariance of the optimal filter converges to the
same `Σ̂`, and the difference of the two tends to zero.
DECISION: in the linear Gauss–Markov model with `W = GGᵀ`; `Σ̂` is given as the positive
semidefinite solution of the ARE (unique, l25:thm:steady (iii)); the initial estimate is any
deterministic `ξ` and `Σ₀` is any initial covariance of the model; the observer runs on the
observed outputs (`observerPred`); "white" is: mutually independent; "its covariance" is the error
second-moment matrix `E[x̃x̃ᵀ]` (the error covariance of l25:def:hat); the optimal filter's error
covariance is `Σ(t | t-1)` (`condErrCov`). -/
private theorem steadyState_filter_error [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (ξ : Fin n → ℝ) :
    let W := G * Gᵀ
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    (∀ t ω, err (t + 1) ω = (A - L * C) *ᵥ err t ω + w t ω - L *ᵥ v t ω) ∧
    IsSchur (A - L * C) ∧
    (∀ t, covMat (fun ω => w t ω - L *ᵥ v t ω) = W + L * V * Lᵀ) ∧
    iIndepFun (fun t ω => w t ω - L *ᵥ v t ω) ∧
    Tendsto (fun t => secondMomentMat (err t)) atTop (𝓝 Sh) ∧
    Sh = (A - L * C) * Sh * (A - L * C)ᵀ + W + L * V * Lᵀ ∧
    (∀ S, S = (A - L * C) * S * (A - L * C)ᵀ + W + L * V * Lᵀ → S = Sh) ∧
    Tendsto (fun t => condErrCov x y t t) atTop (𝓝 Sh) ∧
    Tendsto (fun t => secondMomentMat (err t) - condErrCov x y t t) atTop (𝓝 0) := by
  intro W x y L err
  have hgm := _hgm
  obtain ⟨hShpsd, hShare⟩ := _hSh
  obtain ⟨-, Sh', -, -, hschur', -, huniq', -, -, hconv'⟩ :=
    kalman_steady_state A C G V hgm.1 _hdet _hstab
  have hShe : Sh = Sh' := huniq' Sh ⟨hShpsd, hShare⟩
  subst hShe
  set F := A - L * C with hF
  have hW : W.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  have hQ : (W + L * V * Lᵀ).PosSemidef :=
    hW.add (by simpa using hgm.1.posSemidef.mul_mul_conjTranspose_same L)
  have hfix : Sh = F * Sh * Fᵀ + W + L * V * Lᵀ := by
    have hj := (kfRic_joseph_form A C W V hgm.1 Sh hShpsd).2.1
    rw [← hShare] at hj
    exact hj
  have hschur : IsSchur F := hschur'
  obtain ⟨hsum, hfix', huniq, -⟩ := stein_series hschur hQ
  have hun : ∀ S, S = F * S * Fᵀ + W + L * V * Lᵀ → S = Sh := fun S hS => by
    rw [huniq S (by rw [← add_assoc]; exact hS), ← huniq Sh (by rw [← add_assoc]; exact hfix)]
  -- the Riccati iterates
  have hiter : ∀ yv t, (kfPred A B C W V u μ₀ S₀ yv t).2 = (kfRic A C W V)^[t] S₀ := by
    intro yv t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ← ih]
      simp only [kfPred, kfRic, kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
  have hkf := kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm
  have hcond : ∀ t, condErrCov x y t t = (kfRic A C W V)^[t] S₀ := fun t => by
    rw [← (hkf.2 t).2.1 0, hiter]
  have hS₀ : S₀.PosSemidef := ((isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v).2.2.2.2 hgm).2
  have hopt : Tendsto (fun t => condErrCov x y t t) atTop (𝓝 Sh) := by
    simp only [hcond]; exact hconv' S₀ hS₀
  -- the error recursion
  have hrec : ∀ t ω, err (t + 1) ω = F *ᵥ err t ω + w t ω - L *ᵥ v t ω := by
    intro t ω
    simp only [err, observerPred, y, gmOutput]
    rw [show x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t + w t ω from
      congrFun (gmState_succ A B u x₀ w t) ω]
    simp only [F, Matrix.sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
    abel
  -- the noise covariance
  have hnc : ∀ t, covMat (fun ω => w t ω - L *ᵥ v t ω) = W + L * V * Lᵀ := by
    intro t
    have hw := (hgm.2.1 t).moments
    have hv := isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)
    have hind : IndepFun (w t) (v t) :=
      (IndepFun_iff_Indep _ _ _).2 (hgm.iIndep_gmSigma.indep
        (i := some (Sum.inl t)) (j := some (Sum.inr t)) (by simp))
    have hfv := hv.1.affine (-L) 0
    have he : (fun ω => w t ω - L *ᵥ v t ω) = fun ω => w t ω + ((-L) *ᵥ v t ω + 0) := by
      funext ω; rw [neg_mulVec, add_zero, sub_eq_add_neg]
    rw [he, covMat_add' hw.1 hfv, crossCovMat_affine_right hw.1 hv.1,
      crossCovMat_eq_zero_of_indepFun hw.1 hv.1 hind, crossCovMat_affine_left hv.1 hw.1,
      crossCovMat_eq_zero_of_indepFun hv.1 hw.1 hind.symm,
      (meanVec_covMat_affine _ hv.1 (-L) 0).2.2, hw.2.2, hv.2.2]
    simp
    rfl
  have hsm : Tendsto (fun t => secondMomentMat (err t)) atTop (𝓝 Sh) := by
    have hlin : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
        Measurable fun z : Fin b → ℝ => M *ᵥ z :=
      fun M => (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin M)).measurable
    set η : ℕ → Ω → Fin n → ℝ := fun t ω => w t ω + ((-L) *ᵥ v t ω + 0) with hη
    have hηe : ∀ t, (fun ω => w t ω - L *ᵥ v t ω) = η t := fun t => by
      funext ω; simp only [η]; rw [neg_mulVec, add_zero, sub_eq_add_neg]
    have hwm := fun t => (hgm.2.1 t).moments
    have hvm := fun t => isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)
    have hfη : ∀ t, HasFiniteSecondMoments (η t) := fun t =>
      (hwm t).1.add' ((hvm t).1.affine (-L) 0)
    have hmη : ∀ t, meanVec (η t) = 0 := fun t => by
      rw [meanVec_add' (hwm t).1 ((hvm t).1.affine (-L) 0), meanVec_affine (hvm t).1,
        (hwm t).2.1, (hvm t).2.1]
      simp
    have hcη : ∀ t, covMat (η t) = W + L * V * Lᵀ := fun t => by rw [← hηe]; exact hnc t
    -- the error is a function of the past
    have hobs : ∀ t t', t' ≤ t → Measurable[gmPast x₀ w v t t]
        (fun ω => observerPred A B C L u ξ (fun s => y s ω) t') := by
      intro t t' ht'
      induction t' with
      | zero => exact measurable_const
      | succ t' ih =>
        have hy : Measurable[gmPast x₀ w v t t] (y t') :=
          gmOutput_measurable_past A B C u x₀ w v (by omega) (by omega)
        simp only [observerPred]
        exact (((hlin A).comp (ih (by omega))).add_const _).add
          ((hlin L).comp (hy.sub ((hlin C).comp (ih (by omega)))))
    have herrm : ∀ t, Measurable[gmPast x₀ w v t t] (err t) := fun t =>
      (gmState_measurable_past A B u x₀ w v t le_rfl).sub (hobs t t le_rfl)
    have hind : ∀ t, IndepFun (η t) (err t) := by
      intro t
      have h := indep_iSup_of_disjoint hgm.gmSigma_le hgm.iIndep_gmSigma
        (S := {some (Sum.inl t), some (Sum.inr t)}) (T := gmIdx t t) (by
          rw [Set.disjoint_left]
          rintro i (rfl | rfl) hi
          · exact lt_irrefl t hi
          · exact lt_irrefl t hi)
      refine indepFun_of_measurable_indep h ?_ (herrm t)
      have hw' : Measurable[⨆ i ∈ ({some (Sum.inl t), some (Sum.inr t)} :
          Set (Option (ℕ ⊕ ℕ))), gmSigma x₀ w v i] (w t) :=
        (comap_measurable (w t)).mono (le_iSup₂ (f := fun i (_ : i ∈
          ({some (Sum.inl t), some (Sum.inr t)} : Set (Option (ℕ ⊕ ℕ)))) => gmSigma x₀ w v i)
          (some (Sum.inl t)) (by simp)) le_rfl
      have hv' : Measurable[⨆ i ∈ ({some (Sum.inl t), some (Sum.inr t)} :
          Set (Option (ℕ ⊕ ℕ))), gmSigma x₀ w v i] (v t) :=
        (comap_measurable (v t)).mono (le_iSup₂ (f := fun i (_ : i ∈
          ({some (Sum.inl t), some (Sum.inr t)} : Set (Option (ℕ ⊕ ℕ)))) => gmSigma x₀ w v i)
          (some (Sum.inr t)) (by simp)) le_rfl
      exact hw'.add (((hlin (-L)).comp hv').add_const 0)
    -- finite second moments and the recursion of the second moments
    have hstep : ∀ t, err (t + 1) = fun ω => (F *ᵥ err t ω + 0) + η t ω := fun t => by
      funext ω; rw [hrec, add_zero, ← congrFun (hηe t) ω, add_sub_assoc]
    have hfe : ∀ t, HasFiniteSecondMoments (err t) := by
      intro t
      induction t with
      | zero =>
        have h0 := hgm.2.2.2.1.moments.1.affine 1 (-ξ)
        convert h0 using 1
        funext ω; simp only [err, observerPred, one_mulVec, sub_eq_add_neg]; rfl
      | succ t ih => rw [hstep]; exact (ih.affine F 0).add' (hfη t)
    have hP : ∀ t, secondMomentMat (err (t + 1)) =
        F * secondMomentMat (err t) * Fᵀ + (W + L * V * Lᵀ) := by
      intro t
      have hfa := (hfe t).affine F 0
      have hcr : crossCovMat (fun ω => F *ᵥ err t ω + 0) (η t) = 0 := by
        rw [crossCovMat_affine_left (hfe t) (hfη t),
          crossCovMat_eq_zero_of_indepFun (hfe t) (hfη t) (hind t).symm, Matrix.mul_zero]
      have hcr' : crossCovMat (η t) (fun ω => F *ᵥ err t ω + 0) = 0 := by
        rw [crossCovMat_comm, hcr, transpose_zero]
      rw [hstep, secondMomentMat_eq_covMat_add (hfa.add' (hfη t)), covMat_add' hfa (hfη t), hcr,
        hcr', meanVec_add' hfa (hfη t), meanVec_affine (hfe t), hmη, hcη,
        (meanVec_covMat_affine _ (hfe t) F 0).2.2, secondMomentMat_eq_covMat_add (hfe t),
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc F, mul_vecMulVec, vecMulVec_mul,
        vecMul_transpose]
      simp only [add_zero, add_assoc]
      abel
    have hform : ∀ t, secondMomentMat (err t) = F ^ t * secondMomentMat (err 0) * Fᵀ ^ t +
        ∑ j ∈ Finset.range t, F ^ j * (W + L * V * Lᵀ) * Fᵀ ^ j := fun t =>
      stein_recursion_closed (X := fun t => secondMomentMat (err t)) (T := t)
        (fun s _ => hP s) t le_rfl
    have hlim := (tendsto_pow_conj_zero hschur (secondMomentMat (err 0))).add hsum.tendsto_sum_nat
    rw [zero_add, ← huniq Sh (by rw [← add_assoc]; exact hfix)] at hlim
    exact hlim.congr fun t => (hform t).symm
  refine ⟨hrec, hschur, hnc, ?_, hsm, hfix, hun, hopt, ?_⟩
  · rw [iIndepFun_iff_finset]
    intro s
    obtain ⟨K, Ξ, hΞ, -, -, hwa, hva⟩ :=
      gm_affine_stack A B C W V μ₀ S₀ u x₀ w v hgm (s.sup id)
    have hle : ∀ i : s, (i : ℕ) ≤ s.sup id := fun i => Finset.le_sup (f := id) i.2
    have hwm := fun t => (hgm.2.1 t).moments
    have hvm := fun t => isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)
    have hI : ∀ a b : Option (ℕ ⊕ ℕ), a ≠ b → Indep (gmSigma x₀ w v a) (gmSigma x₀ w v b) volume :=
      fun a b h => hgm.iIndep_gmSigma.indep h
    have hww : ∀ i j : ℕ, i ≠ j → crossCovMat (w i) (w j) = 0 := fun i j h =>
      crossCovMat_eq_zero_of_indepFun (hwm i).1 (hwm j).1 ((IndepFun_iff_Indep _ _ _).2
        (hI (some (Sum.inl i)) (some (Sum.inl j)) (by simpa using h)))
    have hwv : ∀ i j : ℕ, crossCovMat (w i) (v j) = 0 := fun i j =>
      crossCovMat_eq_zero_of_indepFun (hwm i).1 (hvm j).1 ((IndepFun_iff_Indep _ _ _).2
        (hI (some (Sum.inl i)) (some (Sum.inr j)) (by simp)))
    have hvw : ∀ i j : ℕ, crossCovMat (v i) (w j) = 0 := fun i j =>
      crossCovMat_eq_zero_of_indepFun (hvm i).1 (hwm j).1 ((IndepFun_iff_Indep _ _ _).2
        (hI (some (Sum.inr i)) (some (Sum.inl j)) (by simp)))
    have hvv : ∀ i j : ℕ, i ≠ j → crossCovMat (v i) (v j) = 0 := fun i j h =>
      crossCovMat_eq_zero_of_indepFun (hvm i).1 (hvm j).1 ((IndepFun_iff_Indep _ _ _).2
        (hI (some (Sum.inr i)) (some (Sum.inr j)) (by simpa using h)))
    have hηe : ∀ t, (fun ω => w t ω - L *ᵥ v t ω) = fun ω => w t ω + ((-L) *ᵥ v t ω + 0) :=
      fun t => by funext ω; rw [neg_mulVec, add_zero, sub_eq_add_neg]
    refine IsAffineIn.iIndepFun_of_crossCovMat hΞ _ (fun i => ?_) fun i j hij => ?_
    · change IsAffineIn Ξ (fun ω => w i ω - L *ᵥ v i ω)
      rw [hηe]
      exact (hwa i (hle i)).add ((hva i (hle i)).mulVec_add (-L) 0)
    · have hij' : (i : ℕ) ≠ j := fun h => hij (Subtype.ext h)
      change crossCovMat (fun ω => w i ω - L *ᵥ v i ω) (fun ω => w j ω - L *ᵥ v j ω) = 0
      have hfl := fun t => (hvm t).1.affine (-L) 0
      have hfη := fun t => (hwm t).1.add' (hfl t)
      rw [hηe, hηe, crossCovMat_add_left' (hwm i).1 (hfl i) (hfη j),
        crossCovMat_add_right' (hwm i).1 (hwm j).1 (hfl j),
        crossCovMat_affine_right (hwm i).1 (hvm j).1, crossCovMat_affine_left (hvm i).1 (hfη j),
        crossCovMat_add_right' (hvm i).1 (hwm j).1 (hfl j),
        crossCovMat_affine_right (hvm i).1 (hvm j).1, hww i j hij', hwv, hvw, hvv i j hij']
      simp
  · simpa using hsm.sub hopt

end S40

/-! ## From `OptimalControl/LQG.lean` -/

section S41

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- An extended-sense Gaussian `x ~ 𝒩(μ, Σ)` (`Σ ≥ 0`) has finite second moments, mean `μ` and
covariance `Σ`. -/
lemma isGaussianVecPSD_moments [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hx : IsGaussianVecPSD x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S := by
  obtain ⟨-, -, k, G, w, hGG, hw, hxw⟩ := hx
  obtain ⟨hw2, hwm, hwc⟩ := isGaussianVec_moments w 0 1 hw
  have hx' : x = fun ω => G *ᵥ w ω + μ := funext fun ω => by rw [hxw, add_comm]
  obtain ⟨h1, h2, h3⟩ := meanVec_covMat_affine w hw2 G μ
  subst hx'
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hwm, mulVec_zero, zero_add]
  · rw [h3, hwc, Matrix.mul_one, hGG]

end S41

/-! ## From `LinearSystemsBook/Ch25.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l25:pro:random` For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and inputs `u(t)`, the means
satisfy `μ_x(t+1) = Aμ_x(t) + Bμ_u(t)` and the covariances
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ + AΣ_{xu}(t)Bᵀ + BΣ_{ux}(t)Aᵀ`.
DECISION: `x(0)` and every `u(t)` have finite second moments (so that the means and covariances
exist); the states are any sequence of random vectors satisfying the recursion for every outcome;
`Σ_{xu}(t)` is the cross-covariance `crossCovMat (x t) (u t)`. -/
private theorem random [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t)) (t : ℕ) :
    meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ meanVec (u t) ∧
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ +
      A * crossCovMat (x t) (u t) * Bᵀ + B * crossCovMat (u t) (x t) * Aᵀ :=
  LinearSystems.stochSystem_random_input_moments A B x u _hx _hx₀ _hu t

/-- `l25:cor:uncorrelated` If `Σ_{xu}(t) = 0` for every `t`, then
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ`. If moreover `Σ_u(t) = Σ_u` is constant and `A` is Schur, then
`Σ_x(t)` converges, for every `Σ_x(0)`, to the unique solution `Σ_x` of the Stein equation
`Σ_x = AΣ_xAᵀ + BΣ_uBᵀ`.
DECISION: the setting of `random`; "for every `Σ_x(0)`" is the quantification over every system
(every `x(0)`); "the unique solution" is: exactly one solution exists, and the covariances converge
to it. -/
private theorem uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t))
    (_hxu : ∀ t, crossCovMat (x t) (u t) = 0) :
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ) ∧
    ∀ Su : Matrix (Fin m) (Fin m) ℝ, (∀ t, covMat (u t) = Su) → IsSchur A →
      (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S) :=
  LinearSystems.stochSystem_uncorrelated_input_moments A B x u _hx _hx₀ _hu _hxu

/-- Helper (no book label, Ch. 25 examples): a symmetric `2 × 2` matrix with `a > 0` and
`b² ≤ ac` is positive semidefinite. -/
lemma posSemidef_two_two {a b c : ℝ} (ha : 0 < a) (hd : b ^ 2 ≤ a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine psd_of_quad (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun z => ?_
  simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  have h : 0 ≤ a * (a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2) := by
    nlinarith [sq_nonneg (a * z 0 + b * z 1), sq_nonneg (z 1)]
  have h2 : 0 ≤ a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith) ha
  nlinarith [h2]

/-- Helper (no book label, Ch. 25 examples): equality of `2 × 2` matrices entrywise. -/
lemma two_two_eq_iff {a b c d a' b' c' d' : ℝ} :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a', b'; c', d'] ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
      by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- `l25:def:model` A linear Gauss–Markov model: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`y(t) = Cx(t) + v(t)`, `t ≥ 0`, with (i) the deterministic known input `u`; (ii) `w(t) ~ 𝒩(0, W)`,
`W = Wᵀ ≥ 0`; (iii) `v(t) ~ 𝒩(0, V)`, `V = Vᵀ > 0`; (iv) `x(0) ~ 𝒩(μ₀, Σ₀)`, `Σ₀ ≥ 0`;
(v) `x(0), w(0), w(1), …, v(0), v(1), …` independent.
DECISION: the `IsGaussMarkov` (`w(t)`, `x(0)` possibly degenerate: Ch. 24's
`IsGaussianVecPSD`; `v(t)` with `V > 0`: `IsGaussianVec`; all noises measurable; independence of
the generated σ-algebras),
`gmState` (Ch. 23 `stochTraj` from time 0) and `gmOutput`; state and output are stated by their
recursion. -/
private theorem model_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    (IsGaussMarkov W V μ₀ S₀ x₀ w v ↔
      V.PosDef ∧ (∀ t, IsGaussianVecPSD (w t) 0 W) ∧ (∀ t, IsGaussianVec (v t) 0 V) ∧
      IsGaussianVecPSD x₀ μ₀ S₀ ∧ Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧
      (∀ t, Measurable (v t)) ∧
      iIndep (fun i : Option (ℕ ⊕ ℕ) => i.elim (MeasurableSpace.comap x₀ inferInstance)
        (Sum.elim (fun t => MeasurableSpace.comap (w t) inferInstance)
          (fun t => MeasurableSpace.comap (v t) inferInstance))) volume) ∧
    gmState A B u x₀ w 0 = x₀ ∧
    (∀ t ω, gmState A B u x₀ w (t + 1) ω =
      A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t + w t ω) ∧
    (∀ t ω, gmOutput C (gmState A B u x₀ w) v t ω = C *ᵥ gmState A B u x₀ w t ω + v t ω) ∧
    (IsGaussMarkov W V μ₀ S₀ x₀ w v → W.PosSemidef ∧ S₀.PosSemidef) :=
  LinearSystems.isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v

/-- `l25:pro:properties` In the linear Gauss–Markov model, for every `t ≥ 0`: (i) `x(t)` is a
function of `x(0)`, `W_{t-1} = (w(0), …, w(t-1))` (and the known inputs), and every finite
collection of states, outputs and noises is jointly Gaussian; (ii) the measurement noise sequence
is independent of the state sequence; (iii) `w(t)` is independent of `(X_t, Y_t)` and `v(t)` of
`(X_t, Y_{t-1})`; (iv) (Markov) conditionally on `x(t)`, `x(t+1) ~ 𝒩(Ax(t) + Bu(t), W)` whatever
`x(0), …, x(t-1)`, and `E[x(t+1) | x(0), …, x(t)] = E[x(t+1) | x(t)] = Ax(t) + Bu(t)`.
DECISION: "a function of" is a measurable function of `(x(0), W_{t-1})` (the known inputs enter
the function); a finite collection is any finite lists of times of states, outputs, process and
measurement noises (repetitions allowed), stacked; `X_t = (x(0), …, x(t))`; the conditional
distributions are Mathlib's `condDistrib`, equal `volume.map`-a.e. to the Gaussian kernel, and the
conditional expectations hold a.e. -/
private theorem properties [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, ∃ f : (Fin n → ℝ) × (Fin t → Fin n → ℝ) → Fin n → ℝ, Measurable f ∧
      ∀ ω, x t ω = f (x₀ ω, fun i => w i ω)) ∧
    (∀ (a b c d : ℕ) (ta : Fin a → ℕ) (tb : Fin b → ℕ) (tc : Fin c → ℕ) (td : Fin d → ℕ),
      ∃ μ S, IsGaussianVecPSD (fun ω =>
        Sum.elim (Sum.elim (fun ij : Fin a × Fin n => x (ta ij.1) ω ij.2)
            (fun ij : Fin b × Fin p => y (tb ij.1) ω ij.2))
          (Sum.elim (fun ij : Fin c × Fin n => w (tc ij.1) ω ij.2)
            (fun ij : Fin d × Fin p => v (td ij.1) ω ij.2))) μ S) ∧
    IndepFun (fun ω t => v t ω) (fun ω t => x t ω) ∧
    (∀ t, IndepFun (w t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω))
      ∧ IndepFun (v t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω))) ∧
    (∀ t, condDistrib (x (t + 1)) (x t) volume
        =ᵐ[volume.map (x t)] fun z => gaussianMeasurePSD (A *ᵥ z + B *ᵥ u t) W) ∧
    (∀ t, condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => x i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => x i ω)]
          fun X => gaussianMeasurePSD (A *ᵥ X (Fin.last t) + B *ᵥ u t) W) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (fun ω (i : Fin (t + 1)) => x i ω)
        inferInstance] =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (x t) inferInstance]
        =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) :=
  LinearSystems.gaussMarkov_jointly_gaussian A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:pro:moments` In the linear Gauss–Markov model, `x(t) ~ 𝒩(μ_x(t), Σ_x(t))` with
`μ_x(t+1) = Aμ_x(t) + Bu(t)`, `Σ_x(t+1) = AΣ_x(t)Aᵀ + W`, `μ_x(0) = μ₀`, `Σ_x(0) = Σ₀`, and
`y(t) ~ 𝒩(Cμ_x(t), CΣ_x(t)Cᵀ + V)`. If `A` is Schur, `Σ_x(t)` converges to the solution of
`Σ_x = AΣ_xAᵀ + W`.
DECISION: `μ_x(t)`, `Σ_x(t)` are the mean and covariance of `x(t)`; "the solution" is: there is
exactly one, and `Σ_x(t)` converges to it. -/
private theorem moments [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, IsGaussianVecPSD (x t) (meanVec (x t)) (covMat (x t))) ∧
    (∀ t, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t) ∧
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t, IsGaussianVec (y t) (C *ᵥ meanVec (x t)) (C * covMat (x t) * Cᵀ + V)) ∧
    (IsSchur A → (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S)) :=
  LinearSystems.gaussMarkov_state_moments A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:def:hat` For `t ≥ 0`, `s ≥ -1`: `x̂(t | s) = E[x(t) | Y_s]` and
`Σ(t | s) = E[(x(t) - x̂(t | s))(x(t) - x̂(t | s))ᵀ]`, with `x̂(t | -1) = μ_x(t)` and
`Σ(t | -1) = Σ_x(t)`; the estimation error is `x̃(t | s) = x(t) - x̂(t | s)`.
DECISION: the `condEst` / `condErrCov`, indexed by the number `k = s + 1` of outputs used;
for `k = 0` (no data) the σ-algebra is trivial, so `x̂(t | -1) = μ_x(t)` (a.e.) and
`Σ(t | -1) = Σ_x(t)` are stated as consequences, not conventions. -/
private theorem hat_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t s, condEst x y t (s + 1) =
      volume[x t | MeasurableSpace.comap (fun ω (i : Fin (s + 1)) => y i ω) inferInstance]) ∧
    (∀ t k, condErrCov x y t k = Matrix.of fun i j =>
      ∫ ω, (x t ω i - condEst x y t k ω i) * (x t ω j - condEst x y t k ω j)) ∧
    (∀ t, condEst x y t 0 =ᵐ[volume] fun _ => meanVec (x t)) ∧
    (∀ t, condErrCov x y t 0 = covMat (x t)) :=
  LinearSystems.condEst_spec A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:lem:conditioning` Let `(z, e)` be jointly Gaussian, possibly degenerate, with mean
`(μ_z, μ_e)` and covariance blocks `Σ_z, Σ_{ze}, Σ_e`, `Σ_e > 0`. With
`ẑ = μ_z + Σ_{ze}Σ_e⁻¹(e - μ_e)` and `Λ = Σ_z - Σ_{ze}Σ_e⁻¹Σ_{ez}`: `z - ẑ ~ 𝒩(0, Λ)` is independent
of `e`, `E[z | e] = ẑ`, and the conditional distribution of `z` given `e` is `𝒩(ẑ, Λ)`.
DECISION: `z`, `e` measurable (so that `σ(e)` is a sub-σ-algebra); the means and blocks are those
of `z`, `e` (`meanVec`, `covMat`, `crossCovMat`; Gaussian vectors have finite second moments);
`E[z | e]` holds a.e.; the conditional distribution is `condDistrib`, `volume.map e`-a.e. -/
private theorem conditioning [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (_hz : Measurable z) (_he : Measurable e)
    (_hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (_hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    let Λ := covMat z - crossCovMat z e * (covMat e)⁻¹ * crossCovMat e z
    IsGaussianVecPSD (fun ω => z ω - zhat (e ω)) 0 Λ ∧
    IndepFun (fun ω => z ω - zhat (e ω)) e ∧
    volume[z | MeasurableSpace.comap e inferInstance] =ᵐ[volume] (fun ω => zhat (e ω)) ∧
    condDistrib z e volume =ᵐ[volume.map e] fun c => gaussianMeasurePSD (zhat c) Λ :=
  LinearSystems.gaussian_conditioning_psd z e _hz _he _hze _hSe

/-- `l25:pro:batch` In the linear Gauss–Markov model, for every `t ≥ 0`, `s ≥ 0`: `Cov(Y_s) > 0`,
`x̂(t | s) = μ_x(t) + Σ_{x(t)Y_s}Σ_{Y_s}⁻¹(Y_s - E[Y_s])`,
`Σ(t | s) = Σ_x(t) - Σ_{x(t)Y_s}Σ_{Y_s}⁻¹Σ_{Y_s x(t)}`; the error `x̃(t | s) ~ 𝒩(0, Σ(t | s))` is
independent of `Y_s`, and the conditional distribution of `x(t)` given `Y_s` is
`𝒩(x̂(t | s), Σ(t | s))`.
DECISION: `Y_s` is the stacked vector `outStack y (s + 1)` (for the covariances, the formula, the
independence and the conditional distribution); the estimate holds a.e. -/
private theorem batch [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t s : ℕ,
      let Y := outStack y (s + 1)
      let G := crossCovMat (x t) Y * (covMat Y)⁻¹
      (covMat Y).PosDef ∧
      condEst x y t (s + 1) =ᵐ[volume] (fun ω => meanVec (x t) + G *ᵥ (Y ω - meanVec Y)) ∧
      condErrCov x y t (s + 1) = covMat (x t) - G * crossCovMat Y (x t) ∧
      HasLaw (fun ω => x t ω - condEst x y t (s + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (s + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (s + 1) ω) Y ∧
      condDistrib (x t) Y volume =ᵐ[volume.map Y]
        fun c => gaussianMeasurePSD (meanVec (x t) + G *ᵥ (c - meanVec Y))
          (condErrCov x y t (s + 1)) :=
  LinearSystems.gaussMarkov_batch_estimate A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:thm:measurement` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t | t) = x̂(t | t-1) + M_t(y(t) - Cx̂(t | t-1))`, `Σ(t | t) = Σ(t | t-1) - M_tCΣ(t | t-1)`,
`M_t = Σ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`, and `x̃(t | t) ~ 𝒩(0, Σ(t | t))` is independent of `Y_t`.
DECISION: `M_t` is `kfGain C V Σ(t | t-1)` (stated); `Y_t` is `(y(0), …, y(t))`; the estimate
identity holds a.e. -/
private theorem measurement [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let M := kfGain C V S
      M = S * Cᵀ * (C * S * Cᵀ + V)⁻¹ ∧
      condEst x y t (t + 1) =ᵐ[volume]
        (fun ω => condEst x y t t ω + M *ᵥ (y t ω - C *ᵥ condEst x y t t ω)) ∧
      condErrCov x y t (t + 1) = S - M * C * S ∧
      HasLaw (fun ω => x t ω - condEst x y t (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (t + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) :=
  LinearSystems.kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:cor:measurement` With `Σ = Σ(t | t-1)` and `Λ = Σ(t | t)`: (i) `0 ≤ Λ ≤ Σ`; (ii) if
`Σ > 0`, then `Λ > 0`, `Λ⁻¹ = Σ⁻¹ + CᵀV⁻¹C` and `M_t = ΛCᵀV⁻¹`; (iii) `x̂(t | t)` is the
minimum-variance linear estimate of `x(t)` from `Y_t`, with mean-square error `Tr Σ(t | t)`.
DECISION: in the linear Gauss–Markov model; "linear estimate from `Y_t`" is `LY_t + b` (affine,
as l24:def:mse) with `Y_t = outStack y (t + 1)`; "minimum-variance" is: `x̂(t | t)` is such an
estimate (a.e.) and its error second-moment matrix is `≤` (Loewner) that of every other one; the
mean-square error is `E[(x - x̂)ᵀ(x - x̂)]`. -/
private theorem cor_measurement [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let Λ := condErrCov x y t (t + 1)
      let Y := outStack y (t + 1)
      (Λ.PosSemidef ∧ (S - Λ).PosSemidef) ∧
      (S.PosDef → Λ.PosDef ∧ Λ⁻¹ = S⁻¹ + Cᵀ * V⁻¹ * C ∧ kfGain C V S = Λ * Cᵀ * V⁻¹) ∧
      ((∃ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          condEst x y t (t + 1) =ᵐ[volume] fun ω => L *ᵥ Y ω + b) ∧
        (∀ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          (secondMomentMat (fun ω => x t ω - (L *ᵥ Y ω + b)) - Λ).PosSemidef) ∧
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) =
          Λ.trace) :=
  LinearSystems.kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:pro:time` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t+1 | t) = Ax̂(t | t) + Bu(t)`, `Σ(t+1 | t) = AΣ(t | t)Aᵀ + W`, and the error
`x̃(t+1 | t) = Ax̃(t | t) + w(t)` is `𝒩(0, Σ(t+1 | t))` and independent of `Y_t`.
DECISION: the estimate and error identities hold a.e.; `Y_t = (y(0), …, y(t))`. -/
private theorem time [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      condEst x y (t + 1) (t + 1) =ᵐ[volume]
        (fun ω => A *ᵥ condEst x y t (t + 1) ω + B *ᵥ u t) ∧
      condErrCov x y (t + 1) (t + 1) = A * condErrCov x y t (t + 1) * Aᵀ + W ∧
      (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) =ᵐ[volume]
        (fun ω => A *ᵥ (x t ω - condEst x y t (t + 1) ω) + w t ω) ∧
      HasLaw (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y (t + 1) (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) :=
  LinearSystems.kalman_time_update A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:thm:filter` In the linear Gauss–Markov model the estimates `x̂(t | t)`, `x̂(t+1 | t)` and
their error covariances are generated by the Kalman filter recursion (initialized at
`x̂(0 | -1) = μ₀`, `Σ(0 | -1) = Σ₀`; `M_t`, the innovation `e(t) = y(t) - Cx̂(t | t-1)`, the
measurement update and the time update). At every `t`, `x̂(t | t) = E[x(t) | Y_t]` and
`x̂(t+1 | t) = E[x(t+1) | Y_t]` are the minimum mean-square error estimates over all functions of
`Y_t`, and the conditional distributions are `𝒩(x̂(t | t), Σ(t | t))` and
`𝒩(x̂(t+1 | t), Σ(t+1 | t))`.
DECISION: the recursion is the `kfPred` / `kfFilt` run on the observed values (the
covariances do not depend on them); "generated by" is: the recursion's estimates equal the
conditional expectations a.e. and its covariances equal the error covariances; "over all
functions of `Y_t`" is over measurable `g` with `E‖x - g(Y_t)‖² < ∞`; the conditional distributions
are `condDistrib` given `Y_t = (y(0), …, y(t))`, with the recursion run on data extended by `0`
after `t` (it reads only `y(0), …, y(t)`). -/
private theorem filter [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let kf := kfFilt A B C W V u μ₀ S₀
    let ext : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
      fun t c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
    (∀ yv : ℕ → Fin p → ℝ, kp yv 0 = (μ₀, S₀)) ∧
    ∀ t : ℕ,
      (condEst x y t t =ᵐ[volume] fun ω => (kp (fun s => y s ω) t).1) ∧
      (∀ yv, (kp yv t).2 = condErrCov x y t t) ∧
      (condEst x y t (t + 1) =ᵐ[volume] fun ω => (kf (fun s => y s ω) t).1) ∧
      (∀ yv, (kf yv t).2 = condErrCov x y t (t + 1)) ∧
      (condEst x y (t + 1) (t + 1) =ᵐ[volume] fun ω => (kp (fun s => y s ω) (t + 1)).1) ∧
      (∀ yv, (kp yv (t + 1)).2 = condErrCov x y (t + 1) (t + 1)) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) →
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) ≤
          ∫ ω, (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ
          (x (t + 1) ω - g (fun i => y i ω))) →
        ∫ ω, (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ⬝ᵥ
            (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ≤
          ∫ ω, (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ (x (t + 1) ω - g (fun i => y i ω))) ∧
      condDistrib (x t) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kf (ext t c) t).1 (kf (ext t c) t).2) ∧
      condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kp (ext t c) (t + 1)).1 (kp (ext t c) (t + 1)).2) :=
  LinearSystems.kalman_filter A B C W V μ₀ S₀ u x₀ w v _hgm

/-- Helper (no book label, Ch. 25 scalar examples): the scalar filter Riccati map. -/
lemma kfRic_one_one (a c w v s : ℝ) :
    kfRic !![a] !![c] !![w] !![v] !![s] =
      !![a * s * a + w - a * s * c * (c * s * c + v)⁻¹ * c * s * a] := by
  simp only [kfRic, mul_one_one, add_one_one, sub_one_one, transpose_one_one, inv_one_one]

/-- Helper (no book label, Ch. 25 scalar examples): the scalar Kalman gain. -/
lemma kfGain_one_one (c v s : ℝ) :
    kfGain !![c] !![v] !![s] = !![s * c * (c * s * c + v)⁻¹] := by
  simp only [kfGain, mul_one_one, add_one_one, transpose_one_one, inv_one_one]

/-- `l25:pro:riccati` The prediction error covariances `Σ_t = Σ(t | t-1)` of the Kalman filter
satisfy `Σ_{t+1} = AΣ_tAᵀ + W - AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_tAᵀ` (`= Ric_f(Σ_t)`), with `Σ₀` the prior
covariance, and `Σ(t | t) = Σ_t - Σ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_t`.
DECISION: the covariances of the filter recursion `kfPred` / `kfFilt` (they equal the error
covariances by l25:thm:filter), for every data sequence; no hypotheses are needed for the
algebra. -/
private theorem riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (yv : ℕ → Fin p → ℝ) :
    let S := fun t => (kfPred A B C W V u μ₀ S₀ yv t).2
    S 0 = S₀ ∧
    (∀ t, S (t + 1) = A * S t * Aᵀ + W - A * S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t * Aᵀ) ∧
    (∀ t, S (t + 1) = kfRic A C W V (S t)) ∧ (∀ t, S t = (kfRic A C W V)^[t] S₀) ∧
    ∀ t, (kfFilt A B C W V u μ₀ S₀ yv t).2 = S t - S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t :=
  LinearSystems.kalman_riccati_recursion A B C W V u μ₀ S₀ yv

/-- `l25:lem:joseph` For every symmetric `Σ ≥ 0` and every `L ∈ ℝ^{n×p}`, with `Σ_e = CΣCᵀ + V`
and `L⋆ = AΣCᵀΣ_e⁻¹`: `𝒯_L(Σ) = Ric_f(Σ) + (L - L⋆)Σ_e(L - L⋆)ᵀ`. Consequently
`Ric_f(Σ) = 𝒯_{L⋆}(Σ) ≤ 𝒯_L(Σ)` for every `L`, with equality iff `L = L⋆`; and `Ric_f` is
monotone: `0 ≤ Σ ≤ Σ'` implies `Ric_f(Σ) ≤ Ric_f(Σ')`.
DECISION: `V = Vᵀ > 0` (the model's measurement noise covariance, needed for `Σ_e⁻¹`); `W` is
arbitrary (it cancels). -/
private theorem joseph (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosSemidef) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    (∀ L : Matrix (Fin n) (Fin p) ℝ,
      kfLyap A C W V L S = kfRic A C W V S + (L - Ls) * Se * (L - Ls)ᵀ) ∧
    kfRic A C W V S = kfLyap A C W V Ls S ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, (kfLyap A C W V L S - kfRic A C W V S).PosSemidef) ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, kfLyap A C W V L S = kfRic A C W V S ↔ L = Ls) ∧
    ∀ S' : Matrix (Fin n) (Fin n) ℝ, (S' - S).PosSemidef →
      (kfRic A C W V S' - kfRic A C W V S).PosSemidef :=
  LinearSystems.kfRic_joseph_form A C W V _hV S _hS

/-- Helper (no book label, Ch. 25 examples): entrywise difference of `2 × 2` matrices. -/
lemma sub_two_two (a b c d a' b' c' d' : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) - !![a', b'; c', d'] =
      !![a - a', b - b'; c - c', d - d'] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Helper (no book label, Ch. 25 examples): a Loewner-order certificate for symmetric `2 × 2`
matrices. -/
lemma psd_sub_two_two {a b c a' b' c' : ℝ} (h1 : 0 < a - a')
    (h2 : (b - b') ^ 2 ≤ (a - a') * (c - c')) :
    ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) - !![a', b'; b', c']).PosSemidef := by
  rw [sub_two_two]; exact posSemidef_two_two h1 h2

/-- `l25:pro:observer` The predictions of the Kalman filter satisfy
`x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L_t(y(t) - ŷ(t | t-1))`, `ŷ(t | t-1) = Cx̂(t | t-1)`, with
`L_t = AM_t = AΣ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`; the prediction error obeys
`x̃(t+1 | t) = (A - L_tC)x̃(t | t-1) + w(t) - L_tv(t)`, so `Σ(t+1 | t) = 𝒯_{L_t}(Σ(t | t-1))`.
DECISION: in the linear Gauss–Markov model; the predictions are the filter recursion `kfPred` on
the observed outputs (equal a.e. to `x̂(t | t-1)`, l25:thm:filter), so the error identity holds for
every outcome. -/
private theorem observer [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    ∀ t : ℕ,
      let Lt := A * kfGain C V (kp 0 t).2
      Lt = A * (kp 0 t).2 * Cᵀ * (C * (kp 0 t).2 * Cᵀ + V)⁻¹ ∧
      (∀ yv : ℕ → Fin p → ℝ, (kp yv (t + 1)).1 =
        A *ᵥ (kp yv t).1 + B *ᵥ u t + Lt *ᵥ (yv t - C *ᵥ (kp yv t).1)) ∧
      (∀ ω, x (t + 1) ω - (kp (fun s => y s ω) (t + 1)).1 =
        (A - Lt * C) *ᵥ (x t ω - (kp (fun s => y s ω) t).1) + w t ω - Lt *ᵥ v t ω) ∧
      (kp 0 (t + 1)).2 = kfLyap A C W V Lt (kp 0 t).2 :=
  LinearSystems.kalman_filter_observer_form A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:pro:innovations` The innovations `e(t) = y(t) - Cx̂(t | t-1)` satisfy, for every `t`:
(i) `e(t) ~ 𝒩(0, CΣ(t | t-1)Cᵀ + V)`, independent of `Y_{t-1}`; (ii) `e(0), …, e(t)` are
independent, and `Y_t` is an invertible affine function of `(e(0), …, e(t))`.
DECISION: in the linear Gauss–Markov model; `x̂(t | t-1)` is the filter prediction `kfPred` on the
observed outputs; `Y_{t-1} = (y(0), …, y(t-1))` (empty for `t = 0`); "invertible affine function"
is a Mathlib affine equivalence of `(ℝᵖ)^{t+1}`. -/
private theorem innovations [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    ∀ t : ℕ,
      IsGaussianVec (e t) 0 (C * (kp 0 t).2 * Cᵀ + V) ∧
      IndepFun (e t) (fun ω (i : Fin t) => y i ω) ∧
      iIndepFun (fun i : Fin (t + 1) => e i) ∧
      ∃ F : (Fin (t + 1) → Fin p → ℝ) ≃ᵃ[ℝ] (Fin (t + 1) → Fin p → ℝ),
        ∀ ω, (fun i : Fin (t + 1) => y i ω) = F (fun i => e i ω) :=
  LinearSystems.kalman_innovations A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:def:are` The algebraic Riccati equation of the filter for `(A, C, W, V)` is
`Σ = AΣAᵀ + W - AΣCᵀ(CΣCᵀ + V)⁻¹CΣAᵀ` in the unknown `Σ = Σᵀ ≥ 0`; a solution's gain is
`L = AΣCᵀ(CΣCᵀ + V)⁻¹`, its error matrix `A - LC`, and it is stabilizing if `A - LC` is Schur.
DECISION: the `IsFilterARESolution` / `IsStabilizingFilterARE`. -/
private theorem are_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsFilterARESolution A C W V S ↔ S.PosSemidef ∧
      S = A * S * Aᵀ + W - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C * S * Aᵀ) ∧
    (IsStabilizingFilterARE A C W V S ↔ IsFilterARESolution A C W V S ∧
      IsSchur (A - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C)) :=
  LinearSystems.isFilterARESolution_spec A C W V S

/-- `l25:thm:steady` Let `W = GGᵀ`, `(A, C)` detectable and `(A, G)` stabilizable. Then (i) the
Riccati iterates from `Σ₀ = 0` satisfy `0 = Σ(0 | -1) ≤ Σ(1 | 0) ≤ Σ(2 | 1) ≤ ⋯` and converge to a
matrix `Σ̂ = Σ̂ᵀ ≥ 0` solving the algebraic Riccati equation; (ii) `Σ̂` is stabilizing:
`A - LC` is Schur, `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`; (iii) `Σ̂` is the only positive semidefinite solution,
and the only stabilizing solution; (iv) `Σ̂ > 0` iff `(A, G)` is controllable; (v) the iterates
from any `Σ₀ ≥ 0` converge to `Σ̂`.
DECISION: `V = Vᵀ > 0` (the model); detectability / stabilizability are the approved discrete-time
`IsDetectableDT` / `IsStabilizableDT`; "only stabilizing solution" is among the solutions of
l25:def:are (which are `≥ 0` by definition); controllable is `∃ N, ControllableIn A G N`. -/
private theorem steady {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) :
    let W := G * Gᵀ
    let Ric := fun (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) => (kfRic A C W V)^[t] S₀
    (∀ t, (Ric 0 (t + 1) - Ric 0 t).PosSemidef) ∧
    ∃ Sh : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (Ric 0) atTop (𝓝 Sh) ∧ IsFilterARESolution A C W V Sh ∧
      IsSchur (A - A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * C) ∧
      IsStabilizingFilterARE A C W V Sh ∧
      (∀ S, IsFilterARESolution A C W V S → S = Sh) ∧
      (∀ S, IsStabilizingFilterARE A C W V S → S = Sh) ∧
      (Sh.PosDef ↔ ∃ N, ControllableIn A G N) ∧
      ∀ S₀ : Matrix (Fin n) (Fin n) ℝ, S₀.PosSemidef → Tendsto (Ric S₀) atTop (𝓝 Sh) :=
  LinearSystems.kalman_steady_state A C G V _hV _hdet _hstab

/-- `l25:pro:ssfilter` Under the hypotheses of l25:thm:steady, the steady-state Kalman filter is
the time-invariant observer `x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L(y(t) - Cx̂(t | t-1))` with
`L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. Whatever `x̂(0 | -1)` and `Σ₀`, its error obeys
`x̃(t+1 | t) = (A - LC)x̃(t | t-1) + w(t) - Lv(t)`, a stable linear system driven by the white noise
`w(t) - Lv(t)` of covariance `W + LVLᵀ`; its covariance converges to `Σ̂`, the unique solution of
`Σ̂ = (A - LC)Σ̂(A - LC)ᵀ + W + LVLᵀ`. The error covariance of the optimal filter converges to the
same `Σ̂`, and the difference of the two tends to zero.
DECISION: in the linear Gauss–Markov model with `W = GGᵀ`; `Σ̂` is given as the positive
semidefinite solution of the ARE (unique, l25:thm:steady (iii)); the initial estimate is any
deterministic `ξ` and `Σ₀` is any initial covariance of the model; the observer runs on the
observed outputs (`observerPred`); "white" is: mutually independent; "its covariance" is the error
second-moment matrix `E[x̃x̃ᵀ]` (the error covariance of l25:def:hat); the optimal filter's error
covariance is `Σ(t | t-1)` (`condErrCov`). -/
private theorem ssfilter [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (ξ : Fin n → ℝ) :
    let W := G * Gᵀ
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    (∀ t ω, err (t + 1) ω = (A - L * C) *ᵥ err t ω + w t ω - L *ᵥ v t ω) ∧
    IsSchur (A - L * C) ∧
    (∀ t, covMat (fun ω => w t ω - L *ᵥ v t ω) = W + L * V * Lᵀ) ∧
    iIndepFun (fun t ω => w t ω - L *ᵥ v t ω) ∧
    Tendsto (fun t => secondMomentMat (err t)) atTop (𝓝 Sh) ∧
    Sh = (A - L * C) * Sh * (A - L * C)ᵀ + W + L * V * Lᵀ ∧
    (∀ S, S = (A - L * C) * S * (A - L * C)ᵀ + W + L * V * Lᵀ → S = Sh) ∧
    Tendsto (fun t => condErrCov x y t t) atTop (𝓝 Sh) ∧
    Tendsto (fun t => secondMomentMat (err t) - condErrCov x y t t) atTop (𝓝 0) :=
  LinearSystems.steadyState_filter_error A B C G V _hdet _hstab Sh _hSh μ₀ S₀ u x₀ w v _hgm ξ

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
open ProbabilityTheory

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 25 results, one theorem per part (linear systems driven by random
inputs, the linear Gauss–Markov model)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Proposition 25.1 (`stochSystem_random_input_moments`, wrapped by `random`),
Corollary 25.1 (`stochSystem_uncorrelated_input_moments`, wrapped by `uncorrelated`),
Definition 25.1 (`isGaussMarkov_spec`, wrapped by `model_spec`), Proposition 25.2
(`gaussMarkov_jointly_gaussian`, wrapped by `properties`; parts (iii) and (iv) are projected
from George's helpers `gm_indep_noise` and `gm_markov`, which state them with fewer parameters)
and Proposition 25.3 (`gaussMarkov_state_moments`, wrapped by `moments`).

Not restated here. Of Definition 25.1: the characterization of `IsGaussMarkov` is its
definition, `x(0) = x₀` is the definition of `gmState` (`stochTraj` from time `0`), and
`y(t) = Cx(t) + v(t)` is the definition of `gmOutput`; the recursion
`x(t+1) = Ax(t) + Bu(t) + w(t)` is George's helper `gmState_succ`, which carries its own
blueprint node. Of Proposition 25.2: "`x(t)` is a function of `x(0)` and `W_{t-1}`" is George's
helper `gmState_eq_comp` (no probability hypothesis at all), and "the measurement noise sequence
is independent of the state sequence" is George's helper `gm_indep_v_x` (no output matrix):
both carry their own blueprint nodes.

The existence and uniqueness of the steady-state covariance (Corollary 25.1 and
Proposition 25.3) are the Stein results of Proposition 23.7 at the forcing `BΣ_uBᵀ`,
respectively `W`; they are kept because ControlLib's Stein lemma needs positive definite forcing,
while these forcings are only positive semidefinite.

Parts that never use the output matrix `C` drop it (George's bundles are applied at `C = 0`).

Conventions: `Ω` carries a probability measure (`volume`); random vectors are maps `Ω → ℝⁿ`;
`μ_x`, `Σ_x`, `Σ_xu` are `meanVec x`, `covMat x`, `crossCovMat x u`; the linear Gauss–Markov
model is `IsGaussMarkov W V μ₀ S₀ x₀ w v` with states `x = gmState A B u x₀ w` and outputs
`y = gmOutput C x v`, the input `u : ℕ → ℝᵐ` being deterministic; `X_t = (x(0), …, x(t))`,
`Y_t = (y(0), …, y(t))`. -/

/-! ### Linear systems driven by random inputs (Proposition 25.1, Corollary 25.1) -/

-- Propagation of the mean with a random input
/-- For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and random inputs `u(t)`, all with finite
second moments, the means satisfy `μ_x(t+1) = Aμ_x(t) + Bμ_u(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.1. -/
@[blueprint "thm:stochSystem-meanVec-succ"
  (title := "Propagation of the mean with a random input")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$ ($t \in \mathbb{N}$) be random vectors with
    $x(t+1)(\omega) = Ax(t)(\omega) + Bu(t)(\omega)$ for every $t$ and every
    $\omega \in \Omega$, where $x(0)$ and every $u(t)$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}). Then for every $t$, with $\mu_x(t)$ and $\mu_u(t)$ the
    means of $x(t)$ and $u(t)$ (\cref{def:meanVec}),
    \[
    \mu_x(t+1) = A\mu_x(t) + B\mu_u(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.1.
  -/)
  (proof := /-- By induction every $x(t)$ has finite second moments: affine images and sums of
    vectors with finite second moments have them. Taking expectations in
    $x(t+1) = Ax(t) + Bu(t)$ and using linearity of the expectation gives the identity. -/)]
theorem stochSystem_meanVec_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t)) (t : ℕ) :
    meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ meanVec (u t) :=
  (stochSystem_random_input_moments A B x u hx hx₀ hu t).1

-- Propagation of the covariance with a random input
/-- For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and random inputs `u(t)`, all with finite
second moments, the covariances satisfy
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ + AΣ_{xu}(t)Bᵀ + BΣ_{ux}(t)Aᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.1. -/
@[blueprint "thm:stochSystem-covMat-succ"
  (title := "Propagation of the covariance with a random input")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$ ($t \in \mathbb{N}$) be random vectors with
    $x(t+1)(\omega) = Ax(t)(\omega) + Bu(t)(\omega)$ for every $t$ and every
    $\omega \in \Omega$, where $x(0)$ and every $u(t)$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}). Then for every $t$, with $\Sigma_x(t)$, $\Sigma_u(t)$
    the covariances (\cref{def:covMat}) and $\Sigma_{xu}(t)$, $\Sigma_{ux}(t)$ the
    cross-covariances (\cref{def:crossCovMat}) of $x(t)$ and $u(t)$,
    \[
    \Sigma_x(t+1) = A\Sigma_x(t)A^{\mathsf{T}} + B\Sigma_u(t)B^{\mathsf{T}}
    + A\Sigma_{xu}(t)B^{\mathsf{T}} + B\Sigma_{ux}(t)A^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.1.
  -/)
  (proof := /-- Every $x(t)$ has finite second moments, by induction. The covariance of the sum
    $Ax(t) + Bu(t)$ is the sum of the covariances of $Ax(t)$ and $Bu(t)$ plus their two
    cross-covariances. A matrix image transforms covariances and cross-covariances by
    $\Sigma_{Fy,Gz} = F\Sigma_{yz}G^{\mathsf{T}}$, which gives the four terms. -/)]
theorem stochSystem_covMat_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t)) (t : ℕ) :
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ +
      A * crossCovMat (x t) (u t) * Bᵀ + B * crossCovMat (u t) (x t) * Aᵀ :=
  (stochSystem_random_input_moments A B x u hx hx₀ hu t).2

-- Propagation of the covariance with an uncorrelated input
/-- For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and random inputs `u(t)`, all with finite
second moments, if `Σ_{xu}(t) = 0` for every `t`, then `Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.1. -/
@[blueprint "thm:stochSystem-covMat-succ-of-uncorrelated"
  (title := "Propagation of the covariance with an uncorrelated input")
  (latexEnv := "corollary")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$ ($t \in \mathbb{N}$) be random vectors with
    $x(t+1)(\omega) = Ax(t)(\omega) + Bu(t)(\omega)$ for every $t$ and every
    $\omega \in \Omega$, where $x(0)$ and every $u(t)$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}). If $\Sigma_{xu}(t) = 0$ for every $t$
    (\cref{def:crossCovMat}), then for every $t$, with $\Sigma_x(t)$, $\Sigma_u(t)$ the
    covariances (\cref{def:covMat}),
    \[
    \Sigma_x(t+1) = A\Sigma_x(t)A^{\mathsf{T}} + B\Sigma_u(t)B^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.1.
  -/)
  (proof := /-- This is \cref{thm:stochSystem-covMat-succ} with the cross terms removed:
    $\Sigma_{xu}(t) = 0$ by hypothesis and $\Sigma_{ux}(t) = \Sigma_{xu}(t)^{\mathsf{T}} = 0$. -/)]
theorem stochSystem_covMat_succ_of_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t))
    (hxu : ∀ t, crossCovMat (x t) (u t) = 0) (t : ℕ) :
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ :=
  (stochSystem_uncorrelated_input_moments A B x u hx hx₀ hu hxu).1 t

-- The steady-state covariance with an uncorrelated input exists and is unique
/-- For `x(t+1) = Ax(t) + Bu(t)` as above, with `Σ_{xu}(t) = 0` for every `t`, a constant input
covariance `Σ_u(t) = Σ_u` and `A` Schur, the Stein equation `Σ = AΣAᵀ + BΣ_uBᵀ` has exactly one
solution. This is the Stein result of Proposition 23.7 at the positive semidefinite forcing
`BΣ_uBᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.1. -/
@[blueprint "thm:stochSystem-existsUnique-stein-of-uncorrelated"
  (title := "The steady-state covariance with an uncorrelated input is unique")
  (latexEnv := "corollary")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$ ($t \in \mathbb{N}$) be random vectors with
    $x(t+1)(\omega) = Ax(t)(\omega) + Bu(t)(\omega)$ for every $t$ and every
    $\omega \in \Omega$, where $x(0)$ and every $u(t)$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}), and $\Sigma_{xu}(t) = 0$ for every $t$
    (\cref{def:crossCovMat}). Let $\Sigma_u \in \mathbb{R}^{m\times m}$ with
    $\Sigma_u(t) = \Sigma_u$ for every $t$ (\cref{def:covMat}), and let $A$ be Schur
    (\cref{def:stability-isSchur}). Then there is exactly one $\Sigma \in \mathbb{R}^{n\times n}$
    with
    \[
    \Sigma = A\Sigma A^{\mathsf{T}} + B\Sigma_uB^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.1.
  -/)
  (proof := /-- $\Sigma_u = \Sigma_u(0)$ is a covariance, hence positive semidefinite, and so is
    its congruence $B\Sigma_uB^{\mathsf{T}}$. For $A$ Schur and positive semidefinite forcing
    the Stein equation has exactly one solution, the convergent series
    $\sum_{j\ge0}A^jB\Sigma_uB^{\mathsf{T}}(A^{\mathsf{T}})^j$ (Proposition~23.7). -/)]
theorem stochSystem_existsUnique_stein_of_uncorrelated
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t))
    (hxu : ∀ t, crossCovMat (x t) (u t) = 0) (Su : Matrix (Fin m) (Fin m) ℝ)
    (hSu : ∀ t, covMat (u t) = Su) (hA : IsSchur A) :
    ∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ :=
  ((stochSystem_uncorrelated_input_moments A B x u hx hx₀ hu hxu).2 Su hSu hA).1

-- The covariance with an uncorrelated input converges
/-- For `x(t+1) = Ax(t) + Bu(t)` as above, with `Σ_{xu}(t) = 0` for every `t`, a constant input
covariance `Σ_u(t) = Σ_u` and `A` Schur, the covariances `Σ_x(t)` converge to every solution of
the Stein equation `Σ = AΣAᵀ + BΣ_uBᵀ` (there is exactly one), whatever `Σ_x(0)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.1. -/
@[blueprint "thm:stochSystem-tendsto-covMat-of-uncorrelated"
  (title := "The covariance with an uncorrelated input converges")
  (latexEnv := "corollary")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(t) : \Omega \to \mathbb{R}^n$ and
    $u(t) : \Omega \to \mathbb{R}^m$ ($t \in \mathbb{N}$) be random vectors with
    $x(t+1)(\omega) = Ax(t)(\omega) + Bu(t)(\omega)$ for every $t$ and every
    $\omega \in \Omega$, where $x(0)$ and every $u(t)$ have finite second moments
    (\cref{def:hasFiniteSecondMoments}), and $\Sigma_{xu}(t) = 0$ for every $t$
    (\cref{def:crossCovMat}). Let $\Sigma_u \in \mathbb{R}^{m\times m}$ with
    $\Sigma_u(t) = \Sigma_u$ for every $t$ (\cref{def:covMat}), and let $A$ be Schur
    (\cref{def:stability-isSchur}). If $\Sigma \in \mathbb{R}^{n\times n}$ satisfies
    $\Sigma = A\Sigma A^{\mathsf{T}} + B\Sigma_uB^{\mathsf{T}}$, then
    \[
    \Sigma_x(t) \to \Sigma \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.1.
  -/)
  (proof := /-- By \cref{thm:stochSystem-covMat-succ-of-uncorrelated} and the Stein equation,
    $D(t) = \Sigma_x(t) - \Sigma$ satisfies $D(t+1) = AD(t)A^{\mathsf{T}}$, so
    $D(t) = A^tD(0)(A^{\mathsf{T}})^t$. Since $A$ is Schur, $A^tD(0)(A^{\mathsf{T}})^t \to 0$. -/)]
theorem stochSystem_tendsto_covMat_of_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (hx₀ : HasFiniteSecondMoments (x 0)) (hu : ∀ t, HasFiniteSecondMoments (u t))
    (hxu : ∀ t, crossCovMat (x t) (u t) = 0) (Su : Matrix (Fin m) (Fin m) ℝ)
    (hSu : ∀ t, covMat (u t) = Su) (hA : IsSchur A) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S = A * S * Aᵀ + B * Su * Bᵀ) :
    Tendsto (fun t => covMat (x t)) atTop (𝓝 S) :=
  ((stochSystem_uncorrelated_input_moments A B x u hx hx₀ hu hxu).2 Su hSu hA).2 S hS

/-! ### The linear Gauss–Markov model (Definition 25.1) -/

-- The process noise covariance of a Gauss–Markov model is positive semidefinite
/-- In a linear Gauss–Markov model (`IsGaussMarkov W V μ₀ Σ₀ x₀ w v`) the process noise
covariance satisfies `W = Wᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "thm:isGaussMarkov-processNoiseCov-posSemidef"
  (title := "The process noise covariance is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a measure space, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Then $W = W^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)
  (proof := /-- The model makes $w(0) \sim \mathcal{N}(0, W)$ in the extended sense
    (\cref{def:isGaussianVecPSD}), which requires $W = W^{\mathsf{T}} \ge 0$. -/)]
theorem IsGaussMarkov.processNoiseCov_posSemidef {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin p) (Fin p) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ}
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) : W.PosSemidef :=
  ((isGaussMarkov_spec (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 0) ℝ)
    (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ (fun _ => 0) x₀ w v).2.2.2.2 hgm).1

-- The initial covariance of a Gauss–Markov model is positive semidefinite
/-- In a linear Gauss–Markov model (`IsGaussMarkov W V μ₀ Σ₀ x₀ w v`) the initial state
covariance satisfies `Σ₀ = Σ₀ᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.1. -/
@[blueprint "thm:isGaussMarkov-initialCov-posSemidef"
  (title := "The initial covariance is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a measure space, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Then
    $\Sigma_0 = \Sigma_0^{\mathsf{T}} \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.1.
  -/)
  (proof := /-- The model makes $x(0) \sim \mathcal{N}(\mu_0, \Sigma_0)$ in the extended sense
    (\cref{def:isGaussianVecPSD}), which requires $\Sigma_0 = \Sigma_0^{\mathsf{T}} \ge 0$. -/)]
theorem IsGaussMarkov.initialCov_posSemidef {W : Matrix (Fin n) (Fin n) ℝ}
    {V : Matrix (Fin p) (Fin p) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {v : ℕ → Ω → Fin p → ℝ}
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) : S₀.PosSemidef :=
  ((isGaussMarkov_spec (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 0) ℝ)
    (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ (fun _ => 0) x₀ w v).2.2.2.2 hgm).2

/-! ### Properties of the model (Proposition 25.2) -/

-- Finite collections of states, outputs and noises are jointly Gaussian
/-- In the linear Gauss–Markov model, every finite collection of states `x(t)`, outputs `y(t)`,
process noises `w(t)` and measurement noises `v(t)` (any finite lists of times, repetitions
allowed), stacked into one vector, is jointly Gaussian, possibly degenerate: `∃ μ Σ`,
`IsGaussianVecPSD`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-isGaussianVecPSD-stack"
  (title := "Finite collections in the model are jointly Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). Then for
    all $a, b, c, d \in \mathbb{N}$ and all times $r_1, \dots, r_a$, $s_1, \dots, s_b$,
    $k_1, \dots, k_c$, $l_1, \dots, l_d$ (repetitions allowed) the stacked vector
    \[
    \bigl(x(r_1), \dots, x(r_a),\ y(s_1), \dots, y(s_b),\ w(k_1), \dots, w(k_c),\
    v(l_1), \dots, v(l_d)\bigr)
    \]
    is Gaussian in the extended sense: it is $\mathcal{N}(\mu, \Sigma)$ for some $\mu$ and
    $\Sigma$ (\cref{def:isGaussianVecPSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- By induction, $x(t+1) = Ax(t) + Bu(t) + w(t)$ is an affine function of
    $x(0), w(0), \dots, w(t)$, and $y(t) = Cx(t) + v(t)$ is affine in the same variables and
    $v(t)$. With $N$ the sum of all the times that occur, the stacked vector is therefore an
    affine image of the finitely many independent vectors
    $x(0), w(0), \dots, w(N), v(0), \dots, v(N)$. Each of these is Gaussian in the extended
    sense, $z_i = \mu_i + G_i\eta_i$ with $\eta_i$ standard; the $\eta_i$ can be chosen as
    functions of the $z_i$, so they are independent and the stacked $\eta$ is standard. The
    stacked vector is $\mu + G\eta$ with $G$ block diagonal, hence Gaussian in the extended
    sense. -/)]
theorem gaussMarkov_isGaussianVecPSD_stack [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ (a b c d : ℕ) (ta : Fin a → ℕ) (tb : Fin b → ℕ) (tc : Fin c → ℕ) (td : Fin d → ℕ),
      ∃ μ S, IsGaussianVecPSD (fun ω =>
        Sum.elim (Sum.elim (fun ij : Fin a × Fin n => x (ta ij.1) ω ij.2)
            (fun ij : Fin b × Fin p => y (tb ij.1) ω ij.2))
          (Sum.elim (fun ij : Fin c × Fin n => w (tc ij.1) ω ij.2)
            (fun ij : Fin d × Fin p => v (td ij.1) ω ij.2))) μ S :=
  (gaussMarkov_jointly_gaussian A B C W V μ₀ S₀ u x₀ w v hgm).2.1

-- The process noise is independent of the past states and outputs
/-- In the linear Gauss–Markov model, `w(t)` is independent of `(X_t, Y_t)`, the states and
outputs up to time `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-indepFun-processNoise-past"
  (title := "The process noise is independent of the past")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). Then for
    every $t$, $w(t)$ is independent of the pair
    \[
    (X_t, Y_t), \qquad X_t = \bigl(x(0), \dots, x(t)\bigr), \quad
    Y_t = \bigl(y(0), \dots, y(t)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $(X_t, Y_t)$ is a measurable function of $x(0), w(0), \dots, w(t-1)$ and
    $v(0), \dots, v(t)$, a subfamily of the independent family of the model that excludes
    $w(t)$. Functions of disjoint subfamilies of an independent family are independent. -/)]
theorem gaussMarkov_indepFun_processNoise_past [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    IndepFun (w t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω)) :=
  (gm_indep_noise A B C W V μ₀ S₀ u x₀ w v hgm t).1

-- The measurement noise is independent of the past states and outputs
/-- In the linear Gauss–Markov model, `v(t)` is independent of `(X_t, Y_{t-1})`, the states up
to time `t` and the outputs up to time `t - 1`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-indepFun-measNoise-past"
  (title := "The measurement noise is independent of the past")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). Then for
    every $t$, $v(t)$ is independent of the pair
    \[
    (X_t, Y_{t-1}), \qquad X_t = \bigl(x(0), \dots, x(t)\bigr), \quad
    Y_{t-1} = \bigl(y(0), \dots, y(t-1)\bigr)
    \]
    ($Y_{-1}$ is empty).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $(X_t, Y_{t-1})$ is a measurable function of $x(0), w(0), \dots, w(t-1)$ and
    $v(0), \dots, v(t-1)$, a subfamily of the independent family of the model that excludes
    $v(t)$. Functions of disjoint subfamilies of an independent family are independent. -/)]
theorem gaussMarkov_indepFun_measNoise_past [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    IndepFun (v t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω)) :=
  (gm_indep_noise A B C W V μ₀ S₀ u x₀ w v hgm t).2

-- Markov property: the conditional law of the next state given the current state
/-- In the linear Gauss–Markov model, conditionally on `x(t)`, the next state is
`x(t+1) ~ 𝒩(Ax(t) + Bu(t), W)`: Mathlib's `condDistrib` of `x(t+1)` given `x(t)` equals the
Gaussian kernel `z ↦ 𝒩(Az + Bu(t), W)` almost everywhere for the law of `x(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-condDistrib-state"
  (title := "Markov property: the law of the next state given the current one")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then for every $t$ the
    conditional distribution of $x(t+1)$ given $x(t)$ is
    \[
    \mathcal{N}\bigl(Az + Bu(t), W\bigr) \qquad \text{at } x(t) = z,
    \]
    for almost every $z$ with respect to the law of $x(t)$ (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $x(t+1) = (Ax(t) + Bu(t)) + w(t)$, where $w(t)$ is independent of $x(t)$
    (\cref{thm:gaussMarkov-indepFun-processNoise-past}) and has law $\mathcal{N}(0, W)$. Given
    $x(t) = z$, the first summand is the known vector $Az + Bu(t)$ and the conditional law of
    $w(t)$ is its unconditional one, so the conditional law of $x(t+1)$ is the translate
    $\mathcal{N}(Az + Bu(t), W)$. -/)]
theorem gaussMarkov_condDistrib_state [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    condDistrib (x (t + 1)) (x t) volume
      =ᵐ[volume.map (x t)] fun z => gaussianMeasurePSD (A *ᵥ z + B *ᵥ u t) W :=
  (gm_markov A B W V μ₀ S₀ u x₀ w v hgm t).1

-- Markov property: the conditional law of the next state given the past states
/-- In the linear Gauss–Markov model, conditionally on `X_t = (x(0), …, x(t))`, the next state
is `x(t+1) ~ 𝒩(Ax(t) + Bu(t), W)`, whatever `x(0), …, x(t-1)`: Mathlib's `condDistrib` of
`x(t+1)` given `X_t` equals the Gaussian kernel `X ↦ 𝒩(AX_t + Bu(t), W)` almost everywhere for
the law of `X_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-condDistrib-states"
  (title := "Markov property: the law of the next state given the past")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then for every $t$ the
    conditional distribution of $x(t+1)$ given $X_t = (x(0), \dots, x(t))$ is
    \[
    \mathcal{N}\bigl(Az_t + Bu(t), W\bigr) \qquad \text{at } X_t = (z_0, \dots, z_t),
    \]
    for almost every $(z_0, \dots, z_t)$ with respect to the law of $X_t$
    (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $x(t+1) = (Ax(t) + Bu(t)) + w(t)$, where $Ax(t) + Bu(t)$ is a function of $X_t$
    and $w(t)$ is independent of $X_t$ (\cref{thm:gaussMarkov-indepFun-processNoise-past}) with
    law $\mathcal{N}(0, W)$. Given $X_t = (z_0, \dots, z_t)$, the conditional law of $w(t)$ is
    its unconditional one, so the conditional law of $x(t+1)$ is the translate
    $\mathcal{N}(Az_t + Bu(t), W)$. -/)]
theorem gaussMarkov_condDistrib_states [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => x i ω) volume
      =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => x i ω)]
        fun X => gaussianMeasurePSD (A *ᵥ X (Fin.last t) + B *ᵥ u t) W :=
  (gm_markov A B W V μ₀ S₀ u x₀ w v hgm t).2.1

-- Markov property: the conditional mean of the next state given the past states
/-- In the linear Gauss–Markov model, `E[x(t+1) | x(0), …, x(t)] = Ax(t) + Bu(t)` almost
surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-condExp-states"
  (title := "Markov property: the conditional mean given the past")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then for every $t$,
    almost surely,
    \[
    \mathbb{E}\bigl[x(t+1) \bigm| x(0), \dots, x(t)\bigr] = Ax(t) + Bu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $x(t+1) = (Ax(t) + Bu(t)) + w(t)$. The first summand is measurable with respect
    to $x(0), \dots, x(t)$, so it is its own conditional expectation; $w(t)$ is integrable,
    independent of $x(0), \dots, x(t)$ (\cref{thm:gaussMarkov-indepFun-processNoise-past}) and
    has mean $0$, so its conditional expectation is $0$. -/)]
theorem gaussMarkov_condExp_states [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    volume[x (t + 1) | MeasurableSpace.comap (fun ω (i : Fin (t + 1)) => x i ω) inferInstance]
      =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t :=
  (gm_markov A B W V μ₀ S₀ u x₀ w v hgm t).2.2.1

-- Markov property: the conditional mean of the next state given the current state
/-- In the linear Gauss–Markov model, `E[x(t+1) | x(t)] = Ax(t) + Bu(t)` almost surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.2. -/
@[blueprint "thm:gaussMarkov-condExp-state"
  (title := "Markov property: the conditional mean given the current state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then for every $t$,
    almost surely,
    \[
    \mathbb{E}\bigl[x(t+1) \bigm| x(t)\bigr] = Ax(t) + Bu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.2.
  -/)
  (proof := /-- $x(t+1) = (Ax(t) + Bu(t)) + w(t)$. The first summand is a function of $x(t)$, so
    it is its own conditional expectation; $w(t)$ is integrable, independent of $x(t)$
    (\cref{thm:gaussMarkov-indepFun-processNoise-past}) and has mean $0$, so its conditional
    expectation is $0$. -/)]
theorem gaussMarkov_condExp_state [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    volume[x (t + 1) | MeasurableSpace.comap (x t) inferInstance]
      =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t :=
  (gm_markov A B W V μ₀ S₀ u x₀ w v hgm t).2.2.2

/-! ### Mean and covariance of the state (Proposition 25.3) -/

-- The state is Gaussian with its own mean and covariance
/-- In the linear Gauss–Markov model, every state is `x(t) ~ 𝒩(μ_x(t), Σ_x(t))` (possibly
degenerate, `IsGaussianVecPSD`), with `μ_x(t)`, `Σ_x(t)` its mean and covariance.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-isGaussianVecPSD-state"
  (title := "The state is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then for every $t$,
    \[
    x(t) \sim \mathcal{N}\bigl(\mu_x(t), \Sigma_x(t)\bigr)
    \]
    in the extended sense (\cref{def:isGaussianVecPSD}), where $\mu_x(t)$ is the mean
    (\cref{def:meanVec}) and $\Sigma_x(t)$ the covariance (\cref{def:covMat}) of $x(t)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $x(t)$ is an affine image of the independent vectors
    $x(0), w(0), \dots, w(t-1)$, each Gaussian in the extended sense, so it is Gaussian in the
    extended sense (\cref{thm:gaussMarkov-isGaussianVecPSD-stack}). A vector
    $\mathcal{N}(\mu, \Sigma)$ in the extended sense has finite second moments, mean $\mu$ and
    covariance $\Sigma$, so its parameters are $\mu_x(t)$ and $\Sigma_x(t)$. -/)]
theorem gaussMarkov_isGaussianVecPSD_state [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    IsGaussianVecPSD (x t) (meanVec (x t)) (covMat (x t)) :=
  (gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v hgm).1 t

-- Propagation of the mean in the Gauss–Markov model
/-- In the linear Gauss–Markov model, the means of the states satisfy
`μ_x(t+1) = Aμ_x(t) + Bu(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-meanVec-succ"
  (title := "Propagation of the mean of the state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input, $x(t)$ the states (\cref{def:gmState}) and $\mu_x(t)$ the mean of
    $x(t)$ (\cref{def:meanVec}). Then for every $t$,
    \[
    \mu_x(t+1) = A\mu_x(t) + Bu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- Every $x(t)$ has finite second moments. Taking expectations in
    $x(t+1) = (Ax(t) + Bu(t)) + w(t)$, with $w(t)$ of mean $0$, gives the identity by linearity
    of the expectation. -/)]
theorem gaussMarkov_meanVec_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t :=
  (gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v hgm).2.1 t

-- Propagation of the covariance in the Gauss–Markov model
/-- In the linear Gauss–Markov model, the covariances of the states satisfy the Lyapunov
recursion `Σ_x(t+1) = AΣ_x(t)Aᵀ + W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-covMat-succ"
  (title := "Propagation of the covariance of the state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input, $x(t)$ the states (\cref{def:gmState}) and $\Sigma_x(t)$ the
    covariance of $x(t)$ (\cref{def:covMat}). Then for every $t$,
    \[
    \Sigma_x(t+1) = A\Sigma_x(t)A^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $x(t)$ is independent of $w(t)$ (\cref{thm:gaussMarkov-indepFun-processNoise-past}),
    so $Ax(t) + Bu(t)$ and $w(t)$ are uncorrelated. The covariance of their sum $x(t+1)$ is the
    sum of their covariances, $A\Sigma_x(t)A^{\mathsf{T}}$ (the deterministic shift $Bu(t)$ does
    not change it) and $W$. -/)]
theorem gaussMarkov_covMat_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W :=
  (gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v hgm).2.2.1 t

-- The initial mean of the Gauss–Markov model
/-- In the linear Gauss–Markov model, the initial state has mean `μ_x(0) = μ₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-meanVec-zero"
  (title := "The initial mean of the state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then the mean of $x(0)$
    (\cref{def:meanVec}) is
    \[
    \mu_x(0) = \mu_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $x(0) \sim \mathcal{N}(\mu_0, \Sigma_0)$ in the extended sense, so
    $x(0) = \mu_0 + G\eta$ with $\eta$ standard; its mean is $\mu_0 + G \cdot 0 = \mu_0$. -/)]
theorem gaussMarkov_meanVec_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    meanVec (gmState A B u x₀ w 0) = μ₀ :=
  (gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v hgm).2.2.2.1

-- The initial covariance of the Gauss–Markov model
/-- In the linear Gauss–Markov model, the initial state has covariance `Σ_x(0) = Σ₀`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-covMat-zero"
  (title := "The initial covariance of the state")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input and $x(t)$ the states (\cref{def:gmState}). Then the covariance of
    $x(0)$ (\cref{def:covMat}) is
    \[
    \Sigma_x(0) = \Sigma_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $x(0) \sim \mathcal{N}(\mu_0, \Sigma_0)$ in the extended sense, so
    $x(0) = \mu_0 + G\eta$ with $\eta$ standard and $GG^{\mathsf{T}} = \Sigma_0$; its covariance
    is $G I G^{\mathsf{T}} = \Sigma_0$. -/)]
theorem gaussMarkov_covMat_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    covMat (gmState A B u x₀ w 0) = S₀ :=
  (gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v hgm).2.2.2.2.1

-- The output is Gaussian
/-- In the linear Gauss–Markov model, every output is `y(t) ~ 𝒩(Cμ_x(t), CΣ_x(t)Cᵀ + V)`, a
nondegenerate Gaussian (`IsGaussianVec`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-isGaussianVec-output"
  (title := "The output is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}), $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}), and
    $\mu_x(t)$, $\Sigma_x(t)$ the mean (\cref{def:meanVec}) and covariance (\cref{def:covMat})
    of $x(t)$. Then for every $t$,
    \[
    y(t) \sim \mathcal{N}\bigl(C\mu_x(t), C\Sigma_x(t)C^{\mathsf{T}} + V\bigr)
    \]
    (\cref{def:isGaussianVec}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $v(t)$ is independent of $x(t)$, so $Cx(t)$ and $v(t)$ are uncorrelated: the
    mean of $y(t)$ is $C\mu_x(t)$ and its covariance $C\Sigma_x(t)C^{\mathsf{T}} + V$. As an
    affine image of independent Gaussian vectors, $y(t)$ is Gaussian in the extended sense
    (\cref{thm:gaussMarkov-isGaussianVecPSD-stack}) with these parameters. Since $V > 0$, the
    covariance $C\Sigma_x(t)C^{\mathsf{T}} + V$ is symmetric positive definite, so $y(t)$ is a
    Gaussian vector with a density. -/)]
theorem gaussMarkov_isGaussianVec_output [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    IsGaussianVec (y t) (C *ᵥ meanVec (x t)) (C * covMat (x t) * Cᵀ + V) :=
  (gaussMarkov_state_moments A B C W V μ₀ S₀ u x₀ w v hgm).2.2.2.2.2.1 t

-- The steady-state covariance of the Gauss–Markov model exists and is unique
/-- In the linear Gauss–Markov model with `A` Schur, the Stein equation `Σ = AΣAᵀ + W` has
exactly one solution. This is the Stein result of Proposition 23.7 at the positive semidefinite
forcing `W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-existsUnique-stein"
  (title := "The steady-state covariance of the state is unique")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}), and let $u : \mathbb{N} \to
    \mathbb{R}^m$ be a deterministic input. If $A$ is Schur (\cref{def:stability-isSchur}), then
    there is exactly one $\Sigma \in \mathbb{R}^{n\times n}$ with
    \[
    \Sigma = A\Sigma A^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- $W$ is positive semidefinite
    (\cref{thm:isGaussMarkov-processNoiseCov-posSemidef}). For $A$ Schur and positive
    semidefinite forcing the Stein equation has exactly one solution, the convergent series
    $\sum_{j\ge0}A^jW(A^{\mathsf{T}})^j$ (Proposition~23.7). -/)]
theorem gaussMarkov_existsUnique_stein [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (hA : IsSchur A) :
    ∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W :=
  ((gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v
    hgm).2.2.2.2.2.2 hA).1

-- The covariance of the Gauss–Markov state converges
/-- In the linear Gauss–Markov model with `A` Schur, the state covariances `Σ_x(t)` converge to
every solution of the Stein equation `Σ = AΣAᵀ + W` (there is exactly one).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.3. -/
@[blueprint "thm:gaussMarkov-tendsto-covMat"
  (title := "The covariance of the state converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u : \mathbb{N} \to \mathbb{R}^m$
    be a deterministic input, $x(t)$ the states (\cref{def:gmState}) and $\Sigma_x(t)$ the
    covariance of $x(t)$ (\cref{def:covMat}). If $A$ is Schur (\cref{def:stability-isSchur})
    and $\Sigma \in \mathbb{R}^{n\times n}$ satisfies $\Sigma = A\Sigma A^{\mathsf{T}} + W$,
    then
    \[
    \Sigma_x(t) \to \Sigma \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.3.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-covMat-succ} and induction,
    $\Sigma_x(t) = A^t\Sigma_x(0)(A^{\mathsf{T}})^t + \sum_{j=0}^{t-1}A^jW(A^{\mathsf{T}})^j$.
    Since $A$ is Schur, the first term tends to $0$ and the partial sums converge to the series
    $\sum_{j\ge0}A^jW(A^{\mathsf{T}})^j$, which is the only solution of the Stein equation
    (\cref{thm:gaussMarkov-existsUnique-stein}), hence equals $\Sigma$. -/)]
theorem gaussMarkov_tendsto_covMat [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (hA : IsSchur A) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S = A * S * Aᵀ + W) :
    Tendsto (fun t => covMat (gmState A B u x₀ w t)) atTop (𝓝 S) :=
  ((gaussMarkov_state_moments A B (0 : Matrix (Fin p) (Fin n) ℝ) W V μ₀ S₀ u x₀ w v
    hgm).2.2.2.2.2.2 hA).2 S hS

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

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 25 results, one theorem per part (estimates, conditioning, the batch estimate,
the measurement and time updates)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 25.2 (`condEst_spec`, wrapped by `hat_spec`), Lemma 25.1
(`gaussian_conditioning_psd`, wrapped by `conditioning`), Proposition 25.4 (George's helper
`gm_cond`, any number `k` of outputs, of which `gaussMarkov_batch_estimate`, wrapped by `batch`,
is the case `k = s + 1`), Theorem 25.1 (`kalman_measurement_update`, wrapped by `measurement`),
Corollary 25.2 (`kalman_measurement_update_optimal`, wrapped by `cor_measurement`) and
Proposition 25.5 (`kalman_time_update`, wrapped by `time`). Some parts get no theorem here:
- of Definition 25.2, `x̂(t | s) = E[x(t) | Y_s]` and `Σ(t | s) = E[(x(t) - x̂)(x(t) - x̂)ᵀ]` are
  the definitions `condEst` and `condErrCov` (`rfl`); the definitions are tagged in
  `attrs_B.lean`;
- of Proposition 25.4, `Cov(Y_s) > 0` is George's helper `gm_covMat_outStack_posDef`, for any
  number of outputs (tagged in `attrs_B.lean`);
- of Theorem 25.1, `M_t = Σ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹` is the definition `kfGain` (`rfl`);
  `x̃(t | t) ~ 𝒩(0, Σ(t | t))` is `gaussMarkov_error_hasLaw` at `k = t + 1`; the independence of
  `x̃(t | t)` and `Y_t` is `gaussMarkov_error_indepFun_outStack` at `k = t + 1` (`Y_t` stacked;
  George's `IndepFun.outFun` passes to the tuple `(y(0), …, y(t))`);
- of Proposition 25.5, `x̃(t+1 | t) ~ 𝒩(0, Σ(t+1 | t))` and its independence of `Y_t` are the
  same two theorems at time `t + 1` and `k = t + 1`;
- Corollary 25.2(iii) is chapter 24's Theorem 24.1 (`minVarianceLinearEstimator_errorCov_le_affine`
  and `mse_minVarianceLinearEstimator`, George's `minVarianceLinearEstimator_spec`, wrapped by
  `mvle`) applied to `x(t)` and `Y_t`, with `x̂(t | t)` affine in `Y_t` by
  `gaussMarkov_condEst_ae_eq_batch`.

Conventions: the probability space is `(Ω, volume)`; the model is `IsGaussMarkov W V μ₀ Σ₀ x₀ w v`
with states `x = gmState A B u x₀ w` and outputs `y = gmOutput C x v`; `x̂(t | k-1)` is
`condEst x y t k` and `Σ(t | k-1)` is `condErrCov x y t k` (the first `k` outputs, `k = 0` meaning
no data); estimate identities hold almost everywhere. -/

/-! ### Estimates without data (Definition 25.2) -/

-- Without data the estimate is the mean
/-- In the linear Gauss–Markov model, the estimate of `x(t)` from no data is its mean:
`x̂(t | -1) = μ_x(t)` almost everywhere.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.2. -/
@[blueprint "thm:gaussMarkov-condEst-zero-ae-eq-meanVec"
  (title := "Without data the estimate is the mean")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the estimate of $x(t)$ from
    no outputs (\cref{def:condEst}) is the mean $\mu_x(t)$ of $x(t)$ (\cref{def:meanVec}):
    \[
    \hat x(t\mid {-1}) = \mu_x(t) \quad \text{almost surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.2.
  -/)
  (proof := /-- The $\sigma$-algebra generated by the empty family of outputs is trivial, and
    the conditional expectation given the trivial $\sigma$-algebra is the constant
    $\mathbb{E}[x(t)]$. The state $x(t)$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}), being an affine function of the Gaussian vectors
    $x(0), w(0), \dots, w(t-1)$, so its expectation is the vector $\mu_x(t)$ of the expectations
    of its entries. -/)]
theorem gaussMarkov_condEst_zero_ae_eq_meanVec [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condEst x y t 0 =ᵐ[volume] fun _ => meanVec (x t) :=
  (condEst_spec A B C W V μ₀ S₀ u x₀ w v hgm).2.2.1 t

-- Without data the error covariance is the covariance
/-- In the linear Gauss–Markov model, the error covariance of the estimate of `x(t)` from no data
is the covariance of `x(t)`: `Σ(t | -1) = Σ_x(t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.2. -/
@[blueprint "thm:gaussMarkov-condErrCov-zero-eq-covMat"
  (title := "Without data the error covariance is the covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the error covariance of the
    estimate of $x(t)$ from no outputs (\cref{def:condErrCov}) is the covariance $\Sigma_x(t)$ of
    $x(t)$ (\cref{def:covMat}):
    \[
    \Sigma(t\mid {-1}) = \Sigma_x(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.2.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condEst-zero-ae-eq-meanVec} the error is
    $x(t) - \hat x(t\mid {-1}) = x(t) - \mu_x(t)$, so
    $\Sigma(t\mid {-1}) = \mathbb{E}\bigl[(x(t) - \mu_x(t))(x(t) - \mu_x(t))^{\mathsf{T}}\bigr]
    = \Sigma_x(t)$. -/)]
theorem gaussMarkov_condErrCov_zero_eq_covMat [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condErrCov x y t 0 = covMat (x t) :=
  (condEst_spec A B C W V μ₀ S₀ u x₀ w v hgm).2.2.2 t

/-! ### Conditioning on a nondegenerate vector (Lemma 25.1) -/

-- The conditioning error is Gaussian
/-- Let `(z, e)` be jointly Gaussian, possibly degenerate, with `Σ_e > 0`, and put
`ẑ(c) = μ_z + Σ_{ze}Σ_e⁻¹(c - μ_e)` and `Λ = Σ_z - Σ_{ze}Σ_e⁻¹Σ_{ez}`. Then
`z - ẑ(e) ~ 𝒩(0, Λ)`, possibly degenerate (`IsGaussianVecPSD`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.1. -/
@[blueprint "thm:isGaussianVecPSD-error-of-isGaussianVecPSD"
  (title := "The conditioning error is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and let
    $z : \Omega \to \mathbb{R}^a$ and $e : \Omega \to \mathbb{R}^b$ be measurable, with $(z, e)$
    jointly Gaussian, possibly degenerate: $(z, e) \sim \mathcal{N}(\mu, \Sigma)$ for some $\mu$
    and $\Sigma$ (\cref{def:isGaussianVecPSD}). Let $\mu_z$, $\mu_e$ be the means of $z$, $e$
    (\cref{def:meanVec}), $\Sigma_z$, $\Sigma_e$ their covariances (\cref{def:covMat}) and
    $\Sigma_{ze}$, $\Sigma_{ez}$ their cross-covariances (\cref{def:crossCovMat}), suppose
    $\Sigma_e > 0$, and put
    \[
    \hat z(c) = \mu_z + \Sigma_{ze}\Sigma_e^{-1}(c - \mu_e), \qquad
    \Lambda = \Sigma_z - \Sigma_{ze}\Sigma_e^{-1}\Sigma_{ez} .
    \]
    Then $z - \hat z(e) \sim \mathcal{N}(0, \Lambda)$, possibly degenerate
    (\cref{def:isGaussianVecPSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.1.
  -/)
  (proof := /-- Write $(z, e) = (\mu_z', \mu_e') + G\omega$ with $\omega$ standard in some
    $\mathbb{R}^N$ and $G = \left[\begin{smallmatrix}H\\ E\end{smallmatrix}\right]$ partitioned
    to match $z$ and $e$. Then $\mu_z = \mu_z'$, $\mu_e = \mu_e'$, $\Sigma_z = HH^{\mathsf{T}}$,
    $\Sigma_{ze} = HE^{\mathsf{T}}$, $\Sigma_{ez} = EH^{\mathsf{T}}$ and
    $\Sigma_e = EE^{\mathsf{T}}$. Hence $z - \hat z(e) = H'\omega$ with
    $H' = H - HE^{\mathsf{T}}(EE^{\mathsf{T}})^{-1}E$, an affine image of a standard vector, and
    $H'H'^{\mathsf{T}} = HH^{\mathsf{T}} - HE^{\mathsf{T}}(EE^{\mathsf{T}})^{-1}EH^{\mathsf{T}} =
    \Lambda$ after expanding (the two cross terms each equal
    $-\Sigma_{ze}\Sigma_e^{-1}\Sigma_{ez}$ and the last term equals
    $+\Sigma_{ze}\Sigma_e^{-1}\Sigma_{ez}$). -/)]
theorem isGaussianVecPSD_error_of_isGaussianVecPSD [IsProbabilityMeasure (volume : Measure Ω)]
    {a b : ℕ} (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (hz : Measurable z) (he : Measurable e)
    (hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    let Λ := covMat z - crossCovMat z e * (covMat e)⁻¹ * crossCovMat e z
    IsGaussianVecPSD (fun ω => z ω - zhat (e ω)) 0 Λ :=
  (gaussian_conditioning_psd z e hz he hze hSe).1

-- The conditioning error is independent of the data
/-- Let `(z, e)` be jointly Gaussian, possibly degenerate, with `Σ_e > 0`, and put
`ẑ(c) = μ_z + Σ_{ze}Σ_e⁻¹(c - μ_e)`. Then the error `z - ẑ(e)` is independent of `e`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.1. -/
@[blueprint "thm:indepFun-error-of-isGaussianVecPSD"
  (title := "The conditioning error is independent of the data")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and let
    $z : \Omega \to \mathbb{R}^a$ and $e : \Omega \to \mathbb{R}^b$ be measurable, with $(z, e)$
    jointly Gaussian, possibly degenerate: $(z, e) \sim \mathcal{N}(\mu, \Sigma)$ for some $\mu$
    and $\Sigma$ (\cref{def:isGaussianVecPSD}). Let $\mu_z$, $\mu_e$ be the means of $z$, $e$
    (\cref{def:meanVec}), $\Sigma_e$ the covariance of $e$ (\cref{def:covMat}) and $\Sigma_{ze}$
    the cross-covariance of $z$ and $e$ (\cref{def:crossCovMat}), suppose $\Sigma_e > 0$, and put
    $\hat z(c) = \mu_z + \Sigma_{ze}\Sigma_e^{-1}(c - \mu_e)$. Then $z - \hat z(e)$ is independent
    of $e$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.1.
  -/)
  (proof := /-- In the representation of the proof of
    \cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD}, $e - \mu_e = E\omega$ and
    $z - \hat z(e) = H'\omega$ with $H'E^{\mathsf{T}} = 0$. Let
    $\Pi = E^{\mathsf{T}}(EE^{\mathsf{T}})^{-1}E$, the orthogonal projector onto the row space of
    $E$. Then $E\omega = E\Pi\omega$ and $H'\omega = H'(I - \Pi)\omega$, so $e$ is a function of
    $\Pi\omega$ and $z - \hat z(e)$ a function of $(I - \Pi)\omega$. Choosing an orthogonal $U$
    whose first rows span the row space of $E$, $U\omega$ is standard, so its coordinates are
    independent; $\Pi\omega$ and $(I - \Pi)\omega$ are functions of disjoint groups of them,
    hence independent. -/)]
theorem indepFun_error_of_isGaussianVecPSD [IsProbabilityMeasure (volume : Measure Ω)]
    {a b : ℕ} (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (hz : Measurable z) (he : Measurable e)
    (hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    IndepFun (fun ω => z ω - zhat (e ω)) e :=
  (gaussian_conditioning_psd z e hz he hze hSe).2.1

-- The conditional mean of a jointly Gaussian vector
/-- Let `(z, e)` be jointly Gaussian, possibly degenerate, with `Σ_e > 0`. Then
`E[z | e] = ẑ(e) = μ_z + Σ_{ze}Σ_e⁻¹(e - μ_e)` almost everywhere.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.1. -/
@[blueprint "thm:condExp-ae-eq-of-isGaussianVecPSD"
  (title := "The conditional mean given a nondegenerate vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and let
    $z : \Omega \to \mathbb{R}^a$ and $e : \Omega \to \mathbb{R}^b$ be measurable, with $(z, e)$
    jointly Gaussian, possibly degenerate: $(z, e) \sim \mathcal{N}(\mu, \Sigma)$ for some $\mu$
    and $\Sigma$ (\cref{def:isGaussianVecPSD}). Let $\mu_z$, $\mu_e$ be the means of $z$, $e$
    (\cref{def:meanVec}), $\Sigma_e$ the covariance of $e$ (\cref{def:covMat}) and $\Sigma_{ze}$
    the cross-covariance of $z$ and $e$ (\cref{def:crossCovMat}), and suppose $\Sigma_e > 0$.
    Then the conditional expectation of $z$ given the $\sigma$-algebra generated by $e$ is
    \[
    \mathbb{E}[z \mid e] = \mu_z + \Sigma_{ze}\Sigma_e^{-1}(e - \mu_e) \quad \text{almost
    surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.1.
  -/)
  (proof := /-- Put $\hat z = \mu_z + \Sigma_{ze}\Sigma_e^{-1}(e - \mu_e)$ and $r = z - \hat z$.
    By \cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD} $r$ has mean $0$, and by
    \cref{thm:indepFun-error-of-isGaussianVecPSD} it is independent of $e$, so
    $\mathbb{E}[r \mid e] = \mathbb{E}[r] = 0$. As $\hat z$ is a function of $e$,
    $\mathbb{E}[z \mid e] = \hat z + \mathbb{E}[r \mid e] = \hat z$. -/)]
theorem condExp_ae_eq_of_isGaussianVecPSD [IsProbabilityMeasure (volume : Measure Ω)]
    {a b : ℕ} (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (hz : Measurable z) (he : Measurable e)
    (hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    volume[z | MeasurableSpace.comap e inferInstance] =ᵐ[volume] (fun ω => zhat (e ω)) :=
  (gaussian_conditioning_psd z e hz he hze hSe).2.2.1

-- The conditional distribution given a nondegenerate vector
/-- Let `(z, e)` be jointly Gaussian, possibly degenerate, with `Σ_e > 0`. For almost every `c`
(for the law of `e`), the conditional distribution of `z` given `e = c` is `𝒩(ẑ(c), Λ)`, with
`ẑ(c) = μ_z + Σ_{ze}Σ_e⁻¹(c - μ_e)` and `Λ = Σ_z - Σ_{ze}Σ_e⁻¹Σ_{ez}` (`gaussianMeasurePSD`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.1. -/
@[blueprint "thm:condDistrib-ae-eq-gaussianMeasurePSD"
  (title := "The conditional distribution given a nondegenerate vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and let
    $z : \Omega \to \mathbb{R}^a$ and $e : \Omega \to \mathbb{R}^b$ be measurable, with $(z, e)$
    jointly Gaussian, possibly degenerate: $(z, e) \sim \mathcal{N}(\mu, \Sigma)$ for some $\mu$
    and $\Sigma$ (\cref{def:isGaussianVecPSD}). Let $\mu_z$, $\mu_e$ be the means of $z$, $e$
    (\cref{def:meanVec}), $\Sigma_z$, $\Sigma_e$ their covariances (\cref{def:covMat}) and
    $\Sigma_{ze}$, $\Sigma_{ez}$ their cross-covariances (\cref{def:crossCovMat}), suppose
    $\Sigma_e > 0$, and put
    \[
    \hat z(c) = \mu_z + \Sigma_{ze}\Sigma_e^{-1}(c - \mu_e), \qquad
    \Lambda = \Sigma_z - \Sigma_{ze}\Sigma_e^{-1}\Sigma_{ez} .
    \]
    Then for almost every $c$ (with respect to the law of $e$) the conditional distribution of
    $z$ given $e = c$ is the Gaussian law $\mathcal{N}(\hat z(c), \Lambda)$
    (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.1.
  -/)
  (proof := /-- $z = \hat z(e) + r$ with $r = z - \hat z(e) \sim \mathcal{N}(0, \Lambda)$
    (\cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD}) independent of $e$
    (\cref{thm:indepFun-error-of-isGaussianVecPSD}). Given $e = c$, $z$ is the fixed vector
    $\hat z(c)$ plus $r$, whose law does not depend on $c$, so the conditional law is the law of
    $\hat z(c) + r$, which is $\mathcal{N}(\hat z(c), \Lambda)$. -/)]
theorem condDistrib_ae_eq_gaussianMeasurePSD [IsProbabilityMeasure (volume : Measure Ω)]
    {a b : ℕ} (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (hz : Measurable z) (he : Measurable e)
    (hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    let Λ := covMat z - crossCovMat z e * (covMat e)⁻¹ * crossCovMat e z
    condDistrib z e volume =ᵐ[volume.map e] fun c => gaussianMeasurePSD (zhat c) Λ :=
  (gaussian_conditioning_psd z e hz he hze hSe).2.2.2

/-! ### The batch estimate (Proposition 25.4)

Stated, as in George's helper `gm_cond`, for the first `k` outputs, any `k ≥ 0`: the book's
`Y_s` is `k = s + 1`, and `k = 0` (no data) is included. -/

-- The batch estimate
/-- In the linear Gauss–Markov model, for every `t` and `k`, with `Y` the first `k` outputs
stacked (`outStack`), the estimate of `x(t)` from them is
`x̂(t | k-1) = μ_x(t) + Σ_{x(t)Y}Σ_Y⁻¹(Y - E[Y])` almost everywhere.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gaussMarkov-condEst-ae-eq-batch"
  (title := "The batch estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t, k \ge 0$, let
    $Y \in \mathbb{R}^{kp}$ be the outputs $y(0), \dots, y(k-1)$ stacked into one vector
    (\cref{def:outStack}), and let $\mu_x(t)$, $\mu_Y$ be the means of $x(t)$, $Y$
    (\cref{def:meanVec}), $\Sigma_Y$ the covariance of $Y$ (\cref{def:covMat}) and
    $\Sigma_{x(t)Y}$ the cross-covariance of $x(t)$ and $Y$ (\cref{def:crossCovMat}). Then the
    estimate of $x(t)$ from these outputs (\cref{def:condEst}) is
    \[
    \hat x(t\mid k-1) = \mu_x(t) + \Sigma_{x(t)Y}\Sigma_Y^{-1}(Y - \mu_Y) \quad \text{almost
    surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- The $\sigma$-algebra generated by $y(0), \dots, y(k-1)$ is the one generated
    by the stacked vector $Y$. The pair $(x(t), Y)$ is an affine function of the independent
    Gaussian primitives $x(0), w(0), w(1), \dots, v(0), v(1), \dots$, hence jointly Gaussian,
    possibly degenerate, and $\Sigma_Y > 0$ by \cref{thm:gm-covMat-outStack-posDef}. Apply
    \cref{thm:condExp-ae-eq-of-isGaussianVecPSD} with $z = x(t)$ and $e = Y$. -/)]
theorem gaussMarkov_condEst_ae_eq_batch [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    let G := crossCovMat (x t) Y * (covMat Y)⁻¹
    condEst x y t k =ᵐ[volume] (fun ω => meanVec (x t) + G *ᵥ (Y ω - meanVec Y)) :=
  (gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k).2.1

-- The batch error covariance
/-- In the linear Gauss–Markov model, for every `t` and `k`, with `Y` the first `k` outputs
stacked (`outStack`), the error covariance of the estimate of `x(t)` from them is
`Σ(t | k-1) = Σ_x(t) - Σ_{x(t)Y}Σ_Y⁻¹Σ_{Yx(t)}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gaussMarkov-condErrCov-eq-batch"
  (title := "The batch error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t, k \ge 0$, let
    $Y \in \mathbb{R}^{kp}$ be the outputs $y(0), \dots, y(k-1)$ stacked into one vector
    (\cref{def:outStack}), let $\Sigma_x(t)$, $\Sigma_Y$ be the covariances of $x(t)$, $Y$
    (\cref{def:covMat}) and $\Sigma_{x(t)Y}$, $\Sigma_{Yx(t)}$ their cross-covariances
    (\cref{def:crossCovMat}). Then the error covariance of the estimate of $x(t)$ from these
    outputs (\cref{def:condErrCov}) is
    \[
    \Sigma(t\mid k-1) = \Sigma_x(t) - \Sigma_{x(t)Y}\Sigma_Y^{-1}\Sigma_{Yx(t)} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condEst-ae-eq-batch} the error is
    $x(t) - \hat z(Y)$ with $\hat z$ as in \cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD}
    for $z = x(t)$, $e = Y$, which is $\mathcal{N}(0, \Lambda)$ with
    $\Lambda = \Sigma_x(t) - \Sigma_{x(t)Y}\Sigma_Y^{-1}\Sigma_{Yx(t)}$. Its mean is $0$, so its
    second-moment matrix $\Sigma(t\mid k-1)$ is its covariance $\Lambda$. -/)]
theorem gaussMarkov_condErrCov_eq_batch [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    let G := crossCovMat (x t) Y * (covMat Y)⁻¹
    condErrCov x y t k = covMat (x t) - G * crossCovMat Y (x t) :=
  (gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k).2.2.1

-- The estimation error is Gaussian
/-- In the linear Gauss–Markov model, for every `t` and `k`, the error of the estimate of `x(t)`
from the first `k` outputs is Gaussian: `x̃(t | k-1) = x(t) - x̂(t | k-1) ~ 𝒩(0, Σ(t | k-1))`
(`HasLaw`, `gaussianMeasurePSD`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gaussMarkov-error-hasLaw"
  (title := "The estimation error is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t, k \ge 0$ the error
    $\tilde x(t\mid k-1) = x(t) - \hat x(t\mid k-1)$ of the estimate of $x(t)$ from
    $y(0), \dots, y(k-1)$ (\cref{def:condEst}) has law
    \[
    \tilde x(t\mid k-1) \sim \mathcal{N}\bigl(0, \Sigma(t\mid k-1)\bigr)
    \]
    (\cref{def:condErrCov}, \cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condEst-ae-eq-batch} the error equals, almost surely,
    $x(t) - \hat z(Y)$ for $z = x(t)$ and $e = Y$ the stacked outputs, which is
    $\mathcal{N}(0, \Lambda)$ by \cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD}, and
    $\Lambda = \Sigma(t\mid k-1)$ by \cref{thm:gaussMarkov-condErrCov-eq-batch}. -/)]
theorem gaussMarkov_error_hasLaw [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    HasLaw (fun ω => x t ω - condEst x y t k ω)
      (gaussianMeasurePSD 0 (condErrCov x y t k)) volume :=
  (gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k).2.2.2.1

-- The estimation error is independent of the data
/-- In the linear Gauss–Markov model, for every `t` and `k`, the error
`x̃(t | k-1) = x(t) - x̂(t | k-1)` of the estimate of `x(t)` from the first `k` outputs is
independent of those outputs, stacked into one vector `Y` (`outStack`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gaussMarkov-error-indepFun-outStack"
  (title := "The estimation error is independent of the data")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t, k \ge 0$ and let
    $Y \in \mathbb{R}^{kp}$ be the outputs $y(0), \dots, y(k-1)$ stacked into one vector
    (\cref{def:outStack}). Then the error $\tilde x(t\mid k-1) = x(t) - \hat x(t\mid k-1)$ of
    the estimate of $x(t)$ from these outputs (\cref{def:condEst}) is independent of $Y$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condEst-ae-eq-batch} the error equals, almost surely,
    $x(t) - \hat z(Y)$ for $z = x(t)$ and $e = Y$, which is independent of $Y$ by
    \cref{thm:indepFun-error-of-isGaussianVecPSD}; independence is unchanged by almost-sure
    equality. -/)]
theorem gaussMarkov_error_indepFun_outStack [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    IndepFun (fun ω => x t ω - condEst x y t k ω) Y :=
  (gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k).2.2.2.2.1

-- The conditional distribution of the state given the data
/-- In the linear Gauss–Markov model, for every `t` and `k`, with `Y` the first `k` outputs
stacked (`outStack`), for almost every value `c` of `Y` the conditional distribution of `x(t)`
given `Y = c` is `𝒩(μ_x(t) + Σ_{x(t)Y}Σ_Y⁻¹(c - E[Y]), Σ(t | k-1))` (`gaussianMeasurePSD`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.4. -/
@[blueprint "thm:gaussMarkov-condDistrib-outStack-ae-eq"
  (title := "The conditional distribution of the state given the data")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t, k \ge 0$, let
    $Y \in \mathbb{R}^{kp}$ be the outputs $y(0), \dots, y(k-1)$ stacked into one vector
    (\cref{def:outStack}), and let $\mu_x(t)$, $\mu_Y$ be the means of $x(t)$, $Y$
    (\cref{def:meanVec}), $\Sigma_Y$ the covariance of $Y$ (\cref{def:covMat}) and
    $\Sigma_{x(t)Y}$ the cross-covariance of $x(t)$ and $Y$ (\cref{def:crossCovMat}). Then for
    almost every $c$ (with respect to the law of $Y$) the conditional distribution of $x(t)$
    given $Y = c$ is
    \[
    \mathcal{N}\bigl(\mu_x(t) + \Sigma_{x(t)Y}\Sigma_Y^{-1}(c - \mu_Y),\;
    \Sigma(t\mid k-1)\bigr)
    \]
    (\cref{def:condErrCov}, \cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.4.
  -/)
  (proof := /-- The pair $(x(t), Y)$ is jointly Gaussian, possibly degenerate, and
    $\Sigma_Y > 0$ (\cref{thm:gm-covMat-outStack-posDef}), so
    \cref{thm:condDistrib-ae-eq-gaussianMeasurePSD} with $z = x(t)$, $e = Y$ gives the
    conditional law $\mathcal{N}(\hat z(c), \Lambda)$, and
    $\Lambda = \Sigma_x(t) - \Sigma_{x(t)Y}\Sigma_Y^{-1}\Sigma_{Yx(t)} = \Sigma(t\mid k-1)$ by
    \cref{thm:gaussMarkov-condErrCov-eq-batch}. -/)]
theorem gaussMarkov_condDistrib_outStack_ae_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t k : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Y := outStack y k
    let G := crossCovMat (x t) Y * (covMat Y)⁻¹
    condDistrib (x t) Y volume =ᵐ[volume.map Y]
      fun c => gaussianMeasurePSD (meanVec (x t) + G *ᵥ (c - meanVec Y)) (condErrCov x y t k) :=
  (gm_cond A B C W V μ₀ S₀ u x₀ w v hgm t k).2.2.2.2.2

/-! ### The measurement update (Theorem 25.1) -/

-- The measurement update of the estimate
/-- In the linear Gauss–Markov model, for every `t`, with `Σ = Σ(t | t-1)` and
`M_t = ΣCᵀ(CΣCᵀ + V)⁻¹` (`kfGain`), the estimate is updated by the new output as
`x̂(t | t) = x̂(t | t-1) + M_t(y(t) - Cx̂(t | t-1))` almost everywhere.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.1. -/
@[blueprint "thm:gaussMarkov-condEst-measurementUpdate"
  (title := "The measurement update of the estimate")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$, with
    $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}, \cref{def:condErrCov}), the estimates (\cref{def:condEst}) satisfy
    \[
    \hat x(t\mid t) = \hat x(t\mid t-1) + M_t\bigl(y(t) - C\hat x(t\mid t-1)\bigr) \quad
    \text{almost surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.1.
  -/)
  (proof := /-- Abbreviate $\hat x = \hat x(t\mid t-1)$, $\Sigma = \Sigma(t\mid t-1)$ and
    $\tilde x = x(t) - \hat x$. By \cref{thm:gaussMarkov-condEst-ae-eq-batch},
    \cref{thm:gaussMarkov-error-hasLaw} and \cref{thm:gaussMarkov-error-indepFun-outStack}
    (with $k = t$), $\hat x$ is a function of $Y_{t-1}$ and
    $\tilde x \sim \mathcal{N}(0, \Sigma)$ is independent of $Y_{t-1}$. The innovation
    $e = y(t) - C\hat x = C\tilde x + v(t)$ makes $(Y_{t-1}, y(t)) \mapsto (Y_{t-1}, e)$ an
    invertible affine map, so $\mathbb{E}[x(t)\mid Y_t] = \mathbb{E}[x(t)\mid Y_{t-1}, e]$. The
    noise $v(t)$ is independent of $(\tilde x, Y_{t-1})$, so the pair $(\tilde x, e)$ is
    independent of $Y_{t-1}$, and $\mathbb{E}[\tilde x\mid Y_{t-1}, e] =
    \mathbb{E}[\tilde x\mid e]$. The pair $(\tilde x, e)$ is jointly Gaussian with mean zero and
    blocks $\Sigma_{\tilde x e} = \Sigma C^{\mathsf{T}}$ and
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V > 0$, so
    \cref{thm:condExp-ae-eq-of-isGaussianVecPSD} gives
    $\mathbb{E}[\tilde x\mid e] = M_te$. Hence
    $\hat x(t\mid t) = \hat x + \mathbb{E}[\tilde x\mid e] = \hat x + M_te$. -/)]
theorem gaussMarkov_condEst_measurementUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let M := kfGain C V S
    condEst x y t (t + 1) =ᵐ[volume]
      (fun ω => condEst x y t t ω + M *ᵥ (y t ω - C *ᵥ condEst x y t t ω)) :=
  (kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v hgm t).2.1

-- The measurement update of the error covariance
/-- In the linear Gauss–Markov model, for every `t`, with `Σ = Σ(t | t-1)` and
`M_t = ΣCᵀ(CΣCᵀ + V)⁻¹` (`kfGain`), the error covariance is updated by the new output as
`Σ(t | t) = Σ - M_tCΣ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.1. -/
@[blueprint "thm:gaussMarkov-condErrCov-measurementUpdate"
  (title := "The measurement update of the error covariance")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$, with
    $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}), the error covariances (\cref{def:condErrCov}) satisfy
    \[
    \Sigma(t\mid t) = \Sigma(t\mid t-1) - M_tC\Sigma(t\mid t-1) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.1.
  -/)
  (proof := /-- In the notation of the proof of
    \cref{thm:gaussMarkov-condEst-measurementUpdate}, the new error is
    $x(t) - \hat x(t\mid t) = \tilde x - \mathbb{E}[\tilde x\mid e]$, which by
    \cref{thm:isGaussianVecPSD-error-of-isGaussianVecPSD} (with $z = \tilde x$, $e$ the
    innovation) is $\mathcal{N}(0, \Lambda)$ with
    $\Lambda = \Sigma - \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}C\Sigma =
    \Sigma - M_tC\Sigma$. Its mean is $0$, so its second-moment matrix $\Sigma(t\mid t)$ is
    $\Lambda$. -/)]
theorem gaussMarkov_condErrCov_measurementUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let M := kfGain C V S
    condErrCov x y t (t + 1) = S - M * C * S :=
  (kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v hgm t).2.2.1

/-! ### Properties of the measurement update (Corollary 25.2) -/

-- The filtered error covariance is positive semidefinite
/-- In the linear Gauss–Markov model, for every `t`, the error covariance after the measurement
update is positive semidefinite: `Σ(t | t) ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.2. -/
@[blueprint "thm:gaussMarkov-condErrCov-measurementUpdate-posSemidef"
  (title := "The filtered error covariance is positive semidefinite")
  (latexEnv := "corollary")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the error covariance
    $\Lambda = \Sigma(t\mid t)$ (\cref{def:condErrCov}) satisfies $\Lambda \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.2.
  -/)
  (proof := /-- $\Lambda$ is the second-moment matrix (\cref{def:secondMomentMat}) of the error
    $\tilde x(t\mid t)$, which has finite second moments (it is Gaussian by
    \cref{thm:gaussMarkov-error-hasLaw}), so $\Lambda \ge 0$ by
    \cref{thm:posSemidef-secondMomentMat}. -/)]
theorem gaussMarkov_condErrCov_measurementUpdate_posSemidef
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let Λ := condErrCov x y t (t + 1)
    Λ.PosSemidef :=
  (kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v hgm t).1.1

-- A measurement never increases the error covariance
/-- In the linear Gauss–Markov model, for every `t`, the measurement update does not increase
the error covariance: `Σ(t | t) ≤ Σ(t | t-1)` (Loewner order, `(Σ - Λ).PosSemidef`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.2. -/
@[blueprint "thm:gaussMarkov-condErrCov-measurementUpdate-le"
  (title := "A measurement never increases the error covariance")
  (latexEnv := "corollary")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the error covariances
    $\Sigma = \Sigma(t\mid t-1)$ and $\Lambda = \Sigma(t\mid t)$ (\cref{def:condErrCov}) satisfy
    \[
    \Lambda \le \Sigma ,
    \]
    that is, $\Sigma - \Lambda$ is positive semidefinite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.2.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condErrCov-measurementUpdate},
    $\Sigma - \Lambda = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}C\Sigma =
    Z^{\mathsf{T}}\Sigma_e^{-1}Z$ with $Z = C\Sigma$ ($\Sigma$ is symmetric) and
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V$. As $\Sigma \ge 0$ (a second-moment matrix) and
    $V > 0$, $\Sigma_e > 0$, so $\Sigma_e^{-1} > 0$ and $Z^{\mathsf{T}}\Sigma_e^{-1}Z \ge 0$. -/)]
theorem gaussMarkov_condErrCov_measurementUpdate_le [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let Λ := condErrCov x y t (t + 1)
    (S - Λ).PosSemidef :=
  (kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v hgm t).1.2

-- The filtered error covariance is positive definite
/-- In the linear Gauss–Markov model, for every `t`, if `Σ = Σ(t | t-1) > 0` then
`Λ = Σ(t | t) > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.2. -/
@[blueprint "thm:gaussMarkov-condErrCov-measurementUpdate-posDef"
  (title := "The filtered error covariance is positive definite")
  (latexEnv := "corollary")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t \ge 0$, and let
    $\Sigma = \Sigma(t\mid t-1)$ and $\Lambda = \Sigma(t\mid t)$ (\cref{def:condErrCov}). If
    $\Sigma > 0$, then $\Lambda > 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.2.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condErrCov-measurementUpdate},
    $\Lambda = \Sigma - \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}C\Sigma$, the error
    covariance of the linear measurement with $\Sigma_x = \Sigma > 0$ and $\Sigma_v = V > 0$. By
    \cref{thm:linearMeasurement-errorCov-inv-eq} it is the inverse of
    $\Sigma^{-1} + C^{\mathsf{T}} V^{-1}C$, which is positive definite ($\Sigma^{-1} > 0$,
    $C^{\mathsf{T}} V^{-1}C \ge 0$); the inverse of a positive definite matrix is positive
    definite. -/)]
theorem gaussMarkov_condErrCov_measurementUpdate_posDef
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let Λ := condErrCov x y t (t + 1)
    S.PosDef → Λ.PosDef := by
  intro _ _ _ _ hS
  exact ((kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v hgm t).2.1 hS).1

-- The information form of the measurement update
/-- In the linear Gauss–Markov model, for every `t`, if `Σ = Σ(t | t-1) > 0` then
`Λ = Σ(t | t)` satisfies `Λ⁻¹ = Σ⁻¹ + CᵀV⁻¹C`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.2. -/
@[blueprint "thm:gaussMarkov-condErrCov-measurementUpdate-inv"
  (title := "The information form of the measurement update")
  (latexEnv := "corollary")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t \ge 0$, and let
    $\Sigma = \Sigma(t\mid t-1)$ and $\Lambda = \Sigma(t\mid t)$ (\cref{def:condErrCov}). If
    $\Sigma > 0$, then
    \[
    \Lambda^{-1} = \Sigma^{-1} + C^{\mathsf{T}} V^{-1}C .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.2.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condErrCov-measurementUpdate},
    $\Lambda = \Sigma - \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}C\Sigma$; with
    $\Sigma_x = \Sigma > 0$ and $\Sigma_v = V > 0$ this is
    \cref{thm:linearMeasurement-errorCov-inv-eq}. -/)]
theorem gaussMarkov_condErrCov_measurementUpdate_inv [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let Λ := condErrCov x y t (t + 1)
    S.PosDef → Λ⁻¹ = S⁻¹ + Cᵀ * V⁻¹ * C := by
  intro _ _ _ _ hS
  exact ((kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v hgm t).2.1 hS).2.1

-- The gain from the filtered error covariance
/-- In the linear Gauss–Markov model, for every `t`, if `Σ = Σ(t | t-1) > 0` then the gain
`M_t = ΣCᵀ(CΣCᵀ + V)⁻¹` (`kfGain`) is `M_t = ΛCᵀV⁻¹`, with `Λ = Σ(t | t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 25.2. -/
@[blueprint "thm:gaussMarkov-kfGain-eq-condErrCov-mul"
  (title := "The gain from the filtered error covariance")
  (latexEnv := "corollary")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Let $t \ge 0$, let
    $\Sigma = \Sigma(t\mid t-1)$ and $\Lambda = \Sigma(t\mid t)$ (\cref{def:condErrCov}), and let
    $M_t = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$ (\cref{def:kfGain}). If
    $\Sigma > 0$, then
    \[
    M_t = \Lambda C^{\mathsf{T}} V^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~25.2.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-condErrCov-measurementUpdate},
    $\Lambda = \Sigma - \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}C\Sigma$; with
    $\Sigma_x = \Sigma > 0$ and $\Sigma_v = V > 0$ the claim is
    \cref{thm:linearMeasurement-gain-eq-errorCov-mul}. -/)]
theorem gaussMarkov_kfGain_eq_condErrCov_mul [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let S := condErrCov x y t t
    let Λ := condErrCov x y t (t + 1)
    S.PosDef → kfGain C V S = Λ * Cᵀ * V⁻¹ := by
  intro _ _ _ _ hS
  exact ((kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v hgm t).2.1 hS).2.2

/-! ### The time update (Proposition 25.5) -/

-- The time update of the estimate
/-- In the linear Gauss–Markov model, for every `t`, the prediction is
`x̂(t+1 | t) = Ax̂(t | t) + Bu(t)` almost everywhere.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.5. -/
@[blueprint "thm:gaussMarkov-condEst-timeUpdate"
  (title := "The time update of the estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the estimates
    (\cref{def:condEst}) satisfy
    \[
    \hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t) \quad \text{almost surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.5.
  -/)
  (proof := /-- Condition $x(t+1) = Ax(t) + Bu(t) + w(t)$ on $Y_t$. By linearity of conditional
    expectation, $\hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t) + \mathbb{E}[w(t)\mid Y_t]$. The
    noise $w(t)$ is independent of $Y_t$, a function of $x(0), w(0), \dots, w(t-1)$ and
    $v(0), \dots, v(t)$, so $\mathbb{E}[w(t)\mid Y_t] = \mathbb{E}[w(t)] = 0$. -/)]
theorem gaussMarkov_condEst_timeUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condEst x y (t + 1) (t + 1) =ᵐ[volume]
      (fun ω => A *ᵥ condEst x y t (t + 1) ω + B *ᵥ u t) :=
  (kalman_time_update A B C W V μ₀ S₀ u x₀ w v hgm t).1

-- The time update of the error covariance
/-- In the linear Gauss–Markov model, for every `t`, the prediction error covariance is
`Σ(t+1 | t) = AΣ(t | t)Aᵀ + W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.5. -/
@[blueprint "thm:gaussMarkov-condErrCov-timeUpdate"
  (title := "The time update of the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the error covariances
    (\cref{def:condErrCov}) satisfy
    \[
    \Sigma(t+1\mid t) = A\Sigma(t\mid t)A^{\mathsf{T}} + W .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.5.
  -/)
  (proof := /-- By \cref{thm:gaussMarkov-predError-timeUpdate},
    $\tilde x(t+1\mid t) = A\tilde x(t\mid t) + w(t)$ almost surely. The two terms are
    independent ($\tilde x(t\mid t)$ is a function of $(x(t), Y_t)$, and $w(t)$ is independent
    of it), the first has mean $0$ and covariance $A\Sigma(t\mid t)A^{\mathsf{T}}$, the second
    mean $0$ and covariance $W$, so the second-moment matrix of the sum is
    $A\Sigma(t\mid t)A^{\mathsf{T}} + W$ (\cref{thm:covMat-add-of-crossCovMat-eq-zero}). -/)]
theorem gaussMarkov_condErrCov_timeUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condErrCov x y (t + 1) (t + 1) = A * condErrCov x y t (t + 1) * Aᵀ + W :=
  (kalman_time_update A B C W V μ₀ S₀ u x₀ w v hgm t).2.1

-- The prediction error recursion
/-- In the linear Gauss–Markov model, for every `t`, the prediction error follows the state
equation: `x̃(t+1 | t) = Ax̃(t | t) + w(t)` almost everywhere, with
`x̃(t+1 | t) = x(t+1) - x̂(t+1 | t)` and `x̃(t | t) = x(t) - x̂(t | t)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.5. -/
@[blueprint "thm:gaussMarkov-predError-timeUpdate"
  (title := "The prediction error recursion")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $u(0), u(1), \ldots \in \mathbb{R}^m$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with these data
    (\cref{def:isGaussMarkov}), with states $x(t)$ (\cref{def:gmState}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). For every $t \ge 0$ the errors
    $\tilde x(t+1\mid t) = x(t+1) - \hat x(t+1\mid t)$ and
    $\tilde x(t\mid t) = x(t) - \hat x(t\mid t)$ (\cref{def:condEst}) satisfy
    \[
    \tilde x(t+1\mid t) = A\tilde x(t\mid t) + w(t) \quad \text{almost surely.}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.5.
  -/)
  (proof := /-- Subtract $\hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t)$
    (\cref{thm:gaussMarkov-condEst-timeUpdate}) from $x(t+1) = Ax(t) + Bu(t) + w(t)$. -/)]
theorem gaussMarkov_predError_timeUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) =ᵐ[volume]
      (fun ω => A *ᵥ (x t ω - condEst x y t (t + 1) ω) + w t ω) :=
  (kalman_time_update A B C W V μ₀ S₀ u x₀ w v hgm t).2.2.1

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

open Matrix MeasureTheory Filter Topology ProbabilityTheory
open scoped Matrix

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 25 results, one theorem per part (the Kalman filter, the Riccati
recursion, the Joseph form, the observer form, the innovations)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Theorem 25.2 (`kalman_filter`, wrapped by `filter`), Proposition 25.6
(`kalman_riccati_recursion`, wrapped by `riccati`), Lemma 25.2 (`kfRic_joseph_form`, wrapped by
`joseph`), Proposition 25.7 (`kalman_filter_observer_form`, wrapped by `observer`) and
Proposition 25.8 (`kalman_innovations`, wrapped by `innovations`).

Not restated here:
- Theorem 25.2: the initialization `x̂(0 | -1) = μ₀`, `Σ(0 | -1) = Σ₀` of the recursion is the
  definition of `kfPred` at `0`; the statements at `t + 1` (`x̂(t+1 | t) = E[x(t+1) | Y_t]` a.e.
  and its covariance) are `condEst_ae_eq_kfPred_fst` and `kfPred_snd_eq_condErrCov` at `t + 1`;
  the two minimum mean-square error statements are Theorem 24.5 (chapter 24 `condmean`, George's
  `condExp_isMMSEEstimator`, part `exists_isMMSEEstimator_ae_eq_condExp`) applied to
  `x(t)`, `x(t+1)` and `Y_t`.
- Proposition 25.6: `Σ_0 = Σ₀` is the definition of `kfPred` at `0`; the explicit form
  `Σ_{t+1} = AΣ_tAᵀ + W - AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_tAᵀ` is `kfPred_snd_succ` with `kfRic`
  unfolded; `Σ(t | t) = Σ_t - Σ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_t` is the definition of `kfFilt` and `kfGain`.
- Proposition 25.7: `L_t = AM_t = AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹` is the definition of `kfGain` (and
  `Matrix.mul_assoc`).
- Proposition 25.8: "`Y_t` is an invertible affine function of `(e(0), …, e(t))`" is George's
  helper `kfPred_innovations_affineEquiv`, for every data sequence and with no probability
  hypothesis (tagged in `attrs_C.lean`).

Lemma 25.2 is the filter form of Chapter 20's Joseph form: with `Ric_f(Σ) = riccatiStep Aᵀ Cᵀ W V Σ`
(`kfRic_eq_riccatiStep`), `Ric_f(Σ) = 𝒯_{L⋆}(Σ)` is the dual of the third part of
`riccatiStep_eq_gain`; the transposition (`L⋆ = -(lqrGain Aᵀ Cᵀ V Σ)ᵀ` needs `Σ`, `V` symmetric)
and the completion of squares in `L` are new.

Conventions: `Ω` carries a probability measure (`volume`); the linear Gauss–Markov model is
`IsGaussMarkov W V μ₀ S₀ x₀ w v` with states `x = gmState A B u x₀ w` and outputs
`y = gmOutput C x v`, the input `u : ℕ → ℝᵐ` being deterministic; `x̂(t | s) = E[x(t) | Y_s]` is
`condEst x y t (s + 1)` and `Σ(t | s)` is `condErrCov x y t (s + 1)`; the filter is the
deterministic recursion `kfPred` (prediction pair) / `kfFilt` (filtered pair) run on a data
sequence, on the observed outputs `fun s => y s ω` for the estimates; its covariances do not
depend on the data, and `Σ_t` is the covariance run on the zero sequence, `(kfPred … 0 t).2`.
`Ric_f = kfRic`, `𝒯_L = kfLyap`; `X ≤ Y` is `(Y - X).PosSemidef`. -/

/-! ### The Kalman filter (Theorem 25.2) -/

-- The filter's prediction is the conditional mean given the past outputs
/-- In the linear Gauss–Markov model, for every `t`, the prediction of the Kalman filter run on the
observed outputs is `x̂(t | t-1) = E[x(t) | Y_{t-1}]` almost surely (`condEst x y t t`; the mean of
`x(0)` for `t = 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:condEst-ae-eq-kfPred-fst"
  (title := "The Kalman filter prediction is the conditional mean")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\hat x_t[\eta]$ be the prediction at
    time $t$ of the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$
    (\cref{def:kfPred}). Then for every $t \in \mathbb{N}$, almost surely,
    \[
    \mathbb{E}[x(t) \mid Y_{t-1}] = \hat x_t[y] ,
    \]
    where the left side is the conditional expectation of $x(t)$ given $y(0), \dots, y(t-1)$
    (\cref{def:condEst}; the mean of $x(0)$ for $t = 0$) and the right side is the recursion
    run on the observed outputs $y(0)(\omega), y(1)(\omega), \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- By induction on $t$, together with \cref{thm:kfPred-snd-eq-condErrCov}. At
    $t = 0$ the recursion gives $(\mu_0, \Sigma_0)$, and conditioning on no data gives the mean
    $\mu_0$ and the covariance $\Sigma_0$ of $x(0)$. If $\hat x_t[y] = \hat x(t \mid t-1)$
    almost surely and the recursion's covariance is $\Sigma(t \mid t-1)$, the measurement
    update (Theorem~25.1) shows that the filtered pair of the recursion is
    $(\hat x(t \mid t), \Sigma(t \mid t))$, and the time update (Proposition~25.5) gives
    $\hat x(t+1 \mid t) = A\hat x(t \mid t) + Bu(t)$ and
    $\Sigma(t+1 \mid t) = A\Sigma(t \mid t)A^{\mathsf{T}} + W$ almost surely, which is the
    recursion's next prediction pair. -/)]
theorem condEst_ae_eq_kfPred_fst [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condEst x y t t =ᵐ[volume] fun ω => (kfPred A B C W V u μ₀ S₀ (fun s => y s ω) t).1 :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).1

-- The filter's prediction covariance is the prediction error covariance
/-- In the linear Gauss–Markov model, for every `t` and every data sequence, the covariance of
the Kalman filter's prediction is the error covariance `Σ(t | t-1)` of
`x̂(t | t-1) = E[x(t) | Y_{t-1}]` (`condErrCov x y t t`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:kfPred-snd-eq-condErrCov"
  (title := "The Kalman filter prediction covariance is the error covariance")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\Sigma_t[\eta]$ be the covariance
    at time $t$ of the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$
    (\cref{def:kfPred}). Then for every $t \in \mathbb{N}$ and every $\eta$,
    \[
    \Sigma_t[\eta] = \Sigma(t \mid t-1) ,
    \]
    the error covariance
    $\mathbb{E}\bigl[(x(t) - \hat x(t \mid t-1))(x(t) - \hat x(t \mid t-1))^{\mathsf{T}}\bigr]$
    of $\hat x(t \mid t-1) = \mathbb{E}[x(t) \mid Y_{t-1}]$ (\cref{def:condErrCov}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- The covariances of the recursion do not depend on the data. By induction on
    $t$, together with \cref{thm:condEst-ae-eq-kfPred-fst}: $\Sigma_0[\eta] = \Sigma_0$ is the
    covariance of $x(0)$, which is $\Sigma(0 \mid -1)$; the measurement update
    (Theorem~25.1) turns $\Sigma(t \mid t-1)$ into
    $\Sigma(t \mid t) = \Sigma(t \mid t-1) - M_tC\Sigma(t \mid t-1)$, and the time update
    (Proposition~25.5) gives $\Sigma(t+1 \mid t) = A\Sigma(t \mid t)A^{\mathsf{T}} + W$, the
    recursion's next covariance. -/)]
theorem kfPred_snd_eq_condErrCov [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) (yv : ℕ → Fin p → ℝ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (kfPred A B C W V u μ₀ S₀ yv t).2 = condErrCov x y t t :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).2.1 yv

-- The filtered estimate is the conditional mean given the outputs so far
/-- In the linear Gauss–Markov model, for every `t`, the filtered estimate of the Kalman filter
run on the observed outputs is `x̂(t | t) = E[x(t) | Y_t]` almost surely
(`condEst x y t (t + 1)`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:condEst-ae-eq-kfFilt-fst"
  (title := "The Kalman filter estimate is the conditional mean")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\hat x_{t\mid t}[\eta]$ be the
    filtered estimate at time $t$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfFilt}). Then for every $t \in \mathbb{N}$, almost surely,
    \[
    \mathbb{E}[x(t) \mid Y_t] = \hat x_{t\mid t}[y] ,
    \]
    where the left side is the conditional expectation of $x(t)$ given $y(0), \dots, y(t)$
    (\cref{def:condEst}) and the right side is the recursion run on the observed outputs
    $y(0)(\omega), y(1)(\omega), \dots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- By \cref{thm:condEst-ae-eq-kfPred-fst} and \cref{thm:kfPred-snd-eq-condErrCov}
    the recursion's prediction pair at $t$ is $(\hat x(t \mid t-1), \Sigma(t \mid t-1))$ almost
    surely. The measurement update (Theorem~25.1) gives
    $\hat x(t \mid t) = \hat x(t \mid t-1) + M_t\bigl(y(t) - C\hat x(t \mid t-1)\bigr)$ with
    $M_t = \Sigma(t \mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t \mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$,
    which is the recursion's filtered estimate. -/)]
theorem condEst_ae_eq_kfFilt_fst [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    condEst x y t (t + 1) =ᵐ[volume] fun ω => (kfFilt A B C W V u μ₀ S₀ (fun s => y s ω) t).1 :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).2.2.1

-- The filtered covariance is the filtered error covariance
/-- In the linear Gauss–Markov model, for every `t` and every data sequence, the covariance of
the Kalman filter's filtered estimate is the error covariance `Σ(t | t)` of
`x̂(t | t) = E[x(t) | Y_t]` (`condErrCov x y t (t + 1)`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:kfFilt-snd-eq-condErrCov"
  (title := "The Kalman filter covariance is the error covariance")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\Sigma_{t\mid t}[\eta]$ be the
    filtered covariance at time $t$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfFilt}). Then for every $t \in \mathbb{N}$ and every $\eta$,
    \[
    \Sigma_{t\mid t}[\eta] = \Sigma(t \mid t) ,
    \]
    the error covariance
    $\mathbb{E}\bigl[(x(t) - \hat x(t \mid t))(x(t) - \hat x(t \mid t))^{\mathsf{T}}\bigr]$ of
    $\hat x(t \mid t) = \mathbb{E}[x(t) \mid Y_t]$ (\cref{def:condErrCov}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- By \cref{thm:kfPred-snd-eq-condErrCov} the recursion's prediction covariance at
    $t$ is $\Sigma(t \mid t-1)$, and the measurement update (Theorem~25.1) gives
    $\Sigma(t \mid t) = \Sigma(t \mid t-1) - M_tC\Sigma(t \mid t-1)$, which is the recursion's
    filtered covariance. -/)]
theorem kfFilt_snd_eq_condErrCov [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) (yv : ℕ → Fin p → ℝ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (kfFilt A B C W V u μ₀ S₀ yv t).2 = condErrCov x y t (t + 1) :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).2.2.2.1 yv

-- The conditional law of the state given the outputs so far
/-- In the linear Gauss–Markov model, for every `t`, the conditional distribution of `x(t)` given
`Y_t = (y(0), …, y(t)) = c` is `𝒩(x̂(t | t), Σ(t | t))` (`gaussianMeasurePSD`) for almost every
`c`, with the filtered pair of the Kalman filter run on `c` extended by `0` after `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:condDistrib-ae-eq-kfFilt"
  (title := "The conditional law of the state given the outputs so far")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let
    $(\hat x_{t\mid t}[\eta], \Sigma_{t\mid t}[\eta])$ be the filtered pair at time $t$ of the
    Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$ (\cref{def:kfFilt}). Let
    $t \in \mathbb{N}$ and $Y_t = (y(0), \dots, y(t))$, with values in
    $(\mathbb{R}^p)^{t+1}$; for $c \in (\mathbb{R}^p)^{t+1}$ let $\bar c$ be the sequence
    $c_0, \dots, c_t, 0, 0, \dots$. Then for almost every $c$ with respect to the law of $Y_t$,
    the conditional distribution of $x(t)$ given $Y_t = c$ is
    \[
    \mathcal{N}\bigl(\hat x_{t\mid t}[\bar c], \Sigma_{t\mid t}[\bar c]\bigr)
    \]
    (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- The vector $(x(t), Y_t)$ is jointly Gaussian, possibly degenerate, with
    $\operatorname{Cov}(Y_t) > 0$ (Proposition~25.4), so by Lemma~25.1 the conditional
    distribution of $x(t)$ given $Y_t = c$ is Gaussian with the batch mean, an affine function
    of $c$, and covariance $\Sigma(t \mid t)$. The batch mean evaluated at $Y_t$ is
    $\mathbb{E}[x(t) \mid Y_t]$, which is the filtered estimate almost surely
    (\cref{thm:condEst-ae-eq-kfFilt-fst}); the filtered estimate at $t$ reads only
    $\eta(0), \dots, \eta(t)$, so it may be evaluated at $\bar c$. Two measurable functions of
    $c$ that agree at $Y_t$ almost surely agree for almost every $c$ under the law of $Y_t$. The
    covariance is \cref{thm:kfFilt-snd-eq-condErrCov}. -/)]
theorem condDistrib_ae_eq_kfFilt [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kf := kfFilt A B C W V u μ₀ S₀
    let ext : (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
      fun c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
    condDistrib (x t) (fun ω (i : Fin (t + 1)) => y i ω) volume
      =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
        (fun c => gaussianMeasurePSD (kf (ext c) t).1 (kf (ext c) t).2) :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).2.2.2.2.2.2.2.2.1

-- The conditional law of the next state given the outputs so far
/-- In the linear Gauss–Markov model, for every `t`, the conditional distribution of `x(t+1)`
given `Y_t = (y(0), …, y(t)) = c` is `𝒩(x̂(t+1 | t), Σ(t+1 | t))` (`gaussianMeasurePSD`) for
almost every `c`, with the prediction pair of the Kalman filter run on `c` extended by `0` after
`t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.2. -/
@[blueprint "thm:condDistrib-succ-ae-eq-kfPred"
  (title := "The conditional law of the next state given the outputs so far")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $(\hat x_s[\eta], \Sigma_s[\eta])$
    be the prediction pair at time $s$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}). Let $t \in \mathbb{N}$ and
    $Y_t = (y(0), \dots, y(t))$, with values in $(\mathbb{R}^p)^{t+1}$; for
    $c \in (\mathbb{R}^p)^{t+1}$ let $\bar c$ be the sequence $c_0, \dots, c_t, 0, 0, \dots$.
    Then for almost every $c$ with respect to the law of $Y_t$, the conditional distribution of
    $x(t+1)$ given $Y_t = c$ is
    \[
    \mathcal{N}\bigl(\hat x_{t+1}[\bar c], \Sigma_{t+1}[\bar c]\bigr)
    \]
    (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.2.
  -/)
  (proof := /-- As for \cref{thm:condDistrib-ae-eq-kfFilt}, with $x(t+1)$ in place of $x(t)$:
    the conditional distribution of $x(t+1)$ given $Y_t = c$ is Gaussian with the batch mean
    and covariance $\Sigma(t+1 \mid t)$ (Proposition~25.4, Lemma~25.1); the batch mean at $Y_t$
    is $\mathbb{E}[x(t+1) \mid Y_t]$, which is the prediction $\hat x_{t+1}[y]$ almost surely
    (\cref{thm:condEst-ae-eq-kfPred-fst} at $t+1$), and that prediction reads only
    $\eta(0), \dots, \eta(t)$. The covariance is \cref{thm:kfPred-snd-eq-condErrCov} at
    $t+1$. -/)]
theorem condDistrib_succ_ae_eq_kfPred [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let ext : (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
      fun c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
    condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => y i ω) volume
      =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
        (fun c => gaussianMeasurePSD (kp (ext c) (t + 1)).1 (kp (ext c) (t + 1)).2) :=
  ((kalman_filter A B C W V μ₀ S₀ u x₀ w v hgm).2 t).2.2.2.2.2.2.2.2.2

/-! ### The Riccati recursion of the filter (Proposition 25.6) -/

-- One step of the filter's covariance recursion is the filter Riccati map
/-- The prediction covariances `Σ_t` of the Kalman filter recursion, run on any data sequence,
satisfy `Σ_{t+1} = Ric_f(Σ_t) = AΣ_tAᵀ + W - AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_tAᵀ` (`kfRic`). No
hypothesis is needed: the inverse is Mathlib's, the zero matrix when `CΣ_tCᵀ + V` is singular.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.6. -/
@[blueprint "thm:kfPred-snd-succ"
  (title := "Riccati recursion of the filter")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $u : \mathbb{N} \to \mathbb{R}^m$, $\mu_0 \in \mathbb{R}^n$,
    $\Sigma_0 \in \mathbb{R}^{n\times n}$ and a data sequence
    $\eta : \mathbb{N} \to \mathbb{R}^p$, and let $\Sigma_t$ be the covariance at time $t$ of
    the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}). Then
    for every $t \in \mathbb{N}$,
    \[
    \Sigma_{t+1} = \operatorname{Ric}_f(\Sigma_t) = A\Sigma_tA^{\mathsf{T}} + W -
    A\Sigma_tC^{\mathsf{T}}\bigl(C\Sigma_tC^{\mathsf{T}} + V\bigr)^{-1}C\Sigma_tA^{\mathsf{T}}
    \]
    (\cref{def:kfRic}), where the inverse is taken to be $0$ when
    $C\Sigma_tC^{\mathsf{T}} + V$ is singular.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.6.
  -/)
  (proof := /-- With $M_t = \Sigma_tC^{\mathsf{T}}(C\Sigma_tC^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}) the recursion sets
    $\Sigma_{t+1} = A(\Sigma_t - M_tC\Sigma_t)A^{\mathsf{T}} + W$. Distributing $A$ and
    $A^{\mathsf{T}}$ over the difference gives
    $A\Sigma_tA^{\mathsf{T}} + W - A\Sigma_tC^{\mathsf{T}}(C\Sigma_tC^{\mathsf{T}} + V)^{-1}
    C\Sigma_tA^{\mathsf{T}}$. -/)]
theorem kfPred_snd_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (yv : ℕ → Fin p → ℝ)
    (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ yv (t + 1)).2 = kfRic A C W V (kfPred A B C W V u μ₀ S₀ yv t).2 :=
  (kalman_riccati_recursion A B C W V u μ₀ S₀ yv).2.2.1 t

-- The filter's covariances are the Riccati iterates
/-- The prediction covariances of the Kalman filter recursion, run on any data sequence, are the
iterates of the filter Riccati map from the prior covariance: `Σ_t = Ric_f^t(Σ₀)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.6. -/
@[blueprint "thm:kfPred-snd-eq-iterate-kfRic"
  (title := "The filter covariances are the Riccati iterates")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $u : \mathbb{N} \to \mathbb{R}^m$, $\mu_0 \in \mathbb{R}^n$,
    $\Sigma_0 \in \mathbb{R}^{n\times n}$ and a data sequence
    $\eta : \mathbb{N} \to \mathbb{R}^p$, and let $\Sigma_t$ be the covariance at time $t$ of
    the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}). Then
    for every $t \in \mathbb{N}$,
    \[
    \Sigma_t = \operatorname{Ric}_f^{\,t}(\Sigma_0) ,
    \]
    the $t$-th iterate of the filter Riccati map (\cref{def:kfRic}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.6.
  -/)
  (proof := /-- By induction on $t$: $\Sigma_0$ is the prior covariance, and
    $\Sigma_{t+1} = \operatorname{Ric}_f(\Sigma_t)$ by \cref{thm:kfPred-snd-succ}. -/)]
theorem kfPred_snd_eq_iterate_kfRic (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (yv : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ yv t).2 = (kfRic A C W V)^[t] S₀ :=
  (kalman_riccati_recursion A B C W V u μ₀ S₀ yv).2.2.2.1 t

/-! ### The Joseph form and the optimal gain (Lemma 25.2) -/

-- The Joseph form: completing the square in the gain
/-- For `V = Vᵀ > 0`, `Σ = Σᵀ ≥ 0` and every gain `L`, with `Σ_e = CΣCᵀ + V` and
`L⋆ = AΣCᵀΣ_e⁻¹`: `𝒯_L(Σ) = Ric_f(Σ) + (L - L⋆)Σ_e(L - L⋆)ᵀ` (`kfLyap`, `kfRic`). This is the
filter (dual, `(Aᵀ, Cᵀ)`) form of Chapter 20's completion of squares, `riccatiStep_eq_gain`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.2. -/
@[blueprint "thm:kfLyap-eq-kfRic-add"
  (title := "Joseph form of the filter Riccati map")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$ and
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Put
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V$ and $L^\star = A\Sigma C^{\mathsf{T}}\Sigma_e^{-1}$.
    Then for every $L \in \mathbb{R}^{n\times p}$,
    \[
    \mathcal{T}_L(\Sigma) = \operatorname{Ric}_f(\Sigma) + (L - L^\star)\Sigma_e(L -
    L^\star)^{\mathsf{T}}
    \]
    (\cref{def:kfLyap}, \cref{def:kfRic}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.2.
  -/)
  (proof := /-- $\Sigma_e > 0$ is invertible and symmetric. Put $Z = A\Sigma C^{\mathsf{T}}$, so
    $L^\star = Z\Sigma_e^{-1}$. Expanding,
    $\mathcal{T}_L(\Sigma) = A\Sigma A^{\mathsf{T}} + W - LZ^{\mathsf{T}} - ZL^{\mathsf{T}} +
    L\Sigma_eL^{\mathsf{T}}$, while
    $(L - Z\Sigma_e^{-1})\Sigma_e(L - Z\Sigma_e^{-1})^{\mathsf{T}} = L\Sigma_eL^{\mathsf{T}} -
    LZ^{\mathsf{T}} - ZL^{\mathsf{T}} + Z\Sigma_e^{-1}Z^{\mathsf{T}}$. Subtracting leaves
    $A\Sigma A^{\mathsf{T}} + W - Z\Sigma_e^{-1}Z^{\mathsf{T}} = \operatorname{Ric}_f(\Sigma)$.
    -/)]
theorem kfLyap_eq_kfRic_add (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (L : Matrix (Fin n) (Fin p) ℝ) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    kfLyap A C W V L S = kfRic A C W V S + (L - Ls) * Se * (L - Ls)ᵀ :=
  (kfRic_joseph_form A C W V hV S hS).1 L

-- The filter Riccati map is the covariance map of the optimal gain
/-- For `V = Vᵀ > 0` and `Σ = Σᵀ ≥ 0`, with `L⋆ = AΣCᵀ(CΣCᵀ + V)⁻¹`: `Ric_f(Σ) = 𝒯_{L⋆}(Σ)`. This
is the filter (dual, `(Aᵀ, Cᵀ)`) form of the third part of Chapter 20's `riccatiStep_eq_gain`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.2. -/
@[blueprint "thm:kfRic-eq-kfLyap"
  (title := "The filter Riccati map is the covariance map of the optimal gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$ and
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Put
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V$ and $L^\star = A\Sigma C^{\mathsf{T}}\Sigma_e^{-1}$.
    Then
    \[
    \operatorname{Ric}_f(\Sigma) = \mathcal{T}_{L^\star}(\Sigma)
    \]
    (\cref{def:kfRic}, \cref{def:kfLyap}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.2.
  -/)
  (proof := /-- Take $L = L^\star$ in \cref{thm:kfLyap-eq-kfRic-add}: the quadratic term
    vanishes. -/)]
theorem kfRic_eq_kfLyap (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    kfRic A C W V S = kfLyap A C W V Ls S :=
  (kfRic_joseph_form A C W V hV S hS).2.1

-- The optimal gain minimizes the error covariance
/-- For `V = Vᵀ > 0`, `Σ = Σᵀ ≥ 0` and every gain `L`: `Ric_f(Σ) ≤ 𝒯_L(Σ)` in the Loewner order.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.2. -/
@[blueprint "thm:posSemidef-kfLyap-sub-kfRic"
  (title := "The optimal gain minimizes the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$ and
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Then for every
    $L \in \mathbb{R}^{n\times p}$,
    \[
    \operatorname{Ric}_f(\Sigma) \le \mathcal{T}_L(\Sigma) ,
    \]
    that is, $\mathcal{T}_L(\Sigma) - \operatorname{Ric}_f(\Sigma)$ is positive semidefinite
    (\cref{def:kfRic}, \cref{def:kfLyap}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.2.
  -/)
  (proof := /-- By \cref{thm:kfLyap-eq-kfRic-add} the difference is
    $(L - L^\star)\Sigma_e(L - L^\star)^{\mathsf{T}}$, a congruence of
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V > 0$, hence positive semidefinite. -/)]
theorem posSemidef_kfLyap_sub_kfRic (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    (kfLyap A C W V L S - kfRic A C W V S).PosSemidef :=
  (kfRic_joseph_form A C W V hV S hS).2.2.1 L

-- The optimal gain is the only minimizer
/-- For `V = Vᵀ > 0`, `Σ = Σᵀ ≥ 0` and every gain `L`, with `L⋆ = AΣCᵀ(CΣCᵀ + V)⁻¹`:
`𝒯_L(Σ) = Ric_f(Σ)` if and only if `L = L⋆`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.2. -/
@[blueprint "thm:kfLyap-eq-kfRic-iff"
  (title := "The optimal gain is the only minimizer")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$ and
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Put
    $\Sigma_e = C\Sigma C^{\mathsf{T}} + V$ and $L^\star = A\Sigma C^{\mathsf{T}}\Sigma_e^{-1}$.
    Then for every $L \in \mathbb{R}^{n\times p}$,
    \[
    \mathcal{T}_L(\Sigma) = \operatorname{Ric}_f(\Sigma) \iff L = L^\star
    \]
    (\cref{def:kfLyap}, \cref{def:kfRic}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.2.
  -/)
  (proof := /-- By \cref{thm:kfLyap-eq-kfRic-add}, $\mathcal{T}_L(\Sigma) =
    \operatorname{Ric}_f(\Sigma)$ exactly when $X\Sigma_eX^{\mathsf{T}} = 0$ for
    $X = L - L^\star$. Since $\Sigma_e > 0$, the $i$-th diagonal entry
    $x_i^{\mathsf{T}}\Sigma_ex_i$ ($x_i$ the $i$-th row of $X$) vanishes only for $x_i = 0$, so
    $X\Sigma_eX^{\mathsf{T}} = 0$ forces $X = 0$; the converse is immediate. -/)]
theorem kfLyap_eq_kfRic_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (L : Matrix (Fin n) (Fin p) ℝ) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    kfLyap A C W V L S = kfRic A C W V S ↔ L = Ls :=
  (kfRic_joseph_form A C W V hV S hS).2.2.2.1 L

-- The filter Riccati map is monotone
/-- For `V = Vᵀ > 0`, the filter Riccati map is monotone: `0 ≤ Σ ≤ Σ'` implies
`Ric_f(Σ) ≤ Ric_f(Σ')` in the Loewner order. (George's helper of the same name and statement,
from the chapter file, used in Example 25.4.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 25.2. -/
@[blueprint "thm:kfRic-mono"
  (title := "The filter Riccati map is monotone")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$ and $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$, and
    let $\Sigma, \Sigma' \in \mathbb{R}^{n\times n}$ with $0 \le \Sigma \le \Sigma'$ (that is,
    $\Sigma$ and $\Sigma' - \Sigma$ symmetric positive semidefinite). Then
    \[
    \operatorname{Ric}_f(\Sigma) \le \operatorname{Ric}_f(\Sigma')
    \]
    (\cref{def:kfRic}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~25.2.
  -/)
  (proof := /-- $\Sigma' \ge 0$ as a sum of positive semidefinite matrices. Let
    $L' = A\Sigma'C^{\mathsf{T}}(C\Sigma'C^{\mathsf{T}} + V)^{-1}$. By
    \cref{thm:posSemidef-kfLyap-sub-kfRic} and \cref{thm:kfRic-eq-kfLyap},
    \[
    \operatorname{Ric}_f(\Sigma) \le \mathcal{T}_{L'}(\Sigma) \le \mathcal{T}_{L'}(\Sigma') =
    \operatorname{Ric}_f(\Sigma') ,
    \]
    the middle inequality because $\mathcal{T}_{L'}(\Sigma') - \mathcal{T}_{L'}(\Sigma) =
    (A - L'C)(\Sigma' - \Sigma)(A - L'C)^{\mathsf{T}} \ge 0$. -/)]
theorem kfRic_mono {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    {S S' : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (h : (S' - S).PosSemidef) :
    (kfRic A C W V S' - kfRic A C W V S).PosSemidef :=
  (kfRic_joseph_form A C W V hV S hS).2.2.2.2 S' h

/-! ### The Kalman filter as an observer (Proposition 25.7) -/

-- The filter's prediction in observer form
/-- In the linear Gauss–Markov model, the predictions of the Kalman filter recursion, run on any
data sequence `y`, satisfy `x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L_t(y(t) - Cx̂(t | t-1))` with the
observer gain `L_t = AM_t = A kfGain C V Σ_t`, `Σ_t` the filter's (data-independent) prediction
covariance.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.7. -/
@[blueprint "thm:kfPred-fst-succ-eq-observer"
  (title := "The Kalman filter as an observer")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}), and
    $u : \mathbb{N} \to \mathbb{R}^m$ a deterministic input. For a data sequence
    $\eta : \mathbb{N} \to \mathbb{R}^p$ let $(\hat x_t[\eta], \Sigma_t[\eta])$ be the
    prediction pair at time $t$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}), and put $\Sigma_t = \Sigma_t[0]$ and
    \[
    L_t = AM_t = A\Sigma_tC^{\mathsf{T}}\bigl(C\Sigma_tC^{\mathsf{T}} + V\bigr)^{-1}
    \]
    (\cref{def:kfGain}). Then for every $t \in \mathbb{N}$ and every $\eta$,
    \[
    \hat x_{t+1}[\eta] = A\hat x_t[\eta] + Bu(t) + L_t\bigl(\eta(t) - C\hat x_t[\eta]\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.7.
  -/)
  (proof := /-- The covariances of the recursion do not depend on the data, so
    $\Sigma_t[\eta] = \Sigma_t$ and the recursion's gain at $t$ is $M_t$. By definition
    $\hat x_{t+1}[\eta] = A\bigl(\hat x_t[\eta] + M_t(\eta(t) - C\hat x_t[\eta])\bigr) + Bu(t)$;
    distributing $A$ gives the observer form with $L_t = AM_t$. -/)]
theorem kfPred_fst_succ_eq_observer [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) (yv : ℕ → Fin p → ℝ) :
    let kp := kfPred A B C W V u μ₀ S₀
    let Lt := A * kfGain C V (kp 0 t).2
    (kp yv (t + 1)).1 = A *ᵥ (kp yv t).1 + B *ᵥ u t + Lt *ᵥ (yv t - C *ᵥ (kp yv t).1) :=
  (kalman_filter_observer_form A B C W V μ₀ S₀ u x₀ w v hgm t).2.1 yv

-- The prediction error recursion
/-- In the linear Gauss–Markov model, the prediction error of the Kalman filter run on the
observed outputs obeys `x̃(t+1 | t) = (A - L_tC)x̃(t | t-1) + w(t) - L_tv(t)` at every outcome,
with `x̃(t | t-1) = x(t) - x̂(t | t-1)` and the observer gain `L_t = A kfGain C V Σ_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.7. -/
@[blueprint "thm:gmState-succ-sub-kfPred-fst-succ"
  (title := "The prediction error recursion of the Kalman filter")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $(\hat x_t[\eta], \Sigma_t[\eta])$ be
    the prediction pair at time $t$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}), put $\Sigma_t = \Sigma_t[0]$ and
    $L_t = A\Sigma_tC^{\mathsf{T}}(C\Sigma_tC^{\mathsf{T}} + V)^{-1}$ (\cref{def:kfGain}), and
    let $\tilde x(t \mid t-1) = x(t) - \hat x_t[y]$ be the prediction error of the recursion run
    on the observed outputs. Then for every $t \in \mathbb{N}$ and every $\omega \in \Omega$,
    \[
    \tilde x(t+1 \mid t) = (A - L_tC)\,\tilde x(t \mid t-1) + w(t) - L_tv(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.7.
  -/)
  (proof := /-- Subtract the observer form \cref{thm:kfPred-fst-succ-eq-observer} (with
    $\eta = y(\omega)$) from $x(t+1) = Ax(t) + Bu(t) + w(t)$ and use
    $y(t) - C\hat x_t[y] = C\tilde x(t \mid t-1) + v(t)$:
    $\tilde x(t+1 \mid t) = A\tilde x(t \mid t-1) + w(t) - L_t\bigl(C\tilde x(t \mid t-1) +
    v(t)\bigr)$. -/)]
theorem gmState_succ_sub_kfPred_fst_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) (ω : Ω) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let Lt := A * kfGain C V (kp 0 t).2
    x (t + 1) ω - (kp (fun s => y s ω) (t + 1)).1 =
      (A - Lt * C) *ᵥ (x t ω - (kp (fun s => y s ω) t).1) + w t ω - Lt *ᵥ v t ω :=
  (kalman_filter_observer_form A B C W V μ₀ S₀ u x₀ w v hgm t).2.2.1 ω

-- The prediction covariance is the covariance map of the observer gain
/-- In the linear Gauss–Markov model, the prediction covariances of the Kalman filter satisfy
`Σ_{t+1} = 𝒯_{L_t}(Σ_t)` (`kfLyap`) with the observer gain `L_t = A kfGain C V Σ_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.7. -/
@[blueprint "thm:kfPred-snd-succ-eq-kfLyap"
  (title := "The filter covariance is the covariance map of the observer gain")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}), and
    $u : \mathbb{N} \to \mathbb{R}^m$ a deterministic input. Let $\Sigma_t$ be the covariance at
    time $t$ of the Kalman filter recursion run on the zero data sequence from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}) and
    $L_t = A\Sigma_tC^{\mathsf{T}}(C\Sigma_tC^{\mathsf{T}} + V)^{-1}$ (\cref{def:kfGain}). Then
    for every $t \in \mathbb{N}$,
    \[
    \Sigma_{t+1} = \mathcal{T}_{L_t}(\Sigma_t) = (A - L_tC)\Sigma_t(A - L_tC)^{\mathsf{T}} + W +
    L_tVL_t^{\mathsf{T}}
    \]
    (\cref{def:kfLyap}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.7.
  -/)
  (proof := /-- In the model $W \ge 0$, $V > 0$ and $\Sigma_0 \ge 0$, so every $\Sigma_t \ge 0$.
    By \cref{thm:kfPred-snd-succ}, $\Sigma_{t+1} = \operatorname{Ric}_f(\Sigma_t)$, and by
    \cref{thm:kfRic-eq-kfLyap} this is $\mathcal{T}_{L^\star}(\Sigma_t)$ with
    $L^\star = A\Sigma_tC^{\mathsf{T}}(C\Sigma_tC^{\mathsf{T}} + V)^{-1} = L_t$. -/)]
theorem kfPred_snd_succ_eq_kfLyap [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let kp := kfPred A B C W V u μ₀ S₀
    let Lt := A * kfGain C V (kp 0 t).2
    (kp 0 (t + 1)).2 = kfLyap A C W V Lt (kp 0 t).2 :=
  (kalman_filter_observer_form A B C W V μ₀ S₀ u x₀ w v hgm t).2.2.2

/-! ### The innovations (Proposition 25.8) -/

-- The innovation is Gaussian
/-- In the linear Gauss–Markov model, the innovation `e(t) = y(t) - Cx̂(t | t-1)` of the Kalman
filter run on the observed outputs is `𝒩(0, CΣ_tCᵀ + V)`, `Σ_t` the filter's prediction
covariance.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.8. -/
@[blueprint "thm:isGaussianVec-innovation"
  (title := "The innovation is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $(\hat x_t[\eta], \Sigma_t[\eta])$ be
    the prediction pair at time $t$ of the Kalman filter recursion run on $\eta$ from
    $(\mu_0, \Sigma_0)$ (\cref{def:kfPred}), put $\Sigma_t = \Sigma_t[0]$, and let
    $e(t) = y(t) - C\hat x_t[y]$ be the innovations of the recursion run on the observed
    outputs. Then for every $t \in \mathbb{N}$,
    \[
    e(t) \sim \mathcal{N}\bigl(0, C\Sigma_tC^{\mathsf{T}} + V\bigr)
    \]
    (\cref{def:isGaussianVec}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.8.
  -/)
  (proof := /-- Almost surely $e(t) = C\tilde x(t \mid t-1) + v(t)$ with
    $\tilde x(t \mid t-1) = x(t) - \mathbb{E}[x(t) \mid Y_{t-1}]$
    (\cref{thm:condEst-ae-eq-kfPred-fst}). The error $\tilde x(t \mid t-1)$ has mean $0$ and
    covariance $\Sigma(t \mid t-1) = \Sigma_t$ (\cref{thm:kfPred-snd-eq-condErrCov}) and is
    independent of $v(t)$, which is $\mathcal{N}(0, V)$. Both are affine in one standard
    Gaussian vector, so $e(t)$ is Gaussian in the extended sense with mean $0$ and covariance
    $C\Sigma_tC^{\mathsf{T}} + V$; this covariance is positive definite since $V > 0$, so
    $e(t) \sim \mathcal{N}(0, C\Sigma_tC^{\mathsf{T}} + V)$. -/)]
theorem isGaussianVec_innovation [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    IsGaussianVec (e t) 0 (C * (kp 0 t).2 * Cᵀ + V) :=
  (kalman_innovations A B C W V μ₀ S₀ u x₀ w v hgm t).1

-- The innovation is independent of the past outputs
/-- In the linear Gauss–Markov model, the innovation `e(t) = y(t) - Cx̂(t | t-1)` of the Kalman
filter run on the observed outputs is independent of `Y_{t-1} = (y(0), …, y(t-1))` (empty for
`t = 0`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.8. -/
@[blueprint "thm:indepFun-innovation-outputs"
  (title := "The innovation is independent of the past outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\hat x_t[\eta]$ be the prediction at
    time $t$ of the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$
    (\cref{def:kfPred}), and let $e(t) = y(t) - C\hat x_t[y]$ be the innovations of the
    recursion run on the observed outputs. Then for every $t \in \mathbb{N}$, $e(t)$ is
    independent of $Y_{t-1} = (y(0), \dots, y(t-1))$ (a constant for $t = 0$).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.8.
  -/)
  (proof := /-- Almost surely $e(t) = C\tilde x(t \mid t-1) + v(t)$, where $\tilde x(t \mid t-1)$
    is the error of the batch estimate, uncorrelated with $Y_{t-1}$, and $v(t)$ is independent
    of the past, so $e(t)$ is uncorrelated with $Y_{t-1}$. The innovation and $Y_{t-1}$ are
    affine in one standard Gaussian vector (the initial state and the noises up to time $t$),
    and jointly Gaussian vectors that are uncorrelated are independent. Independence passes to
    $e(t)$ itself, which equals this vector almost surely. -/)]
theorem indepFun_innovation_outputs [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    IndepFun (e t) (fun ω (i : Fin t) => y i ω) :=
  (kalman_innovations A B C W V μ₀ S₀ u x₀ w v hgm t).2.1

-- The innovations are independent
/-- In the linear Gauss–Markov model, the innovations `e(0), …, e(t)` of the Kalman filter run on
the observed outputs are (mutually) independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.8. -/
@[blueprint "thm:iIndepFun-innovations"
  (title := "The innovations are independent")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov
    model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let
    $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input, $x(t)$ the states
    (\cref{def:gmState}) and $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). For a
    data sequence $\eta : \mathbb{N} \to \mathbb{R}^p$ let $\hat x_t[\eta]$ be the prediction at
    time $t$ of the Kalman filter recursion run on $\eta$ from $(\mu_0, \Sigma_0)$
    (\cref{def:kfPred}), and let $e(t) = y(t) - C\hat x_t[y]$ be the innovations of the
    recursion run on the observed outputs. Then for every $t \in \mathbb{N}$, the random vectors
    $e(0), e(1), \dots, e(t)$ are (mutually) independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.8.
  -/)
  (proof := /-- Up to almost sure equality, every $e(s)$, $s \le t$, is affine in one standard
    Gaussian vector. For $r < s$, $e(r)$ is an affine function of $Y_r$, which is part of
    $Y_{s-1}$, and $e(s)$ is uncorrelated with $Y_{s-1}$ (proof of
    \cref{thm:indepFun-innovation-outputs}); so the $e(s)$ are pairwise uncorrelated. Vectors
    affine in one standard Gaussian vector that are pairwise uncorrelated are mutually
    independent. -/)]
theorem iIndepFun_innovations [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    iIndepFun (fun i : Fin (t + 1) => e i) :=
  (kalman_innovations A B C W V μ₀ S₀ u x₀ w v hgm t).2.2.1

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

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 25 results, one theorem per part (the filter algebraic Riccati equation, the
steady-state Kalman filter)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 25.3 (`isFilterARESolution_spec`, wrapped by `are_spec`), Theorem 25.3
(`kalman_steady_state`, wrapped by `steady`) and Proposition 25.9 (`steadyState_filter_error`,
wrapped by `ssfilter`).

Theorem 25.3 is chapter 21 for the dual data `(A', B', Q', R') = (Aᵀ, Cᵀ, GGᵀ, V)`: the filter
Riccati map is the Riccati step of the dual data (George's `kfRic_eq_riccatiStep`), `(A, C)`
detectable is `(Aᵀ, Cᵀ)` stabilizable and `(A, G)` stabilizable is `(Aᵀ, Gᵀ)` detectable
(George's `isDetectableDT_iff_transpose`), the dual regulator gain is `-Lᵀ` and the dual closed
loop is `(A - LC)ᵀ`. Each part's docstring names the chapter 21 theorem it is the dual of.

Parts that get no theorem here:
- In Definition 25.3, `IsFilterARESolution A C W V S ↔ S ≥ 0 ∧ S = AΣAᵀ + W - …` is the
  unfolding of `IsFilterARESolution` and `kfRic` (`Iff.rfl`); the definition is tagged in
  `attrs_D.lean`.
- In Theorem 25.3, "`A - LC` is Schur, `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`" is the second half of
  `isStabilizingFilterARE_of_tendsto_iterate_kfRic` read through `isStabilizingFilterARE_iff`;
  "`Σ̂` is the only stabilizing solution" is `eq_of_isFilterARESolution_of_tendsto_iterate_kfRic`
  applied to the first half `hS.1` of a stabilizing solution (stabilizing solutions are
  solutions by definition).

Hypotheses dropped (parts that never use them):
- Proposition 25.9, the error recursion (`gmState_sub_observerPred_succ`): it holds for every
  gain `L` and needs none of George's hypotheses (the book: "it did not use the optimality of
  the gain"); George's proof.
- Proposition 25.9, the matrix facts (`isSchur_of_isFilterARESolution`,
  `eq_stein_of_isFilterARESolution`, `eq_of_stein_of_isFilterARESolution`): they use only
  `V > 0` (the first clause of `IsGaussMarkov`) of the model, which they assume instead; the
  Stein identity `Σ̂ = (A - LC)Σ̂(A - LC)ᵀ + W + LVLᵀ` holds for every `W`.
- Proposition 25.9, the noise covariance and independence: `B`, `u` and `ξ` do not enter them.

Conventions: `W = GGᵀ`; the Riccati iterates from `Σ₀` are `(kfRic A C W V)^[t] Σ₀` (the book's
`Σ(t | t-1)` for the model with initial covariance `Σ₀`); the limit `Σ̂` of the iterates from `0`
enters as the hypothesis that they tend to `Σ̂` (limits are unique); "controllable" is
`∃ N, ControllableIn A G N`; the steady-state gain is `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. -/

/-! ### The filter algebraic Riccati equation (Definition 25.3) -/

-- A stabilizing solution: a solution whose error matrix A - LC is Schur
/-- `Σ` is a stabilizing solution of the filter algebraic Riccati equation
(`IsStabilizingFilterARE`) if and only if it is a solution (`IsFilterARESolution`) and the error
matrix `A - LC`, with gain `L = AΣCᵀ(CΣCᵀ + V)⁻¹`, is Schur.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 25.3. -/
@[blueprint "thm:isStabilizingFilterARE-iff"
  (title := "Stabilizing solutions of the filter Riccati equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W, \Sigma \in \mathbb{R}^{n\times n}$ and $V \in \mathbb{R}^{p\times p}$, and let
    $L = A\Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$. Then $\Sigma$ is a stabilizing
    solution of the filter algebraic Riccati equation (\cref{def:isStabilizingFilterARE}) if and
    only if $\Sigma$ solves the filter algebraic Riccati equation
    (\cref{def:isFilterARESolution}) and
    \[
    A - LC \text{ is Schur (\cref{def:stability-isSchur})} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~25.3.
  -/)
  (proof := /-- By definition, $\Sigma$ is stabilizing if it is a solution and $A - AMC$ is
    Schur, where $M = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}). Matrix multiplication is associative, so $AM = L$ and
    $A - AMC = A - LC$. -/)]
theorem isStabilizingFilterARE_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingFilterARE A C W V S ↔ IsFilterARESolution A C W V S ∧
      IsSchur (A - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C) :=
  (isFilterARESolution_spec A C W V S).2

/-! ### Convergence of the filter Riccati recursion (Theorem 25.3) -/

-- The Riccati iterates from 0 increase
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable. The Riccati
iterates `Σ(t | t-1) = Ric_fᵗ(0)` (`kfRic`) increase: `Σ(t+1 | t) - Σ(t | t-1)` is positive
semidefinite for every `t`. This is the dual of chapter 21's
`iterate_riccatiStep_succ_sub_posSemidef` (Theorem 21.1) at `(Aᵀ, Cᵀ, W, V)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:iterate-kfRic-succ-sub-posSemidef"
  (title := "The filter Riccati iterates increase")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\Sigma(t\mid t-1) =
    \operatorname{Ric}_f^{\,t}(0)$ be the iterates of the filter Riccati map of $(A, C, W, V)$
    (\cref{def:kfRic}) from $0$. Then for every $t \in \mathbb{N}$,
    \[
    \Sigma(t+1\mid t) - \Sigma(t\mid t-1) = \bigl(\Sigma(t+1\mid t) - \Sigma(t\mid
    t-1)\bigr)^{\mathsf{T}} \ge 0 ,
    \]
    that is, $0 = \Sigma(0\mid {-1}) \le \Sigma(1\mid 0) \le \Sigma(2\mid 1) \le \cdots$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- Expanding both maps, $\operatorname{Ric}_f$ for $(A, C, W, V)$ is the Riccati
    step (\cref{def:riccatiStep}) for the dual data $A' = A^{\mathsf{T}}$,
    $B' = C^{\mathsf{T}}$, $Q' = W$, $R' = V$, so the iterates are the Riccati iterates of the
    dual data from $0$. Transposing the PBH rank test, $(A, C)$ is detectable if and only if
    $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is stabilizable; $W = GG^{\mathsf{T}} \ge 0$ and $V > 0$.
    Apply \cref{thm:iterate-riccatiStep-succ-sub-posSemidef} to the dual data. -/)]
theorem iterate_kfRic_succ_sub_posSemidef {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G) (t : ℕ) :
    ((kfRic A C (G * Gᵀ) V)^[t + 1] 0 - (kfRic A C (G * Gᵀ) V)^[t] 0).PosSemidef :=
  (kalman_steady_state A C G V hV hdet hstab).1 t

-- The Riccati iterates from 0 converge
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable. The Riccati
iterates `Ric_fᵗ(0)` (`kfRic`) converge to some matrix `Σ̂`. This is the dual of chapter 21's
`exists_tendsto_iterate_riccatiStep` (Theorem 21.1) at `(Aᵀ, Cᵀ, W, V)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:exists-tendsto-iterate-kfRic"
  (title := "The filter Riccati iterates converge")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}). Then there is
    $\hat\Sigma \in \mathbb{R}^{n\times n}$ with
    \[
    \operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- The iterates are the Riccati iterates from $0$ of the dual data
    $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$, and $(A^{\mathsf{T}}, C^{\mathsf{T}})$ is
    stabilizable (see \cref{thm:iterate-kfRic-succ-sub-posSemidef}). Apply
    \cref{thm:exists-tendsto-iterate-riccatiStep} to the dual data. -/)]
theorem exists_tendsto_iterate_kfRic {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G) :
    ∃ Sh : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh) := by
  obtain ⟨-, Sh, hSh, -⟩ := kalman_steady_state A C G V hV hdet hstab
  exact ⟨Sh, hSh⟩

-- The limit solves the filter algebraic Riccati equation
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` be the
limit of the Riccati iterates `Ric_fᵗ(0)` (`kfRic`). Then `Σ̂ = Σ̂ᵀ ≥ 0` solves the filter
algebraic Riccati equation (`IsFilterARESolution`). This is the dual of chapter 21's
`posSemidef_of_tendsto_iterate_riccatiStep` and `isDARESolution_of_tendsto_iterate_riccatiStep`
(Theorem 21.1) at `(Aᵀ, Cᵀ, W, V)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:isFilterARESolution-of-tendsto-iterate-kfRic"
  (title := "The limit of the filter Riccati iterates solves the ARE")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}) and let
    $\operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma$
    (\cref{thm:exists-tendsto-iterate-kfRic}). Then $\hat\Sigma$ solves the filter algebraic
    Riccati equation (\cref{def:isFilterARESolution}): $\hat\Sigma = \hat\Sigma^{\mathsf{T}} \ge 0$
    and
    \[
    \hat\Sigma = A\hat\Sigma A^{\mathsf{T}} + W - A\hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma
    C^{\mathsf{T}} + V\bigr)^{-1}C\hat\Sigma A^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- $\hat\Sigma$ is the limit of the Riccati iterates from $0$ of the dual data
    $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$, with $(A^{\mathsf{T}}, C^{\mathsf{T}})$
    stabilizable. By \cref{thm:posSemidef-of-tendsto-iterate-riccatiStep} it is symmetric
    positive semidefinite, and by \cref{thm:isDARESolution-of-tendsto-iterate-riccatiStep} it is
    a fixed point of the dual Riccati step, which is $\operatorname{Ric}_f$. -/)]
theorem isFilterARESolution_of_tendsto_iterate_kfRic {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh)) :
    IsFilterARESolution A C (G * Gᵀ) V Sh := by
  obtain ⟨-, P, hP, hARE, -⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := tendsto_nhds_unique hSh hP
  exact hARE

-- The limit is a stabilizing solution
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` be the
limit of the Riccati iterates `Ric_fᵗ(0)` (`kfRic`). Then `Σ̂` is a stabilizing solution of the
filter algebraic Riccati equation (`IsStabilizingFilterARE`): `A - LC` is Schur,
`L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. This is the dual of chapter 21's
`isStabilizingDARESolution_of_tendsto_riccati` (Theorem 21.2) at `(Aᵀ, Cᵀ, W, V)` with
`C' = Gᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:isStabilizingFilterARE-of-tendsto-iterate-kfRic"
  (title := "The limit of the filter Riccati iterates is stabilizing")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}) and let
    $\operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma$
    (\cref{thm:exists-tendsto-iterate-kfRic}). Then $\hat\Sigma$ is a stabilizing solution of the
    filter algebraic Riccati equation (\cref{def:isStabilizingFilterARE}): it is a solution and,
    with $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$,
    \[
    A - LC \text{ is Schur (\cref{def:stability-isSchur})} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- $\hat\Sigma$ is a solution by
    \cref{thm:isFilterARESolution-of-tendsto-iterate-kfRic}. For the dual data $A' =
    A^{\mathsf{T}}$, $B' = C^{\mathsf{T}}$, $Q' = W = C'^{\mathsf{T}}C'$
    with $C' = G^{\mathsf{T}}$, $R' = V$: $(A', B')$ is stabilizable and $(A', C')$ is
    detectable (transpose the PBH rank tests; $(A, G)$ is stabilizable). By
    \cref{thm:isStabilizingDARESolution-of-tendsto-riccati}, $A' + B'K'$ is Schur, where
    $K' = -(V + C\hat\Sigma C^{\mathsf{T}})^{-1}C\hat\Sigma A^{\mathsf{T}} = -L^{\mathsf{T}}$
    ($\hat\Sigma$ and $V$ are symmetric). So $(A - LC)^{\mathsf{T}} = A' + B'K'$ is Schur, and a
    matrix and its transpose have the same eigenvalues. -/)]
theorem isStabilizingFilterARE_of_tendsto_iterate_kfRic {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh)) :
    IsStabilizingFilterARE A C (G * Gᵀ) V Sh := by
  obtain ⟨-, P, hP, -, -, hstabP, -⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := tendsto_nhds_unique hSh hP
  exact hstabP

-- The limit is the only positive semidefinite solution
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` be the
limit of the Riccati iterates `Ric_fᵗ(0)` (`kfRic`). Then every solution `Σ` of the filter
algebraic Riccati equation (`IsFilterARESolution`, which includes `Σ ≥ 0`) equals `Σ̂`. In
particular `Σ̂` is the only stabilizing solution. This is the dual of chapter 21's
`eq_of_isDARESolution_of_posSemidef_of_tendsto_riccati` (Theorem 21.2) at `(Aᵀ, Cᵀ, W, V)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:eq-of-isFilterARESolution-of-tendsto-iterate-kfRic"
  (title := "Uniqueness of the solution of the filter Riccati equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}) and let
    $\operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma$
    (\cref{thm:exists-tendsto-iterate-kfRic}). If $\Sigma \in \mathbb{R}^{n\times n}$ solves the
    filter algebraic Riccati equation (\cref{def:isFilterARESolution}), then
    \[
    \Sigma = \hat\Sigma .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ and $V > 0$ give
    $V + C\Sigma C^{\mathsf{T}} > 0$, so $\Sigma$ solves the DARE (\cref{def:isDARESolution})
    of the dual data $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$, whose Riccati step is
    $\operatorname{Ric}_f$; $W = C'^{\mathsf{T}}C'$ with $C' = G^{\mathsf{T}}$, and the dual
    pairs are stabilizable and detectable (see
    \cref{thm:isStabilizingFilterARE-of-tendsto-iterate-kfRic}). Apply
    \cref{thm:eq-of-isDARESolution-of-posSemidef-of-tendsto-riccati} to the dual data. -/)]
theorem eq_of_isFilterARESolution_of_tendsto_iterate_kfRic {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef) (hdet : IsDetectableDT A C)
    (hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsFilterARESolution A C (G * Gᵀ) V S) : S = Sh := by
  obtain ⟨-, P, hP, -, -, -, huniq, -⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := tendsto_nhds_unique hSh hP
  exact huniq S hS

-- The limit is positive definite iff (A, G) is controllable
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` be the
limit of the Riccati iterates `Ric_fᵗ(0)` (`kfRic`). Then `Σ̂ > 0` if and only if `(A, G)` is
controllable (`ControllableIn A G N` for some `N`). This is the dual of chapter 21's
`posDef_iff_rank_observabilityMatrix_of_tendsto_riccati` (Theorem 21.2) at `(Aᵀ, Cᵀ, W, V)` with
`C' = Gᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:posDef-iff-controllableIn-of-tendsto-iterate-kfRic"
  (title := "The filter Riccati limit is positive definite iff controllable")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}) and let
    $\operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma$
    (\cref{thm:exists-tendsto-iterate-kfRic}). Then
    \[
    \hat\Sigma > 0 \iff x(t+1) = Ax(t) + Gu(t) \text{ is controllable in } N \text{ steps for
    some } N \in \mathbb{N}
    \]
    (\cref{def:controllableIn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- For the dual data $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$ with
    $W = C'^{\mathsf{T}}C'$, $C' = G^{\mathsf{T}}$,
    \cref{thm:posDef-iff-rank-observabilityMatrix-of-tendsto-riccati} gives $\hat\Sigma > 0$ if
    and only if $\operatorname{rank}\mathcal{O}(A^{\mathsf{T}}, G^{\mathsf{T}}) = n$. The
    observability matrix of $(A^{\mathsf{T}}, G^{\mathsf{T}})$ is the transpose of the
    controllability matrix of $(A, G)$, which has the same rank, and
    $\operatorname{rank}\mathcal{C}(A, G) = n$ if and only if $(A, G)$ is controllable in some
    number of steps (the discrete-time rank test). -/)]
theorem posDef_iff_controllableIn_of_tendsto_iterate_kfRic {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : V.PosDef) (hdet : IsDetectableDT A C)
    (hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh)) :
    Sh.PosDef ↔ ∃ N, ControllableIn A G N := by
  obtain ⟨-, P, hP, -, -, -, -, -, hpd, -⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := tendsto_nhds_unique hSh hP
  exact hpd

-- The Riccati iterates from any Σ₀ ≥ 0 converge to the same limit
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` be the
limit of the Riccati iterates `Ric_fᵗ(0)` (`kfRic`). Then for every `Σ₀ ≥ 0` the iterates
`Ric_fᵗ(Σ₀)` also tend to `Σ̂`. This is the dual of chapter 21's
`tendsto_iterate_riccatiStep_of_posSemidef` (Corollary 21.1) at `(Aᵀ, Cᵀ, W, V)` with
`C' = Gᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 25.3. -/
@[blueprint "thm:tendsto-iterate-kfRic-of-posSemidef"
  (title := "Convergence of the filter Riccati iterates from any initial covariance")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\operatorname{Ric}_f$ be the filter Riccati
    map of $(A, C, W, V)$ (\cref{def:kfRic}) and let
    $\operatorname{Ric}_f^{\,t}(0) \to \hat\Sigma$
    (\cref{thm:exists-tendsto-iterate-kfRic}). Let $\Sigma_0 = \Sigma_0^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$. Then
    \[
    \operatorname{Ric}_f^{\,t}(\Sigma_0) \to \hat\Sigma \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~25.3.
  -/)
  (proof := /-- The iterates from $\Sigma_0$ are the Riccati iterates of the dual data
    $(A^{\mathsf{T}}, C^{\mathsf{T}}, W, V)$ from the terminal weight $\Sigma_0$, with
    $W = C'^{\mathsf{T}}C'$, $C' = G^{\mathsf{T}}$, and the dual pairs stabilizable and
    detectable (see \cref{thm:isStabilizingFilterARE-of-tendsto-iterate-kfRic}). Apply
    \cref{thm:tendsto-iterate-riccatiStep-of-posSemidef} to the dual data. -/)]
theorem tendsto_iterate_kfRic_of_posSemidef {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] 0) atTop (𝓝 Sh))
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS₀ : S₀.PosSemidef) :
    Tendsto (fun t => (kfRic A C (G * Gᵀ) V)^[t] S₀) atTop (𝓝 Sh) := by
  obtain ⟨-, P, hP, -, -, -, -, -, -, hconv⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := tendsto_nhds_unique hSh hP
  exact hconv S₀ hS₀

/-! ### The steady-state Kalman filter (Proposition 25.9) -/

-- The error of a constant-gain observer
omit [MeasureSpace Ω] in
/-- In the linear Gauss–Markov dynamics `x(t+1) = Ax(t) + Bu(t) + w(t)` (`gmState`),
`y(t) = Cx(t) + v(t)` (`gmOutput`), let `x̂(t | t-1)` be the predictions of the time-invariant
observer `x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L(y(t) - Cx̂(t | t-1))` from `x̂(0 | -1) = ξ`, run on
the observed outputs (`observerPred`). Then for every gain `L`, time `t` and outcome `ω`, the
error `x̃(t | t-1) = x(t) - x̂(t | t-1)` obeys `x̃(t+1 | t) = (A - LC)x̃(t | t-1) + w(t) - Lv(t)`.
George's statement has the steady-state gain and the hypotheses of the proposition, none of which
the identity uses; it is stated for every `L` without them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:gmState-sub-observerPred-succ"
  (title := "The error of a constant-gain observer")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a set of outcomes, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $L \in \mathbb{R}^{n\times p}$, $u : \mathbb{N} \to \mathbb{R}^m$, $\xi \in \mathbb{R}^n$, and
    let $x(0)$, $w(t)$, $v(t)$ be random vectors in $\mathbb{R}^n$, $\mathbb{R}^n$,
    $\mathbb{R}^p$. Let $x(t)$ be the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$
    (\cref{def:gmState}), $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let
    $\hat x(t\mid t-1)$ be the predictions of the observer
    \[
    \hat x(t+1\mid t) = A\hat x(t\mid t-1) + Bu(t) + L\bigl(y(t) - C\hat x(t\mid t-1)\bigr),
    \qquad \hat x(0\mid {-1}) = \xi ,
    \]
    run on the observed outputs (\cref{def:observerPred}). Then the error
    $\tilde x(t\mid t-1) = x(t) - \hat x(t\mid t-1)$ satisfies, for every $t \in \mathbb{N}$ and
    every outcome,
    \[
    \tilde x(t+1\mid t) = (A - LC)\,\tilde x(t\mid t-1) + w(t) - Lv(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- Subtract the observer recursion from $x(t+1) = Ax(t) + Bu(t) + w(t)$ and
    substitute $y(t) = Cx(t) + v(t)$:
    $\tilde x(t+1\mid t) = A\tilde x(t\mid t-1) + w(t) - L\bigl(C\tilde x(t\mid t-1) +
    v(t)\bigr)$. -/)]
theorem gmState_sub_observerPred_succ (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (ξ : Fin n → ℝ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    ∀ t ω, err (t + 1) ω = (A - L * C) *ᵥ err t ω + w t ω - L *ᵥ v t ω := by
  intro x y err t ω
  simp only [err, observerPred, y, gmOutput]
  rw [show x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t + w t ω from
    congrFun (gmState_succ A B u x₀ w t) ω]
  simp only [Matrix.sub_mulVec, mulVec_sub, mulVec_add, ← mulVec_mulVec]
  abel

-- Every solution of the filter ARE is stabilizing
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, and let `Σ̂` solve the
filter algebraic Riccati equation (`IsFilterARESolution`). Then the error matrix `A - LC` of the
steady-state gain `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹` is Schur. George's statement assumes the whole linear
Gauss–Markov model, of which only `V > 0` is used; it is assumed instead.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:isSchur-of-isFilterARESolution"
  (title := "The steady-state filter is stable")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\hat\Sigma$ solve the filter algebraic
    Riccati equation for $(A, C, W, V)$ (\cref{def:isFilterARESolution}) and
    $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$. Then
    \[
    A - LC \text{ is Schur (\cref{def:stability-isSchur})} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- The Riccati iterates from $0$ converge to some $\Sigma^\star$
    (\cref{thm:exists-tendsto-iterate-kfRic}); $\hat\Sigma = \Sigma^\star$ by
    \cref{thm:eq-of-isFilterARESolution-of-tendsto-iterate-kfRic}, and $\Sigma^\star$ is
    stabilizing (\cref{thm:isStabilizingFilterARE-of-tendsto-iterate-kfRic},
    \cref{thm:isStabilizingFilterARE-iff}). -/)]
theorem isSchur_of_isFilterARESolution {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) :
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    IsSchur (A - L * C) := by
  obtain ⟨-, P, -, -, hschur, -, huniq, -⟩ := kalman_steady_state A C G V hV hdet hstab
  obtain rfl : Sh = P := huniq Sh hSh
  exact hschur

-- The driving noise of the steady-state filter error has covariance W + LVLᵀ
/-- In the linear Gauss–Markov model (`IsGaussMarkov`, `W = GGᵀ`) under the hypotheses of
Theorem 25.3, with `Σ̂` a solution of the filter algebraic Riccati equation and
`L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`, the noise `w(t) - Lv(t)` driving the steady-state filter error has
covariance `W + LVLᵀ` for every `t`. The input, `B` and the initial estimate do not enter and
are dropped from George's statement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:covMat-steadyStateFilter-noise"
  (title := "Covariance of the steady-state filter noise")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $C \in \mathbb{R}^{p\times n}$, $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and
    $V \in \mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and
    $(A, G)$ stabilizable (\cref{def:isStabilizableDT}). Let $\hat\Sigma$ solve the filter
    algebraic Riccati equation for $(A, C, W, V)$ (\cref{def:isFilterARESolution}) and
    $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$. Let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with noise
    covariances $W$, $V$, initial mean $\mu_0$ and initial covariance $\Sigma_0$
    (\cref{def:isGaussMarkov}). Then for every $t \in \mathbb{N}$ the covariance
    (\cref{def:covMat}) of $w(t) - Lv(t)$ is
    \[
    \operatorname{Cov}\bigl(w(t) - Lv(t)\bigr) = W + LVL^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- $w(t) \sim \mathcal{N}(0, W)$ and $v(t) \sim \mathcal{N}(0, V)$ are independent,
    so their cross-covariances vanish, and
    $\operatorname{Cov}(w(t) - Lv(t)) = \operatorname{Cov}(w(t)) +
    L\operatorname{Cov}(v(t))L^{\mathsf{T}} = W + LVL^{\mathsf{T}}$ (Proposition~23.4). -/)]
theorem covMat_steadyStateFilter_noise [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) :
    let W := G * Gᵀ
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    ∀ t, covMat (fun ω => w t ω - L *ᵥ v t ω) = W + L * V * Lᵀ :=
  (steadyState_filter_error A (0 : Matrix (Fin n) (Fin 0) ℝ) C G V hdet hstab Sh hSh μ₀ S₀
    (fun _ => 0) x₀ w v hgm 0).2.2.1

-- The driving noise of the steady-state filter error is white
/-- In the setting of `covMat_steadyStateFilter_noise`, the noises `w(t) - Lv(t)`, `t ∈ ℕ`, are
mutually independent (`iIndepFun`). The input, `B` and the initial estimate do not enter and are
dropped from George's statement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:iIndepFun-steadyStateFilter-noise"
  (title := "The steady-state filter noise is white")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:covMat-steadyStateFilter-noise}, the random
    vectors
    \[
    w(0) - Lv(0),\ w(1) - Lv(1),\ w(2) - Lv(2),\ \ldots
    \]
    are mutually independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- The $\sigma$-algebras generated by $x(0)$, the $w(t)$ and the $v(t)$ are
    independent (\cref{def:isGaussMarkov}). Grouping them as the pairs $(w(t), v(t))$, the
    $\sigma$-algebras generated by the pairs are independent, and $w(t) - Lv(t)$ is a
    measurable function of the $t$-th pair. -/)]
theorem iIndepFun_steadyStateFilter_noise [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) :
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    iIndepFun (fun t ω => w t ω - L *ᵥ v t ω) :=
  (steadyState_filter_error A (0 : Matrix (Fin n) (Fin 0) ℝ) C G V hdet hstab Sh hSh μ₀ S₀
    (fun _ => 0) x₀ w v hgm 0).2.2.2.1

-- The error second moment of the steady-state filter converges to Σ̂
/-- In the linear Gauss–Markov model (`IsGaussMarkov`, `W = GGᵀ`) under the hypotheses of
Theorem 25.3, let `Σ̂` solve the filter algebraic Riccati equation, `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`, and
let `x̂(t | t-1)` be the predictions of the steady-state filter (`observerPred` with gain `L`)
from any deterministic `x̂(0 | -1) = ξ`, run on the observed outputs. Then the error second
moment `E[x̃(t | t-1)x̃(t | t-1)ᵀ]` (`secondMomentMat`) tends to `Σ̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:tendsto-secondMomentMat-steadyStateFilter-error"
  (title := "The steady-state filter error covariance converges")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V \in \mathbb{R}^{p\times p}$,
    with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$ stabilizable
    (\cref{def:isStabilizableDT}). Let $\hat\Sigma$ solve the filter algebraic Riccati equation
    for $(A, C, W, V)$ (\cref{def:isFilterARESolution}) and
    $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$. Let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with noise
    covariances $W$, $V$, initial mean $\mu_0$ and initial covariance $\Sigma_0$
    (\cref{def:isGaussMarkov}), let $u : \mathbb{N} \to \mathbb{R}^m$ be a deterministic input,
    $x(t)$ the states of $x(t+1) = Ax(t) + Bu(t) + w(t)$ (\cref{def:gmState}),
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and $\hat x(t\mid t-1)$ the predictions of the
    steady-state filter
    $\hat x(t+1\mid t) = A\hat x(t\mid t-1) + Bu(t) + L\bigl(y(t) - C\hat x(t\mid t-1)\bigr)$
    from $\hat x(0\mid {-1}) = \xi \in \mathbb{R}^n$, run on the observed outputs
    (\cref{def:observerPred}). Let $\tilde x(t\mid t-1) = x(t) - \hat x(t\mid t-1)$. Then
    \[
    \mathbb{E}\bigl[\tilde x(t\mid t-1)\,\tilde x(t\mid t-1)^{\mathsf{T}}\bigr] \to \hat\Sigma
    \qquad (t \to \infty)
    \]
    (\cref{def:secondMomentMat}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- By \cref{thm:gmState-sub-observerPred-succ} the error obeys
    $\tilde x(t+1\mid t) = (A - LC)\tilde x(t\mid t-1) + w(t) - Lv(t)$; $\tilde x(t\mid t-1)$
    is a function of $x(0), w(0), \ldots, w(t-1), v(0), \ldots, v(t-1)$, hence independent of
    the noise $w(t) - Lv(t)$, which has mean $0$ and covariance $W + LVL^{\mathsf{T}}$
    (\cref{thm:covMat-steadyStateFilter-noise}). So the second moments obey the Lyapunov
    recursion $M_{t+1} = (A - LC)M_t(A - LC)^{\mathsf{T}} + W + LVL^{\mathsf{T}}$. Since
    $A - LC$ is Schur (\cref{thm:isSchur-of-isFilterARESolution}), the recursion converges from
    every $M_0$ to the unique solution of the Stein equation
    (Proposition~23.7), which is $\hat\Sigma$
    (\cref{thm:eq-stein-of-isFilterARESolution},
    \cref{thm:eq-of-stein-of-isFilterARESolution}). -/)]
theorem tendsto_secondMomentMat_steadyStateFilter_error
    [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (ξ : Fin n → ℝ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    Tendsto (fun t => secondMomentMat (err t)) atTop (𝓝 Sh) :=
  (steadyState_filter_error A B C G V hdet hstab Sh hSh μ₀ S₀ u x₀ w v hgm ξ).2.2.2.2.1

-- Σ̂ solves the Stein equation of its own gain
/-- If `V > 0` and `Σ̂` solves the filter algebraic Riccati equation for `(A, C, W, V)`
(`IsFilterARESolution`), then with `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`,
`Σ̂ = (A - LC)Σ̂(A - LC)ᵀ + W + LVLᵀ`. George's statement has `W = GGᵀ` and the hypotheses of the
proposition, of which only `V > 0` (part of `IsGaussMarkov`) is used; it is stated for every `W`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:eq-stein-of-isFilterARESolution"
  (title := "The Riccati solution solves the Stein equation of its gain")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$ and $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$, let
    $\hat\Sigma$ solve the filter algebraic Riccati equation for $(A, C, W, V)$
    (\cref{def:isFilterARESolution}), and let
    $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$. Then
    \[
    \hat\Sigma = (A - LC)\hat\Sigma(A - LC)^{\mathsf{T}} + W + LVL^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- For $\hat\Sigma \ge 0$ and $V > 0$, Lemma~25.2 gives
    $\operatorname{Ric}_f(\hat\Sigma) = \mathcal{T}_L(\hat\Sigma) = (A - LC)\hat\Sigma(A -
    LC)^{\mathsf{T}} + W + LVL^{\mathsf{T}}$ (\cref{def:kfLyap}) at the gain
    $L = L^\star(\hat\Sigma)$, and $\operatorname{Ric}_f(\hat\Sigma) = \hat\Sigma$. -/)]
theorem eq_stein_of_isFilterARESolution (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsFilterARESolution A C W V Sh) :
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    Sh = (A - L * C) * Sh * (A - L * C)ᵀ + W + L * V * Lᵀ := by
  intro L
  have hj := (kfRic_joseph_form A C W V hV Sh hSh.1).2.1
  rw [← hSh.2] at hj
  exact hj

-- Σ̂ is the only solution of that Stein equation
/-- Let `W = GGᵀ`, `V > 0`, `(A, C)` detectable and `(A, G)` stabilizable, let `Σ̂` solve the
filter algebraic Riccati equation (`IsFilterARESolution`) and `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. Then every
solution `Σ` of the Stein equation `Σ = (A - LC)Σ(A - LC)ᵀ + W + LVLᵀ` equals `Σ̂`. George's
statement assumes the whole linear Gauss–Markov model, of which only `V > 0` is used; it is
assumed instead. ControlLib's `IsSchur.exists_posDef_unique_solution_discrete_lyapunov` needs a
positive definite forcing, which `W + LVLᵀ` need not be.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:eq-of-stein-of-isFilterARESolution"
  (title := "Uniqueness for the Stein equation of the steady-state filter")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $G \in \mathbb{R}^{n\times r}$, $W = GG^{\mathsf{T}}$ and $V = V^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{p\times p}$, with $(A, C)$ detectable (\cref{def:isDetectableDT}) and $(A, G)$
    stabilizable (\cref{def:isStabilizableDT}). Let $\hat\Sigma$ solve the filter algebraic
    Riccati equation for $(A, C, W, V)$ (\cref{def:isFilterARESolution}) and
    $L = A\hat\Sigma C^{\mathsf{T}}(C\hat\Sigma C^{\mathsf{T}} + V)^{-1}$. If
    $\Sigma \in \mathbb{R}^{n\times n}$ satisfies
    \[
    \Sigma = (A - LC)\Sigma(A - LC)^{\mathsf{T}} + W + LVL^{\mathsf{T}} ,
    \]
    then $\Sigma = \hat\Sigma$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- $A - LC$ is Schur (\cref{thm:isSchur-of-isFilterARESolution}) and the forcing
    $W + LVL^{\mathsf{T}}$ is symmetric positive semidefinite. A Stein equation with Schur matrix
    and positive semidefinite forcing has exactly one solution, the series
    $\sum_{j\ge0}(A - LC)^j(W + LVL^{\mathsf{T}})\bigl((A - LC)^{\mathsf{T}}\bigr)^j$
    (Proposition~23.7). Both $\Sigma$ and $\hat\Sigma$
    (\cref{thm:eq-stein-of-isFilterARESolution}) solve it, so they are equal. -/)]
theorem eq_of_stein_of_isFilterARESolution {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : V.PosDef) (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) :
    let W := G * Gᵀ
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    ∀ S : Matrix (Fin n) (Fin n) ℝ,
      S = (A - L * C) * S * (A - L * C)ᵀ + W + L * V * Lᵀ → S = Sh := by
  intro W L S hS
  have hschur : IsSchur (A - L * C) :=
    isSchur_of_isFilterARESolution A C G V hV hdet hstab Sh hSh
  have hfix : Sh = (A - L * C) * Sh * (A - L * C)ᵀ + W + L * V * Lᵀ :=
    eq_stein_of_isFilterARESolution A C W V hV Sh hSh
  have hW : W.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  have hQ : (W + L * V * Lᵀ).PosSemidef :=
    hW.add (by simpa using hV.posSemidef.mul_mul_conjTranspose_same L)
  have huniq := (stein_series hschur hQ).2.2.1
  exact (huniq S (by rw [← add_assoc]; exact hS)).trans
    (huniq Sh (by rw [← add_assoc]; exact hfix)).symm

-- The optimal filter's error covariance converges to Σ̂
/-- In the setting of `tendsto_secondMomentMat_steadyStateFilter_error` (without the initial
estimate, which does not enter), the error covariance `Σ(t | t-1)` of the optimal (Kalman)
predictor (`condErrCov`) tends to `Σ̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:tendsto-condErrCov-steadyState"
  (title := "The optimal error covariance converges to the Riccati limit")
  (statement := /-- In the setting of
    \cref{thm:tendsto-secondMomentMat-steadyStateFilter-error}, let $\Sigma(t\mid t-1)$ be the
    error covariance of the conditional mean $\hat x(t\mid t-1) = \mathbb{E}[x(t) \mid
    y(0), \ldots, y(t-1)]$ (\cref{def:condErrCov}). Then
    \[
    \Sigma(t\mid t-1) \to \hat\Sigma \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- $\Sigma(t\mid t-1) = \operatorname{Ric}_f^{\,t}(\Sigma_0)$ by the Kalman filter
    (Theorem~25.2), with $\Sigma_0 \ge 0$ the initial covariance of the model. By
    \cref{thm:tendsto-iterate-kfRic-of-posSemidef} these iterates tend to the limit of the
    iterates from $0$, which is $\hat\Sigma$ by
    \cref{thm:eq-of-isFilterARESolution-of-tendsto-iterate-kfRic}. -/)]
theorem tendsto_condErrCov_steadyState [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    Tendsto (fun t => condErrCov x y t t) atTop (𝓝 Sh) :=
  (steadyState_filter_error A B C G V hdet hstab Sh hSh μ₀ S₀ u x₀ w v hgm 0).2.2.2.2.2.2.2.1

-- The steady-state gain is optimal in the limit
/-- In the setting of `tendsto_secondMomentMat_steadyStateFilter_error`, the difference between
the error second moment of the steady-state filter and the error covariance `Σ(t | t-1)` of the
optimal predictor (`condErrCov`) tends to `0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 25.9. -/
@[blueprint "thm:tendsto-secondMomentMat-steadyStateFilter-error-sub-condErrCov"
  (title := "The steady-state gain is optimal in the limit")
  (statement := /-- In the setting of
    \cref{thm:tendsto-secondMomentMat-steadyStateFilter-error}, let $\Sigma(t\mid t-1)$ be the
    error covariance of the conditional mean $\mathbb{E}[x(t) \mid y(0), \ldots, y(t-1)]$
    (\cref{def:condErrCov}). Then
    \[
    \mathbb{E}\bigl[\tilde x(t\mid t-1)\,\tilde x(t\mid t-1)^{\mathsf{T}}\bigr] -
    \Sigma(t\mid t-1) \to 0 \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~25.9.
  -/)
  (proof := /-- Both terms tend to $\hat\Sigma$
    (\cref{thm:tendsto-secondMomentMat-steadyStateFilter-error},
    \cref{thm:tendsto-condErrCov-steadyState}), and subtraction is continuous. -/)]
theorem tendsto_secondMomentMat_steadyStateFilter_error_sub_condErrCov
    [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (hdet : IsDetectableDT A C) (hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (ξ : Fin n → ℝ) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    Tendsto (fun t => secondMomentMat (err t) - condErrCov x y t t) atTop (𝓝 0) :=
  (steadyState_filter_error A B C G V hdet hstab Sh hSh μ₀ S₀ u x₀ w v hgm ξ).2.2.2.2.2.2.2.2

end PartsD

end PartsD

end LinearSystems
