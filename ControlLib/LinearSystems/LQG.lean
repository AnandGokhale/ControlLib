/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.KalmanFilter
public import ControlLib.LinearSystems.Stability.Discrete.LyapunovEquation
public import Architect

/-!
# Linear quadratic Gaussian control

Chapter 26 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
the LQG problem with admissible output-feedback policies; the estimation errors, information and
distributions under feedback; the cost in terms of the filtered estimate; the estimate dynamics;
dynamic programming on the estimate and the separation principle; the three-term cost; the
stationary LQG controller, its closed loop, the optimal average cost and pole placement.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
technical-debt notes.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/MatrixFunction.lean` -/

section S4

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l06:pro:polyalgebra` `(p + q)(A) = p(A) + q(A)`, `(pq)(A) = p(A)q(A) = q(A)p(A)`; `p(A)`
commutes with `A` and `q(A)`; `p(Aᵀ) = p(A)ᵀ`; for upper triangular `A`, `p(A)` is upper
triangular with diagonal `p(aᵢᵢ)`.
DECISION: real coefficients (the book's `A` is real). -/
private theorem poly_algebra (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A (q + r) = Polynomial.aeval A q + Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A q * Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval A q * A = A * Polynomial.aeval A q ∧
    Polynomial.aeval A q * Polynomial.aeval A r = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ ∧
    ((∀ i j : Fin n, j < i → A i j = 0) →
      (∀ i j : Fin n, j < i → (Polynomial.aeval A q) i j = 0) ∧
      ∀ i, (Polynomial.aeval A q) i i = q.eval (A i i)) := by
  have hqr := ((Commute.all q r).map (Polynomial.aeval A)).eq
  refine ⟨map_add _ _ _, map_mul _ _ _, by rw [map_mul, hqr], ?_, hqr, ?_, fun hU => ?_⟩
  · simpa using ((Commute.all q Polynomial.X).map (Polynomial.aeval A)).eq
  · simp [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_pow]
  · rw [Polynomial.aeval_eq_sum_range]
    refine ⟨(upper_triangular_sum_smul_pow hU _ _).1, fun i => ?_⟩
    rw [(upper_triangular_sum_smul_pow hU _ _).2 i, Polynomial.eval_eq_sum_range]

end S4

/-! ## From `Foundations/Probability.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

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

/-- `l23:pro:sum` If `x, y ∈ ℝⁿ` (finite second moments) are uncorrelated, `x + y` has mean
`μ_x + μ_y` and covariance `Σ_x + Σ_y`; in particular when `x`, `y` are independent. -/
private theorem covMat_add_of_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω →
    Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y) :
    (crossCovMat x y = 0 →
      meanVec (x + y) = meanVec x + meanVec y ∧ covMat (x + y) = covMat x + covMat y) ∧
    (IndepFun x y → crossCovMat x y = 0) := by
  have hmean : meanVec (x + y) = meanVec x + meanVec y := by
    funext i
    simp only [meanVec, Pi.add_apply]
    exact MeasureTheory.integral_add (_hx.integrable i) (_hy.integrable i)
  refine ⟨fun h0 => ⟨hmean, ?_⟩, fun hind => ?_⟩
  · ext i j
    have h1 := congrFun (congrFun h0 i) j
    have h2 := congrFun (congrFun h0 j) i
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0 at h1
    change ∫ ω, (x ω j - meanVec x j) * (y ω i - meanVec y i) = 0 at h2
    change ∫ ω, ((x + y) ω i - meanVec (x + y) i) * ((x + y) ω j - meanVec (x + y) j) =
      (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
        ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j)
    rw [hmean]
    have e : (fun ω => ((x + y) ω i - (meanVec x + meanVec y) i) *
        ((x + y) ω j - (meanVec x + meanVec y) j)) = fun ω =>
        ((x ω i - meanVec x i) * (x ω j - meanVec x j) +
          (y ω i - meanVec y i) * (y ω j - meanVec y j)) +
        ((x ω i - meanVec x i) * (y ω j - meanVec y j) +
          (x ω j - meanVec x j) * (y ω i - meanVec y i)) := by
      funext ω; simp only [Pi.add_apply]; ring
    have ixx : Integrable fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) :=
      (_hx.centered i _).integrable_mul (_hx.centered j _)
    have iyy : Integrable fun ω => (y ω i - meanVec y i) * (y ω j - meanVec y j) :=
      (_hy.centered i _).integrable_mul (_hy.centered j _)
    have ixy : Integrable fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) :=
      (_hx.centered i _).integrable_mul (_hy.centered j _)
    have iyx : Integrable fun ω => (x ω j - meanVec x j) * (y ω i - meanVec y i) :=
      (_hx.centered j _).integrable_mul (_hy.centered i _)
    rw [e, MeasureTheory.integral_add (f := fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) +
        (y ω i - meanVec y i) * (y ω j - meanVec y j))
      (g := fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) +
        (x ω j - meanVec x j) * (y ω i - meanVec y i)) (ixx.add iyy) (ixy.add iyx),
      MeasureTheory.integral_add ixx iyy,
      MeasureTheory.integral_add ixy iyx]
    rw [h1, h2]; ring
  · ext i j
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0
    have hij : IndepFun (fun ω => x ω i - meanVec x i) (fun ω => y ω j - meanVec y j) :=
      hind.comp ((measurable_pi_apply i).sub_const _) ((measurable_pi_apply j).sub_const _)
    have := hij.integral_mul_eq_mul_integral (_hx.centered i _).aestronglyMeasurable
      (_hy.centered j _).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, MeasureTheory.integral_sub (_hx.integrable i) (integrable_const _)]
    simp [meanVec]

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

/-! ## From `Estimation/Observers.lean` -/

section S30

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

open Polynomial (X) in
/-- `l18:cor:ackermann` Let `p = 1`, `(A, cᵀ)` observable with observability matrix `𝒪`, and `χ_d`
monic real of degree `n`. The unique gain `L ∈ ℝⁿ` with `det(λI - A + Lcᵀ) = χ_d(λ)` is
`L = χ_d(A)𝒪⁻¹e_n`.
DECISION: "the unique gain … is" is: this gain achieves `χ_d`, and every gain achieving `χ_d`
equals it (Ch. 17's form). -/
private theorem observer_ackermann (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒪 := (observabilityMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    (A - L * c).charpoly = χd ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * c).charpoly = χd → L' = L := by
  intro 𝒪 L
  have hc : ∀ T, 0 < T → ControllableOn Aᵀ cᵀ T := fun T hT =>
    (observableOn_iff_controllableOn A c hT).1 (ho T hT)
  obtain ⟨-, hk, huniq⟩ := ackermann Aᵀ cᵀ hc χd hm hd
  set 𝒞 := (controllabilityMatrix Aᵀ cᵀ).submatrix id (fun j : Fin n => (j, (0 : Fin 1))) with h𝒞
  have h𝒪 : 𝒞 = 𝒪ᵀ := by
    rw [h𝒞, ← obsMatrix_transpose]
    rfl
  have hL : -(-((ccfB 1 : Matrix (Fin n) (Fin 1) ℝ)ᵀ * 𝒞⁻¹ * Polynomial.aeval Aᵀ χd :
      Matrix (Fin 1) (Fin n) ℝ))ᵀ = L := by
    rw [transpose_neg, neg_neg, h𝒪, (poly_algebra A χd χd).2.2.2.2.2.1, transpose_mul,
      transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  have hdual : ∀ L' : Matrix (Fin n) (Fin 1) ℝ,
      (A - L' * c).charpoly = (Aᵀ + cᵀ * (-L'ᵀ)).charpoly := fun L' => by
    rw [obsk_dual, charpoly_transpose]
  refine ⟨?_, fun L' hL' => ?_⟩
  · rw [← hL, hdual, transpose_neg, transpose_transpose, neg_neg]
    exact hk
  · have := huniq (-L'ᵀ) (by rw [← hdual]; exact hL')
    have h2 : L' = -(-L'ᵀ)ᵀ := by rw [transpose_neg, transpose_transpose, neg_neg]
    rw [h2, this]
    exact hL

end S30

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

/-! ## From `OptimalControl/LQRInfinite.lean` -/

section S37

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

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

/-! ## From `OptimalControl/LQStochastic.lean` -/

section S39

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l23:def:system` A linear stochastic system on `{0, …, N}`: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`t = 0, …, N-1`, with (i) noise `w(0), …, w(N-1)` of mean zero and covariance `W = Wᵀ ≥ 0`;
(ii) `x(0)` of mean `μ₀`, covariance `Σ₀` and second-moment matrix `X = Σ₀ + μ₀μ₀ᵀ`; (iii)
`x(0), w(0), …, w(N-1)` independent. An input sequence makes `x(1), …, x(N)` random vectors.
DECISION: the `IsLinStochSystem` (noise and initial state have finite second moments) and
`stochTraj` (stated: its recursion); "random vectors" for inputs with finite second moments is:
the states have finite second moments. -/
private theorem isLinStochSystem_spec [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    (IsLinStochSystem N W μ₀ S₀ x₀ w ↔ W.PosSemidef ∧
      (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
      HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
      iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochTraj A B 0 x₀ w u 0 = x₀ ∧
      ∀ t ω, stochTraj A B 0 x₀ w u (t + 1) ω =
        A *ᵥ stochTraj A B 0 x₀ w u t ω + B *ᵥ u t ω + w t ω) ∧
    (IsLinStochSystem N W μ₀ S₀ x₀ w →
      Wᵀ = W ∧ secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ ∧
      ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t < N, HasFiniteSecondMoments (u t)) →
        ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t)) := by
  refine ⟨Iff.rfl, fun u => ⟨rfl, fun t ω => stochTraj_succ A B x₀ w u (Nat.zero_le t) ω⟩,
    fun hsys => ⟨lqr_transpose_of_psd hsys.1, ?_, fun u hu => ?_⟩⟩
  · have := (covMat_eq_secondMoment_sub x₀ hsys.2.2.1).1
    rw [this, hsys.2.2.2.2.1, hsys.2.2.2.1]
  · exact stochTraj_hasFiniteSecondMoments A B hsys.2.2.1 (fun j hj => (hsys.2.1 j hj).1)
      fun j _ hj => hu j hj

/-- `l23:pro:feedback` Under `u(t) = Kx(t)`, `A_K = A + BK`, the closed-loop mean, covariance and
second-moment matrix satisfy `μ(t+1) = A_Kμ(t)`, `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`,
`M(t+1) = A_KM(t)A_Kᵀ + W`, and for `Q ≥ 0`, `R > 0` the expected stage cost is
`E[xᵀQx + uᵀRu] = Tr((Q + KᵀRK)M(t))`.
DECISION: `u` is the input process with `u(t) = Kx(t)` along its own states (`stochTraj`); the
recursions for `t < N`, the stage cost for `t ≤ N`; the Schur part is `feedback_steady`. -/
private theorem stochSystem_feedback_covariance [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (K : Matrix (Fin m) (Fin n) ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    (∀ t < N, meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) ∧
      covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W ∧
      secondMomentMat (x (t + 1)) = AK * secondMomentMat (x t) * AKᵀ + W) ∧
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      ∀ t ≤ N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := by
  intro x AK
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hna : IsNonanticipativeInput 0 N x₀ w u :=
    feedback_isNonanticipative A B (G := fun _ => K) _hsys.2.2.1 hw fun j _ _ ω => _hu j ω
  have hxF : ∀ t ≤ N, HasFiniteSecondMoments (x t) :=
    stochTraj_hasFiniteSecondMoments A B _hsys.2.2.1 hw fun j h1 h2 => (hna j h1 h2).1
  have hdet := stochTraj_noiseDet A B x₀ w u (fun j h1 h2 => (hna j h1 h2).2)
  refine ⟨fun t ht => ?_, fun Q R hQ hR t ht => ?_⟩
  · obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x t) (hxF t ht.le) AK 0
    obtain ⟨φ, hφ, hxφ⟩ := hdet t (Nat.zero_le t) ht.le
    have hd : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, AK *ᵥ x t ω + 0 = φ (x₀ ω, fun i => w (0 + i) ω) :=
      ⟨fun v => AK *ᵥ φ v + 0, by fun_prop, fun ω => by
        change AK *ᵥ stochTraj A B 0 x₀ w u t ω + 0 = _; rw [hxφ]⟩
    obtain ⟨hF1, hm, hc⟩ := stochTraj_step_moments _hsys ht _ hyF hd
    have e : x (t + 1) = (fun ω => AK *ᵥ x t ω + 0) + w t := by
      funext ω
      simp only [Pi.add_apply, add_zero, x, stochTraj_succ A B x₀ w u (Nat.zero_le t) ω,
        _hu t ω, AK, add_mulVec, mulVec_mulVec]
    have hmean : meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) := by
      rw [e, hm, hym, add_zero]
    have hcov : covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W := by
      rw [e, hc, hyc]
    refine ⟨hmean, hcov, ?_⟩
    rw [(covMat_eq_secondMoment_sub _ (hxF (t + 1) ht)).1, (covMat_eq_secondMoment_sub _
      (hxF t ht.le)).1, hcov, hmean, vecMulVec_mulVec_self, Matrix.mul_add AK,
      Matrix.add_mul (AK * covMat (x t))]
    abel
  · have e : ∀ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω) =
        x t ω ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t ω) := fun ω => by
      rw [_hu t ω]; exact feedback_stage Q R K _
    simp_rw [e]
    have hs : (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
        lqr_transpose_of_psd hQ, lqr_transpose_of_psd hR.posSemidef, Matrix.mul_assoc]
    exact (expectation_quadratic_trace (x t) (hxF t ht) _ hs).1

/-- `l23:pro:feedback` (part: steady) If `A_K` is Schur, then `M(t) → Σ_ss^K`, the unique solution
of `Σ = A_KΣA_Kᵀ + W`, and the expected stage cost converges to `Tr((Q + KᵀRK)Σ_ss^K)`.
DECISION: on the infinite horizon (`∀ N, IsLinStochSystem N …`). -/
private theorem stochSystem_feedback_steady [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (_hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = AK * SK * AKᵀ + W ∧
      (∀ S, S = AK * S * AKᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (x t)) atTop (𝓝 SK) ∧
      Tendsto (fun t => ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
        (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) := by
  intro x AK
  obtain ⟨hP, hStein, huniq, -⟩ := stein_series _hK (_hsys 0).1
  have hMt : Tendsto (fun t => secondMomentMat (x t)) atTop
      (𝓝 (∑' j : ℕ, AK ^ j * W * AKᵀ ^ j)) := by
    have hM : ∀ t, secondMomentMat (x t) = AK ^ t * secondMomentMat (x 0) * AKᵀ ^ t +
        ∑ j ∈ Finset.range t, AK ^ j * W * AKᵀ ^ j := fun t =>
      stein_recursion_closed (F := AK) (W := W) (X := fun t => secondMomentMat (x t)) (T := t)
        (fun s _ => ((stochSystem_feedback_covariance A B (s + 1) W μ₀ S₀ x₀ w (_hsys (s + 1)) K
          u _hu).1 s (Nat.lt_succ_self s)).2.2) t le_rfl
    have h := (tendsto_pow_conj_zero _hK (secondMomentMat (x 0))).add hP.tendsto_sum_nat
    rw [zero_add] at h
    exact h.congr fun t => (hM t).symm
  refine ⟨_, hStein, huniq, hMt, ?_⟩
  · have hc : ∀ t, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := fun t =>
      (stochSystem_feedback_covariance A B t W μ₀ S₀ x₀ w (_hsys t) K u _hu).2 Q R _hQ _hR t
        le_rfl
    simp_rw [hc]
    exact ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto _).comp hMt

/-- `l23:lem:square` For `P' = P'ᵀ ≥ 0`, `S = R + BᵀP'B` (so `S > 0`), `K = -S⁻¹BᵀP'A` and
`P = Q + AᵀP'A - AᵀP'BS⁻¹BᵀP'A`: for all `z`, `v`,
`zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv) = zᵀPz + (v - Kz)ᵀS(v - Kz)`; so the left side is minimized
uniquely at `v = Kz`, with minimum `zᵀPz`, and `P = Pᵀ ≥ 0`.
DECISION: the chapter's weights `Q ≥ 0`, `R > 0`; `K` and `P` are also stated to be the approved
`lqrGain A B R P'` and `riccatiStep A B Q R P'`. -/
private theorem riccatiStep_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (_hP' : P'.PosSemidef) :
    let S := R + Bᵀ * P' * B
    let K := -(S⁻¹ * Bᵀ * P' * A)
    let P := Q + Aᵀ * P' * A - Aᵀ * P' * B * S⁻¹ * Bᵀ * P' * A
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    S.PosDef ∧
    (∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z))) ∧
    (∀ z, L z (K *ᵥ z) = z ⬝ᵥ (P *ᵥ z)) ∧ (∀ z v, v ≠ K *ᵥ z → z ⬝ᵥ (P *ᵥ z) < L z v) ∧
    P.PosSemidef ∧ K = lqrGain A B R P' ∧ P = riccatiStep A B Q R P' := by
  intro S K P L
  have hS : S.PosDef := _hR.add_posSemidef (lqr_psd_conj _hP' B)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hK : K = lqrGain A B R P' := rfl
  have hP : P = riccatiStep A B Q R P' := rfl
  have hL : ∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := fun z v =>
    lqr_step_identity A B Q R P' (lqr_transpose_of_psd _hR.posSemidef)
      (lqr_transpose_of_psd _hP') hu z v
  refine ⟨hS, hL, fun z => by rw [hL]; simp, fun z v hv => ?_, ?_, hK, hP⟩
  · rw [hL]
    have : 0 < (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := by
      have := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hv)
      simpa using this
    linarith
  · rw [hP, (riccatiStep_eq_gain A B Q R P' hu).2.2]
    exact (_hQ.add (lqr_psd_conj _hR.posSemidef _)).add (lqr_psd_conj _hP' _)

/-- `l23:lem:noisysquare` With `P_t`, `K_t` of l20:thm:riccati (`P_N = Q_f`),
`S_t = R + BᵀP_{t+1}B`, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})` (the sum of `Tr(WP_j)`,
`j = t+1, …, N`): for every nonanticipative input from time `t` and deterministic `x(t) = z`,
`E[∑_{j=t}^{N-1} (xᵀQx + uᵀRu) + x(N)ᵀQ_f x(N)]`
`= zᵀP_tz + c_t + E[∑_{j=t}^{N-1} (u - K_jx)ᵀS_j(u - K_jx)]`.
The same holds from a random `x(t)` independent of `w(t), …, w(N-1)`, with `E[x(t)ᵀP_tx(t)]`.
DECISION: under the system's noise hypotheses and the chapter's weights; `P_t` is the approved
`riccatiSeq`, `K_t` the approved `lqrGain A B R P_{t+1}`; the random `x(t)` has finite second
moments and the inputs are nonanticipative from `(t, x(t))`. -/
private theorem lqs_noisy_completion_of_squares [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    c N = 0 ∧ (∀ t < N, c t = c (t + 1) + trace (W * P (t + 1))) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsNonanticipativeInput t N (fun _ => z) w u →
      let x := stochTraj A B t (fun _ => z) w u
      stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))) ∧
    ∀ t ≤ N, ∀ (ξ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      IsNonanticipativeInput t N ξ w u →
      let x := stochTraj A B t ξ w u
      stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) := by
  intro P K S c
  refine ⟨by simp [c], fun t ht => ?_, fun t ht z u hu => ?_,
    fun t ht ξ u hξ hind hu => lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu⟩
  · simp only [c]
    rw [← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)),
      ← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)), Finset.sum_eq_sum_Ico_succ_bot ht]
    ring
  · have := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _) hu
    simpa using this

/-- `l23:thm:solution` With `P_N = Q_f`, `S_t`, `K_t`, `P_t` the Riccati recursion and gains of
l20:thm:riccati, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})`: (i) `V_t(z) = zᵀP_tz + c_t`,
`t = 0, …, N`; (ii) `u(t) = K_tx(t)` is optimal from every state at every time, and any optimal
nonanticipative input has `u(t) = K_tx(t)` with probability one for each `t`; (iii)
`J⋆ = E[x(0)ᵀP_0x(0)] + c_0 = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t)`, `X = E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`.
DECISION: `P_t`, `K_t` as in `noisysquare`; "optimal from every state at every time" is: from
every `(t, z)` (value `V_t(z)`) and from `x(0)` (value `J⋆`), every input following `K_t x(t)`
along its own states is nonanticipative and attains the optimum; "any optimal input" is one from
`x(0)` attaining `J⋆`; certainty equivalence (the gains do not involve `W`, `μ₀`, `Σ₀`) is the
form of `K_t`. -/
private theorem lqs_riccati_solution [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w)
    (∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      IsNonanticipativeInput t N (fun _ => z) w u ∧
        stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u =
          lqsValue A B Q R Qf N w t z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      IsNonanticipativeInput 0 N x₀ w u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω) ∧
    Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 ∧
    (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) ∧
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ := by
  intro P K c Jstar
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hSpd : ∀ j < N, (R + Bᵀ * P (j + 1) * B).PosDef := fun j hj =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
      _hQf hj
  -- the decomposition, its lower bound and the feedback that attains it
  have claim : ∀ t ≤ N, ∀ ξ : Ω → Fin n → ℝ, HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      (∀ u, IsNonanticipativeInput t N ξ w u →
        (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t ≤ stochCost Q R Qf t N (stochTraj A B t ξ w u) u) ∧
      (∀ u, (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t ξ w u j ω) →
        IsNonanticipativeInput t N ξ w u ∧
          stochCost Q R Qf t N (stochTraj A B t ξ w u) u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t) := by
    intro t ht ξ hξ hind
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu
      dsimp only at h
      rw [h]
      have : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj =>
          lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
      linarith
    · have hna := feedback_isNonanticipative A B hξ hw hu
      refine ⟨hna, ?_⟩
      have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hna
      dsimp only at h
      rw [h]
      have : ∀ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) = 0 :=
        fun ω => Finset.sum_eq_zero fun j hj => by
          have hj := Finset.mem_Ico.1 hj
          rw [hu j hj.1 hj.2 ω]; simp [K]
      rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ)) (Eventually.of_forall this),
        MeasureTheory.integral_zero, add_zero]
  -- the value function
  have hV : ∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t := by
    intro t ht z
    obtain ⟨hlow, hatt⟩ := claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)
    obtain ⟨u, hu⟩ := exists_feedback_input A B t (fun _ => z) w K
    obtain ⟨hna, hcost⟩ := hatt u fun j _ _ ω => hu j ω
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hlow hcost
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow u' hu'
  -- from x(0)
  obtain ⟨hlow0, hatt0⟩ := claim 0 (Nat.zero_le N) x₀ _hsys.2.2.1 _hsys.indepFun_init
  have hJ : Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 := by
    obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
    obtain ⟨hna, hcost⟩ := hatt0 u fun j _ _ ω => hu j ω
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow0 u' hu'
  refine ⟨hV, fun t ht z u hu => ?_, fun u hu => ?_, fun u hu hcost => ?_, hJ, ?_, ?_⟩
  · obtain ⟨hna, hcost⟩ := (claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)).2 u hu
    refine ⟨hna, ?_⟩
    rw [hcost, hV t ht z]; simp
  · obtain ⟨hna, hcost⟩ := hatt0 u fun j _ hj ω => hu j hj ω
    exact ⟨hna, by rw [hcost, hJ]⟩
  · have hx0 := _hsys.2.2.1
    have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys (Nat.zero_le N) hx0 _hsys.indepFun_init hu
    dsimp only at h
    rw [hJ] at hcost
    have hxF : ∀ j ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u j) :=
      stochTraj_hasFiniteSecondMoments A B hx0 hw fun j h1 h2 => (hu j h1 h2).1
    set f : Ω → ℝ := fun ω => ∑ j ∈ Finset.Ico 0 N,
      (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
        ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) with hf
    have hI : ∫ ω, f ω = 0 := by linarith
    have hfi : Integrable f := integrable_finsetSum _ fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      have h1 : HasFiniteSecondMoments fun ω => u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω :=
        (hu j hj.1 hj.2).1.subVec ((hxF j hj.2.le).matMulVec _)
      exact h1.integrable_bilin h1 _
    have hnn : ∀ ω, ∀ j ∈ Finset.Ico 0 N, 0 ≤
        (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
      fun ω j hj => lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => Finset.sum_nonneg (hnn ω)) hfi).1 hI
    intro t ht
    filter_upwards [hae] with ω hω
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn ω)).1 hω t
      (Finset.mem_Ico.2 ⟨Nat.zero_le t, ht⟩)
    exact sub_eq_zero.1 ((lqr_res_eq_zero (hSpd t ht) _).1 h0)
  · rw [(expectation_quadratic_trace x₀ _hsys.2.2.1 (P 0) (lqr_transpose_of_psd
      (riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
        _hQf 0 (Nat.zero_le N)))).1, trace_mul_comm]
    congr 1
  · exact (covMat_eq_secondMoment_sub x₀ _hsys.2.2.1).1.trans
      (by rw [_hsys.2.2.2.2.1, _hsys.2.2.2.1])

/-- `l23:def:problem` For weights `Q, Q_f ≥ 0`, `R > 0`, the expected cost of an input is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)]`; the LQ stochastic control problem is to
minimize `J` over nonanticipative inputs, equivalently state-feedback policies; `J⋆` is the
minimum value.
DECISION: `J` is the `stochCost` (stated: its unfolding), `J⋆` the `lqsMinCost`
over `IsNonanticipativeInput 0 N x₀ w`; "equivalently the state-feedback policy" is stated: the
infimum over state-feedback inputs is the same. -/
private theorem lqsProblem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      sInf {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) := by
  refine ⟨fun u => by simp only [stochCost, lqrCost, Finset.range_eq_Ico], rfl, ?_⟩
  obtain ⟨-, -, hatt, -⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys
  set K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R
    (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1))
  obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
  obtain ⟨hna, hcost⟩ := hatt u fun j _ ω => hu j ω
  have hbdd : BddBelow {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
      J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨u, ⟨fun t => fun z => K t *ᵥ z, fun t => by fun_prop,
    fun t _ ht => ⟨(hna t (Nat.zero_le t) ht).1, hu t⟩⟩, hcost.symm⟩, ?_⟩
  rintro J ⟨u', ⟨π, hπ, hu'⟩, rfl⟩
  have hna' := stateFeedback_isNonanticipative A B hπ (fun j h1 h2 => (hu' j h1 h2).1)
    fun j h1 h2 => (hu' j h1 h2).2
  exact csInf_le hbdd ⟨u', hna', rfl⟩

/-- `l23:thm:average` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
stabilizing DARE solution of l21:thm:stability, `K = -(R + BᵀPB)⁻¹BᵀPA`. (i) Every nonanticipative
input has `J_av ≥ Tr(WP)`; (ii) `u = Kx` has `J_av = Tr(WP)` and its running average converges;
(iii) the optimal average cost is `Tr(WP)`, independent of the distribution of `x(0)`, and the
optimal policy depends on neither `X` nor `W`.
DECISION: "the stabilizing DARE solution" is written out from approved pieces (`Pᵀ = P`,
`R + BᵀPB > 0`, `P = riccatiStep A B Q R P`, `A + B·lqrGain A B R P` Schur), not the Ch. 21
definitions; `K = lqrGain A B R P`; stabilizable / detectable are the approved discrete-time
notions; the system is on the infinite horizon; (iii) is the infimum of `avgCost` over
nonanticipative inputs; "independent of `x(0)`" and "depends on neither `X` nor `W`" are the form
of the statement (the value and `K` do not involve them). -/
private theorem lqs_average_cost_optimal [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (_hR : R.PosDef)
    (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B) (_hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hPsym : Pᵀ = P) (_hPd : (R + Bᵀ * P * B).PosDef)
    (_hP : P = riccatiStep A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let K := lqrGain A B R P
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P)))) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) := by
  intro K
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa using lqr_psd_conj (PosSemidef.one (n := Fin p) (R := ℝ)) C
  have hW : W.PosSemidef := (_hsys 0).1
  have hx₀ : HasFiniteSecondMoments x₀ := (_hsys 0).2.2.1
  have hw : ∀ N, ∀ j < N, HasFiniteSecondMoments (w j) := fun N j hj => ((_hsys N).2.1 j hj).1
  set Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0 with hPit
  -- the value iteration converges to `P`
  have hlim : Tendsto Pit atTop (𝓝 P) := by
    obtain ⟨P', hP', -⟩ := (riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB).2.2.2.2
    have := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P' hP').2.2.1 P
      ⟨⟨_hPsym, _hPd, _hP⟩, _hPs⟩
    rwa [this]
  have htr : Tendsto (fun k => trace (W * Pit k)) atTop (𝓝 (trace (W * P))) :=
    ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto P).comp hlim
  -- part 1: lower bound for every nonanticipative input
  have hlow : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    intro u hu
    have hb : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, trace (W * Pit k) ≤
        (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
      intro N
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      have hc := (lqs_noisy_completion_of_squares A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀
        w (_hsys N)).2.2.2 0 (Nat.zero_le N) x₀ u hx₀ (_hsys N).indepFun_init (hu N)
      dsimp only at hc
      rw [(lqsProblem_spec A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀ w (_hsys N)).1 u] at hc
      simp only [zero_mulVec, dotProduct_zero, add_zero] at hc
      rw [hc]
      have hPs : ∀ j ≤ N, (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N
          j).PosSemidef := riccatiSeq_posSemidef (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
      have h1 : 0 ≤ ∫ ω, x₀ ω ⬝ᵥ (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
          (fun _ => R) 0 N 0 *ᵥ x₀ ω) :=
        integral_nonneg fun ω => quad_nonneg (hPs 0 (Nat.zero_le N)) _
      have h3 : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico 0 N,
          (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N (j + 1) *
            B) *ᵥ (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj => lqr_res_nonneg
          (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
      (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
            (Finset.mem_Ico.1 hj).2) _
      have h2 : ∑ j ∈ Finset.Ioc 0 N, trace (W * riccatiSeq (fun _ => A) (fun _ => B)
          (fun _ => Q) (fun _ => R) 0 N j) = ∑ k ∈ Finset.range N, trace (W * Pit k) := by
        rw [← sum_Ico_succ_eq_sum_Ioc, ← Finset.range_eq_Ico, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [riccatiSeq_const_eq_iterate A B Q 0 R N j (N - 1 - j + 1) (by omega)]
      linarith
    have hh := htr.cesaro
    unfold avgCost
    rw [← (EReal.tendsto_coe.2 hh).limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun N => EReal.coe_le_coe_iff.2 (hb N))
  -- part 2: the stationary feedback attains it
  have hfb : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
    intro u hu
    have hna : ∀ N, IsNonanticipativeInput 0 N x₀ w u := fun N =>
      feedback_isNonanticipative A B (N := N) (G := fun _ => K) hx₀ (hw N)
        fun j _ _ ω => hu j ω
    have hxF : ∀ t, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t) := fun t =>
      stochTraj_hasFiniteSecondMoments A B hx₀ (hw t) (fun j h1 h2 => (hna t j h1 h2).1) t le_rfl
    have huF : ∀ t, HasFiniteSecondMoments (u t) := fun t =>
      (hna (t + 1) t (Nat.zero_le t) (Nat.lt_succ_self t)).1
    obtain ⟨SK, hSK, -, -, hcost⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w _hsys K _hPs u
      hu Q R hQ _hR
    have hL : trace ((Q + Kᵀ * R * K) * SK) = trace (W * P) := by
      refine stein_dual_trace (A + B * K) _hPs W (Q + Kᵀ * R * K) (lqr_transpose_of_psd hW) ?_
        SK P hSK ?_
      · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
          lqr_transpose_of_psd hQ, lqr_transpose_of_psd _hR.posSemidef, Matrix.mul_assoc]
      · rw [← add_assoc]; exact dare_joseph ⟨_hPsym, _hPd, _hP⟩
    rw [hL] at hcost
    have hsw : ∀ N : ℕ, (∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) = ∑ t ∈ Finset.range N, ∫ ω,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω)) := fun N =>
      MeasureTheory.integral_finsetSum _ fun t _ =>
        ((hxF t).integrable_bilin (hxF t) Q).add ((huF t).integrable_bilin (huF t) R)
    have hT : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
      simp_rw [hsw]; exact hcost.cesaro
    exact ⟨hna, (EReal.tendsto_coe.2 hT).limsup_eq, hT⟩
  obtain ⟨u₀, hu₀⟩ := exists_feedback_input A B 0 x₀ w (fun _ => K)
  obtain ⟨hna₀, havg₀, -⟩ := hfb u₀ hu₀
  exact ⟨hlow, hfb, le_antisymm (sInf_le ⟨u₀, hna₀, havg₀.symm⟩)
    (le_sInf fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu)⟩

end S39

/-! ## From `Estimation/KalmanFilter.lean` -/

section S40

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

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
      exact ⟨h1, h2, h3, h4, h5, h6, h7, by convert h8 using 2; exact congrFun hfun _⟩
  exact stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω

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

/-- `kfPredCov A C W V Σ₀ t`: the prediction error covariances `Σ(t ∣ t-1)` of the Kalman filter
for `(A, C, W, V, Σ₀)`: `Σ(0 ∣ -1) = Σ₀` and `Σ(t+1 ∣ t) = A(Σ - M_tCΣ)Aᵀ + W` with
`Σ = Σ(t ∣ t-1)` and `M_t = kfGain C V Σ`. They involve only `(A, C, W, V, Σ₀)`: the covariance
component of chapter 25's `kfPred` is this sequence whatever the inputs and the observed values
(`kfPred_snd_eq_kfPredCov`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "def:kfPredCov"
  (title := "Kalman filter: the prediction covariances")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$ and
    $\Sigma_0 \in \mathbb{R}^{n\times n}$. The \emph{prediction covariances} of the Kalman filter
    are the matrices $\Sigma(t\mid t-1) \in \mathbb{R}^{n\times n}$, $t \ge 0$, defined by
    $\Sigma(0\mid -1) = \Sigma_0$ and, with $\Sigma = \Sigma(t\mid t-1)$ and
    $M_t = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$ (\cref{def:kfGain}),
    \[
    \Sigma(t+1\mid t) = A\bigl(\Sigma - M_tC\Sigma\bigr)A^{\mathsf{T}} + W .
    \]
    They are the covariance component of the Kalman filter predictions (\cref{def:kfPred}) for
    any inputs and observed values (\cref{thm:kfPred-snd-eq-kfPredCov}), and involve only
    $(A, C, W, V, \Sigma_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)]
noncomputable def kfPredCov (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => S₀
  | t + 1 =>
    let S := kfPredCov A C W V S₀ t
    A * (S - kfGain C V S * C * S) * Aᵀ + W

/-- `kfFiltCov A C W V Σ₀ t`: the filtered error covariance `Σ(t ∣ t) = Σ - M_tCΣ` of the Kalman
filter for `(A, C, W, V, Σ₀)`, where `Σ = Σ(t ∣ t-1) = kfPredCov A C W V Σ₀ t` and
`M_t = kfGain C V Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "def:kfFiltCov"
  (title := "Kalman filter: the filtered covariances")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$ and
    $\Sigma_0 \in \mathbb{R}^{n\times n}$, with prediction covariances $\Sigma(t\mid t-1)$
    (\cref{def:kfPredCov}). The \emph{filtered covariances} of the Kalman filter are, for
    $t \ge 0$, with $\Sigma = \Sigma(t\mid t-1)$ and
    $M_t = \Sigma C^{\mathsf{T}}(C\Sigma C^{\mathsf{T}} + V)^{-1}$ (\cref{def:kfGain}),
    \[
    \Sigma(t\mid t) = \Sigma - M_tC\Sigma .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)]
noncomputable def kfFiltCov (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  kfPredCov A C W V S₀ t - kfGain C V (kfPredCov A C W V S₀ t) * C * kfPredCov A C W V S₀ t

end S40

/-! ## From `OptimalControl/LQG.lean` -/

section S41

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsLQGAdmissible A B C N x₀ w v u`: the input process `u` is an admissible output-feedback
policy on `{0, …, N-1}`. There are Borel measurable control laws `π_t` of the output record
`Y_t = (y(0), …, y(t))` such that, for every `t < N`, `u(t)` has finite second moments and
`u(t) = π_t(Y_t)` at every sample, where `x = stochTraj A B 0 x₀ w u` are the closed-loop states
and `y = gmOutput C x v` the outputs. (`y(j)`, `j ≤ t`, depends on `u` only before `t`, so the
condition is not circular.) The record is a function `Fin (t + 1) → ℝᵖ` rather than a vector of
`ℝ^{p(t+1)}` (the two are measurably isomorphic). The expected cost of a policy is chapter 23's
`stochCost`, and `J⋆_LQG` is chapter 23's `lqsMinCost` over `IsLQGAdmissible A B C N x₀ w v`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 26.1. -/
@[blueprint "def:isLQGAdmissible"
  (title := "LQG problem: admissible policies")
  (statement := /-- Let $\Omega$ be a measure space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and let
    $x(0) : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $v(0), v(1), \ldots : \Omega \to \mathbb{R}^p$ be random vectors. For an input process
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ let $x(t)$ be the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), $y(t) = Cx(t) + v(t)$
    the outputs (\cref{def:gmOutput}) and $Y_t = (y(0), \dots, y(t))$. The input $u$ is an
    \emph{admissible policy} on the horizon $N$ if there are Borel measurable \emph{control laws}
    $\pi_t : (\mathbb{R}^p)^{t+1} \to \mathbb{R}^m$, $t \ge 0$, such that for every $t < N$
    \[
    u(t)(\omega) = \pi_t\bigl(Y_t(\omega)\bigr) \quad \text{for every } \omega \in \Omega
    \]
    and $u(t)$ has finite second moments (\cref{def:hasFiniteSecondMoments}). For the linear
    Gauss--Markov model (\cref{def:isGaussMarkov}) and weights $Q, Q_f \ge 0$, $R > 0$, the
    \emph{expected cost} of a policy is $J$ of \cref{def:stochCost}, and the minimum value
    $J^\star_{\rm LQG}$ of the \emph{LQG problem} is the least expected cost over the admissible
    policies (\cref{def:lqsMinCost}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~26.1.
  -/)]
def IsLQGAdmissible (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∃ π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
    ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∀ ω, u t ω = π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω)

/-- `lqgPred A B C W V μ₀ Σ₀ x₀ w v u t`: the prediction `x̂(t ∣ t-1)` of the Kalman filter run
along the closed loop, as a random vector: at every sample, chapter 25's `kfPred` from
`(μ₀, Σ₀)` on the inputs `u(·)` actually applied and the outputs `y = gmOutput C x v` of the
states `x = stochTraj A B 0 x₀ w u`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "def:lqgPred"
  (title := "The Kalman filter under feedback: the predictions")
  (statement := /-- Let $\Omega$ be a measure space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$ and
    $\Sigma_0 \in \mathbb{R}^{n\times n}$, let $x(0)$, $w(0), w(1), \ldots$,
    $v(0), v(1), \ldots$ and $u(0), u(1), \ldots$ be random vectors, and let $x(t)$ be the states
    of $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and
    $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}). The \emph{prediction}
    $\hat x(t\mid t-1) : \Omega \to \mathbb{R}^n$ of the Kalman filter run along this closed
    loop is, at each sample $\omega$, the estimate component of the Kalman filter predictions
    (\cref{def:kfPred}) from $(\mu_0, \Sigma_0)$ with inputs $u(0)(\omega), u(1)(\omega), \ldots$
    and observed values $y(0)(\omega), y(1)(\omega), \ldots$:
    \[
    \hat x(0\mid -1) = \mu_0, \qquad
    \hat x(t+1\mid t) = A\bigl(\hat x(t\mid t-1) + M_t(y(t) - C\hat x(t\mid t-1))\bigr) + Bu(t) ,
    \]
    where $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}) and $\Sigma(t\mid t-1)$ are the prediction covariances
    (\cref{def:kfPredCov}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)]
noncomputable def lqgPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) :
    Ω → Fin n → ℝ :=
  fun ω => (kfPred A B C W V (fun j => u j ω) μ₀ S₀
    (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).1

/-- `lqgFilt A B C W V μ₀ Σ₀ x₀ w v u t`: the filtered estimate `x̂(t ∣ t)` of the Kalman filter
run along the closed loop, as a random vector: at every sample, chapter 25's `kfFilt` on the
inputs actually applied and the outputs of the closed loop.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "def:lqgFilt"
  (title := "The Kalman filter under feedback: the filtered estimates")
  (statement := /-- Let $\Omega$, $A, B, C, W, V$, $\mu_0$, $\Sigma_0$, the random vectors
    $x(0)$, $w(t)$, $v(t)$, $u(t)$, the states $x(t)$ and the outputs $y(t)$ be as in
    \cref{def:lqgPred}. The \emph{filtered estimate}
    $\hat x(t\mid t) : \Omega \to \mathbb{R}^n$ of the Kalman filter run along this closed loop
    is, at each sample $\omega$, the estimate component of the Kalman filter filtered estimates
    (\cref{def:kfFilt}) with inputs $u(0)(\omega), u(1)(\omega), \ldots$ and observed values
    $y(0)(\omega), y(1)(\omega), \ldots$:
    \[
    \hat x(t\mid t) = \hat x(t\mid t-1) + M_t\bigl(y(t) - C\hat x(t\mid t-1)\bigr) ,
    \]
    with $\hat x(t\mid t-1)$ and $M_t$ as in \cref{def:lqgPred}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)]
noncomputable def lqgFilt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) :
    Ω → Fin n → ℝ :=
  fun ω => (kfFilt A B C W V (fun j => u j ω) μ₀ S₀
    (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).1

/-- `IsStationaryLQGInput A B C K M ξ x₀ w v u`: `u` is the input of the stationary LQG
controller with gains `K`, `M`, started from `x̂(0 ∣ -1) = ξ`, in closed loop with the plant:
`x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t+1 ∣ t) = Ax̂(t ∣ t) + Bu(t)`, where `x = stochTraj A B 0 x₀ w u` are the closed-loop states
and `y = gmOutput C x v` the outputs, at every time `t ≥ 0` and every sample. The predictions
`x̂(t ∣ t-1)` are chapter 25's `observerPred` with gain `L = AM` (the same recursion). The gains
are arguments: the stationary LQG controller of the book has `K = lqrGain A B R P` for `P` the
stabilizing solution of the DARE and `M = kfGain C V Σ̂` for `Σ̂` the stabilizing solution of the
filter ARE. (`y(j)`, `j ≤ t`, depends on `u` only before `t`, so the condition is not circular.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 26.3. -/
@[blueprint "def:isStationaryLQGInput"
  (title := "Stationary LQG controller")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $K \in \mathbb{R}^{m\times n}$,
    $M \in \mathbb{R}^{n\times p}$ and $\xi \in \mathbb{R}^n$, and let
    $x(0) : \Omega \to \mathbb{R}^n$, $w(0), w(1), \ldots : \Omega \to \mathbb{R}^n$ and
    $v(0), v(1), \ldots : \Omega \to \mathbb{R}^p$ be random vectors. For an input process
    $u(0), u(1), \ldots : \Omega \to \mathbb{R}^m$ let $x(t)$ be the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}),
    $y(t) = Cx(t) + v(t)$ the outputs (\cref{def:gmOutput}), and $\hat x(t\mid t-1)$ the
    predictions of the observer
    $\hat x(t+1\mid t) = A\hat x(t\mid t-1) + Bu(t) + AM\bigl(y(t) - C\hat x(t\mid t-1)\bigr)$
    from $\hat x(0\mid -1) = \xi$ (\cref{def:observerPred}), run on the observed outputs. The
    process $u$ is the input of the \emph{stationary LQG controller} with gains $K$, $M$ from
    $\hat x(0\mid -1) = \xi$ if, for every $t \ge 0$ and every sample,
    \[
    \begin{aligned}
    \hat x(t\mid t) &= \hat x(t\mid t-1) + M\bigl(y(t) - C\hat x(t\mid t-1)\bigr) ,\\
    u(t) &= K\hat x(t\mid t) ,
    \end{aligned}
    \]
    so that $\hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t)$. In the book the gains are
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}), with
    $P$ the stabilizing solution of the DARE for $(A, B, Q, R)$
    (\cref{def:isStabilizingDARESolution}), and
    $M = \hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}), with $\hat\Sigma$ the stabilizing solution of the filter algebraic
    Riccati equation for $(A, C, W, V)$ (\cref{def:isStabilizingFilterARE}); the \emph{closed
    loop} is the interconnection of this controller with the plant.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~26.3.
  -/)]
def IsStationaryLQGInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t ω,
    let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
    let z := observerPred A B C (A * M) (fun j => u j ω) ξ y t
    u t ω = K *ᵥ (z + M *ᵥ (y t - C *ᵥ z))

/-- `lqgEstValue A B Q R Qf Sf ε N t ẑ`: the Bellman recursion on the estimate,
`𝒱_t(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ_f(N))` for `t ≥ N` and, for `t < N`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ_f(t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))])`.
The filtered covariances `Σ_f(t)` and the corrections `ε(t)` are arguments: in the LQG problem
`Σ_f(t) = Σ(t ∣ t)` (`kfFiltCov`) and `ε(t) ~ 𝒩(0, W̃_t)` (Theorem 26.1); only the laws of the
`ε(t)` enter. The infimum is a real `⨅` (`0` if unbounded below) and the expectation a Bochner
integral; the values for `t > N` are the terminal formula and are never used.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 26.2. -/
@[blueprint "def:lqgEstValue"
  (title := "Bellman recursion on the estimate")
  (statement := /-- Let $(\Omega, P)$ be a measure space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $Q, Q_f \in \mathbb{R}^{n\times n}$,
    $R \in \mathbb{R}^{m\times m}$, $\Sigma_f(0), \Sigma_f(1), \ldots \in
    \mathbb{R}^{n\times n}$, random vectors
    $\varepsilon(0), \varepsilon(1), \ldots : \Omega \to \mathbb{R}^n$ and $N \in \mathbb{N}$.
    The \emph{Bellman recursion on the estimate} is the sequence of functions
    $\mathcal V_t : \mathbb{R}^n \to \mathbb{R}$ given by
    $\mathcal V_t(\hat z) = \hat z^{\mathsf{T}} Q_f\hat z
    + \operatorname{tr}\bigl(Q_f\Sigma_f(N)\bigr)$ for $t \ge N$ and, for
    $t = N-1, \dots, 0$,
    \[
    \mathcal V_t(\hat z) = \hat z^{\mathsf{T}} Q\hat z + \operatorname{tr}\bigl(Q\Sigma_f(t)\bigr)
    + \inf_{v \in \mathbb{R}^m}\Bigl(v^{\mathsf{T}} Rv + \mathbb{E}\bigl[\mathcal V_{t+1}(A\hat z +
    Bv + \varepsilon(t+1))\bigr]\Bigr) ,
    \]
    where the expectation is the integral over $\Omega$ (taken to be $0$ when the integrand is
    not integrable) and the infimum is taken in $\mathbb{R}$ (taken to be $0$ when the values
    are unbounded below). In the LQG problem $\Sigma_f(t) = \Sigma(t\mid t)$ is the filtered
    error covariance (\cref{def:kfFiltCov}) and
    $\varepsilon(t) \sim \mathcal{N}(0, \widetilde W_t)$ (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~26.2.
  -/)]
noncomputable def lqgEstValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) (t : ℕ)
    (z : Fin n → ℝ) : ℝ :=
  if t < N then
    z ⬝ᵥ (Q *ᵥ z) + (Q * Sf t).trace +
      ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
        ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω))
  else z ⬝ᵥ (Qf *ᵥ z) + (Qf * Sf N).trace
termination_by N - t

/-- The Gauss–Markov model of l25:def:model is a linear stochastic system (l23:def:system) on every
horizon. -/
lemma isLinStochSystem_of_isGaussMarkov [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {μ₀ : Fin n → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {v : ℕ → Ω → Fin p → ℝ} (h : IsGaussMarkov W V μ₀ S₀ x₀ w v) (N : ℕ) :
    IsLinStochSystem N W μ₀ S₀ x₀ w := by
  obtain ⟨-, hw, -, hx, -, -, -, hind⟩ := h
  obtain ⟨hx2, hxm, hxc⟩ := isGaussianVecPSD_moments hx
  refine ⟨(hw 0).2.1, fun t _ => isGaussianVecPSD_moments (hw t), hx2, hxm, hxc, ?_⟩
  let g : Fin (N + 1) → Option (ℕ ⊕ ℕ) := Fin.cons none (fun k => some (Sum.inl (k : ℕ)))
  have hg : Function.Injective g := by
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp_all [g, Fin.ext_iff]
  rw [iIndepFun_iff_iIndep]
  convert hind.precomp hg using 1
  ext i : 1
  induction i using Fin.cases <;> simp [g]

/-- `l26:def:problem` For the Gauss–Markov model of l25:def:model on `{0, …, N}`, a policy is a
sequence of Borel control laws `u(t) = π_t(Y_t)`, `Y_t = (y(0), …, y(t))`, admissible if each
`u(t)` has finite second moments; for `Q, Q_f ≥ 0`, `R > 0` the expected cost is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_fx(N)]`, and `J⋆_LQG` is its minimum over
admissible policies.
DECISION: the model is `IsGaussMarkov` (Ch. 25); admissibility is the `IsLQGAdmissible`
(stated: its unfolding); `J` is Ch. 23's `stochCost`, `J⋆_LQG` Ch. 23's `lqsMinCost` over
`IsLQGAdmissible` (a real `sInf`; "the admissible policy that minimizes" is a name, existence is
l26:thm:separation). -/
private theorem lqgProblem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n)
    (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u ↔
      ∃ π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
        ∀ t < N, HasFiniteSecondMoments (u t) ∧
          ∀ ω, u t ω = π t (fun j => C *ᵥ stochTraj A B 0 x₀ w u j ω + v j ω)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      sInf {J | ∃ u, IsLQGAdmissible A B C N x₀ w v u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} := by
  refine ⟨fun u => Iff.rfl, fun u => ?_, rfl⟩
  simp only [stochCost, lqrCost, Finset.range_eq_Ico]

/-- The covariance component of the Kalman filter predictions (`kfPred`) does not depend on the
inputs or on the observed values: it is `kfPredCov A C W V Σ₀ t`. So the filter's covariances
and gains involve only `(A, C, W, V, Σ₀)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:kfPred-snd-eq-kfPredCov"
  (title := "The filter's covariances involve only the model data")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$,
    $u(0), u(1), \ldots \in \mathbb{R}^m$, $\mu_0 \in \mathbb{R}^n$,
    $\Sigma_0 \in \mathbb{R}^{n\times n}$ and observed values
    $y(0), y(1), \ldots \in \mathbb{R}^p$. For every $t$ the covariance component
    $\Sigma_{t\mid t-1}$ of the Kalman filter predictions (\cref{def:kfPred}) is the prediction
    covariance $\Sigma(t\mid t-1)$ of \cref{def:kfPredCov}; in particular it does not depend on
    the inputs $u$ or on the observed values $y$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By induction on $t$: both start at $\Sigma_0$ and obey the same recursion
    $\Sigma \mapsto A(\Sigma - M C\Sigma)A^{\mathsf{T}} + W$, which does not involve the inputs
    or the observed values. -/)]
lemma kfPred_snd_eq_kfPredCov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ y t).2 = kfPredCov A C W V S₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [kfPred, kfPredCov, ih]

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): one step of the states from time `0`. -/
lemma stochTraj_zero_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    stochTraj A B 0 ξ w u (t + 1) ω = A *ᵥ stochTraj A B 0 ξ w u t ω + B *ᵥ u t ω + w t ω := by
  simp [stochTraj]

/-- Helper (l26:lem:feedback): the measurement update in error form. -/
lemma filt_err_alg {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (x xp : Fin n → ℝ) (v : Fin p → ℝ) :
    x - (xp + M *ᵥ (C *ᵥ x + v - C *ᵥ xp)) = (1 - M * C) *ᵥ (x - xp) - M *ᵥ v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

/-- Helper (l26:lem:feedback): the time update in error form. -/
lemma pred_err_alg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x xf wt : Fin n → ℝ) (ut : Fin m → ℝ) :
    A *ᵥ x + B *ᵥ ut + wt - (A *ᵥ xf + B *ᵥ ut) = A *ᵥ (x - xf) + wt := by
  rw [Matrix.mulVec_sub]
  abel

/-- `l26:lem:feedback` (part: errors) Run the Kalman filter with the inputs actually applied. For
every `t`: `x̃(t ∣ t) = (I - M_tC)x̃(t ∣ t-1) - M_tv(t)`, `x̃(t+1 ∣ t) = Ax̃(t ∣ t) + w(t)`,
`e(t) = Cx̃(t ∣ t-1) + v(t)`, `x̃(0 ∣ -1) = x(0) - μ₀`; these are the same functions of the noises
as with `u ≡ 0`, whatever the policy; and the filter's covariances and matrices involve only
`(A, C, W, V, Σ₀)`.
DECISION: the identities hold for every sample `ω` (the filter is run pathwise, `lqgPred`,
`lqgFilt`); "for every `t`" is `t ≤ N` (`t < N` for `x̃(t+1 ∣ t)`); "same functions as with
`u ≡ 0`" is equality with the errors and innovations of the zero input; "involve only
`(A, C, W, V, Σ₀)`" is: the covariance component of Ch. 25's `kfPred` along the loop is
`kfPredCov A C W V Σ₀` and the matrices are `kfGain C V (kfPredCov … t)`. -/
private theorem lqg_feedback_errors [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (kfPredCov A C W V S₀ t)
    let err : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    let errf : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u' t ω
    let inn : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin p → ℝ := fun u' t ω =>
      gmOutput C (stochTraj A B 0 x₀ w u') v t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    (∀ t ≤ N, ∀ ω, errf u t ω = (1 - M t * C) *ᵥ err u t ω - M t *ᵥ v t ω) ∧
    (∀ t < N, ∀ ω, err u (t + 1) ω = A *ᵥ errf u t ω + w t ω) ∧
    (∀ t ≤ N, ∀ ω, inn u t ω = C *ᵥ err u t ω + v t ω) ∧
    (∀ ω, err u 0 ω = x₀ ω - μ₀) ∧
    (∀ t ≤ N, ∀ ω, err u t ω = err (fun _ _ => 0) t ω ∧ errf u t ω = errf (fun _ _ => 0) t ω ∧
      inn u t ω = inn (fun _ _ => 0) t ω) ∧
    (∀ t ω, (kfPred A B C W V (fun j => u j ω) μ₀ S₀
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).2 = kfPredCov A C W V S₀ t) := by
  intro M err errf inn
  have hcov : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, (kfPred A B C W V (fun j => u' j ω) μ₀ S₀
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u') v j ω) t).2 = kfPredCov A C W V S₀ t :=
    fun u' t ω => kfPred_snd_eq_kfPredCov A B C W V _ μ₀ S₀ _ t
  have hf : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω,
      errf u' t ω = (1 - M t * C) *ᵥ err u' t ω - M t *ᵥ v t ω := by
    intro u' t ω
    have h := filt_err_alg C (M t) (stochTraj A B 0 x₀ w u' t ω)
      (lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω) (v t ω)
    simp only [M] at h ⊢
    rw [← h]
    simp only [errf, lqgFilt, lqgPred, kfFilt, gmOutput]
    rw [kfPred_snd_eq_kfPredCov]
  have hs : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, err u' (t + 1) ω = A *ᵥ errf u' t ω + w t ω := by
    intro u' t ω
    have h := pred_err_alg A B (stochTraj A B 0 x₀ w u' t ω)
      (lqgFilt A B C W V μ₀ S₀ x₀ w v u' t ω) (w t ω) (u' t ω)
    rw [← h]
    simp only [err, stochTraj_zero_succ]
    rfl
  have hi : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, inn u' t ω = C *ᵥ err u' t ω + v t ω := by
    intro u' t ω
    simp only [inn, err, gmOutput, Matrix.mulVec_sub]
    abel
  have h0 : ∀ (u' : ℕ → Ω → Fin m → ℝ) ω, err u' 0 ω = x₀ ω - μ₀ := fun u' ω => rfl
  have hind : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, err u' t ω = err (fun _ _ => 0) t ω := by
    intro u' t
    induction t with
    | zero => intro ω; rw [h0, h0]
    | succ t ih => intro ω; rw [hs, hs, hf, hf, ih]
  refine ⟨fun t _ ω => hf u t ω, fun t _ ω => hs u t ω, fun t _ ω => hi u t ω, h0 u,
    fun t _ ω => ⟨hind u t ω, by rw [hf, hf, hind u t ω], by rw [hi, hi, hind u t ω]⟩,
    hcov u⟩

/-- Helper (l26:lem:feedback): the filter's prediction as a function of the output record, when
the inputs are given by the control laws `π`. -/
noncomputable def predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) :
    (t : ℕ) → (Fin t → Fin p → ℝ) → Fin n → ℝ
  | 0, _ => μ₀
  | t + 1, r =>
    A *ᵥ (predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc))) +
      B *ᵥ π t r

/-- Helper: multiplication by a fixed matrix is measurable. -/
lemma measurable_mulVec' {a b : ℕ} (G : Matrix (Fin a) (Fin b) ℝ) :
    Measurable (fun x : Fin b → ℝ => G *ᵥ x) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

/-- Helper (l26:lem:feedback): `predRec` is Borel measurable. -/
lemma measurable_predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (hπ : ∀ t, Measurable (π t)) :
    ∀ t, Measurable (predRec A B C W V μ₀ S₀ π t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
        predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    have hl : Measurable (fun r : Fin (t + 1) → Fin p → ℝ => r (Fin.last t)) :=
      measurable_pi_apply _
    exact ((measurable_mulVec' A).comp (hz.add ((measurable_mulVec' _).comp
      (hl.sub ((measurable_mulVec' C).comp hz))))).add ((measurable_mulVec' B).comp (hπ t))

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): along an admissible closed loop, the prediction is `predRec` of
the output record. -/
lemma lqgPred_eq_predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω)) :
    ∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      predRec A B C W V μ₀ S₀ π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
  intro t
  induction t with
  | zero => intro _ ω; rfl
  | succ t ih =>
    intro ht ω
    have ih' := ih (Nat.le_of_succ_le ht) ω
    simp only [lqgPred] at ih' ⊢
    rw [kfPred, kfPred_snd_eq_kfPredCov, ih', predRec, ← hu t (Nat.lt_of_succ_le ht) ω]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- Helper (l26:lem:feedback): the outputs rebuilt from the innovations,
`y(j) = e(j) + C x̂(j ∣ j-1)`, by strong recursion on `j`. -/
noncomputable def outRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (e : ℕ → Fin p → ℝ) (j : ℕ) :
    Fin p → ℝ :=
  e j + C *ᵥ predRec A B C W V μ₀ S₀ π j (fun i : Fin j => outRec A B C W V μ₀ S₀ π e i)
termination_by j
decreasing_by exact i.2

/-- Helper (l26:lem:feedback): each `outRec … j` is a measurable function of the innovations. -/
lemma measurable_outRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (hπ : ∀ t, Measurable (π t)) (j : ℕ) :
    Measurable (fun e : ℕ → Fin p → ℝ => outRec A B C W V μ₀ S₀ π e j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h : (fun e : ℕ → Fin p → ℝ => outRec A B C W V μ₀ S₀ π e j) = fun e =>
        e j + C *ᵥ predRec A B C W V μ₀ S₀ π j (fun i : Fin j => outRec A B C W V μ₀ S₀ π e i) := by
      funext e; rw [outRec]
    rw [h]
    exact (measurable_pi_apply j).add ((measurable_mulVec' C).comp
      ((measurable_predRec A B C W V μ₀ S₀ π hπ j).comp
        (measurable_pi_iff.mpr fun i => ih i i.2)))

/-- `l26:lem:feedback` (part: information) `x̂(t ∣ t-1)` is a function of `Y_{t-1}`, `x̂(t ∣ t)` is
a function of `Y_t`, and `Y_t` and `(e(0), …, e(t))` are functions of each other.
DECISION: "a function of" is a Borel measurable function, with pointwise equality for every
sample; records are functions `Fin k → ℝᵖ`; `t ≤ N`. -/
private theorem lqg_feedback_information [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    ∀ t ≤ N,
      (∃ f : (Fin t → Fin p → ℝ) → Fin n → ℝ, Measurable f ∧
        ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω = f (fun j => y j ω)) ∧
      (∃ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g ∧
        ∀ ω, lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = g (fun j => y j ω)) ∧
      (∃ h : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable h ∧
        ∀ ω, (fun j : Fin (t + 1) => e j ω) = h (fun j => y j ω)) ∧
      (∃ k : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable k ∧
        ∀ ω, (fun j : Fin (t + 1) => y j ω) = k (fun j => e j ω)) := by
  intro y e t ht
  obtain ⟨π, hπ, hu⟩ := _hu
  have hu' : ∀ t < N, ∀ ω, u t ω = π t (fun j => y j ω) := fun t h ω => (hu t h).2 ω
  have hP := lqgPred_eq_predRec A B C N W V μ₀ S₀ x₀ w v u π hu'
  set F := predRec A B C W V μ₀ S₀ π with hF
  have hFm := measurable_predRec A B C W V μ₀ S₀ π hπ
  -- the record up to `j ≤ t` inside a record of length `t + 1`
  let sub : (j : Fin (t + 1)) → (Fin (t + 1) → Fin p → ℝ) → Fin j → Fin p → ℝ :=
    fun j r i => r ⟨i, i.2.trans j.2⟩
  have hsub : ∀ j, Measurable (sub j) := fun j =>
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  refine ⟨⟨F t, hFm t, fun ω => hP t ht ω⟩, ⟨fun r => F t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (r (Fin.last t) - C *ᵥ F t (fun j => r j.castSucc)),
    ?_, fun ω => ?_⟩, ⟨fun r j => r j - C *ᵥ F j (sub j r), ?_, fun ω => ?_⟩,
    ⟨fun r j => outRec A B C W V μ₀ S₀ π (fun i => if h : i < t + 1 then r ⟨i, h⟩ else 0) j,
      ?_, fun ω => ?_⟩⟩
  · have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ => F t (fun j => r j.castSucc)) :=
      (hFm t).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    exact hz.add ((measurable_mulVec' _).comp
      ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp hz)))
  · simp only [lqgFilt, kfFilt, kfPred_snd_eq_kfPredCov]
    have := hP t ht ω
    simp only [lqgPred] at this
    rw [this]
    simp only [Fin.val_castSucc, Fin.val_last, y]
  · exact measurable_pi_iff.mpr fun j => (measurable_pi_apply j).sub
      ((measurable_mulVec' C).comp ((hFm j).comp (hsub j)))
  · funext j
    simp only [e, sub]
    rw [hP j (by omega) ω]
  · refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_outRec A B C W V μ₀ S₀ π hπ j).comp
      (measurable_pi_iff.mpr fun i => by
        by_cases h : i < t + 1
        · simp only [h, dite_true]; exact measurable_pi_apply _
        · simp only [h, dite_false]; exact measurable_const)
  · funext j
    have key : ∀ k, k < t + 1 → outRec A B C W V μ₀ S₀ π
        (fun i => if h : i < t + 1 then e i ω else 0) k = y k ω := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rw [outRec]
        have hpre : (fun i : Fin k => outRec A B C W V μ₀ S₀ π
            (fun i => if h : i < t + 1 then e i ω else 0) i) = fun i : Fin k => y i ω :=
          funext fun i => ih i i.2 (i.2.trans hk)
        rw [hpre, dite_eq_left hk]
        simp only [e, y]
        rw [hP k (by omega) ω, hF]
        abel
    exact (key j j.2).symm

/-- Helper (l26:lem:feedback (v)): `E[X ∣ σ(Y)] = X̂` when `X = X̂ + E` with `X̂` a measurable
function of `Y` and `E` integrable, independent of `Y`, of mean zero. -/
lemma condExp_comap_eq_of_split [IsProbabilityMeasure (volume : Measure Ω)] {k q : ℕ}
    (Yv : Ω → Fin k → Fin q → ℝ) (hY : Measurable Yv) (X Xh E : Ω → Fin n → ℝ)
    (hsplit : X = Xh + E) (g : (Fin k → Fin q → ℝ) → Fin n → ℝ) (hg : Measurable g)
    (hXh : ∀ ω, Xh ω = g (Yv ω)) (hEm : Measurable E) (hXi : Integrable X) (hEi : Integrable E)
    (hE0 : ∫ ω, E ω = 0) (hind : IndepFun E Yv) :
    volume[X | MeasurableSpace.comap Yv inferInstance] =ᵐ[volume] Xh := by
  have hm : MeasurableSpace.comap Yv inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hXhm : StronglyMeasurable[MeasurableSpace.comap Yv inferInstance] Xh := by
    have : Measurable[MeasurableSpace.comap Yv inferInstance] Xh := by
      rw [show Xh = g ∘ Yv from funext hXh]
      exact hg.comp (comap_measurable Yv)
    exact this.stronglyMeasurable
  have hXhi : Integrable Xh := by
    have : Xh = X - E := by rw [hsplit]; simp
    rw [this]; exact hXi.sub hEi
  have hE := condExp_indep_eq hEm.comap_le hm (comap_measurable E).stronglyMeasurable
    ((IndepFun_iff_Indep E Yv volume).1 hind)
  rw [hsplit]
  refine (condExp_add hXhi hEi _).trans ?_
  rw [condExp_of_stronglyMeasurable hm hXhm hXhi]
  filter_upwards [hE] with ω hω
  rw [Pi.add_apply, hω, hE0, add_zero]

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): the covariance component of Ch. 25's `kfFilt` is `kfFiltCov`. -/
lemma kfFilt_snd_eq_kfFiltCov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfFilt A B C W V u μ₀ S₀ y t).2 = kfFiltCov A C W V S₀ t := by
  simp only [kfFilt, kfFiltCov, kfPred_snd_eq_kfPredCov]

/-- Helper: finite second moments give integrability. -/
lemma integrable_of_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    {k : ℕ} {x : Ω → Fin k → ℝ} (h : HasFiniteSecondMoments x) : Integrable x :=
  Integrable.of_eval fun i => (h i).integrable one_le_two

/-- `l26:lem:feedback` (part: distributions) (iii) `e(0), e(1), …` are independent,
`e(t) ~ 𝒩(0, Σ_e(t))`, `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`, and `e(t+1)` is independent of `Y_t`;
(iv) `x̃(t ∣ t) ~ 𝒩(0, Σ(t ∣ t))` and `x̃(t+1 ∣ t) ~ 𝒩(0, Σ(t+1 ∣ t))` are independent of `Y_t`;
(v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`, `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`, with error covariances
`Σ(t ∣ t)`, `Σ(t+1 ∣ t)`, the same for every admissible policy.
DECISION: on the horizon, `e(0), …, e(N)` (`Fin (N + 1)`), `t ≤ N` and `t < N` for the
`t + 1` quantities; conditional expectations are Ch. 25's `condEst` (a.e. equality), the error
covariances its `condErrCov`; "the same for every policy" is that they equal the policy-free
`kfFiltCov`, `kfPredCov`. -/
private theorem lqg_feedback_distributions [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ xp t ω
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    iIndepFun (fun t : Fin (N + 1) => e t) ∧
    (∀ t ≤ N, IsGaussianVec (e t) 0 (C * kfPredCov A C W V S₀ t * Cᵀ + V)) ∧
    (∀ t < N, IndepFun (e (t + 1)) (Y t)) ∧
    (∀ t ≤ N, HasLaw (fun ω => x t ω - xf t ω) (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t))
        volume ∧
      IndepFun (fun ω => x t ω - xf t ω) (Y t)) ∧
    (∀ t < N, HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
        (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t)) ∧
    (∀ t ≤ N, xf t =ᵐ[volume] condEst x y t (t + 1) ∧
      condErrCov x y t (t + 1) = kfFiltCov A C W V S₀ t) ∧
    (∀ t < N, xp (t + 1) =ᵐ[volume] condEst x y (t + 1) (t + 1) ∧
      condErrCov x y (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1)) := by
  intro x y xp xf e Y
  -- the zero-input model
  let u0 : ℕ → Ω → Fin m → ℝ := fun _ _ => 0
  let x0 := stochTraj A B 0 x₀ w u0
  let y0 := gmOutput C x0 v
  let xp0 := lqgPred A B C W V μ₀ S₀ x₀ w v u0
  let xf0 := lqgFilt A B C W V μ₀ S₀ x₀ w v u0
  let e0 : ℕ → Ω → Fin p → ℝ := fun t ω => y0 t ω - C *ᵥ xp0 t ω
  let Y0 : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y0 j ω
  have hadm0 : IsLQGAdmissible A B C N x₀ w v u0 :=
    ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨fun _ => memLp_const 0, fun _ => rfl⟩⟩
  obtain ⟨hpi, hpim, hpu⟩ := _hu
  -- the errors and innovations do not depend on the policy (part (i))
  obtain ⟨-, -, -, -, hsame, -⟩ :=
    lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v _hgm u ⟨hpi, hpim, hpu⟩
  have he : ∀ t ≤ N, e t = e0 t := fun t ht => funext fun ω => (hsame t ht ω).2.2
  have herr : ∀ t ≤ N, (fun ω => x t ω - xp t ω) = fun ω => x0 t ω - xp0 t ω :=
    fun t ht => funext fun ω => (hsame t ht ω).1
  have herrf : ∀ t ≤ N, (fun ω => x t ω - xf t ω) = fun ω => x0 t ω - xf0 t ω :=
    fun t ht => funext fun ω => (hsame t ht ω).2.1
  have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u ⟨hpi, hpim, hpu⟩
  have fi0 := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u0 hadm0
  have innov := kalman_innovations A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  have meas := kalman_measurement_update A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  have tim := kalman_time_update A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  obtain ⟨-, filt⟩ := kalman_filter A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  -- measurability of the zero-input signals
  obtain ⟨-, -, -, -, hx₀m, hwm, hvm, -⟩ := id _hgm
  have hx0m : ∀ t, Measurable (x0 t) := by
    intro t
    induction t with
    | zero => exact hx₀m
    | succ t ih =>
      have : x0 (t + 1) = fun ω => A *ᵥ x0 t ω + w t ω := funext fun ω => by
        rw [show x0 (t + 1) ω = _ from stochTraj_zero_succ A B x₀ w u0 t ω]
        change A *ᵥ x0 t ω + B *ᵥ (0 : Fin m → ℝ) + w t ω = _
        rw [Matrix.mulVec_zero, add_zero]
      rw [this]
      exact ((measurable_mulVec' A).comp ih).add (hwm t)
  have hY0m : ∀ t, Measurable (Y0 t) := fun t =>
    measurable_pi_iff.2 fun j => ((measurable_mulVec' C).comp (hx0m j)).add (hvm j)
  have hxf0m : ∀ t ≤ N, Measurable (xf0 t) := fun t ht => by
    obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi0 t ht
    rw [show xf0 t = g ∘ Y0 t from funext hgx]; exact hg.comp (hY0m t)
  have hxp0m : ∀ t ≤ N, Measurable (xp0 t) := fun t ht => by
    obtain ⟨⟨f, hf, hfx⟩, -, -, -⟩ := fi0 t ht
    have hr : Measurable (fun ω (j : Fin t) => y0 j ω) :=
      measurable_pi_iff.2 fun j => ((measurable_mulVec' C).comp (hx0m j)).add (hvm j)
    rw [show xp0 t = f ∘ (fun ω (j : Fin t) => y0 j ω) from funext hfx]; exact hf.comp hr
  -- the record under the policy is a measurable function of the zero-input record
  have hYrec : ∀ t ≤ N, ∃ φ : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ),
      Measurable φ ∧ Y t = fun ω => φ (Y0 t ω) := by
    intro t ht
    obtain ⟨-, -, -, ⟨k, hk, hky⟩⟩ := fi t ht
    obtain ⟨-, -, ⟨h0, hh0, hh0e⟩, -⟩ := fi0 t ht
    refine ⟨k ∘ h0, hk.comp hh0, funext fun ω => ?_⟩
    have : (fun j : Fin (t + 1) => e j ω) = fun j : Fin (t + 1) => e0 j ω :=
      funext fun j => congrFun (he j (by have := j.2; omega)) ω
    change (fun j : Fin (t + 1) => y j ω) = k (h0 (fun j => y0 j ω))
    rw [hky, ← hh0e]
    exact congrArg k this
  have hYm : ∀ t ≤ N, Measurable (Y t) := fun t ht => by
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht
    rw [hφY]; exact hφ.comp (hY0m t)
  -- finite second moments of the states
  have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
    (isLinStochSystem_of_isGaussMarkov _hgm N)
  have hxi : ∀ t ≤ N, Integrable (x t) := fun t ht =>
    integrable_of_hasFiniteSecondMoments (hLS.2.2 u (fun t ht => (hpu t ht).1) t ht)
  have hx0i : ∀ t ≤ N, Integrable (x0 t) := fun t ht =>
    integrable_of_hasFiniteSecondMoments (hLS.2.2 u0 (fun _ _ _ => memLp_const 0) t ht)
  -- the zero-input estimates are the conditional means (Theorem l25:thm:filter)
  have hce4 : ∀ t, (fun ω => x0 t ω - xf0 t ω) =ᵐ[volume]
      fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω := fun t => by
    have f3 : condEst x0 y0 t (t + 1) =ᵐ[volume] xf0 t := (filt t).2.2.1
    filter_upwards [f3] with ω hω
    rw [hω]
  have hcov4 : ∀ t, condErrCov x0 y0 t (t + 1) = kfFiltCov A C W V S₀ t := fun t => by
    have h4 : (kfFilt A B C W V (fun _ => 0) μ₀ S₀ 0 t).2 = condErrCov x0 y0 t (t + 1) :=
      (filt t).2.2.2.1 0
    rw [← h4, kfFilt_snd_eq_kfFiltCov]
  have hce5 : ∀ t, (fun ω => x0 (t + 1) ω - xp0 (t + 1) ω) =ᵐ[volume]
      fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω := fun t => by
    have f5 : condEst x0 y0 (t + 1) (t + 1) =ᵐ[volume] xp0 (t + 1) := (filt t).2.2.2.2.1
    filter_upwards [f5] with ω hω
    rw [hω]
  have hcov5 : ∀ t, condErrCov x0 y0 (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1) :=
    fun t => by
      have h6 : (kfPred A B C W V (fun _ => 0) μ₀ S₀ 0 (t + 1)).2 =
          condErrCov x0 y0 (t + 1) (t + 1) := (filt t).2.2.2.2.2.1 0
      rw [← h6, kfPred_snd_eq_kfPredCov]
  -- parts (iv): the errors, their laws and their independence of the record
  have hP4 : ∀ t ≤ N, HasLaw (fun ω => x t ω - xf t ω)
      (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t)) volume ∧
      IndepFun (fun ω => x t ω - xf t ω) (Y t) := by
    intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht
    rw [herrf t ht]
    have hl : HasLaw (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x0 y0 t (t + 1))) volume := (meas t).2.2.2.1
    have hi : IndepFun (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω) (Y0 t) := (meas t).2.2.2.2
    rw [hcov4 t] at hl
    refine ⟨hl.congr (hce4 t), ?_⟩
    rw [hφY]
    exact (hi.congr (hce4 t).symm (ae_eq_refl _)).comp measurable_id hφ
  have hP5 : ∀ t < N, HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
      (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t) := by
    intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht.le
    rw [herr (t + 1) ht]
    have hl : HasLaw (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x0 y0 (t + 1) (t + 1))) volume := (tim t).2.2.2.1
    have hi : IndepFun (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω) (Y0 t) :=
      (tim t).2.2.2.2
    rw [hcov5 t] at hl
    refine ⟨hl.congr (hce5 t), ?_⟩
    rw [hφY]
    exact (hi.congr (hce5 t).symm (ae_eq_refl _)).comp measurable_id hφ
  refine ⟨?_, ?_, ?_, hP4, hP5, ?_, ?_⟩
  · -- (iii) the innovations are independent
    have : (fun t : Fin (N + 1) => e t) = fun t : Fin (N + 1) => e0 t :=
      funext fun t => he t (by have := t.2; omega)
    rw [this]
    exact (innov N).2.2.1
  · intro t ht
    rw [he t ht]
    have h := (innov t).1
    rw [kfPred_snd_eq_kfPredCov] at h
    exact h
  · intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht.le
    rw [he (t + 1) ht, hφY]
    exact (innov (t + 1)).2.1.comp measurable_id hφ
  · -- (v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi t ht
    have hm : outSigma y0 (t + 1) ≤ (inferInstance : MeasurableSpace Ω) := (hY0m t).comap_le
    have hEm : Measurable (fun ω => x t ω - xf t ω) := by
      rw [herrf t ht]; exact (hx0m t).sub (hxf0m t ht)
    have hEi : Integrable (fun ω => x t ω - xf t ω) := by
      rw [herrf t ht]; exact ((hx0i t ht).sub integrable_condExp).congr (hce4 t).symm
    have hE0 : ∫ ω, x t ω - xf t ω = 0 := by
      rw [herrf t ht, integral_congr_ae (hce4 t)]
      change ∫ ω, x0 t ω - (volume[x0 t | outSigma y0 (t + 1)]) ω = 0
      rw [integral_sub (hx0i t ht) integrable_condExp, integral_condExp hm, sub_self]
    have hc : condEst x y t (t + 1) =ᵐ[volume] xf t :=
      condExp_comap_eq_of_split (Y t) (hYm t ht) (x t) (xf t) (fun ω => x t ω - xf t ω)
        (funext fun ω => by simp) g hg hgx hEm (hxi t ht) hEi hE0 (hP4 t ht).2
    refine ⟨hc.symm, ?_⟩
    calc condErrCov x y t (t + 1) = secondMomentMat (fun ω => x t ω - xf t ω) :=
          secondMomentMat_congr_ae (by filter_upwards [hc] with ω hω; rw [hω])
      _ = secondMomentMat (fun ω => x0 t ω - xf0 t ω) := by rw [herrf t ht]
      _ = secondMomentMat (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω) :=
          secondMomentMat_congr_ae (hce4 t)
      _ = kfFiltCov A C W V S₀ t := hcov4 t
  · -- (v) `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`
    intro t ht
    obtain ⟨⟨f, hf, hfx⟩, -, -, -⟩ := fi (t + 1) ht
    have hm : outSigma y0 (t + 1) ≤ (inferInstance : MeasurableSpace Ω) := (hY0m t).comap_le
    have hEm : Measurable (fun ω => x (t + 1) ω - xp (t + 1) ω) := by
      rw [herr (t + 1) ht]; exact (hx0m (t + 1)).sub (hxp0m (t + 1) ht)
    have hEi : Integrable (fun ω => x (t + 1) ω - xp (t + 1) ω) := by
      rw [herr (t + 1) ht]
      exact ((hx0i (t + 1) ht).sub integrable_condExp).congr (hce5 t).symm
    have hE0 : ∫ ω, x (t + 1) ω - xp (t + 1) ω = 0 := by
      rw [herr (t + 1) ht, integral_congr_ae (hce5 t)]
      change ∫ ω, x0 (t + 1) ω - (volume[x0 (t + 1) | outSigma y0 (t + 1)]) ω = 0
      rw [integral_sub (hx0i (t + 1) ht) integrable_condExp, integral_condExp hm, sub_self]
    have hc : condEst x y (t + 1) (t + 1) =ᵐ[volume] xp (t + 1) :=
      condExp_comap_eq_of_split (Y t) (hYm t ht.le) (x (t + 1)) (xp (t + 1))
        (fun ω => x (t + 1) ω - xp (t + 1) ω) (funext fun ω => by simp) f hf hfx hEm
        (hxi (t + 1) ht) hEi hE0 (hP5 t ht).2
    refine ⟨hc.symm, ?_⟩
    calc condErrCov x y (t + 1) (t + 1) = secondMomentMat (fun ω => x (t + 1) ω - xp (t + 1) ω) :=
          secondMomentMat_congr_ae (by filter_upwards [hc] with ω hω; rw [hω])
      _ = secondMomentMat (fun ω => x0 (t + 1) ω - xp0 (t + 1) ω) := by rw [herr (t + 1) ht]
      _ = secondMomentMat (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω) :=
          secondMomentMat_congr_ae (hce5 t)
      _ = kfPredCov A C W V S₀ (t + 1) := hcov5 t

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:cost): a quadratic form as a double sum. -/
lemma dotProduct_mulVec_eq_sum {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℝ) :
    z ⬝ᵥ (G *ᵥ z) = ∑ i, ∑ j, G i j * (z i * z j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Helper (l26:pro:cost): integrability and the integral of a quadratic form of a random vector
with finite second moments. -/
lemma integral_quad [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) {Z : Ω → Fin k → ℝ} (hZ : ∀ i, MemLp (fun ω => Z ω i) 2) :
    Integrable (fun ω => Z ω ⬝ᵥ (G *ᵥ Z ω)) ∧
      ∫ ω, Z ω ⬝ᵥ (G *ᵥ Z ω) = ∑ i, ∑ j, G i j * ∫ ω, Z ω i * Z ω j := by
  have hij : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) := fun i j =>
    (hZ i).integrable_mul (hZ j)
  simp only [dotProduct_mulVec_eq_sum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hij i j).const_mul _, ?_⟩
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · exact fun j _ => (hij i j).const_mul _
  · exact fun i _ => integrable_finsetSum _ fun j _ => (hij i j).const_mul _

/-- Helper (l26:pro:cost): `E[XᵀGX] = E[X̂ᵀGX̂] + Tr(G E[DDᵀ])` for `X = X̂ + D` with `D`
independent of `X̂` and of mean zero. -/
lemma integral_quad_split [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) (X Xh D : Ω → Fin k → ℝ) (hX : ∀ ω, X ω = Xh ω + D ω)
    (hXh : ∀ i, MemLp (fun ω => Xh ω i) 2) (hD : ∀ i, MemLp (fun ω => D ω i) 2)
    (hind : IndepFun Xh D) (hD0 : ∀ i, ∫ ω, D ω i = 0) :
    ∫ ω, X ω ⬝ᵥ (G *ᵥ X ω) = (∫ ω, Xh ω ⬝ᵥ (G *ᵥ Xh ω)) + trace (G * secondMomentMat D) := by
  have hXm : ∀ i, MemLp (fun ω => X ω i) 2 := fun i => by
    simp only [hX, Pi.add_apply]; exact (hXh i).add (hD i)
  have hcross : ∀ i j, ∫ ω, Xh ω i * D ω j = 0 := fun i j => by
    have h : IndepFun (fun ω => Xh ω i) (fun ω => D ω j) :=
      hind.comp (measurable_pi_apply i) (measurable_pi_apply j)
    rw [h.integral_fun_mul_eq_mul_integral (hXh i).aestronglyMeasurable (hD j).aestronglyMeasurable]
    simp [hD0 j]
  have hcross' : ∀ i j, ∫ ω, D ω i * Xh ω j = 0 := fun i j => by
    simp_rw [mul_comm (D _ i)]; exact hcross j i
  have hent : ∀ i j, ∫ ω, X ω i * X ω j =
      (∫ ω, Xh ω i * Xh ω j) + ∫ ω, D ω i * D ω j := fun i j => by
    have e : (fun ω => X ω i * X ω j) = fun ω => (Xh ω i * Xh ω j + Xh ω i * D ω j) +
        (D ω i * Xh ω j + D ω i * D ω j) := funext fun ω => by simp only [hX, Pi.add_apply]; ring
    have i1 : Integrable (fun ω => Xh ω i * Xh ω j) := (hXh i).integrable_mul (hXh j)
    have i2 : Integrable (fun ω => Xh ω i * D ω j) := (hXh i).integrable_mul (hD j)
    have i3 : Integrable (fun ω => D ω i * Xh ω j) := (hD i).integrable_mul (hXh j)
    have i4 : Integrable (fun ω => D ω i * D ω j) := (hD i).integrable_mul (hD j)
    rw [e]
    refine (integral_add (f := fun ω => Xh ω i * Xh ω j + Xh ω i * D ω j)
      (g := fun ω => D ω i * Xh ω j + D ω i * D ω j) (i1.add i2) (i3.add i4)).trans ?_
    rw [show ∫ ω, Xh ω i * Xh ω j + Xh ω i * D ω j = _ from integral_add i1 i2,
      show ∫ ω, D ω i * Xh ω j + D ω i * D ω j = _ from integral_add i3 i4, hcross, hcross']
    ring
  rw [(integral_quad G hXm).2, (integral_quad G hXh).2]
  simp only [hent, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (D _ j)]

/-- Helper (l26:pro:cost): the integral of a running sum plus a terminal term. -/
lemma integral_sum_add {N : ℕ} (a b : ℕ → Ω → ℝ) (c : Ω → ℝ)
    (ha : ∀ t < N, Integrable (a t)) (hb : ∀ t < N, Integrable (b t)) (hc : Integrable c) :
    ∫ ω, (∑ t ∈ Finset.range N, (a t ω + b t ω)) + c ω =
      (∑ t ∈ Finset.range N, ((∫ ω, a t ω) + ∫ ω, b t ω)) + ∫ ω, c ω := by
  have hab : ∀ t ∈ Finset.range N, Integrable (fun ω => a t ω + b t ω) := fun t ht =>
    (ha t (Finset.mem_range.1 ht)).add (hb t (Finset.mem_range.1 ht))
  rw [integral_add (integrable_finsetSum _ hab) hc, MeasureTheory.integral_finsetSum _ hab]
  congr 1
  exact Finset.sum_congr rfl fun t ht =>
    integral_add (ha t (Finset.mem_range.1 ht)) (hb t (Finset.mem_range.1 ht))

/-- `l26:pro:cost` Under any admissible policy, for `t = 0, …, N`,
`E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))`, likewise with `Q_f`; consequently
`J = E[∑_{t<N} (x̂(t ∣ t)ᵀQx̂(t ∣ t) + u(t)ᵀRu(t)) + x̂(N ∣ N)ᵀQ_fx̂(N ∣ N)]
  + ∑_{t<N} Tr(QΣ(t ∣ t)) + Tr(Q_fΣ(N ∣ N))`.
DECISION: under the weights of l26:def:problem. -/
private theorem lqg_cost_decomposition [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sf := kfFiltCov A C W V S₀
    (∀ t ≤ N, ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) + trace (Q * Sf t)) ∧
    (∀ t ≤ N,
      ∫ ω, x t ω ⬝ᵥ (Qf *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Qf *ᵥ xf t ω)) + trace (Qf * Sf t)) ∧
    stochCost Q R Qf 0 N x u =
      (∫ ω, ((∑ t ∈ Finset.range N, (xf t ω ⬝ᵥ (Q *ᵥ xf t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))) +
      (∑ t ∈ Finset.range N, trace (Q * Sf t)) + trace (Qf * Sf N) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro x xf Sf
  obtain ⟨hpi, hpim, hpu⟩ := id _hu
  have hsplit := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht => (hsplit t ht).1
  have hq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      ∫ ω, x t ω ⬝ᵥ (G *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (G *ᵥ xf t ω)) + trace (G * Sf t) := by
    intro G t ht
    obtain ⟨-, hxf2, hD2, hind, hD0, hsm⟩ := hsplit t ht
    rw [show Sf t = kfFiltCov A C W V S₀ t from rfl, ← hsm]
    exact integral_quad_split G (x t) (xf t) (fun ω => x t ω - xf t ω)
      (fun ω => by simp) hxf2 hD2 hind hD0
  refine ⟨hq Q, hq Qf, ?_⟩
  have hxq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      Integrable (fun ω => x t ω ⬝ᵥ (G *ᵥ x t ω)) := fun G t ht =>
    (integral_quad G (hx2 t ht)).1
  have hxfq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      Integrable (fun ω => xf t ω ⬝ᵥ (G *ᵥ xf t ω)) := fun G t ht =>
    (integral_quad G (hsplit t ht).2.1).1
  have huq : ∀ t < N, Integrable (fun ω => u t ω ⬝ᵥ (R *ᵥ u t ω)) := fun t ht =>
    (integral_quad R (hpu t ht).1).1
  simp only [stochCost, lqrCost, ← Finset.range_eq_Ico]
  rw [integral_sum_add (fun t ω => x t ω ⬝ᵥ (Q *ᵥ x t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
      (fun ω => x N ω ⬝ᵥ (Qf *ᵥ x N ω)) (fun t ht => hxq Q t ht.le) huq (hxq Qf N le_rfl),
    integral_sum_add (fun t ω => xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
      (fun ω => xf N ω ⬝ᵥ (Qf *ᵥ xf N ω)) (fun t ht => hxfq Q t ht.le) huq (hxfq Qf N le_rfl),
    hq Qf N le_rfl,
    Finset.sum_congr rfl fun t ht => by rw [hq Q t (Finset.mem_range.1 ht).le]]
  rw [show ∀ a b c : ℕ → ℝ, ∑ t ∈ Finset.range N, (a t + b t + c t) =
      ∑ t ∈ Finset.range N, (a t + c t) + ∑ t ∈ Finset.range N, b t from fun a b c => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
  ring

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): the predicted covariances are symmetric. -/
lemma kfPredCov_transpose {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hV : Vᵀ = V) (hS₀ : S₀ᵀ = S₀) :
    ∀ t, (kfPredCov A C W V S₀ t)ᵀ = kfPredCov A C W V S₀ t := by
  intro t
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    simp only [kfPredCov, kfGain, transpose_add, transpose_mul, transpose_sub,
      transpose_nonsing_inv, transpose_transpose, ih, hW, hV, Matrix.mul_assoc]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): `M Σ_e Mᵀ = Σ - MCΣ` for `M = ΣCᵀΣ_e⁻¹`, `Σ_e = CΣCᵀ + V`
invertible and symmetric, `Σ` symmetric. -/
lemma kfGain_cov {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (Sg : Matrix (Fin n) (Fin n) ℝ) (hSg : Sgᵀ = Sg) (hSe : (C * Sg * Cᵀ + V)ᵀ = C * Sg * Cᵀ + V)
    (hdet : IsUnit (C * Sg * Cᵀ + V).det) :
    kfGain C V Sg * (C * Sg * Cᵀ + V) * (kfGain C V Sg)ᵀ =
      Sg - (Sg - kfGain C V Sg * C * Sg) := by
  simp only [kfGain, transpose_mul, transpose_nonsing_inv, hSe, transpose_transpose, hSg,
    sub_sub_cancel]
  rw [Matrix.mul_assoc (Sg * Cᵀ) _ (C * Sg * Cᵀ + V), nonsing_inv_mul _ hdet, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): one step of the filtered estimate. -/
lemma kfFilt_succ_fst {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfFilt A B C W V u μ₀ S₀ y (t + 1)).1 = A *ᵥ (kfFilt A B C W V u μ₀ S₀ y t).1 + B *ᵥ u t +
      kfGain C V (kfPredCov A C W V S₀ (t + 1)) *ᵥ
        (y (t + 1) - C *ᵥ (kfPred A B C W V u μ₀ S₀ y (t + 1)).1) := by
  rw [← kfPred_snd_eq_kfPredCov A B C W V u μ₀ S₀ y (t + 1)]
  rfl

/-- `l26:pro:estimate` Under any admissible policy, `x̂(0 ∣ 0) = μ₀ + ε(0)` and
`x̂(t+1 ∣ t+1) = Ax̂(t ∣ t) + Bu(t) + ε(t+1)`, `ε(t) = M_te(t)`. The `ε(t)` are independent,
`ε(t) ~ 𝒩(0, W̃_t)`, `W̃_t = M_tΣ_e(t)M_tᵀ = Σ(t ∣ t-1) - Σ(t ∣ t) ≥ 0`, and `ε(t+1)` is independent
of `Y_t`, hence of `x̂(j ∣ j)` and `u(j)` for all `j ≤ t`.
DECISION: on the horizon (`ε(0), …, ε(N)`; `t < N` for `t + 1`); the identities hold for every
sample. -/
private theorem lqg_estimate_dynamics [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Se : ℕ → Matrix (Fin p) (Fin p) ℝ := fun t => C * Sp t * Cᵀ + V
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * Se t * (M t)ᵀ
    let ε : ℕ → Ω → Fin n → ℝ := fun t ω => M t *ᵥ (y t ω - C *ᵥ xp t ω)
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    (∀ ω, xf 0 ω = μ₀ + ε 0 ω) ∧
    (∀ t < N, ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + ε (t + 1) ω) ∧
    iIndepFun (fun t : Fin (N + 1) => ε t) ∧
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume ∧
      Wt t = Sp t - kfFiltCov A C W V S₀ t ∧
      (Wt t).PosSemidef) ∧
    (∀ t < N, IndepFun (ε (t + 1)) (Y t) ∧
      ∀ j ≤ t, IndepFun (ε (t + 1)) (xf j) ∧ IndepFun (ε (t + 1)) (u j)) := by
  intro y xp xf Sp M Se Wt ε Y
  have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  obtain ⟨hpi, hpim, hpu⟩ := _hu
  have hSp : ∀ t, (Sp t)ᵀ = Sp t := kfPredCov_transpose A C W V S₀ (_hgm.2.1 0).1 _hgm.1.1
    _hgm.2.2.2.1.1
  -- the record `Y_j` is a measurable function of `Y_t` for `j ≤ t`
  have hproj : ∀ j t (hjt : j ≤ t), Measurable
      (fun (c : Fin (t + 1) → Fin p → ℝ) (i : Fin (j + 1)) => c ⟨i, by have := i.2; omega⟩) :=
    fun j t _ => measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨fun ω => rfl, fun t _ ω => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · change (kfFilt A B C W V (fun j => u j ω) μ₀ S₀ (fun j => y j ω) (t + 1)).1 = _
    rw [kfFilt_succ_fst]
    rfl
  · exact fd.1.comp (fun t z => M t *ᵥ z) fun t => measurable_mulVec' _
  · have he := fd.2.1 t ht
    have hdet : IsUnit (Se t).det := (Matrix.isUnit_iff_isUnit_det _).1 he.2.1.isUnit
    have hWt : Wt t = Sp t - kfFiltCov A C W V S₀ t :=
      kfGain_cov C V (Sp t) (hSp t) he.1 hdet
    obtain ⟨-, -, k, G, w', hGG, hw', hx⟩ :=
      (isGaussianVecPSD_iff_isGaussianVec _ _ _ he.2.1 he.1).2 he
    have hPSD : (Wt t).PosSemidef := by
      simpa only [transpose_transpose] using lqr_psd_conj he.2.1.posSemidef (M t)ᵀ
    refine ⟨?_, hWt, hPSD⟩
    have hεG : IsGaussianVecPSD (ε t) 0 (Wt t) := by
      refine ⟨?_, hPSD, k, M t * G, w', ?_, hw', fun ω => ?_⟩
      · have h1 := hPSD.1
        rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
      · change M t * G * (M t * G)ᵀ = M t * Se t * (M t)ᵀ
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGG]
        exact (Matrix.mul_assoc _ _ _).symm
      · change M t *ᵥ (y t ω - C *ᵥ xp t ω) = 0 + (M t * G) *ᵥ w' ω
        rw [show y t ω - C *ᵥ xp t ω = 0 + G *ᵥ w' ω from hx ω, zero_add, zero_add,
          mulVec_mulVec]
    have hl := (isGaussianVecPSD_law (ε t) 0 (Wt t)).1 hεG
    exact ⟨hl.1.aemeasurable, hl.2⟩
  · have h := fd.2.2.1 t ht
    refine ⟨h.comp (measurable_mulVec' _) measurable_id, fun j hj => ⟨?_, ?_⟩⟩
    · obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi j (by omega)
      exact (h.comp (measurable_mulVec' (M (t + 1))) (hg.comp (hproj j t hj))).congr
        (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm))
    · exact (h.comp (measurable_mulVec' (M (t + 1))) ((hpim j).comp (hproj j t hj))).congr
        (Filter.EventuallyEq.of_eq rfl)
        (Filter.EventuallyEq.of_eq (funext fun ω => ((hpu j (by omega)).2 ω).symm))

/-- Helper (l26:thm:dp): a random vector with law `𝒩(0, Σ)` (extended sense, `Σ ≥ 0`) has finite
second moments, mean zero and second moment `Σ`. -/
lemma moments_of_hasLaw_gaussianMeasurePSD [IsProbabilityMeasure (volume : Measure Ω)]
    {k : ℕ} {Wm : Matrix (Fin k) (Fin k) ℝ} (hW : Wm.PosSemidef) {ε : Ω → Fin k → ℝ}
    (h : HasLaw ε (gaussianMeasurePSD 0 Wm)) :
    (∀ i, MemLp (fun ω => ε ω i) 2) ∧ (∀ i, ∫ ω, ε ω i = 0) ∧ secondMomentMat ε = Wm := by
  set ν := multivariateGaussian (WithLp.toLp 2 (0 : Fin k → ℝ)) Wm with hν
  have hL : gaussianMeasurePSD 0 Wm = ν.map WithLp.ofLp := rfl
  have hpi : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin k) => x i) 2 ν := fun i =>
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hmem : ∀ i, MemLp (fun z : Fin k → ℝ => z i) 2 (gaussianMeasurePSD 0 Wm) := fun i => by
    rw [hL]
    exact (memLp_map_measure_iff (g := fun z : Fin k → ℝ => z i)
      (measurable_pi_apply i).aestronglyMeasurable (by fun_prop)).2 (hpi i)
  have hint : ∀ i, ∫ x, x i ∂ν = 0 := fun i => by
    have := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
      (IsGaussian.integrable_id (μ := ν))
    simp only [EuclideanSpace.proj, PiLp.proj_apply, id] at this
    rw [this, hν, integral_id_multivariateGaussian]
    rfl
  have hcomp : ∀ f : (Fin k → ℝ) → ℝ, Measurable f → ∫ ω, f (ε ω) = ∫ x, f (WithLp.ofLp x) ∂ν :=
    fun f hf => by
      rw [show (∫ ω, f (ε ω)) = (volume : Measure Ω)[f ∘ ε] from rfl,
        h.integral_comp hf.aestronglyMeasurable, hL, integral_map (by fun_prop)
          hf.aestronglyMeasurable]
  refine ⟨fun i => h.memLp_comp (hmem i), fun i => ?_, ?_⟩
  · rw [hcomp (fun z => z i) (measurable_pi_apply i)]
    exact hint i
  · ext i j
    simp only [secondMomentMat, Matrix.of_apply]
    rw [hcomp (fun z => z i * z j) ((measurable_pi_apply i).mul (measurable_pi_apply j))]
    have hc := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 (0 : Fin k → ℝ)) hW i j
    rw [covariance_eq_sub (hpi i) (hpi j), hint i, hint j, mul_zero, sub_zero] at hc
    exact hc

/-- Helper (l26:thm:dp): a matrix applied to an L² random vector is L². -/
lemma memLp_mulVec {k l : ℕ} {X : Ω → Fin l → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2) (G : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) :
    MemLp (fun ω => (G *ᵥ X ω) i) 2 := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => (hX j).const_mul _

/-- Helper (l26:thm:dp): `E[(a + ε)ᵀP(a + ε)] = aᵀPa + Tr(P W̃)` for a constant `a` and
`ε ~ 𝒩(0, W̃)`. -/
lemma integral_quad_const_add [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (Pm : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) {Wm : Matrix (Fin k) (Fin k) ℝ}
    (hW : Wm.PosSemidef) {ε : Ω → Fin k → ℝ} (h : HasLaw ε (gaussianMeasurePSD 0 Wm)) :
    Integrable (fun ω => (a + ε ω) ⬝ᵥ (Pm *ᵥ (a + ε ω))) ∧
      ∫ ω, (a + ε ω) ⬝ᵥ (Pm *ᵥ (a + ε ω)) = a ⬝ᵥ (Pm *ᵥ a) + trace (Pm * Wm) := by
  obtain ⟨h2, h0, hsm⟩ := moments_of_hasLaw_gaussianMeasurePSD hW h
  have ha : ∀ i, MemLp (fun _ : Ω => a i) 2 := fun i => memLp_const _
  have hsum : ∀ i, MemLp (fun ω => (a + ε ω) i) 2 := fun i => (ha i).add (h2 i)
  refine ⟨(integral_quad Pm hsum).1, ?_⟩
  rw [integral_quad_split Pm (fun ω => a + ε ω) (fun _ => a) ε (fun _ => rfl) ha h2
    (indepFun_const_left a ε) h0, hsm, MeasureTheory.integral_const]
  simp

/-- Helper (l26:thm:dp): `E[ZᵀGZ] = Tr(G E[ZZᵀ])` for `Z` with finite second moments. -/
lemma integral_quad_trace [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) {Z : Ω → Fin k → ℝ} (hZ : ∀ i, MemLp (fun ω => Z ω i) 2) :
    ∫ ω, Z ω ⬝ᵥ (G *ᵥ Z ω) = trace (G * secondMomentMat Z) := by
  rw [(integral_quad G hZ).2]
  simp only [trace, diag, secondMomentMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- Helper (l26:thm:dp): `E[(a + D)(a + D)ᵀ] = aaᵀ + E[DDᵀ]` for `D` of mean zero. -/
lemma secondMomentMat_const_add [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (a : Fin k → ℝ) {D : Ω → Fin k → ℝ} (hD : ∀ i, MemLp (fun ω => D ω i) 2)
    (hD0 : ∀ i, ∫ ω, D ω i = 0) :
    secondMomentMat (fun ω => a + D ω) = vecMulVec a a + secondMomentMat D := by
  ext i j
  rw [Matrix.add_apply, vecMulVec_apply]
  simp only [secondMomentMat, of_apply, Pi.add_apply]
  have h1 : ∀ i, Integrable (fun ω => D ω i) := fun i => (hD i).integrable one_le_two
  have h2 : Integrable (fun ω => D ω i * D ω j) := (hD i).integrable_mul (hD j)
  have hl : Integrable (fun ω => a i * D ω j + a j * D ω i) :=
    ((h1 j).const_mul _).add ((h1 i).const_mul _)
  rw [show (fun ω => (a i + D ω i) * (a j + D ω j)) =
      fun ω => (a i * a j + (a i * D ω j + a j * D ω i)) + D ω i * D ω j from
    funext fun ω => by ring]
  have hcl : Integrable (fun ω => a i * a j + (a i * D ω j + a j * D ω i)) :=
    (integrable_const _).add hl
  rw [integral_add hcl h2, integral_add (integrable_const _) hl,
    integral_add ((h1 j).const_mul _) ((h1 i).const_mul _)]
  simp [MeasureTheory.integral_const_mul, hD0]

/-- `l26:def:value` `𝒱_N(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ(N ∣ N))` and, for `t = N-1, …, 0`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ(t ∣ t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))])`.
DECISION: the `lqgEstValue` (stated: its unfolding), with the filtered covariances `Σ_f`
and the corrections `ε` as arguments (l26:thm:dp instantiates them). -/
private theorem lqgEstValue_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) :
    (∀ z, lqgEstValue A B Q R Qf Sf ε N N z = z ⬝ᵥ (Qf *ᵥ z) + trace (Qf * Sf N)) ∧
    ∀ t < N, ∀ z, lqgEstValue A B Q R Qf Sf ε N t z =
      z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) +
        ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
          ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω)) := by
  refine ⟨fun z => ?_, fun t ht z => ?_⟩
  · rw [lqgEstValue, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl N))]
  · rw [lqgEstValue, ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- `l26:thm:dp` With `P_t`, `K_t`, `S_t = R + BᵀP_{t+1}B` of l20:thm:riccati,
`γ_N = Tr(Q_fΣ(N ∣ N))`,
`γ_t = γ_{t+1} + Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1})`: (i) `𝒱_t(ẑ) = ẑᵀP_tẑ + γ_t`, `t ≤ N`, and the
infimum is attained uniquely at `v = K_tẑ`; (ii) every admissible policy has
`J = E[𝒱_0(x̂(0 ∣ 0))] + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, with
`E[𝒱_0(x̂(0 ∣ 0))] = Tr(P_0X̂_0) + γ_0`, `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0`.
DECISION: `𝒱` is `lqgEstValue` with `Σ_f = kfFiltCov …` and corrections `ε` that are any random
vectors with `ε(t) ~ 𝒩(0, W̃_t)`, `t ≤ N` (only their laws enter); `γ_t` is written in closed form
`Tr(Q_fΣ(N ∣ N)) + ∑_{t ≤ j < N} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))` (the recursion's solution).
-/
private theorem lqgEstValue_riccati [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let 𝒱 := lqgEstValue A B Q R Qf Sf ε N
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v' =>
      v' ⬝ᵥ (R *ᵥ v') + ∫ ω, 𝒱 (t + 1) (A *ᵥ z + B *ᵥ v' + ε (t + 1) ω)
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume) →
    (∀ t ≤ N, ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t) ∧
    (∀ t < N, ∀ z, G t z (K t *ᵥ z) = ⨅ v', G t z v' ∧
      ∀ v', G t z v' = ⨅ v'', G t z v'' → v' = K t *ᵥ z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        (∫ ω, 𝒱 0 (xf 0 ω)) +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω)) ∧
      (∫ ω, 𝒱 0 (xf 0 ω)) = trace (P 0 * secondMomentMat (xf 0)) + γ 0 ∧
      secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro P K S Sp Sf M Wt γ 𝒱 G hε
  -- the regulator side: `P_t = Ric(P_{t+1})`, `P_N = Q_f`, `P_t ⪰ 0`
  have hPN : P N = Qf := riccatiSeq_self _ _ _ _ _ _
  have hPt : ∀ t < N, P t = riccatiStep A B Q R (P (t + 1)) := fun t ht =>
    riccatiSeq_of_lt _ _ _ _ _ _ ht
  have hPpsd : ∀ t ≤ N, (P t).PosSemidef :=
    riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf
  -- `W̃_t ⪰ 0` (the innovation covariance is positive definite, e.g. for the zero policy)
  have hadm0 : IsLQGAdmissible A B C N x₀ w v (fun _ _ => (0 : Fin m → ℝ)) :=
    ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨fun _ => memLp_const 0, fun _ => rfl⟩⟩
  have hWt : ∀ t ≤ N, (Wt t).PosSemidef := fun t ht =>
    ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm _ hadm0).2.2.2.1 t ht).2.2
  -- completion of squares at each stage
  have hsq : ∀ t < N, ∀ z v', z ⬝ᵥ (Q *ᵥ z) + v' ⬝ᵥ (R *ᵥ v') +
      (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) =
        z ⬝ᵥ (P t *ᵥ z) + (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun t ht z v' => by
    obtain ⟨-, h2, -, -, -, hK, hP⟩ :=
      riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)
    rw [hPt t ht, ← hP]
    have := h2 z v'
    rw [hK] at this
    exact this
  have hlt : ∀ t < N, ∀ z v', v' ≠ K t *ᵥ z → z ⬝ᵥ (P t *ᵥ z) < z ⬝ᵥ (Q *ᵥ z) +
      v' ⬝ᵥ (R *ᵥ v') + (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) :=
    fun t ht z v' hv => by
      obtain ⟨-, -, -, h4, -, hK, hP⟩ :=
        riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)
      rw [hPt t ht, ← hP]
      exact h4 z v' (by rw [hK]; exact hv)
  have hSpd : ∀ t < N, (S t).PosDef := fun t ht =>
    (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)).1
  have hγ : ∀ t < N, γ t = γ (t + 1) + trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1)) :=
    fun t ht => by
      simp only [γ]
      rw [Finset.sum_eq_sum_Ico_succ_bot ht]
      ring
  -- the stage cost `G` given the closed form of `𝒱_{t+1}`
  have hGf : ∀ t < N, (∀ z, 𝒱 (t + 1) z = z ⬝ᵥ (P (t + 1) *ᵥ z) + γ (t + 1)) → ∀ z v',
      G t z v' = z ⬝ᵥ (Q *ᵥ z) + v' ⬝ᵥ (R *ᵥ v') +
        (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) - z ⬝ᵥ (Q *ᵥ z) +
          (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) := fun t ht hV z v' => by
    obtain ⟨hint, hval⟩ := integral_quad_const_add (P (t + 1)) (A *ᵥ z + B *ᵥ v')
      (hWt (t + 1) ht) (hε (t + 1) ht)
    simp only [G, hV]
    rw [integral_add hint (integrable_const _), hval, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hinf : ∀ t < N, (∀ z, 𝒱 (t + 1) z = z ⬝ᵥ (P (t + 1) *ᵥ z) + γ (t + 1)) → ∀ z,
      ⨅ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) := fun t ht hV z => by
    have hG : ∀ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) +
          (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' => by
      rw [hGf t ht hV z v', hsq t ht z v']; ring
    have hq : ∀ v', 0 ≤ (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' =>
      lqr_res_nonneg (hSpd t ht) _
    refine le_antisymm ((ciInf_le ⟨z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)), ?_⟩ (K t *ᵥ z)).trans ?_)
      (le_ciInf fun v' => ?_)
    · rintro _ ⟨v', rfl⟩
      change _ ≤ G t z v'
      rw [hG v']; linarith [hq v']
    · rw [hG, sub_self, mulVec_zero, dotProduct_zero, add_zero]
    · change _ ≤ G t z v'
      rw [hG v']; linarith [hq v']
  -- (i) by backward induction
  have hV : ∀ k t, t + k = N → ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t := by
    intro k
    induction k with
    | zero =>
      intro t ht z
      rw [show t = N by omega]
      change lqgEstValue A B Q R Qf Sf ε N N z = _
      rw [(lqgEstValue_spec A B Q Qf R Sf ε N).1 z, hPN]
      simp [γ]
    | succ k ih =>
      intro t ht z
      have htN : t < N := by omega
      have hV1 := ih (t + 1) (by omega)
      change lqgEstValue A B Q R Qf Sf ε N t z = _
      rw [(lqgEstValue_spec A B Q Qf R Sf ε N).2 t htN z]
      change z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) + ⨅ v', G t z v' = _
      rw [hinf t htN hV1 z, hγ t htN]
      ring
  have hVt : ∀ t ≤ N, ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t := fun t ht => hV (N - t) t (by omega)
  refine ⟨hVt, fun t ht z => ?_, ?_⟩
  · -- (ii) the minimizer
    have hV1 := hVt (t + 1) ht
    have hG : ∀ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) +
          (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' => by
      rw [hGf t ht hV1 z v', hsq t ht z v']; ring
    refine ⟨?_, fun v' hv' => ?_⟩
    · rw [hinf t ht hV1 z, hG, sub_self, mulVec_zero, dotProduct_zero, add_zero]
    · by_contra hne
      have h1 := hlt t ht z v' hne
      rw [hinf t ht hV1 z, hGf t ht hV1 z v'] at hv'
      linarith
  · intro u hu xf
    have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have hsp := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    obtain ⟨π, hπm, hpu⟩ := id hu
    set y := gmOutput C (stochTraj A B 0 x₀ w u) v with hy
    set η : ℕ → Ω → Fin n → ℝ := fun t ω =>
      M t *ᵥ (y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) with hη
    have he0 : ∀ ω, xf 0 ω = μ₀ + η 0 ω := est.1
    have hes : ∀ t < N, ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + η (t + 1) ω := est.2.1
    have hlaw : ∀ t ≤ N, HasLaw (η t) (gaussianMeasurePSD 0 (Wt t)) volume :=
      fun t ht => (est.2.2.2.1 t ht).1
    have hηm : ∀ t ≤ N, (∀ i, MemLp (fun ω => η t ω i) 2) ∧ (∀ i, ∫ ω, η t ω i = 0) ∧
        secondMomentMat (η t) = Wt t := fun t ht =>
      moments_of_hasLaw_gaussianMeasurePSD (hWt t ht) (hlaw t ht)
    have hxf2 : ∀ t ≤ N, ∀ i, MemLp (fun ω => xf t ω i) 2 := fun t ht => (hsp t ht).2.1
    have hu2 : ∀ t < N, ∀ i, MemLp (fun ω => u t ω i) 2 := fun t ht => (hpu t ht).1
    have hr2 : ∀ t < N, ∀ i, MemLp (fun ω => (u t ω - K t *ᵥ xf t ω) i) 2 := fun t ht i =>
      (hu2 t ht i).sub (memLp_mulVec (hxf2 t ht.le) (K t) i)
    -- one stage of the telescoping identity
    have hstage : ∀ j < N,
        (∫ ω, xf (j + 1) ω ⬝ᵥ (P (j + 1) *ᵥ xf (j + 1) ω)) =
          (∫ ω, xf j ω ⬝ᵥ (P j *ᵥ xf j ω)) - (∫ ω, xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) -
            (∫ ω, u j ω ⬝ᵥ (R *ᵥ u j ω)) +
            (∫ ω, (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) +
            trace (P (j + 1) * Wt (j + 1)) := fun j hj => by
      obtain ⟨g, hgm, hg⟩ := (fi j hj.le).2.1
      have hind : IndepFun (η (j + 1)) (fun ω (i : Fin (j + 1)) => y i ω) :=
        (est.2.2.2.2 j hj).1
      let F : (Fin (j + 1) → Fin p → ℝ) → Fin n → ℝ := fun Yv => A *ᵥ g Yv + B *ᵥ π j Yv
      have hFm : Measurable F :=
        ((measurable_mulVec' A).comp hgm).add ((measurable_mulVec' B).comp (hπm j))
      have haeq : (fun ω => A *ᵥ xf j ω + B *ᵥ u j ω) = F ∘ fun ω (i : Fin (j + 1)) => y i ω :=
        funext fun ω => by
          simp only [F, Function.comp_apply]
          rw [← hg ω, ← (hpu j hj).2 ω]
      have hindF : IndepFun (fun ω => A *ᵥ xf j ω + B *ᵥ u j ω) (η (j + 1)) := by
        rw [haeq]; exact (hind.comp measurable_id hFm).symm
      have ha2 : ∀ i, MemLp (fun ω => (A *ᵥ xf j ω + B *ᵥ u j ω) i) 2 := fun i =>
        (memLp_mulVec (hxf2 j hj.le) A i).add (memLp_mulVec (hu2 j hj) B i)
      obtain ⟨hη2, hη0, hηs⟩ := hηm (j + 1) hj
      rw [integral_quad_split (P (j + 1)) (xf (j + 1)) _ (η (j + 1)) (hes j hj) ha2 hη2 hindF hη0,
        hηs]
      have hpt : ∀ ω, (A *ᵥ xf j ω + B *ᵥ u j ω) ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ xf j ω + B *ᵥ u j ω)) =
          xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω) - u j ω ⬝ᵥ (R *ᵥ u j ω) +
            (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω)) := fun ω => by
        have := hsq j hj (xf j ω) (u j ω); linarith
      have iP : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω)) :=
        (integral_quad _ (hxf2 j hj.le)).1
      have iQ : Integrable (fun ω => xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) :=
        (integral_quad _ (hxf2 j hj.le)).1
      have iR : Integrable (fun ω => u j ω ⬝ᵥ (R *ᵥ u j ω)) := (integral_quad _ (hu2 j hj)).1
      have iS : Integrable (fun ω => (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) :=
        (integral_quad _ (hr2 j hj)).1
      have iPQ : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) :=
        iP.sub iQ
      have iPQR : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω) -
          u j ω ⬝ᵥ (R *ᵥ u j ω)) := iPQ.sub iR
      rw [integral_congr_ae (ae_of_all _ hpt), integral_add iPQR iS, integral_sub iPQ iR,
        integral_sub iP iQ]
    have htel : (∫ ω, xf N ω ⬝ᵥ (P N *ᵥ xf N ω)) - ∫ ω, xf 0 ω ⬝ᵥ (P 0 *ᵥ xf 0 ω) =
        ∑ j ∈ Finset.range N, ((∫ ω, (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) +
          trace (P (j + 1) * Wt (j + 1)) - ((∫ ω, xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) +
            ∫ ω, u j ω ⬝ᵥ (R *ᵥ u j ω))) := by
      rw [← Finset.sum_range_sub (fun j => ∫ ω, xf j ω ⬝ᵥ (P j *ᵥ xf j ω))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hstage j (Finset.mem_range.1 hj)]
      ring
    obtain ⟨-, -, hJ⟩ :=
      lqg_cost_decomposition A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm u hu
    have hsm0 : secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0 := by
      rw [show xf 0 = fun ω => μ₀ + η 0 ω from funext he0,
        secondMomentMat_const_add μ₀ (hηm 0 (Nat.zero_le _)).1 (hηm 0 (Nat.zero_le _)).2.1,
        (hηm 0 (Nat.zero_le _)).2.2]
    have hV0 : (∫ ω, 𝒱 0 (xf 0 ω)) = trace (P 0 * secondMomentMat (xf 0)) + γ 0 := by
      simp only [hVt 0 (Nat.zero_le _)]
      rw [integral_add (integral_quad _ (hxf2 0 (Nat.zero_le _))).1 (integrable_const _),
        integral_quad_trace _ (hxf2 0 (Nat.zero_le _)), MeasureTheory.integral_const]
      simp
    refine ⟨?_, hV0, hsm0⟩
    rw [hJ, hV0, ← integral_quad_trace _ (hxf2 0 (Nat.zero_le _)),
      integral_sum_add (fun t ω => xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
        (fun ω => xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))
        (fun t ht => (integral_quad _ (hxf2 t ht.le)).1)
        (fun t ht => (integral_quad _ (hu2 t ht)).1)
        (integral_quad _ (hxf2 N le_rfl)).1,
      MeasureTheory.integral_finsetSum _ fun t ht =>
        (integral_quad _ (hr2 t (Finset.mem_range.1 ht))).1]
    rw [hPN] at htel
    simp only [γ, ← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_sub_distrib] at htel ⊢
    linarith

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the filtered estimate is the measurement update of the
prediction. -/
lemma lqgFilt_eq_pred {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = lqgPred A B C W V μ₀ S₀ x₀ w v u t ω +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (gmOutput C (stochTraj A B 0 x₀ w u) v t ω -
        C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) := by
  simp only [lqgFilt, lqgPred, kfFilt]
  rw [kfPred_snd_eq_kfPredCov]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the time update of the filter along the closed loop. -/
lemma lqgPred_succ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) ω =
      A *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω + B *ᵥ u t ω := by
  rw [lqgFilt_eq_pred]
  simp only [lqgPred]
  rw [kfPred, kfPred_snd_eq_kfPredCov]

/-- Helper (l26:thm:separation): the prediction of the LQG controller `u(t) = K_tx̂(t ∣ t)` as a
function of the output record. -/
noncomputable def ctrlPred {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : (t : ℕ) → (Fin t → Fin p → ℝ) → Fin n → ℝ
  | 0, _ => μ₀
  | t + 1, r =>
    A *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))) +
    B *ᵥ (K t *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))))

/-- Helper (l26:thm:separation): the control law of the LQG controller on the record `Y_t`. -/
noncomputable def ctrlPol {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (r : Fin (t + 1) → Fin p → ℝ) : Fin m → ℝ :=
  K t *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
    kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
      (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc)))

/-- Helper (l26:thm:separation): `ctrlPred` and `ctrlPol` are Borel measurable. -/
lemma measurable_ctrlPol {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    Measurable (ctrlPred A B C W V S₀ μ₀ K t) ∧ Measurable (ctrlPol A B C W V S₀ μ₀ K t) := by
  have step : ∀ t, Measurable (ctrlPred A B C W V S₀ μ₀ K t) →
      Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
        ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
          kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
            (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))) :=
    fun t ih => by
      have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
          ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc)) :=
        ih.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
      exact hz.add ((measurable_mulVec' _).comp
        ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp hz)))
  have hP : ∀ t, Measurable (ctrlPred A B C W V S₀ μ₀ K t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      exact ((measurable_mulVec' A).comp (step t ih)).add
        ((measurable_mulVec' B).comp ((measurable_mulVec' (K t)).comp (step t ih)))
  exact ⟨hP t, (measurable_mulVec' (K t)).comp (step t (hP t))⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): along a closed loop with `u(t) = K_tx̂(t ∣ t)`, `t < N`, the
prediction is `ctrlPred` of the record and `u(t)` is `ctrlPol` of the record. -/
lemma lqgCtrl_rec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    (∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      ctrlPred A B C W V S₀ μ₀ K t (fun j => y j ω)) ∧
    ∀ t < N, ∀ ω, u t ω = ctrlPol A B C W V S₀ μ₀ K t (fun j => y j ω) := by
  intro y
  have hP : ∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      ctrlPred A B C W V S₀ μ₀ K t (fun j => y j ω) := by
    intro t
    induction t with
    | zero => intro _ ω; rfl
    | succ t ih =>
      intro ht ω
      rw [lqgPred_succ, hu t (by omega) ω, lqgFilt_eq_pred, ih (by omega) ω, ctrlPred]
      simp only [Fin.val_castSucc, Fin.val_last]
      rfl
  refine ⟨hP, fun t ht ω => ?_⟩
  rw [hu t ht ω, lqgFilt_eq_pred, hP t ht.le ω, ctrlPol]
  simp only [Fin.val_castSucc, Fin.val_last]
  rfl

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the closed loop of the LQG controller, state and prediction. -/
noncomputable def ctrlPair {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (ω : Ω) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x₀ ω, μ₀)
  | t + 1 =>
    let q := ctrlPair A B C W V S₀ μ₀ K x₀ w v ω t
    let xf := q.2 + kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2)
    (A *ᵥ q.1 + B *ᵥ (K t *ᵥ xf) + w t ω, A *ᵥ xf + B *ᵥ (K t *ᵥ xf))

omit [MeasureSpace Ω] in
/-- For every gain sequence `K_t`, some input process follows `u(t) = K_tx̂(t ∣ t)` at every time
and every outcome, where `x̂(t ∣ t)` is the filtered estimate of the Kalman filter run along the
closed loop that `u` itself drives (`lqgFilt`). The input is built step by step: the estimate at
time `t` depends on `u` only before `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:exists-lqgCtrl"
  (title := "The LQG controller closed loop exists")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$,
    $\Sigma_0 \in \mathbb{R}^{n\times n}$, let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be random vectors on a measurable space $\Omega$, and let
    $K_t \in \mathbb{R}^{m\times n}$ for $t \in \mathbb{N}$. Then there is an input process $u$
    with
    \[
    u(t) = K_t\hat x(t \mid t) \qquad\text{for every } t \in \mathbb{N} \text{ and every
    outcome,}
    \]
    where $\hat x(t \mid t)$ is the filtered estimate of the Kalman filter, from
    $(\mu_0, \Sigma_0)$, run along the states and outputs of the closed loop driven by $u$
    (\cref{def:lqgFilt}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- Define, outcome by outcome, the pair (state, prediction) by recursion: start from
    $(x(0), \mu_0)$; at time $t$ form the filtered estimate
    $\hat x = \hat x(t \mid t-1) + M_t(Cx(t) + v(t) - C\hat x(t \mid t-1))$, apply
    $u(t) = K_t\hat x$, and move to $(Ax(t) + Bu(t) + w(t), A\hat x + Bu(t))$. By induction on
    $t$ the states and the predictions of the closed loop driven by this $u$ are the two
    components of the pair, so $u(t) = K_t\hat x(t \mid t)$. -/)]
lemma exists_lqgCtrl {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, ∀ t, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω := by
  let q := ctrlPair A B C W V S₀ μ₀ K x₀ w v
  let u : ℕ → Ω → Fin m → ℝ := fun t ω => K t *ᵥ ((q ω t).2 +
    kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (C *ᵥ (q ω t).1 + v t ω - C *ᵥ (q ω t).2))
  have hx : ∀ s ω, stochTraj A B 0 x₀ w u s ω = (q ω s).1 := by
    intro s ω
    induction s with
    | zero => rfl
    | succ s ih => rw [stochTraj_zero_succ, ih]; rfl
  have hy : ∀ s ω, gmOutput C (stochTraj A B 0 x₀ w u) v s ω = C *ᵥ (q ω s).1 + v s ω :=
    fun s ω => by change C *ᵥ stochTraj A B 0 x₀ w u s ω + v s ω = _; rw [hx]
  have hz : ∀ s ω, lqgPred A B C W V μ₀ S₀ x₀ w v u s ω = (q ω s).2 := by
    intro s ω
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [lqgPred_succ, lqgFilt_eq_pred, ih, hy]
      rfl
  refine ⟨u, fun t ω => ?_⟩
  rw [lqgFilt_eq_pred, hz, hy]

/-- For the linear Gauss–Markov model and every gain sequence `K_t`, an input with
`u(t) = K_tx̂(t ∣ t)` for `t < N` along its own closed loop (`lqgFilt`) is an admissible LQG policy
(`IsLQGAdmissible`): each `u(t)` is a Borel function of the output record `Y_t` and has finite
second moments.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqgCtrl-admissible"
  (title := "The LQG controller is admissible")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ be the random data of a linear
    Gauss--Markov model with parameters $W$, $V$, $\mu_0$, $\Sigma_0$
    (\cref{def:isGaussMarkov}). Let $K_t \in \mathbb{R}^{m\times n}$ for $t \in \mathbb{N}$,
    and let $u$ be an input process with $u(t) = K_t\hat x(t \mid t)$ for every $t < N$ and
    every outcome, where $\hat x(t \mid t)$ is the filtered estimate along the closed loop
    driven by $u$ (\cref{def:lqgFilt}). Then $u$ is admissible (\cref{def:isLQGAdmissible}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- By induction on $t$, the prediction $\hat x(t \mid t-1)$ is a fixed Borel
    function of the record $y(0), \dots, y(t-1)$ (the filter recursion with
    $u(j) = K_j\hat x(j \mid j)$ substituted), so $u(t) = K_t\hat x(t \mid t)$ is a Borel
    function $\pi_t$ of $Y_t$. Finite second moments follow by the same induction: $x(0)$, the
    noises and hence the outputs have finite second moments, and each step applies linear maps
    and sums. -/)]
lemma lqgCtrl_admissible [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) :
    IsLQGAdmissible A B C N x₀ w v u := by
  set x := stochTraj A B 0 x₀ w u with hxdef
  set xp := lqgPred A B C W V μ₀ S₀ x₀ w v u with hxp
  set xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u with hxf
  obtain ⟨-, hrec⟩ := lqgCtrl_rec A B C N W V μ₀ S₀ x₀ w v K u hu
  have hx0 : HasFiniteSecondMoments x₀ := (isGaussianVecPSD_moments hgm.2.2.2.1).1
  have hw : ∀ t, HasFiniteSecondMoments (w t) := fun t => (isGaussianVecPSD_moments (hgm.2.1 t)).1
  have hv : ∀ t, HasFiniteSecondMoments (v t) := fun t =>
    (isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)).1
  have hfilt : ∀ t, HasFiniteSecondMoments (x t) → HasFiniteSecondMoments (xp t) →
      HasFiniteSecondMoments (xf t) := fun t hx hp i => by
    have h : (fun ω => xf t ω i) = fun ω => (xp t ω + kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (C *ᵥ x t ω + v t ω - C *ᵥ xp t ω)) i :=
      funext fun ω => by rw [hxf, lqgFilt_eq_pred]; rfl
    rw [h]
    exact (hp i).add (memLp_mulVec (X := fun ω => C *ᵥ x t ω + v t ω - C *ᵥ xp t ω)
      (fun j => ((memLp_mulVec hx C j).add (hv t j)).sub (memLp_mulVec hp C j)) _ i)
  have hut : ∀ t < N, HasFiniteSecondMoments (xf t) → HasFiniteSecondMoments (u t) :=
    fun t ht hf i => by
      have h : (fun ω => u t ω i) = fun ω => (K t *ᵥ xf t ω) i :=
        funext fun ω => by rw [hu t ht ω]
      rw [h]
      exact memLp_mulVec hf (K t) i
  have hL2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ HasFiniteSecondMoments (xp t) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hx0, fun i => memLp_const (μ₀ i)⟩
    | succ t ih =>
      intro ht
      obtain ⟨hx, hp⟩ := ih (by omega)
      have hf := hfilt t hx hp
      have hu2 := hut t (by omega) hf
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h : (fun ω => x (t + 1) ω i) = fun ω => (A *ᵥ x t ω + B *ᵥ u t ω + w t ω) i :=
          funext fun ω => by rw [hxdef, stochTraj_zero_succ]
        rw [h]
        exact ((memLp_mulVec hx A i).add (memLp_mulVec hu2 B i)).add (hw t i)
      · have h : (fun ω => xp (t + 1) ω i) = fun ω => (A *ᵥ xf t ω + B *ᵥ u t ω) i :=
          funext fun ω => by rw [hxp, lqgPred_succ]
        rw [h]
        exact (memLp_mulVec hf A i).add (memLp_mulVec hu2 B i)
  refine ⟨ctrlPol A B C W V S₀ μ₀ K, fun t => (measurable_ctrlPol A B C W V S₀ μ₀ K t).2,
    fun t ht => ⟨hut t ht (hfilt t (hL2 t ht.le).1 (hL2 t ht.le).2), hrec t ht⟩⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): `Tr(P aaᵀ) = aᵀPa`. -/
lemma trace_mul_vecMulVec_self {k : ℕ} (Pm : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    trace (Pm * vecMulVec a a) = a ⬝ᵥ (Pm *ᵥ a) := by
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `l26:thm:separation` (i) `u(t) = K_tx̂(t ∣ t)` is optimal, and every optimal admissible policy
has `u(t) = K_tx̂(t ∣ t)` a.s. for each `t`; (ii)
`J⋆_LQG = Tr(P_0X̂_0) + γ_0 = μ₀ᵀP_0μ₀ + Tr(P_0W̃_0)
+ Tr(Q_fΣ(N ∣ N)) + ∑_{t<N} (Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1}))`; (iii) the gains come from the
backward Riccati recursion of `(A, B, Q, R, Q_f)` and the filter matrices from the forward one of
`(A, C, W, V, Σ₀)`; (iv) the optimal controller is `x̂(t ∣ t) = (I - M_tC)x̂(t ∣ t-1) + M_ty(t)`,
`u(t) = K_tx̂(t ∣ t)`, `x̂(t+1 ∣ t) = (A + BK_t)x̂(t ∣ t)` from `x̂(0 ∣ -1) = μ₀`, with direct
feedthrough `K_tM_t` from `y(t)` to `u(t)`.
DECISION: "the policy" is every input process with `u(t) = K_tx̂(t ∣ t)` for `t < N` along its own
closed loop (one exists, stated); "optimal" is admissible with `J = J⋆_LQG`; `X̂_0` is
`μ₀μ₀ᵀ + W̃_0` (l26:thm:dp); (iii) is stated as the defining equalities of `K_t` and `M_t` (their
data are visible in the statement; "completed before any output is observed" is that neither
depends on `y`); in (iv) the feedthrough is `u(t) = K_t(I - M_tC)x̂(t ∣ t-1) + K_tM_ty(t)`. -/
private theorem lqg_separation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v)
    let IsLQGCtrl : (ℕ → Ω → Fin m → ℝ) → Prop := fun u =>
      ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω
    (∃ u, IsLQGCtrl u) ∧
    (∀ u, IsLQGCtrl u → IsLQGAdmissible A B C N x₀ w v u ∧
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u, IsLQGAdmissible A B C N x₀ w v u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) ∧
    Jstar = trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 ∧
    trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 =
      μ₀ ⬝ᵥ (P 0 *ᵥ μ₀) + trace (P 0 * Wt 0) + trace (Qf * Sf N) +
        ∑ t ∈ Finset.range N, (trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1))) ∧
    (∀ t, K t = lqrGain A B R
        (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1)) ∧
      M t = kfGain C V (kfPredCov A C W V S₀ t)) ∧
    (∀ u, IsLQGCtrl u →
      let y := gmOutput C (stochTraj A B 0 x₀ w u) v
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      (∀ ω, xp 0 ω = μ₀) ∧
      ∀ t < N, ∀ ω, xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω ∧
        u t ω = K t *ᵥ xf t ω ∧ xp (t + 1) ω = (A + B * K t) *ᵥ xf t ω ∧
        u t ω = (K t * (1 - M t * C)) *ᵥ xp t ω + (K t * M t) *ᵥ y t ω) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro P K Sp Sf M Wt γ Jstar IsLQGCtrl
  have hPpsd : ∀ t ≤ N, (P t).PosSemidef :=
    riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf
  have hSpd : ∀ t < N, (R + Bᵀ * P (t + 1) * B).PosDef := fun t ht =>
    (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)).1
  set c := trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 with hc
  -- the residual of a policy at stage `t`
  let res : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → ℝ := fun u t ω =>
    (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) ⬝ᵥ
      ((R + Bᵀ * P (t + 1) * B) *ᵥ (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω))
  -- every admissible policy costs `c` plus the expected residuals (l26:thm:dp)
  have hJ : ∀ u, IsLQGAdmissible A B C N x₀ w v u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        c + ∫ ω, ∑ t ∈ Finset.range N, res u t ω := by
    intro u hu
    have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have hε : ∀ t ≤ N, HasLaw (fun ω => M t *ᵥ (gmOutput C (stochTraj A B 0 x₀ w u) v t ω -
        C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω)) (gaussianMeasurePSD 0 (Wt t)) volume :=
      fun t ht => (est.2.2.2.1 t ht).1
    obtain ⟨-, -, h3⟩ := lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm _ hε
    obtain ⟨h31, h32, h33⟩ := h3 u hu
    rw [h31, h32, h33]
  -- the residual sum is integrable and nonnegative
  have hres : ∀ u, IsLQGAdmissible A B C N x₀ w v u → ∀ t < N,
      Integrable (res u t) ∧ 0 ≤ᵐ[volume] res u t := by
    intro u hu t ht
    have hsp := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u hu t ht.le
    obtain ⟨_, _, hpu⟩ := id hu
    have hr2 : ∀ i, MemLp (fun ω =>
        (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) i) 2 := fun i =>
      ((hpu t ht).1 i).sub (memLp_mulVec hsp.2.1 (K t) i)
    exact ⟨(integral_quad _ hr2).1, ae_of_all _ fun ω => lqr_res_nonneg (hSpd t ht) _⟩
  have hsum : ∀ u, IsLQGAdmissible A B C N x₀ w v u →
      Integrable (fun ω => ∑ t ∈ Finset.range N, res u t ω) ∧
        0 ≤ᵐ[volume] fun ω => ∑ t ∈ Finset.range N, res u t ω := by
    intro u hu
    refine ⟨integrable_finsetSum _ fun t ht => (hres u hu t (Finset.mem_range.1 ht)).1, ?_⟩
    have hae : ∀ᵐ ω ∂volume, ∀ t ∈ Finset.range N, 0 ≤ res u t ω :=
      (Filter.eventually_all_finset _).2 fun t ht => (hres u hu t (Finset.mem_range.1 ht)).2
    filter_upwards [hae] with ω hω
    exact Finset.sum_nonneg hω
  -- the LQG controller: admissible, with zero residuals
  have hctrl : ∀ u, IsLQGCtrl u → IsLQGAdmissible A B C N x₀ w v u ∧
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = c := by
    intro u hu
    have had := lqgCtrl_admissible A B C N W V μ₀ S₀ x₀ w v _hgm K u hu
    refine ⟨had, ?_⟩
    rw [hJ u had]
    have h0 : (fun ω => ∑ t ∈ Finset.range N, res u t ω) = fun _ => 0 :=
      funext fun ω => Finset.sum_eq_zero fun t ht => by
        simp only [res]
        rw [← hu t (Finset.mem_range.1 ht) ω, sub_self, mulVec_zero, dotProduct_zero]
    rw [h0, MeasureTheory.integral_zero, add_zero]
  obtain ⟨us, hus⟩ := exists_lqgCtrl A B C W V μ₀ S₀ x₀ w v K
  have hus' : IsLQGCtrl us := fun t _ ω => hus t ω
  have hJs : Jstar = c := by
    refine IsLeast.csInf_eq ⟨⟨us, (hctrl us hus').1, (hctrl us hus').2.symm⟩, ?_⟩
    rintro J ⟨u, hu, rfl⟩
    rw [hJ u hu]
    exact le_add_of_nonneg_right (integral_nonneg_of_ae (hsum u hu).2)
  refine ⟨⟨us, hus'⟩, fun u hu => ⟨(hctrl u hu).1, (hctrl u hu).2.trans hJs.symm⟩,
    fun u hu hopt t ht => ?_, hJs, ?_, fun t => ⟨rfl, rfl⟩, fun u hu => ?_⟩
  · -- (i) an optimal policy has zero residuals a.s.
    rw [hJ u hu, hJs] at hopt
    have hint : ∫ ω, ∑ t ∈ Finset.range N, res u t ω = 0 := by linarith
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hsum u hu).2 (hsum u hu).1).1 hint
    have hae : ∀ᵐ ω ∂volume, ∀ t ∈ Finset.range N, 0 ≤ res u t ω :=
      (Filter.eventually_all_finset _).2 fun t ht => (hres u hu t (Finset.mem_range.1 ht)).2
    filter_upwards [hz, hae] with ω hω hω0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hω0).1 hω t (Finset.mem_range.2 ht)
    exact sub_eq_zero.1 ((lqr_res_eq_zero (hSpd t ht) _).1 h1)
  · -- (ii) the expanded value
    rw [hc, mul_add, trace_add, trace_mul_vecMulVec_self]
    simp only [γ, Finset.range_eq_Ico]
    ring
  · -- (iv) the controller equations
    intro y xp xf
    refine ⟨fun ω => rfl, fun t ht ω => ?_⟩
    have hf : xf t ω = xp t ω + M t *ᵥ (y t ω - C *ᵥ xp t ω) :=
      lqgFilt_eq_pred _ _ _ _ _ _ _ _ _ _ _ _ _
    have hf' : xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω := by
      rw [hf, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]
      abel
    have hut : u t ω = K t *ᵥ xf t ω := hu t ht ω
    refine ⟨hf', hut, ?_, ?_⟩
    · change lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) ω = _
      rw [lqgPred_succ, hut, add_mulVec, mulVec_mulVec]
    · rw [hut, hf', mulVec_add, mulVec_mulVec, mulVec_mulVec]

/-- `l26:thm:three` With `c_0 = ∑_{t=1}^N Tr(WP_t)` and `X = Σ₀ + μ₀μ₀ᵀ`, every admissible policy
has
`J = Tr(XP_0) + c_0 + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))
  + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`; consequently
`J⋆_LQG = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t) + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))`. The first two terms are
the full-information optimum `J⋆` of l23:thm:solution, and `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t`.
DECISION: `J⋆` of l23:thm:solution is Ch. 23's `lqsMinCost` over `IsNonanticipativeInput 0 N x₀ w`
for the same `x₀`, `w`; the identity is for `t < N`; the under-braced names are not formalized. -/
private theorem lqg_cost_three_terms [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sf := kfFiltCov A C W V S₀
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let E : ℝ := ∑ t ∈ Finset.range N, trace ((K t)ᵀ * S t * K t * Sf t)
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        trace (X * P 0) + c₀ + E +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) = trace (X * P 0) + c₀ + E ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) = trace (X * P 0) + c₀ ∧
    ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t := by
  intro P K S Sf c₀ X E
  have hgm0 := _hgm
  have hPs : ∀ t ≤ N, (P t)ᵀ = P t := fun t ht =>
    transpose_eq_of_posSemidef (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf t ht)
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef _hR.posSemidef
  have h4 : ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t := by
    intro t ht
    have hSpd : (S t).PosDef := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
      (fun _ => _hQ) (fun _ => _hR) _hQf ht
    have hSs : (S t)ᵀ = S t := by
      simp only [S, transpose_add, transpose_mul, transpose_transpose, hRs, hPs (t + 1) ht,
        Matrix.mul_assoc]
    obtain ⟨hSK, hstep, -⟩ := riccatiStep_eq_gain A B Q R (P (t + 1))
      (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) := riccatiSeq_of_lt _ _ _ _ _ _ ht
    have hT : Aᵀ * P (t + 1) * B = -((K t)ᵀ * S t) := by
      have h : (S t * K t)ᵀ = (-(Bᵀ * P (t + 1) * A))ᵀ := congrArg Matrix.transpose hSK
      rw [transpose_mul, hSs, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
        hPs (t + 1) ht] at h
      rw [h, neg_neg, Matrix.mul_assoc]
    rw [hPt, hstep]
    change (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - (Q + Aᵀ * P (t + 1) * (A + B * K t))
    rw [Matrix.mul_add (Aᵀ * P (t + 1)), ← Matrix.mul_assoc (Aᵀ * P (t + 1)) B, hT,
      Matrix.neg_mul]
    abel
  have h3 : lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      trace (X * P 0) + c₀ := by
    obtain ⟨-, -, -, -, h5, h6, h7⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w
        (isLinStochSystem_of_isGaussMarkov _hgm N)
    change _ = trace ((S₀ + vecMulVec μ₀ μ₀) * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    rw [h5, h6, h7]
  have hsep := lqg_separation A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm
  obtain ⟨-, -, -, hJ, -, -, -⟩ := hsep
  have h2 : lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      trace (X * P 0) + c₀ + E := by
    obtain ⟨hVpd, hw, -, hx0, -⟩ := _hgm
    have hWs : Wᵀ = W := (hw 0).1
    have hS0s : S₀ᵀ = S₀ := hx0.1
    have hVs : Vᵀ = V := transpose_eq_of_posSemidef hVpd.posSemidef
    set Sp := kfPredCov A C W V S₀ with hSp
    have hgain : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y →
        kfGain C V Y * C * Y = Y * Cᵀ * (C * Y * Cᵀ + V)⁻¹ * C * Y := fun _ _ => rfl
    have hGs : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y → (C * Y * Cᵀ + V)ᵀ = C * Y * Cᵀ + V := by
      intro Y h
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, h, hVs,
        Matrix.mul_assoc]
    have hgs : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y →
        (kfGain C V Y * C * Y)ᵀ = kfGain C V Y * C * Y := by
      intro Y h
      rw [hgain Y h]
      simp only [transpose_mul, transpose_transpose, h, transpose_nonsing_inv]
      rw [hGs Y h]
      simp only [Matrix.mul_assoc]
    have hSps : ∀ t, (Sp t)ᵀ = Sp t := by
      intro t
      induction t with
      | zero => exact hS0s
      | succ t ih =>
        change (A * (Sp t - kfGain C V (Sp t) * C * Sp t) * Aᵀ + W)ᵀ = _
        rw [transpose_add, hWs, transpose_mul, transpose_mul, transpose_transpose, transpose_sub,
          ih, hgs _ ih, ← Matrix.mul_assoc]
        rfl
    have hWt : ∀ t, kfGain C V (Sp t) * (C * Sp t * Cᵀ + V) * (kfGain C V (Sp t))ᵀ =
        Sp t - Sf t := by
      intro t
      have hf : Sp t - Sf t = kfGain C V (Sp t) * C * Sp t := sub_sub_cancel _ _
      rw [hf, hgain _ (hSps t)]
      unfold kfGain
      set G := C * Sp t * Cᵀ + V
      rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hGs _ (hSps t), transpose_transpose,
        hSps t]
      by_cases hG : IsUnit G.det
      · rw [Matrix.mul_assoc (Sp t * Cᵀ * G⁻¹) G, ← Matrix.mul_assoc G G⁻¹,
          Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      · rw [Matrix.nonsing_inv_apply_not_isUnit _ hG]; simp
    have hIcc : ∀ (f : ℕ → ℝ) (k : ℕ),
        ∑ t ∈ Finset.Icc 1 k, f t = ∑ t ∈ Finset.range k, f (t + 1) := by
      intro f k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    beta_reduce at hJ
    simp only [hWt] at hJ
    rw [hJ]
    have hterm : ∀ j ∈ Finset.Ico 0 N,
        trace (Q * Sf j) + trace (P (j + 1) * (Sp (j + 1) - Sf (j + 1))) =
        trace (W * P (j + 1)) + trace ((K j)ᵀ * S j * K j * Sf j) +
          (trace (P j * Sf j) - trace (P (j + 1) * Sf (j + 1))) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [h4 j hj.2, show Sp (j + 1) = A * Sf j * Aᵀ + W from rfl]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, trace_add,
        trace_sub]
      rw [Matrix.trace_mul_comm (P (j + 1)) W,
        show trace (P (j + 1) * (A * Sf j * Aᵀ)) = trace (Aᵀ * P (j + 1) * A * Sf j) by
          calc trace (P (j + 1) * (A * Sf j * Aᵀ)) = trace ((A * Sf j) * (Aᵀ * P (j + 1))) := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = trace ((Aᵀ * P (j + 1)) * (A * Sf j)) := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.range_eq_Ico, Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun j => trace (P j * Sf j))]
    have hPN : P N = Qf := riccatiSeq_self _ _ _ _ _ _
    simp only [c₀, E, X, hIcc, hPN]
    rw [show Sp 0 = S₀ from rfl, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub,
      Matrix.add_mul,
      trace_add, Matrix.trace_mul_comm S₀, Matrix.trace_mul_comm (vecMulVec μ₀ μ₀)]
    ring
  refine ⟨fun u hu => ?_, h2, h3, h4⟩
  intro xf
  have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm0 u hu
  obtain ⟨-, -, hdp⟩ := lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v hgm0 _
    (fun t ht => (est.2.2.2.1 t ht).1)
  obtain ⟨e1, e2, e3⟩ := hdp u hu
  rw [e1, e2, e3, ← h2, hJ]

/-- `l26:pro:perstep` Let `P` solve the DARE for `(A, B, Q, R)` with `A_K = A + BK` Schur,
`K = -(R + BᵀPB)⁻¹BᵀPA`, `S = R + BᵀPB`; let `Σ̂` be the stabilizing solution of the filter ARE,
`Σ_e = CΣ̂Cᵀ + V`, `M = Σ̂CᵀΣ_e⁻¹`, `Σ̂_f = Σ̂ - MCΣ̂`, `W̃ = Σ̂ - Σ̂_f = MΣ_eMᵀ`; and let `Ξ` be
the
unique solution of `Ξ = A_KΞA_Kᵀ + W̃`. Then
`Tr((Q + KᵀRK)Ξ) + Tr(QΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f) = Tr(WP) + Tr(KᵀSKΣ̂_f)`.
DECISION: the weights and noise covariances of l26:def:problem (`Q ≥ 0`, `R > 0`, `W ≥ 0`, `V > 0`);
the DARE is Ch. 21's `IsDARESolution`, `K = lqrGain A B R P`; the filter ARE is Ch. 25's
`IsStabilizingFilterARE`, `M = kfGain C V Σ̂`; "`W̃ = MΣ_eMᵀ`" and "the unique solution" are stated
claims. -/
private theorem lqg_stationary_perstep {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (_hW : W.PosSemidef) (_hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsDARESolution A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let AK := A + B * K
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    Wt = M * (C * Sh * Cᵀ + V) * Mᵀ ∧
    (∃! Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt) ∧
    ∀ Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt →
      trace ((Q + Kᵀ * R * K) * Ξ) + trace (Q * Shf) = trace (P * Wt) + trace (Q * Shf) ∧
      trace (P * Wt) + trace (Q * Shf) = trace (W * P) + trace (Kᵀ * S * K * Shf) := by
  intro K AK S M Shf Wt
  obtain ⟨⟨hShpsd, hShric⟩, -⟩ := _hSh
  have hShs : Shᵀ = Sh := transpose_eq_of_posSemidef hShpsd
  have hPs : Pᵀ = P := _hP.1
  have hVs : Vᵀ = V := transpose_eq_of_posSemidef _hV.posSemidef
  set Se := C * Sh * Cᵀ + V with hSe
  have hSepd : Se.PosDef := by
    have h1 := lqr_psd_conj hShpsd Cᵀ
    rw [transpose_transpose] at h1
    rw [hSe, add_comm]
    exact _hV.add_posSemidef h1
  have hSes : Seᵀ = Se := by
    rw [hSe, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hShs, hVs,
      Matrix.mul_assoc]
  have hSeu : IsUnit Se.det := isUnit_iff_ne_zero.mpr hSepd.det_pos.ne'
  have hM : M = Sh * Cᵀ * Se⁻¹ := rfl
  have hMt : Mᵀ = Se⁻¹ * C * Sh := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, hShs, transpose_nonsing_inv,
      hSes, Matrix.mul_assoc]
  have hWt : Wt = M * C * Sh := by simp only [Wt, Shf, sub_sub_cancel]
  have h1 : Wt = M * Se * Mᵀ := by
    rw [hWt, hMt, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Se⁻¹ Se, Matrix.nonsing_inv_mul _ hSeu, Matrix.one_mul]
  have hWtpsd : Wt.PosSemidef := by
    have h := lqr_psd_conj hSepd.posSemidef Mᵀ
    rw [transpose_transpose] at h
    rw [h1]; exact h
  have hAKt : IsSchur AKᵀ := by
    exact IsSchur.transpose _hPs
  have h2 : ∃! Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt := by
    obtain ⟨Ξ, -, hΞ⟩ := exists_stein_solution hAKt hWtpsd
    rw [transpose_transpose] at hΞ
    refine ⟨Ξ, hΞ, fun Ξ' hΞ' => ?_⟩
    have hd : Ξ' - Ξ = AKᵀᵀ * (Ξ' - Ξ) * AKᵀ := by
      calc Ξ' - Ξ = (AK * Ξ' * AKᵀ + Wt) - (AK * Ξ * AKᵀ + Wt) := by rw [← hΞ', ← hΞ]
        _ = AKᵀᵀ * (Ξ' - Ξ) * AKᵀ := by
          rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]; abel
    exact sub_eq_zero.mp (eq_zero_of_stein_homog hAKt hd)
  -- the regulator side
  have hjos : P = AKᵀ * P * AK + Q + Kᵀ * R * K := dare_joseph _hP
  have hq : Q + Kᵀ * R * K = P - AKᵀ * P * AK := by
    rw [eq_sub_iff_add_eq]
    conv_rhs => rw [hjos]
    abel
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef _hR.posSemidef
  have hSs : Sᵀ = S := by
    simp only [S, transpose_add, transpose_mul, transpose_transpose, hRs, hPs, Matrix.mul_assoc]
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr _hP.2.1.det_pos.ne'
  have hKSK : Kᵀ * S * K = Q + Aᵀ * P * A - P := by
    have hK : K = -(S⁻¹ * Bᵀ * P * A) := rfl
    have hKt : Kᵀ = -(Aᵀ * P * B * S⁻¹) := by
      rw [hK, transpose_neg, transpose_mul, transpose_mul, transpose_mul, transpose_nonsing_inv,
        hSs, hPs, transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hstep := _hP.2.2
    unfold riccatiStep at hstep
    rw [hKt, hK, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc Aᵀ * P * B * S⁻¹ * S * (S⁻¹ * Bᵀ * P * A)
        = Aᵀ * P * B * (S⁻¹ * S) * (S⁻¹ * Bᵀ * P * A) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * P * B * S⁻¹ * Bᵀ * P * A := by
          rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q + Aᵀ * P * A - (Q + Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * Bᵀ * P * A) := by abel
      _ = Q + Aᵀ * P * A - P := by congr 1; exact hstep.symm
  -- the filter side
  have hric : Sh = A * Shf * Aᵀ + W := by
    have h := hShric
    unfold kfRic at h
    rw [h]
    simp only [Shf, M, kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  refine ⟨h1, h2, fun Ξ hΞ => ?_⟩
  have ht : trace (P * Ξ) = trace (AKᵀ * P * AK * Ξ) + trace (P * Wt) := by
    conv_lhs => rw [hΞ]
    rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hq, Matrix.sub_mul, trace_sub, ht]; ring
  · have hPSh : trace (P * Sh) = trace (Aᵀ * P * A * Shf) + trace (W * P) := by
      conv_lhs => rw [hric]
      rw [Matrix.mul_add, trace_add, Matrix.trace_mul_comm P W, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hWt' : Wt = Sh - Shf := rfl
    rw [hWt', Matrix.mul_sub, trace_sub, hPSh, hKSK, Matrix.sub_mul, Matrix.add_mul, trace_sub,
      trace_add]
    ring

omit [MeasureSpace Ω] in
/-- `l26:def:stationary` With `P` the stabilizing DARE solution, `K = -(R + BᵀPB)⁻¹BᵀPA`, and `Σ̂`
the stabilizing filter-ARE solution, `M = Σ̂CᵀΣ_e⁻¹`, the stationary LQG controller is
`x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t+1 ∣ t) = Ax̂(t ∣ t) + Bu(t)` from an arbitrary `x̂(0 ∣ -1)`; its closed loop is its
interconnection with the plant.
DECISION: the `IsStationaryLQGInput` (stated: it holds iff some controller-state sequence
from `ξ = x̂(0 ∣ -1)` obeys the three equations along the closed loop); the closed loop is a name.
-/
private theorem isStationaryLQGInput_spec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsStabilizingDARESolution A B Q R P) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsStabilizingFilterARE A C W V Sh) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    IsStationaryLQGInput A B C K M ξ x₀ w v u ↔
      ∃ xh : ℕ → Ω → Fin n → ℝ, (∀ ω, xh 0 ω = ξ) ∧
        ∀ t ω, u t ω = K *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) ∧
          xh (t + 1) ω = A *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) + B *ᵥ u t ω := by
  intro K M y
  constructor
  · intro hu
    refine ⟨fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t, fun ω => rfl, fun t ω => ⟨hu t ω, ?_⟩⟩
    simp only [observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  · rintro ⟨xh, h0, hx⟩ t ω
    have key : ∀ t, xh t ω = observerPred A B C (A * M) (fun j => u j ω) ξ
        (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t := by
      intro t
      induction t with
      | zero => exact h0 ω
      | succ t ih =>
        rw [(hx t ω).2, observerPred, ← ih, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
        abel
    have := (hx t ω).1
    rw [key t] at this
    exact this

/-- Helper (l26:pro:closedloop): for `F` Schur, `Fᵗ → 0`. -/
lemma tendsto_pow_zero_of_isSchur {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F) :
    Tendsto (fun t : ℕ => F ^ t) atTop (𝓝 0) := by
  have hv := (isSchur_iff_tendsto_pow_mulVec F).1 hF
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have := (continuous_apply i).tendsto _ |>.comp (hv (Pi.single j 1))
  have he : ∀ X : Matrix (Fin k) (Fin k) ℝ, (X *ᵥ Pi.single j 1) i = X i j := fun X => by
    simp [mulVec, dotProduct, Pi.single_apply]
  simpa [Function.comp_def, he] using this

/-- Helper (l26:pro:closedloop): for `F` Schur the Stein equation `Ξ = FΞFᵀ + D` has a unique
solution, and every iteration `X(t+1) = FX(t)Fᵀ + D` converges to it. -/
lemma stein_iter_tendsto {k : ℕ} {F D : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F)
    (X : ℕ → Matrix (Fin k) (Fin k) ℝ) (hX : ∀ t, X (t + 1) = F * X t * Fᵀ + D) :
    ∃! Ξ : Matrix (Fin k) (Fin k) ℝ, Ξ = F * Ξ * Fᵀ + D ∧ Tendsto X atTop (𝓝 Ξ) := by
  have hFt : IsSchur Fᵀ := IsSchur.transpose hF
  have hhom : ∀ Z : Matrix (Fin k) (Fin k) ℝ, Z = F * Z * Fᵀ → Z = 0 := fun Z hZ =>
    eq_zero_of_stein_homog hFt (by rw [transpose_transpose]; exact hZ)
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    { toFun := fun Z => Z - F * Z * Fᵀ
      map_add' := fun a b => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c a => by simp [smul_sub] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    exact hhom Z (sub_eq_zero.1 hZ)
  obtain ⟨Ξ, hΞ⟩ := (LinearMap.injective_iff_surjective.1 hinj) D
  have hΞ' : Ξ = F * Ξ * Fᵀ + D := by
    have : Ξ - F * Ξ * Fᵀ = D := hΞ
    rw [← this]; abel
  have hΔ : ∀ t, X t - Ξ = F ^ t * (X 0 - Ξ) * (Fᵀ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have : X (t + 1) - Ξ = F * (X t - Ξ) * Fᵀ := by
        rw [hX t]; conv_lhs => rw [hΞ']
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [this, ih, pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
  have hlim : Tendsto X atTop (𝓝 Ξ) := by
    have h0 := tendsto_pow_zero_of_isSchur hF
    have h1 : Tendsto (fun t : ℕ => F ^ t * (X 0 - Ξ) * (Fᵀ) ^ t) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℕ => (Fᵀ) ^ t) atTop (𝓝 0) := tendsto_pow_zero_of_isSchur hFt
      simpa using (h0.mul tendsto_const_nhds).mul h2
    have := h1.add (tendsto_const_nhds (x := Ξ))
    simp only [← hΔ, sub_add_cancel, zero_add] at this
    exact this
  refine ⟨Ξ, ⟨hΞ', hlim⟩, fun Ξ' ⟨h1, h2⟩ => tendsto_nhds_unique h2 hlim⟩

/-- Helper (l26:pro:closedloop): finite second moments are closed under sums. -/
lemma hasFiniteSecondMoments_add {k : ℕ} {x y : Ω → Fin k → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)

/-- Helper (l26:pro:closedloop): stacking two vectors with finite second moments. -/
lemma hasFiniteSecondMoments_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) {x : Ω → Fin a → ℝ}
    {y : Ω → Fin b → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    HasFiniteSecondMoments (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) := by
  intro i
  rcases h : e.symm i with j | j
  · simpa [h] using hx j
  · simpa [h] using hy j

/-- Helper (l26:pro:closedloop): the covariance of a stacked vector is block diagonal when the two
parts are uncorrelated. -/
lemma covMat_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (x : Ω → Fin a → ℝ)
    (y : Ω → Fin b → ℝ) (hxy : crossCovMat x y = 0) :
    covMat (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) =
      reindex e e (fromBlocks (covMat x) 0 0 (covMat y)) := by
  have hm : ∀ i, meanVec (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) i =
      Sum.elim (meanVec x) (meanVec y) (e.symm i) := by
    intro i
    rcases h : e.symm i with j | j <;> simp [meanVec, h]
  ext i j
  simp only [covMat, Matrix.of_apply, hm, reindex_apply, submatrix_apply]
  rcases hi : e.symm i with i' | i' <;> rcases hj : e.symm j with j' | j' <;>
    simp only [Function.comp_apply, hi, hj, Sum.elim_inr, Sum.elim_inl, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.of_apply]
  · simpa [crossCovMat] using congrFun (congrFun hxy i') j'
  · have := congrFun (congrFun hxy j') i'
    simp only [crossCovMat, Matrix.of_apply, Matrix.zero_apply] at this
    rw [← this]; congr 1; ext ω; ring

/-- Helper (l26:pro:closedloop): the covariance recursion of `z(t+1) = Fz(t) + Hν(t)` with `ν(t)`
independent of `z(t)`, and its convergence to the unique Stein solution when `F` is Schur. -/
lemma covMat_rec_tendsto [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (F : Matrix (Fin a) (Fin a) ℝ) (H : Matrix (Fin a) (Fin b) ℝ) (Dν : Matrix (Fin b) (Fin b) ℝ)
    (z : ℕ → Ω → Fin a → ℝ) (ν : ℕ → Ω → Fin b → ℝ)
    (hrec : ∀ t ω, z (t + 1) ω = F *ᵥ z t ω + H *ᵥ ν t ω) (hind : ∀ t, IndepFun (z t) (ν t))
    (hz : ∀ t, HasFiniteSecondMoments (z t)) (hν : ∀ t, HasFiniteSecondMoments (ν t))
    (hD : ∀ t, covMat (ν t) = Dν) (hF : IsSchur F) :
    ∃! Ξ : Matrix (Fin a) (Fin a) ℝ, Ξ = F * Ξ * Fᵀ + H * Dν * Hᵀ ∧
      Tendsto (fun t => covMat (z t)) atTop (𝓝 Ξ) := by
  apply stein_iter_tendsto hF
  intro t
  obtain ⟨h1, -, h1c⟩ := meanVec_covMat_affine (z t) (hz t) F 0
  obtain ⟨h2, -, h2c⟩ := meanVec_covMat_affine (ν t) (hν t) H 0
  simp only [add_zero] at h1 h1c h2 h2c
  have hi : IndepFun (fun ω => F *ᵥ z t ω) (fun ω => H *ᵥ ν t ω) :=
    (hind t).comp (φ := fun x => F *ᵥ x) (ψ := fun x => H *ᵥ x)
      (continuous_const.matrix_mulVec continuous_id).measurable
      (continuous_const.matrix_mulVec continuous_id).measurable
  obtain ⟨hadd, hcc⟩ := covMat_add_of_uncorrelated _ _ h1 h2
  have hzt : z (t + 1) = (fun ω => F *ᵥ z t ω) + (fun ω => H *ᵥ ν t ω) := funext (hrec t)
  rw [hzt, (hadd (hcc hi)).2, h1c, h2c, hD]

/-- Helper (l26:ex:deadbeat): for `F` Schur, the Stein equation `Ξ = FΞFᵀ + D` has at most one
solution. -/
lemma stein_unique {k : ℕ} {F D Y Y' : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F)
    (hY : Y = F * Y * Fᵀ + D) (hY' : Y' = F * Y' * Fᵀ + D) : Y = Y' := by
  have hFt : IsSchur Fᵀ := IsSchur.transpose hF
  have h0 := eq_zero_of_stein_homog hFt (D := Y - Y') (by
    rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hY, hY']
    abel)
  exact sub_eq_zero.1 h0

/-- Helper (l26:ex:deadbeat): the mean of a stacked vector. -/
lemma meanVec_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (x : Ω → Fin a → ℝ)
    (y : Ω → Fin b → ℝ) :
    meanVec (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) =
      Sum.elim (meanVec x) (meanVec y) ∘ e.symm := by
  funext i
  rcases h : e.symm i with j | j <;> simp [meanVec, h]

/-- Helper (l26:ex:deadbeat): the trace is invariant under reindexing. -/
lemma trace_reindex' {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (X : Matrix ι ι ℝ) :
    trace (reindex e e X) = trace X := by
  simp only [trace, reindex_apply, submatrix_apply, diag]
  exact Equiv.sum_comp e.symm (fun i => X i i)

/-- Helper (l26:ex:deadbeat): if the means tend to `0` and the covariances to `Ξ`, the Cesàro
averages of `E[z(t)ᵀPz(t)]` tend to `Tr(PΞ)` (`P` symmetric). -/
lemma quad_cesaro_tendsto [IsProbabilityMeasure (volume : Measure Ω)] {a : ℕ}
    (z : ℕ → Ω → Fin a → ℝ) (hz : ∀ t, HasFiniteSecondMoments (z t))
    (P Ξ : Matrix (Fin a) (Fin a) ℝ) (hP : Pᵀ = P)
    (hm : Tendsto (fun t => meanVec (z t)) atTop (𝓝 0))
    (hc : Tendsto (fun t => covMat (z t)) atTop (𝓝 Ξ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N, z t ω ⬝ᵥ (P *ᵥ z t ω)) atTop
      (𝓝 (trace (P * Ξ))) := by
  have hint : ∀ t, Integrable (fun ω => z t ω ⬝ᵥ (P *ᵥ z t ω)) := by
    intro t
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have := ((hz t i).integrable_mul (hz t j)).const_mul (P i j)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have hval : ∀ t, ∫ ω, z t ω ⬝ᵥ (P *ᵥ z t ω) =
      trace (P * covMat (z t)) + meanVec (z t) ⬝ᵥ (P *ᵥ meanVec (z t)) := by
    intro t
    obtain ⟨h1, h2, -⟩ := expectation_quadratic_trace (z t) (hz t) P hP
    rw [h1, h2]
  have hlim : Tendsto (fun t => ∫ ω, z t ω ⬝ᵥ (P *ᵥ z t ω)) atTop (𝓝 (trace (P * Ξ))) := by
    simp only [hval]
    have h1 : Tendsto (fun t => trace (P * covMat (z t))) atTop (𝓝 (trace (P * Ξ))) :=
      ((continuous_id.matrix_trace.comp (continuous_const.matrix_mul continuous_id)).tendsto
        Ξ).comp hc
    have h2 : Tendsto (fun t => meanVec (z t) ⬝ᵥ (P *ᵥ meanVec (z t))) atTop (𝓝 0) := by
      have hcont : Continuous (fun m : Fin a → ℝ => m ⬝ᵥ (P *ᵥ m)) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      have := (hcont.tendsto 0).comp hm
      simpa [Function.comp_def] using this
    simpa using h1.add h2
  have := hlim.cesaro
  refine this.congr fun N => ?_
  rw [integral_finsetSum _ fun t _ => hint t]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:closedloop): independent σ-algebras grouped along pairwise disjoint index sets
stay independent. -/
lemma iIndep_iSup_of_pairwiseDisjoint {ι κ Ω' : Type*} [mΩ : MeasurableSpace Ω']
    {μ : Measure Ω'}
    {m : ι → MeasurableSpace Ω'} (h_le : ∀ i, m i ≤ mΩ) (h : iIndep m μ) {S : κ → Set ι}
    (hS : Pairwise (Function.onFun Disjoint S)) :
    iIndep (fun k => ⨆ i ∈ S k, m i) μ := by
  classical
  refine iIndepSets.iIndep (m := fun k => ⨆ i ∈ S k, m i)
    (h_le := fun k => iSup₂_le fun i _ => h_le i)
    (π := fun k => piiUnionInter (fun i => {s | MeasurableSet[m i] s}) (S k))
    (h_pi := fun k => isPiSystem_piiUnionInter _
      (fun i => @MeasurableSpace.isPiSystem_measurableSet _ (m i)) _)
    (h_generate := fun k => (generateFrom_piiUnionInter_measurableSet m (S k)).symm) ?_
  rw [iIndepSets_iff]
  intro s f hf
  choose! t ht g hg hfeq using hf
  -- the index sets `t k` (k ∈ s) are pairwise disjoint
  have hdisj : ∀ k ∈ s, ∀ k' ∈ s, ∀ i, i ∈ t k → i ∈ t k' → k = k' := by
    intro k hk k' hk' i hi hi'
    by_contra hne
    exact Set.disjoint_left.1 (hS hne) (ht k hk hi) (ht k' hk' hi')
  let F : ι → Set Ω' := fun i => ⋂ k ∈ s, if i ∈ t k then g k i else Set.univ
  have hF : ∀ k ∈ s, ∀ i ∈ t k, F i = g k i := by
    intro k hk i hi
    ext ω
    simp only [F, Set.mem_iInter]
    constructor
    · intro H; simpa [hi] using H k hk
    · intro H k' hk'
      by_cases hi' : i ∈ t k'
      · obtain rfl := hdisj k hk k' hk' i hi hi'
        simpa [hi'] using H
      · simp [hi']
  let T := s.biUnion t
  have hFm : ∀ i ∈ T, MeasurableSet[m i] (F i) := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 hi
    rw [hF k hk i hik]; exact hg k hk i hik
  have hinter : ⋂ k ∈ s, f k = ⋂ i ∈ T, F i := by
    ext ω
    simp only [Set.mem_iInter, T, Finset.mem_biUnion]
    constructor
    · rintro H i ⟨k, hk, hik⟩
      rw [hF k hk i hik]
      have := H k hk; rw [hfeq k hk] at this
      exact Set.mem_iInter₂.1 this i hik
    · intro H k hk
      rw [hfeq k hk]
      exact Set.mem_iInter₂.2 fun i hik => by rw [← hF k hk i hik]; exact H i ⟨k, hk, hik⟩
  rw [hinter, h.meas_biInter hFm, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [hfeq k hk, h.meas_biInter (hg k hk)]
    exact Finset.prod_congr rfl fun i hi => by rw [hF k hk i hi]
  · intro k hk k' hk' hne
    exact Finset.disjoint_left.2 fun i hi hi' => hne (hdisj k hk k' hk' i hi hi')

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:closedloop): stacking a pair into one vector is measurable. -/
lemma measurable_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) :
    Measurable (fun q : (Fin a → ℝ) × (Fin b → ℝ) => Sum.elim q.1 q.2 ∘ e.symm) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Function.comp_apply]
  rcases e.symm i with j | j
  · exact (measurable_pi_apply j).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Helper (l26:pro:closedloop): a linear image has finite second moments. -/
lemma affine_moments [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    {x : Ω → Fin b → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin a) (Fin b) ℝ) :
    HasFiniteSecondMoments (fun ω => F *ᵥ x ω) := by
  have := (meanVec_covMat_affine x hx F 0).1
  simpa only [add_zero] using this

/-- `l26:pro:closedloop` With `x̂_f(t) = x̂(t ∣ t)`, `x̃_f(t) = x(t) - x̂(t ∣ t)`:
`x = x̂_f + x̃_f`,
`u = Kx̂_f`, and
`(x̂_f, x̃_f)(t+1) = [A + BK, MCA; 0, (I - MC)A](x̂_f, x̃_f)(t) + G_cl(w(t), v(t+1))`,
`G_cl = [MC, M; I - MC, -M]`; the noise `(w(t), v(t+1))` has covariance `diag(W, V)`, is
independent of the closed-loop state at `t`, and independent across `t`. The closed-loop matrix
has spectrum `σ(A + BK) ∪ σ((I - MC)A) = σ(A + BK) ∪ σ(A - LC)`, `L = AM`, with multiplicity. If
`(A, B)` is stabilizable, `(A, C_Q)` detectable (`Q = C_QᵀC_Q`), `(A, C)` detectable and `(A, G)`
stabilizable (`W = GGᵀ`), the closed-loop matrix is Schur, and the closed-loop covariance converges,
from every initial condition and covariance, to the unique solution of the closed-loop Stein
equation.
DECISION: under l26:def:stationary's hypotheses and the model `IsGaussMarkov`; `x̂(t ∣ t)` is the
controller's correction of Ch. 25's `observerPred` with `L = AM`; block matrices are `fromBlocks`
on `Fin n ⊕ Fin n`, stacked vectors `Sum.elim`; "covariance `diag(W, V)`" is `cov w(t) = W`,
`cov v(t+1) = V`, cross-covariance `0`; "spectrum with multiplicity" is the factorization of the
characteristic polynomial; Schur and the covariance use the matrix moved to `Fin (n + n)` by
`finSumFinEquiv`; "every initial condition and covariance" is every `ξ` and every prior
`(μ₀, Σ₀)` of the model (both are arguments). -/
lemma closedloop_any [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    let Dn : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fromBlocks W 0 0 V
    let e := finSumFinEquiv (m := n) (n := n)
    IsStationaryLQGInput A B C K M ξ x₀ w v u →
    (∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω)) ∧
    (∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧ crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω))) ∧
    iIndepFun (fun t ω => (w t ω, v (t + 1) ω)) ∧
    Acl.charpoly = (A + B * K).charpoly * ((1 - M * C) * A).charpoly ∧
    ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly ∧
    (IsSchur (reindex e e Acl) →
      (∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ))) ∧
      (∀ t, HasFiniteSecondMoments (u t)) ∧
      (Qᵀ = Q → Rᵀ = R → ∀ Ξ : Matrix (Fin (n + n)) (Fin (n + n)) ℝ,
        Ξ = reindex e e Acl * Ξ * (reindex e e Acl)ᵀ +
          reindex e finSumFinEquiv Gcl * reindex finSumFinEquiv finSumFinEquiv Dn *
            (reindex e finSumFinEquiv Gcl)ᵀ →
        avgCost Q R x u =
          ((trace (reindex e e (fromBlocks (Q + Kᵀ * R * K) Q Q Q) * Ξ) : ℝ) : EReal) ∧
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
          (𝓝 (trace (reindex e e (fromBlocks (Q + Kᵀ * R * K) Q Q Q) * Ξ))))) := by
  intro x y xh xf ef Acl Gcl Dn e hu
  have hpath : ∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω) := by
    intro t ω
    have hu' : u t ω = K *ᵥ xf t ω := hu t ω
    refine ⟨(add_sub_cancel _ _).symm, hu', ?_⟩
    have hx : xh (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω := by
      simp only [xh, xf, observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    have hx1 : x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω + w t ω := stochTraj_zero_succ A B x₀ w u t ω
    have hinn : y (t + 1) ω - C *ᵥ xh (t + 1) ω =
        C *ᵥ (A *ᵥ ef t ω) + C *ᵥ w t ω + v (t + 1) ω := by
      change C *ᵥ x (t + 1) ω + v (t + 1) ω - _ = _
      rw [hx1, hx]
      simp only [ef, Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
    have hf : xf (t + 1) ω = (A + B * K) *ᵥ xf t ω + (M * C * A) *ᵥ ef t ω +
        ((M * C) *ᵥ w t ω + M *ᵥ v (t + 1) ω) := by
      change xh (t + 1) ω + M *ᵥ (y (t + 1) ω - C *ᵥ xh (t + 1) ω) = _
      rw [hinn, hx, hu']
      generalize xf t ω = z
      generalize ef t ω = d
      simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    have he : ef (t + 1) ω = (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ xf t ω +
        ((1 - M * C) * A) *ᵥ ef t ω + ((1 - M * C) *ᵥ w t ω + (-M) *ᵥ v (t + 1) ω) := by
      change x (t + 1) ω - xf (t + 1) ω = _
      rw [hf, hx1, hu']
      have hxe : x t ω = xf t ω + ef t ω := (add_sub_cancel _ _).symm
      rw [hxe]
      generalize xf t ω = z
      generalize ef t ω = d
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mulVec_add, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, Matrix.mul_assoc]
      abel
    simp only [Acl, Gcl, Matrix.fromBlocks_mulVec]
    rw [hf, he]
    ext i; cases i <;> simp
  have hpart2 : ∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧
      crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω)) := by
    intro t
    have hwG := isGaussianVecPSD_moments (_hgm.2.1 t)
    have hvG := isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))
    obtain ⟨-, -, -, -, hx, hwm, hvm, hind⟩ := _hgm
    let 𝓜 : Option (ℕ ⊕ ℕ) → MeasurableSpace Ω := fun i => match i with
      | none => MeasurableSpace.comap x₀ inferInstance
      | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
      | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance
    have h_le : ∀ i, 𝓜 i ≤ ‹MeasureSpace Ω›.toMeasurableSpace := by
      rintro (_ | (t | t))
      exacts [hx.comap_le, (hwm t).comap_le, (hvm t).comap_le]
    have hwv : IndepFun (w t) (v (t + 1)) := by
      rw [IndepFun_iff_Indep]
      have := indep_iSup_of_disjoint h_le hind (S := {some (Sum.inl t)})
        (T := {some (Sum.inr (t + 1))}) (by simp)
      simpa only [iSup_singleton] using this
    -- the moments of `w(t)` and `v(t + 1)` come from the Gaussian laws
    refine ⟨hwG.2.2, hvG.2.2, crossCovMat_eq_zero_of_indepFun hwG.1 hvG.1 hwv, ?_⟩
    let T : ℕ → Set (Option (ℕ ⊕ ℕ)) := fun t =>
      {i | i = none ∨ (∃ j < t, i = some (Sum.inl j)) ∨ ∃ j ≤ t, i = some (Sum.inr j)}
    let F : ℕ → MeasurableSpace Ω := fun t => ⨆ i ∈ T t, 𝓜 i
    have hFle : ∀ t i, i ∈ T t → 𝓜 i ≤ F t := fun t i hi =>
      le_iSup₂ (f := fun i (_ : i ∈ T t) => 𝓜 i) i hi
    have hFmono : ∀ t, F t ≤ F (t + 1) := by
      intro t
      refine iSup₂_le fun i hi => hFle (t + 1) i ?_
      rcases hi with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      exacts [Or.inl h, Or.inr (Or.inl ⟨j, by omega, h⟩), Or.inr (Or.inr ⟨j, by omega, h⟩)]
    have hx0 : ∀ t, Measurable[F t] x₀ := fun t =>
      Measurable.of_comap_le (hFle t none (Or.inl rfl))
    have hw' : ∀ j t, j < t → Measurable[F t] (w j) := fun j t hj =>
      Measurable.of_comap_le (hFle t (some (Sum.inl j)) (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    have hv' : ∀ j t, j ≤ t → Measurable[F t] (v j) := fun j t hj =>
      Measurable.of_comap_le (hFle t (some (Sum.inr j)) (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
    have hstep : ∀ t, Measurable[F t] (x t) → Measurable[F t] (xh t) →
        Measurable[F t] (y t) ∧ Measurable[F t] (xf t) ∧ Measurable[F t] (u t) := by
      intro t h1 h2
      have hy : Measurable[F t] (y t) :=
        ((measurable_mulVec' C).comp h1).add (hv' t t le_rfl)
      have hxf : Measurable[F t] (xf t) :=
        h2.add ((measurable_mulVec' M).comp (hy.sub ((measurable_mulVec' C).comp h2)))
      refine ⟨hy, hxf, ?_⟩
      have : u t = fun ω => K *ᵥ xf t ω := funext fun ω => hu t ω
      rw [this]; exact (measurable_mulVec' K).comp hxf
    have key : ∀ t, Measurable[F t] (x t) ∧ Measurable[F t] (xh t) := by
      intro t
      induction t with
      | zero => exact ⟨hx0 0, measurable_const⟩
      | succ t ih =>
        obtain ⟨hy, -, hu'⟩ := hstep t ih.1 ih.2
        have e1 : x (t + 1) = fun ω => A *ᵥ x t ω + B *ᵥ u t ω + w t ω :=
          funext fun ω => stochTraj_zero_succ A B x₀ w u t ω
        have e2 : xh (t + 1) = fun ω => A *ᵥ xh t ω + B *ᵥ u t ω +
            (A * M) *ᵥ (y t ω - C *ᵥ xh t ω) := rfl
        constructor
        · rw [e1]
          exact ((((measurable_mulVec' A).comp ih.1).add ((measurable_mulVec' B).comp hu')).mono
            (hFmono t) le_rfl).add (hw' t (t + 1) (by omega))
        · rw [e2]
          exact ((((measurable_mulVec' A).comp ih.2).add ((measurable_mulVec' B).comp hu')).add
            ((measurable_mulVec' (A * M)).comp (hy.sub ((measurable_mulVec' C).comp ih.2)))).mono
            (hFmono t) le_rfl
    obtain ⟨-, hxf, -⟩ := hstep t (key t).1 (key t).2
    have hef : Measurable[F t] (ef t) := (key t).1.sub hxf
    have hInd := indep_iSup_of_disjoint h_le hind
      (S := ({some (Sum.inl t), some (Sum.inr (t + 1))} : Set (Option (ℕ ⊕ ℕ)))) (T := T t) (by
        rw [Set.disjoint_left]
        rintro i hi (h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;>
          rcases hi with rfl | rfl <;> simp_all; omega)
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd ?_) (hxf.prodMk hef).comap_le
    refine (MeasurableSpace.comap_prodMk (w t) (v (t + 1))).trans_le ?_
    rw [iSup_insert, iSup_singleton]
  refine ⟨hpath, hpart2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, hx, hwm, hvm, hind⟩ := _hgm
    have h_le : ∀ i : Option (ℕ ⊕ ℕ), (match i with
        | none => MeasurableSpace.comap x₀ inferInstance
        | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
        | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance) ≤
          ‹MeasureSpace Ω›.toMeasurableSpace := by
      rintro (_ | (t | t))
      exacts [hx.comap_le, (hwm t).comap_le, (hvm t).comap_le]
    have key := iIndep_iSup_of_pairwiseDisjoint h_le hind
      (S := fun t : ℕ => ({some (Sum.inl t), some (Sum.inr (t + 1))} : Set (Option (ℕ ⊕ ℕ))))
      (fun a b hab => by
        simp only [Function.onFun, Set.disjoint_insert_left, Set.disjoint_singleton_left,
          Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, or_false, false_or]
        omega)
    rw [iIndepFun_iff_iIndep]
    convert key using 2 with t
    refine (MeasurableSpace.comap_prodMk (w t) (v (t + 1))).trans ?_
    rw [iSup_insert, iSup_singleton]
  · exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  · rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  · intro hschur
    let e' := finSumFinEquiv (m := n) (n := p)
    let z : ℕ → Ω → Fin (n + n) → ℝ := fun t ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm
    let ν : ℕ → Ω → Fin (n + p) → ℝ := fun t ω => Sum.elim (w t ω) (v (t + 1) ω) ∘ e'.symm
    have hrec : ∀ t ω, z (t + 1) ω = reindex e e Acl *ᵥ z t ω + reindex e e' Gcl *ᵥ ν t ω := by
      intro t ω
      simp only [z, ν, reindex_apply, Matrix.submatrix_mulVec_equiv, (hpath t ω).2.2,
        Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
      rfl
    have hind : ∀ t, IndepFun (z t) (ν t) := fun t =>
      (hpart2 t).2.2.2.symm.comp (measurable_stack e) (measurable_stack e')
    have hx0 := (isGaussianVecPSD_moments _hgm.2.2.2.1).1
    have hv0 := (isGaussianVec_moments _ _ _ (_hgm.2.2.1 0)).1
    have hν : ∀ t, HasFiniteSecondMoments (ν t) := fun t =>
      hasFiniteSecondMoments_stack e' (isGaussianVecPSD_moments (_hgm.2.1 t)).1
        (isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))).1
    have hz : ∀ t, HasFiniteSecondMoments (z t) := by
      intro t
      induction t with
      | zero =>
        have hs := hasFiniteSecondMoments_add (affine_moments hx0 C) hv0
        have hxf0 : xf 0 = fun ω => M *ᵥ (C *ᵥ x₀ ω + v 0 ω) + (ξ - M *ᵥ (C *ᵥ ξ)) := by
          funext ω
          change ξ + M *ᵥ (C *ᵥ x₀ ω + v 0 ω - C *ᵥ ξ) = _
          simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
        have h1 : HasFiniteSecondMoments (xf 0) := by
          rw [hxf0]; exact (meanVec_covMat_affine _ hs M _).1
        have h2 : HasFiniteSecondMoments (ef 0) := fun i => (hx0 i).sub (h1 i)
        exact hasFiniteSecondMoments_stack e h1 h2
      | succ t ih =>
        have := hasFiniteSecondMoments_add (affine_moments ih (reindex e e Acl))
          (affine_moments (hν t) (reindex e e' Gcl))
        rwa [show z (t + 1) = _ from funext (hrec t)]
    have hD : ∀ t, covMat (ν t) = reindex e' e' Dn := by
      intro t
      rw [covMat_stack e' _ _ (hpart2 t).2.2.1, (hpart2 t).1, (hpart2 t).2.1]
    obtain ⟨Ξ', ⟨hΞ1, hΞ2⟩, huniq⟩ :=
      covMat_rec_tendsto _ _ _ z ν hrec hind hz hν hD hschur
    have hst : ∀ Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        reindex e e (Acl * Y * Aclᵀ + Gcl * Dn * Gclᵀ) =
          reindex e e Acl * reindex e e Y * (reindex e e Acl)ᵀ +
            reindex e e' Gcl * reindex e' e' Dn * (reindex e e' Gcl)ᵀ := by
      intro Y
      simp only [reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      rfl
    have hback : reindex e e (reindex e.symm e.symm Ξ') = Ξ' := by
      simp [reindex_apply]
    have hu2 : ∀ t, HasFiniteSecondMoments (u t) := by
      intro t
      have hxf : HasFiniteSecondMoments (xf t) := fun i => by
        simpa [z] using hz t (e (Sum.inl i))
      rw [show u t = fun ω => K *ᵥ xf t ω from funext fun ω => (hpath t ω).2.1]
      exact affine_moments hxf K
    refine ⟨⟨reindex e.symm e.symm Ξ', ⟨?_, ?_⟩, fun Y ⟨hY1, hY2⟩ => ?_⟩, hu2, ?_⟩
    · apply (reindex e e).injective
      rw [hst, hback]; exact hΞ1
    · rw [hback]; exact hΞ2
    · apply (reindex e e).injective
      rw [hback]
      refine huniq _ ⟨?_, hY2⟩
      rw [← hst, ← hY1]
    intro hQs hRs Ξ hΞ
    have hΞe : Ξ = Ξ' := stein_unique hschur hΞ hΞ1
    -- the means: `m(t+1) = A_cl m(t)`, so `m(t) → 0`
    have hmean : ∀ t, meanVec (z (t + 1)) = reindex e e Acl *ᵥ meanVec (z t) := by
      intro t
      obtain ⟨h1, h1m, -⟩ := meanVec_covMat_affine (z t) (hz t) (reindex e e Acl) 0
      obtain ⟨h2, h2m, -⟩ := meanVec_covMat_affine (ν t) (hν t) (reindex e e' Gcl) 0
      simp only [add_zero] at h1 h1m h2 h2m
      have hi : IndepFun (fun ω => reindex e e Acl *ᵥ z t ω)
          (fun ω => reindex e e' Gcl *ᵥ ν t ω) :=
        (hind t).comp (measurable_mulVec' _) (measurable_mulVec' _)
      obtain ⟨hadd, hcc⟩ := covMat_add_of_uncorrelated _ _ h1 h2
      have hν0 : meanVec (ν t) = 0 := by
        rw [meanVec_stack, (isGaussianVecPSD_moments (_hgm.2.1 t)).2.1,
          (isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))).2.1]
        funext i; rcases e'.symm i with j | j <;> simp
      have hzt : z (t + 1) = (fun ω => reindex e e Acl *ᵥ z t ω) +
          (fun ω => reindex e e' Gcl *ᵥ ν t ω) := funext (hrec t)
      rw [hzt, (hadd (hcc hi)).1, h1m, h2m, hν0, mulVec_zero, add_zero]
    have hm : Tendsto (fun t => meanVec (z t)) atTop (𝓝 0) := by
      have hpow : ∀ t, meanVec (z t) = (reindex e e Acl) ^ t *ᵥ meanVec (z 0) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [hmean, ih, mulVec_mulVec, ← pow_succ']
      rw [show (fun t => meanVec (z t)) = fun t => (reindex e e Acl) ^ t *ᵥ meanVec (z 0) from
        funext hpow]
      exact (isSchur_iff_tendsto_pow_mulVec _).1 hschur _
    -- the stage cost in the stacked coordinates
    let Hs : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (Q + Kᵀ * R * K) Q Q Q
    have hstage : ∀ t ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω) =
        z t ω ⬝ᵥ (reindex e e Hs *ᵥ z t ω) := by
      intro t ω
      obtain ⟨h1, h2, -⟩ := hpath t ω
      simp only [z, reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
        Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        comp_equiv_symm_dotProduct, Hs, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      rw [h1, h2]
      have := feedback_stage Q R K (xf t ω)
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.mulVec_add,
        dotProduct_add, add_dotProduct] at this ⊢
      linarith
    have hHs : (reindex e e Hs)ᵀ = reindex e e Hs := by
      rw [reindex_apply, Matrix.transpose_submatrix]
      congr 1
      simp only [Hs, fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hQs, hRs, Matrix.mul_assoc]
    have hlim := quad_cesaro_tendsto z hz _ Ξ' hHs hm hΞ2
    rw [← hΞe] at hlim
    refine ⟨?_, ?_⟩
    · simp only [avgCost, hstage]
      exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq
    · simp only [hstage]
      exact hlim

/-- `l26:pro:closedloop` With `x̂_f(t) = x̂(t ∣ t)`, `x̃_f(t) = x(t) - x̂(t ∣ t)`:
`x = x̂_f + x̃_f`,
`u = Kx̂_f`, and
`(x̂_f, x̃_f)(t+1) = [A + BK, MCA; 0, (I - MC)A](x̂_f, x̃_f)(t) + G_cl(w(t), v(t+1))`,
`G_cl = [MC, M; I - MC, -M]`; the noise `(w(t), v(t+1))` has covariance `diag(W, V)`, is
independent of the closed-loop state at `t`, and independent across `t`. The closed-loop matrix
has spectrum `σ(A + BK) ∪ σ((I - MC)A) = σ(A + BK) ∪ σ(A - LC)`, `L = AM`, with multiplicity. If
`(A, B)` is stabilizable, `(A, C_Q)` detectable (`Q = C_QᵀC_Q`), `(A, C)` detectable and `(A, G)`
stabilizable (`W = GGᵀ`), the closed-loop matrix is Schur, and the closed-loop covariance converges,
from every initial condition and covariance, to the unique solution of the closed-loop Stein
equation.
DECISION: under l26:def:stationary's hypotheses and the model `IsGaussMarkov`; `x̂(t ∣ t)` is the
controller's correction of Ch. 25's `observerPred` with `L = AM`; block matrices are `fromBlocks`
on `Fin n ⊕ Fin n`, stacked vectors `Sum.elim`; "covariance `diag(W, V)`" is `cov w(t) = W`,
`cov v(t+1) = V`, cross-covariance `0`; "spectrum with multiplicity" is the factorization of the
characteristic polynomial; Schur and the covariance use the matrix moved to `Fin (n + n)` by
`finSumFinEquiv`; "every initial condition and covariance" is every `ξ` and every prior
`(μ₀, Σ₀)` of the model (both are arguments). -/
private theorem lqg_stationary_closedloop [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    let Dn : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fromBlocks W 0 0 V
    let e := finSumFinEquiv (m := n) (n := n)
    IsStationaryLQGInput A B C K M ξ x₀ w v u →
    (∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω)) ∧
    (∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧ crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω))) ∧
    iIndepFun (fun t ω => (w t ω, v (t + 1) ω)) ∧
    Acl.charpoly = (A + B * K).charpoly * ((1 - M * C) * A).charpoly ∧
    ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly ∧
    ∀ (CQ : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ),
      Q = CQᵀ * CQ → W = G * Gᵀ → IsStabilizableDT A B → IsDetectableDT A CQ →
      IsDetectableDT A C → IsStabilizableDT A G →
      IsSchur (reindex e e Acl) ∧
      ∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ)) := by
  intro K M x y xh xf ef Acl Gcl Dn e hu
  obtain ⟨h1, h2, h3, h4, h5', h6⟩ :=
    closedloop_any A B C Q R W V K M μ₀ S₀ x₀ w v _hgm ξ u hu
  refine ⟨h1, h2, h3, h4, h5', fun CQ G _ _ _ _ _ _ => ?_⟩
  have h5 : ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (complexify Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : complexify Z = Z.map Complex.ofRealHom := by ext i k; simp [complexify]
    rw [this, Matrix.charpoly_map]
  have hschur : IsSchur (reindex e e Acl) := by
    rw [isSchur_iff_forall_mem_spectrum]
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul, h5] at hμ
    rcases hμ with h | h
    · exact (isSchur_iff_forall_mem_spectrum _).1 _hP.2 μ (by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
    · exact (isSchur_iff_forall_mem_spectrum _).1 _hSh.2 μ (by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  exact ⟨hschur, (h6 hschur).1⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller run on an output record `r`; its state
at `t` is the predicted estimate `x̂(t ∣ t-1)`. -/
noncomputable def obsCL (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (r : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => ξ
  | j + 1 => A *ᵥ obsCL A B C K M ξ r j +
      B *ᵥ (K *ᵥ (obsCL A B C K M ξ r j + M *ᵥ (r j - C *ᵥ obsCL A B C K M ξ r j))) +
      (A * M) *ᵥ (r j - C *ᵥ obsCL A B C K M ξ r j)

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): `obsCL` at `t` uses the record only before `t`. -/
lemma obsCL_congr (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) {r r' : ℕ → Fin p → ℝ} (t : ℕ) (h : ∀ j < t, r j = r' j) :
    obsCL A B C K M ξ r t = obsCL A B C K M ξ r' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => h j (by omega)
    simp only [obsCL, ih', h t (by omega)]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller is admissible on every horizon when its
inputs have finite second moments. -/
lemma stationary_admissible {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin n → ℝ) [MeasureSpace Ω] (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : IsStationaryLQGInput A B C K M ξ x₀ w v u) (h2 : ∀ t, HasFiniteSecondMoments (u t)) :
    ∀ N, IsLQGAdmissible A B C N x₀ w v u := by
  intro N
  let ext : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ := fun t rec j =>
    if h : j < t + 1 then rec ⟨j, h⟩ else 0
  let π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ := fun t rec =>
    K *ᵥ (obsCL A B C K M ξ (ext t rec) t +
      M *ᵥ (rec (Fin.last t) - C *ᵥ obsCL A B C K M ξ (ext t rec) t))
  have hmext : ∀ t j, Measurable (fun rec : Fin (t + 1) → Fin p → ℝ => ext t rec j) := by
    intro t j
    by_cases h : j < t + 1
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  have hmo : ∀ t s, Measurable (fun rec : Fin (t + 1) → Fin p → ℝ =>
      obsCL A B C K M ξ (ext t rec) s) := by
    intro t s
    induction s with
    | zero => exact measurable_const
    | succ s ih =>
      simp only [obsCL]
      have hr := hmext t s
      refine (((measurable_mulVec' A).comp ih).add ((measurable_mulVec' B).comp
        ((measurable_mulVec' K).comp (ih.add ((measurable_mulVec' M).comp
          (hr.sub ((measurable_mulVec' C).comp ih))))))).add
        ((measurable_mulVec' (A * M)).comp (hr.sub ((measurable_mulVec' C).comp ih)))
  refine ⟨π, fun t => ?_, fun t _ => ⟨h2 t, fun ω => ?_⟩⟩
  · exact (measurable_mulVec' K).comp ((hmo t t).add ((measurable_mulVec' M).comp
      ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp (hmo t t)))))
  · let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
    have hobs : ∀ s, observerPred A B C (A * M) (fun j => u j ω) ξ y s =
        obsCL A B C K M ξ y s := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        have hus : u s ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y s +
            M *ᵥ (y s - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y s)) := hu s ω
        simp only [observerPred, obsCL, hus, ih]
    have hext : obsCL A B C K M ξ (ext t fun j => y j) t = obsCL A B C K M ξ y t :=
      obsCL_congr A B C K M ξ t fun j hj => by
        change (if h : j < t + 1 then y j else 0) = y j
        simp [show j < t + 1 by omega]
    have hut : u t ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y t +
        M *ᵥ (y t - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y t)) := hu t ω
    rw [hut, hobs t]
    change _ = π t (fun j => y j)
    simp only [π]
    rw [hext]
    rfl

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the closed loop of the stationary LQG controller, state and
controller state together. -/
noncomputable def clPair (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (ω : Ω) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x₀ ω, ξ)
  | t + 1 =>
    let q := clPair A B C K M ξ x₀ w v ω t
    let uu := K *ᵥ (q.2 + M *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2))
    (A *ᵥ q.1 + B *ᵥ uu + w t ω, A *ᵥ q.2 + B *ᵥ uu + (A * M) *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2))

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller exists, from every `x̂(0 ∣ -1) = ξ`. -/
lemma exists_stationary_input {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, IsStationaryLQGInput A B C K M ξ x₀ w v u := by
  let q := clPair A B C K M ξ x₀ w v
  let u : ℕ → Ω → Fin m → ℝ := fun t ω =>
    K *ᵥ ((q ω t).2 + M *ᵥ (C *ᵥ (q ω t).1 + v t ω - C *ᵥ (q ω t).2))
  refine ⟨u, fun t ω => ?_⟩
  let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
  have hx : ∀ s, stochTraj A B 0 x₀ w u s ω = (q ω s).1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [stochTraj_zero_succ, ih]; rfl
  have hz : ∀ s, observerPred A B C (A * M) (fun j => u j ω) ξ y s = (q ω s).2 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [observerPred, ih]
      have : y s = C *ᵥ (q ω s).1 + v s ω := by
        change C *ᵥ stochTraj A B 0 x₀ w u s ω + v s ω = _; rw [hx]
      rw [this]; rfl
  change u t ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y t +
    M *ᵥ (y t - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y t))
  rw [hz]
  have : y t = C *ᵥ (q ω t).1 + v t ω := by
    change C *ᵥ stochTraj A B 0 x₀ w u t ω + v t ω = _; rw [hx]
  rw [this]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the trace of a block matrix. -/
lemma trace_fromBlocks' {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℝ)
    (Y : Matrix (Fin a) (Fin b) ℝ) (Z : Matrix (Fin b) (Fin a) ℝ) (U : Matrix (Fin b) (Fin b) ℝ) :
    trace (fromBlocks X Y Z U) = trace X + trace U := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Helper (l26:thm:average (ii) and the last identity): the stationary LQG controller has average
cost `Tr(WP) + Tr(KᵀSKΣ̂_f)` and its running average converges; `Tr(WP) + Tr(KᵀSKΣ̂_f) =
Tr(PW̃) + Tr(QΣ̂_f)`. The stationary covariance is `diag(Ξ_x̂, Σ̂_f)`. -/
lemma average_ii [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hWG : W = G * Gᵀ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    let Jav : ℝ := trace (W * P) + trace (Kᵀ * S * K * Shf)
    (∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ t, HasFiniteSecondMoments (u t)) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav)) ∧
    Jav = trace (P * Wt) + trace (Q * Shf) := by
  intro K S M Shf Wt Jav
  have hV : V.PosDef := hgm.1
  have hW : W.PosSemidef := by
    rw [hWG]; simpa using lqr_psd_conj PosSemidef.one Gᵀ
  obtain ⟨hWt, ⟨X, hX, -⟩, htr⟩ :=
    lqg_stationary_perstep A B C Q R W V hQ hR hW hV P hP.1 hP.2 Sh hSh
  have hWt' : Wt = M * (C * Sh * Cᵀ + V) * Mᵀ := hWt
  have hX' : X = (A + B * K) * X * (A + B * K)ᵀ + Wt := hX
  have htr' : trace ((Q + Kᵀ * R * K) * X) + trace (Q * Shf) = Jav :=
    (htr X hX).1.trans (htr X hX).2
  refine ⟨fun ξ u hu => ?_, ((htr X hX).2).symm⟩
  obtain ⟨-, -, -, -, -, h6⟩ := closedloop_any A B C Q R W V K M μ₀ S₀ x₀ w v hgm ξ u hu
  -- the closed loop is Schur
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (complexify Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : complexify Z = Z.map Complex.ofRealHom := by ext i k; simp [complexify]
    rw [this, Matrix.charpoly_map]
  have h5 : ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hschur : IsSchur (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A))) := by
    rw [isSchur_iff_forall_mem_spectrum]
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul, h5] at hμ
    rcases hμ with h | h
    · exact (isSchur_iff_forall_mem_spectrum _).1 hP.2 μ (by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
    · exact (isSchur_iff_forall_mem_spectrum _).1 hSh.2 μ (by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  obtain ⟨-, hu2, hJ⟩ := h6 hschur
  have hQs : Qᵀ = Q := (by simpa [conjTranspose_eq_transpose_of_trivial] using hQ.1 :
    Q.IsSymm)
  have hRs : Rᵀ = R := (by simpa [conjTranspose_eq_transpose_of_trivial] using hR.1 :
    R.IsSymm)
  have hShs : Shᵀ = Sh := (by simpa [conjTranspose_eq_transpose_of_trivial] using hSh.1.1.1 :
    Sh.IsSymm)
  have hVs : Vᵀ = V := (by simpa [conjTranspose_eq_transpose_of_trivial] using hV.1 :
    V.IsSymm)
  -- the gain identities
  have hSg : (C * Sh * Cᵀ + V).PosDef := by
    have := lqr_psd_conj hSh.1.1 Cᵀ
    rw [transpose_transpose] at this
    rw [add_comm]; exact hV.add_posSemidef this
  have hMS : M * (C * Sh * Cᵀ + V) = Sh * Cᵀ := by
    change Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * (C * Sh * Cᵀ + V) = _
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hSg.isUnit)]
  have hSgs : (C * Sh * Cᵀ + V)ᵀ = C * Sh * Cᵀ + V := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hShs, hVs,
      Matrix.mul_assoc]
  have hSgM : (C * Sh * Cᵀ + V) * Mᵀ = C * Sh := by
    have := congrArg transpose hMS
    rwa [transpose_mul, hSgs, transpose_mul, transpose_transpose, hShs] at this
  have hW1 : M * C * Sh = M * (C * Sh * Cᵀ + V) * Mᵀ := by
    rw [Matrix.mul_assoc M (C * Sh * Cᵀ + V), hSgM, Matrix.mul_assoc]
  have hW2 : Sh * Cᵀ * Mᵀ = M * (C * Sh * Cᵀ + V) * Mᵀ := by rw [← hMS]
  have hare : Sh = A * Shf * Aᵀ + W := by
    have h := hSh.1.2
    simp only [kfRic] at h
    conv_lhs => rw [h]
    change _ = A * (Sh - Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * C * Sh) * Aᵀ + W
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  -- the stationary covariance `diag(Ξ_x̂, Σ̂_f)`
  let Ξs : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks X 0 0 Shf
  have hst : Ξs = fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A) * Ξs *
      (fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A))ᵀ +
      fromBlocks (M * C) M (1 - M * C) (-M) * fromBlocks W 0 0 V *
      (fromBlocks (M * C) M (1 - M * C) (-M))ᵀ := by
    simp only [Ξs, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero]
    rw [fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc X = (A + B * K) * X * (A + B * K)ᵀ + M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hWt']; exact hX'
        _ = (A + B * K) * X * (A + B * K)ᵀ + (M * C * (A * Shf * Aᵀ + W) * (M * C)ᵀ +
            M * V * Mᵀ) := by
            rw [← hare]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
              Matrix.transpose_mul]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul]
            abel
    · symm
      calc M * C * A * Shf * ((1 - M * C) * A)ᵀ + (M * C * W * (1 - M * C)ᵀ + M * V * (-M)ᵀ)
          = M * C * (A * Shf * Aᵀ + W) * (1 - M * C)ᵀ - M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.transpose_neg, Matrix.mul_neg]
            abel
        _ = M * C * Sh - M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
              Matrix.mul_one]
            abel
        _ = 0 := by rw [hW1, sub_self]
    · symm
      calc (1 - M * C) * A * Shf * (M * C * A)ᵀ + ((1 - M * C) * W * (M * C)ᵀ + -M * V * Mᵀ)
          = (1 - M * C) * (A * Shf * Aᵀ + W) * (M * C)ᵀ - M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.neg_mul]
            abel
        _ = Sh * Cᵀ * Mᵀ - M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.one_mul]
            abel
        _ = 0 := by rw [hW2, sub_self]
    · symm
      calc (1 - M * C) * A * Shf * ((1 - M * C) * A)ᵀ +
            ((1 - M * C) * W * (1 - M * C)ᵀ + -M * V * (-M)ᵀ)
          = (1 - M * C) * (A * Shf * Aᵀ + W) * (1 - M * C)ᵀ + M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]
            abel
        _ = Sh - M * C * Sh - Sh * Cᵀ * Mᵀ + M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
              Matrix.mul_one, Matrix.one_mul]
            abel
        _ = Shf := by rw [hW2]; change _ = Sh - M * C * Sh; abel
  -- move to `Fin (n + n)` and read off the cost
  have hst' := congrArg (reindex finSumFinEquiv finSumFinEquiv) hst
  simp only [reindex_apply,
    Matrix.submatrix_add] at hst'
  obtain ⟨hJ1, hJ2⟩ := hJ hQs hRs (reindex finSumFinEquiv finSumFinEquiv Ξs) (by
    simp only [reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    exact hst')
  have htrace : trace (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Q + Kᵀ * R * K) Q Q Q) *
      reindex finSumFinEquiv finSumFinEquiv Ξs) = Jav := by
    rw [reindex_apply, reindex_apply, Matrix.submatrix_mul_equiv, ← reindex_apply, trace_reindex']
    simp only [Ξs, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, trace_fromBlocks']
    exact htr'
  refine ⟨hu2, ?_, ?_⟩
  · rw [hJ1, htrace]
  · rw [← htrace]; exact hJ2

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): a two-sided Cesàro average: `a_j → α` and `b_t → β` give
`(1/N) ∑_{t<N} a_{N-1-t} b_t → αβ`. -/
lemma tendsto_cesaro_rev {a b : ℕ → ℝ} {α β : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a (N - 1 - t) * b t) atTop
      (𝓝 (α * β)) := by
  obtain ⟨Bd, hBd⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto b hb)
  have hBd' : ∀ t, |b t| ≤ Bd := fun t => hBd _ ⟨t, rfl⟩
  have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, α * b t) atTop
      (𝓝 (α * β)) := by
    have := hb.cesaro.const_mul α
    refine this.congr fun N => ?_
    rw [← Finset.mul_sum]; ring
  have hc : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |a j - α|) atTop (𝓝 0) := by
    have : Tendsto (fun j => |a j - α|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j => a j - α) atTop (𝓝 0) := by
        simpa using ha.sub_const α
      have := (continuous_abs.tendsto (0 : ℝ)).comp h0
      simpa [Function.comp_def] using this
    exact this.cesaro
  have h2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (a (N - 1 - t) - α) * b t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (by simpa using hc.const_mul Bd)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * |∑ t ∈ Finset.range N, (a (N - 1 - t) - α) * b t|
        ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, |a (N - 1 - t) - α| * Bd := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBd' t) (abs_nonneg _)
      _ = Bd * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |a j - α|) := by
          rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => |a j - α|) N]; ring
  have := h2.add h1
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): the two-sided Cesàro average of `Tr(Γ_{N-1-t} Σ_t)`. -/
lemma tendsto_cesaro_rev_trace {k : ℕ} {Γ Sg : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {Γl Sgl : Matrix (Fin k) (Fin k) ℝ} (hΓ : Tendsto Γ atTop (𝓝 Γl))
    (hSg : Tendsto Sg atTop (𝓝 Sgl)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, trace (Γ (N - 1 - t) * Sg t)) atTop
      (𝓝 (trace (Γl * Sgl))) := by
  have hent : ∀ i j, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, Γ (N - 1 - t) i j * Sg t j i) atTop (𝓝 (Γl i j * Sgl j i)) :=
    fun i j => tendsto_cesaro_rev (a := fun s => Γ s i j) (b := fun s => Sg s j i)
      (((continuous_id.matrix_elem i j).tendsto Γl).comp hΓ)
      (((continuous_id.matrix_elem j i).tendsto Sgl).comp hSg)
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hent i j
  have he : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, trace (Γ (N - 1 - t) * Sg t) =
      ∑ i, ∑ j, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, Γ (N - 1 - t) i j * Sg t j i := by
    intro N
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hl : trace (Γl * Sgl) = ∑ i, ∑ j, Γl i j * Sgl j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hl]
  exact h.congr fun N => (he N).symm

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): the predicted covariances are the iterates of `Ric_f`. -/
lemma kfPredCov_eq_iterate {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    kfPredCov A C W V S₀ t = (kfRic A C W V)^[t] S₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [kfPredCov, kfRic, kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): `Tr(HHᵀP) ≥ 0` for `P ⪰ 0`. -/
lemma trace_mul_transpose_mul_nonneg {ι : Type*} [Fintype ι] (H : Matrix (Fin n) ι ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) : 0 ≤ trace (H * Hᵀ * P) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (hP.conjTranspose_mul_mul_same H).trace_nonneg

omit [MeasureSpace Ω] in
lemma qf_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (d : Fin k → ℝ) : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
  simpa using hM.dotProduct_mulVec_nonneg d

/-- `l26:thm:average` Under l26:pro:closedloop's hypotheses, with `P`, `K`, `S = R + BᵀPB`, `Σ̂`,
`M`,
`Σ̂_f` as in l26:pro:perstep and `J_av` the average cost of l23:def:average over admissible policies
`u(t) = π_t(Y_t)`, `t ≥ 0`: (i) every admissible policy has `J_av ≥ Tr(WP) + Tr(KᵀSKΣ̂_f)`; (ii) the
stationary LQG controller, from any `x̂(0 ∣ -1)` and any prior, has `J_av = Tr(WP) + Tr(KᵀSKΣ̂_f)`
and its running average converges; (iii) `J⋆_av = Tr(WP) + Tr(KᵀSKΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)`,
independent of the prior, and the optimal controller depends on neither `μ₀` nor `Σ₀`.
DECISION: admissible on the infinite horizon is `∀ N, IsLQGAdmissible …`; the stationary
controller is `IsStationaryLQGInput` (stated also to be admissible); `J⋆_av` is the `sInf` of
`avgCost` over admissible policies; "independent of the prior" and "depends on neither" are the
form of the statement (the value, `K` and `M` do not involve `μ₀`, `Σ₀`, which are arguments). -/
private theorem lqg_average_cost_optimal [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (CQ G : Matrix (Fin n) (Fin n) ℝ) (_hQC : Q = CQᵀ * CQ) (_hWG : W = G * Gᵀ)
    (_hAB : IsStabilizableDT A B) (_hACQ : IsDetectableDT A CQ) (_hAC : IsDetectableDT A C)
    (_hAG : IsStabilizableDT A G)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    let Jav : ℝ := trace (W * P) + trace (Kᵀ * S * K * Shf)
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      (Jav : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav)) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = (Jav : EReal) ∧
    Jav = trace (P * Wt) + trace (Q * Shf) := by
  have average_i : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
      (hQ : Q.PosSemidef) (hR : R.PosDef) (V : Matrix (Fin p) (Fin p) ℝ)
      (CQ G : Matrix (Fin n) (Fin n) ℝ) (hQC : Q = CQᵀ * CQ) (hAB : IsStabilizableDT A B)
      (hACQ : IsDetectableDT A CQ) (hAC : IsDetectableDT A C) (hAG : IsStabilizableDT A G)
      (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
      (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C (G * Gᵀ) V Sh)
      (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
      (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (hadm : ∀ N, IsLQGAdmissible A B C N x₀ w v u),
      ((trace (G * Gᵀ * P) + trace ((lqrGain A B R P)ᵀ * (R + Bᵀ * P * B) * lqrGain A B R P *
        (Sh - kfGain C V Sh * C * Sh)) : ℝ) : EReal) ≤
        avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    intro p A B C Q R hQ hR V CQ G hQC hAB hACQ hAC hAG P hP Sh hSh μ₀ S₀ x₀ w v hgm u hadm
    -- the regulator iterates `P⁽ʲ⁾ → P`
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j => (riccatiStep A B Q R)^[j] 0
    obtain ⟨-, -, -, -, P0, hP0, hP0psd, -, -, -, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
    have hPP : P = P0 :=
      (ihlqr_stabilizing_solution A B Q R CQ hR hQC hAB hACQ P0 hP0).2.2.1 P hP
    rw [← hPP] at hP0 hP0psd
    have hPlim : Tendsto Pit atTop (𝓝 P) := hP0
    have hSdet : (R + Bᵀ * P * B).det ≠ 0 :=
      (hR.add_posSemidef (lqr_psd_conj hP0psd B)).det_pos.ne'
    let Γf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X =>
      (lqrGain A B R X)ᵀ * (R + Bᵀ * X * B) * lqrGain A B R X
    have hΓ : Tendsto (fun j => Γf (Pit j)) atTop (𝓝 (Γf P)) := by
      have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => R + Bᵀ * X * B) :=
        continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const)
      have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (R + Bᵀ * X * B)⁻¹) P :=
        (continuousAt_matrix_inv _
          (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSdet)).comp
          h2.continuousAt
      have hg : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
          -(q.2 * Bᵀ * q.1 * A)) :=
        (((continuous_snd.matrix_mul continuous_const).matrix_mul continuous_fst).matrix_mul
          continuous_const).neg
      have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
          (-(q.2 * Bᵀ * q.1 * A))ᵀ * (R + Bᵀ * q.1 * B) * -(q.2 * Bᵀ * q.1 * A)) :=
        (hg.matrix_transpose.matrix_mul (continuous_const.add
          ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const))).matrix_mul hg
      exact (hF.continuousAt.comp (x := P) (continuousAt_id.prodMk hinv)).tendsto.comp hPlim
    -- the filter covariances `Σ(t ∣ t) → Σ̂_f` (Theorem l25:thm:steady)
    obtain ⟨-, Sh', -, -, -, -, -, hU, -, hconv⟩ := kalman_steady_state A C G V hgm.1 hAC hAG
    have hSS : Sh = Sh' := hU Sh hSh
    rw [← hSS] at hconv
    have hSp : Tendsto (kfPredCov A C (G * Gᵀ) V S₀) atTop (𝓝 Sh) :=
      (hconv S₀ hgm.2.2.2.1.2.1).congr fun t => (kfPredCov_eq_iterate A C _ V S₀ t).symm
    have hVdet : (C * Sh * Cᵀ + V).det ≠ 0 := by
      have := hgm.1.add_posSemidef (lqr_psd_conj hSh.1.1 Cᵀ)
      rw [transpose_transpose, add_comm] at this
      exact this.det_pos.ne'
    have hSf : Tendsto (kfFiltCov A C (G * Gᵀ) V S₀) atTop
        (𝓝 (Sh - kfGain C V Sh * C * Sh)) := by
      have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => C * X * Cᵀ + V) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
          continuous_const
      have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (C * X * Cᵀ + V)⁻¹) Sh :=
        (continuousAt_matrix_inv _
          (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hVdet)).comp
          h2.continuousAt
      have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
          q.1 - q.1 * Cᵀ * q.2 * C * q.1) :=
        continuous_fst.sub ((((continuous_fst.matrix_mul continuous_const).matrix_mul
          continuous_snd).matrix_mul continuous_const).matrix_mul continuous_fst)
      exact (hF.continuousAt.comp (x := Sh) (continuousAt_id.prodMk hinv)).tendsto.comp hSp
    -- the two Cesàro limits
    have hc1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j))
        atTop (𝓝 (trace (G * Gᵀ * P))) :=
      ((((continuous_const.matrix_mul continuous_id).matrix_trace).tendsto P).comp hPlim).cesaro
    have hc2 := tendsto_cesaro_rev_trace hΓ hSf
    -- Theorem l26:thm:three at each horizon, `Q_f = 0`, the nonnegative terms dropped
    have key : ∀ a x c e i : ℝ, a = x + c + e + i → 0 ≤ x → 0 ≤ i → c + e ≤ a := by
      intros; linarith
    have hle : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j) +
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          trace (Γf (Pit (N - 1 - t)) * kfFiltCov A C (G * Gᵀ) V S₀ t) ≤
        (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
      intro N
      have hPN : ∀ t ≤ N,
          riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N t = Pit (N - t) :=
        fun t ht => riccatiSeq_const_eq_iterate A B Q 0 R N (N - t) t (by omega)
      have hPpsd : ∀ t ≤ N,
          (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N t).PosSemidef :=
        riccatiSeq_posSemidef (fun _ => hQ) (fun _ => hR) PosSemidef.zero
      have h1 := (lqg_cost_three_terms A B C Q 0 R hQ PosSemidef.zero hR N (G * Gᵀ) V μ₀ S₀ x₀ w v
        hgm).1 u
        (hadm N)
      dsimp only at h1
      have hcost : stochCost Q R 0 0 N (stochTraj A B 0 x₀ w u) u = ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
        simp only [stochCost, lqrCost, zero_mulVec, dotProduct_zero, add_zero, Finset.range_eq_Ico]
      rw [hcost] at h1
      set Pq := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N with hPq
      have e1 : ∑ t ∈ Finset.Icc 1 N, trace (G * Gᵀ * Pq t) =
          ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j) := by
        refine (Finset.sum_nbij' (fun j => N - j) (fun t => N - t) ?_ ?_ ?_ ?_ ?_).symm
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
        · intro j hj; simp only [Finset.mem_range] at *; omega
        · intro j hj; simp only [Finset.mem_Icc] at *; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          rw [hPN _ (by omega), Nat.sub_sub_self (by omega)]
      have e2 : ∑ t ∈ Finset.range N, trace ((lqrGain A B R (Pq (t + 1)))ᵀ *
          (R + Bᵀ * Pq (t + 1) * B) * lqrGain A B R (Pq (t + 1)) * kfFiltCov A C (G * Gᵀ) V S₀ t) =
          ∑ t ∈ Finset.range N, trace (Γf (Pit (N - 1 - t)) * kfFiltCov A C (G * Gᵀ) V S₀ t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_range] at ht
        rw [hPN (t + 1) (by omega), show N - (t + 1) = N - 1 - t by omega]
      have hX : 0 ≤ trace ((S₀ + vecMulVec μ₀ μ₀) * Pq 0) := by
        obtain ⟨-, -, k, G₀, w₀, hG₀, -, -⟩ := hgm.2.2.2.1
        rw [← hG₀, Matrix.add_mul, trace_add]
        refine add_nonneg (trace_mul_transpose_mul_nonneg G₀ (hPpsd 0 (Nat.zero_le _))) ?_
        have hvv : vecMulVec μ₀ μ₀ = replicateCol Unit μ₀ * (replicateCol Unit μ₀)ᵀ := by
          rw [vecMulVec_eq Unit]; simp
        rw [hvv]
        exact trace_mul_transpose_mul_nonneg _ (hPpsd 0 (Nat.zero_le _))
      have hI : ∀ t < N, (R + Bᵀ * Pq (t + 1) * B).PosSemidef := fun t ht =>
        hR.posSemidef.add (lqr_psd_conj (hPpsd _ (by omega)) B)
      rw [e1, e2] at h1
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [h1]
      refine le_add_of_le_of_nonneg (by linarith) (integral_nonneg fun ω => ?_)
      exact Finset.sum_nonneg fun t ht => qf_nonneg (hI t (Finset.mem_range.1 ht)) _
    unfold avgCost
    refine Eq.trans_le ?_ (limsup_le_limsup (Eventually.of_forall fun N =>
      EReal.coe_le_coe_iff.2 (hle N)))
    exact (((continuous_coe_real_ereal.tendsto _).comp (hc1.add hc2)).limsup_eq).symm
  intro K S M Shf Wt Jav
  obtain ⟨hii, hiv⟩ := average_ii A B C Q R _hQ _hR W V G _hWG P _hP Sh _hSh μ₀ S₀ x₀ w v _hgm
  have hst : ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav) := fun ξ u hu => by
    obtain ⟨h2, h1, h3⟩ := hii ξ u hu
    exact ⟨stationary_admissible A B C K M ξ x₀ w v u hu h2, h1, h3⟩
  have hi : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      (Jav : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    subst _hWG
    exact average_i A B C Q R _hQ _hR V CQ G _hQC _hAB _hACQ _hAC _hAG P _hP Sh _hSh μ₀ S₀ x₀ w v
      _hgm
  refine ⟨hi, hst, le_antisymm ?_ (le_sInf ?_), hiv⟩
  · obtain ⟨u, hu⟩ := exists_stationary_input A B C K M 0 x₀ w v
    obtain ⟨hadm, hJ, -⟩ := hst 0 u hu
    exact sInf_le ⟨u, hadm, hJ.symm⟩
  · rintro _ ⟨u, hadm, rfl⟩
    exact hi u hadm

/-- Helper (l26:pro:placement (ii)): for a single-input controllable, single-output observable
`(A, B, C)`, a characteristic polynomial determines the state-feedback gain and the observer
gain. -/
lemma placement_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (L : Matrix (Fin n) (Fin 1) ℝ)
    (hc : (controllabilityMatrix A B).rank = n) (ho : (observabilityMatrix A C).rank = n) :
    (∀ K' : Matrix (Fin 1) (Fin n) ℝ, (A + B * K').charpoly = (A + B * K).charpoly → K' = K) ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * C).charpoly = (A - L * C).charpoly → L' = L := by
  refine ⟨fun K' hK' => ?_, fun L' hL' => ?_⟩
  · obtain ⟨-, -, hu⟩ := ackermann A B ((rank_ctrb_eq_iff_controllable A B).1 hc)
      (A + B * K).charpoly (charpoly_monic _) (charpoly_natDegree_eq_dim _ |>.trans (by simp))
    exact (hu K' hK').trans (hu K rfl).symm
  · obtain ⟨-, hu⟩ := observer_ackermann A C (fun T hT => (observableOn_iff_rank A C hT).2 ho)
      (A - L * C).charpoly (charpoly_monic _) (charpoly_natDegree_eq_dim _ |>.trans (by simp))
    exact (hu L' hL').trans (hu L rfl).symm

/-- `l26:pro:placement` The stationary LQG controller is the current-observer-based controller of
l18:def:dt(ii) with feedback gain `K` and `M` in place of the observer gain, and its closed loop has
error matrix `(I - MC)A`. If `m = p = 1`, `(A, B)` controllable and `(A, C)` observable, then `K` is
the unique gain placing the eigenvalues of `A + BK` where the LQG regulator puts them, and `L = AM`
the unique gain placing those of `A - LC` where the LQG filter puts them.
DECISION: "is the current-observer-based controller" is: along the closed loop,
`x̂(t+1 ∣ t+1) = x̄(t+1) + M(y(t+1) - Cx̄(t+1))`, `x̄(t+1) = Ax̂(t ∣ t) + Bu(t)`,
`u(t) = Kx̂(t ∣ t)`;
the closed loop with error matrix `(I - MC)A` is l26:pro:closedloop (the exercise is not
formalized); "places the eigenvalues where … puts them, with multiplicity" is equality of
characteristic polynomials; controllable / observable are the discrete-time rank conditions; the
Ackermann sentence restates the uniqueness and is not formalized separately. -/
private theorem lqg_placement [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    (∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
      ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
        let y := gmOutput C (stochTraj A B 0 x₀ w u) v
        let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
          (fun j => y j ω) t
        let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
        ∀ t ω, u t ω = K *ᵥ xf t ω ∧
          xf (t + 1) ω = (A *ᵥ xf t ω + B *ᵥ u t ω) +
            M *ᵥ (y (t + 1) ω - C *ᵥ (A *ᵥ xf t ω + B *ᵥ u t ω))) ∧
    (m = 1 → p = 1 → (controllabilityMatrix A B).rank = n → (observabilityMatrix A C).rank = n →
      (∀ K' : Matrix (Fin m) (Fin n) ℝ, (A + B * K').charpoly = (A + B * K).charpoly → K' = K) ∧
      ∀ L' : Matrix (Fin n) (Fin p) ℝ, (A - L' * C).charpoly = (A - A * M * C).charpoly →
        L' = A * M) := by
  intro K M
  refine ⟨?_, ?_⟩
  · intro μ₀ S₀ x₀ w v _hgm ξ u hu y xh xf t ω
    refine ⟨hu t ω, ?_⟩
    have hx : xh (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω := by
      simp only [xh, xf, observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    change xh (t + 1) ω + M *ᵥ (y (t + 1) ω - C *ᵥ xh (t + 1) ω) = _
    rw [hx]
  · intro hm hp hr ho
    subst hm hp
    exact placement_unique A B C K (A * M) hr ho

end S41

/-! ## From `LinearSystemsBook/Ch26.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l26:def:problem` For the Gauss–Markov model of l25:def:model on `{0, …, N}`, a policy is a
sequence of Borel control laws `u(t) = π_t(Y_t)`, `Y_t = (y(0), …, y(t))`, admissible if each
`u(t)` has finite second moments; for `Q, Q_f ≥ 0`, `R > 0` the expected cost is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_fx(N)]`, and `J⋆_LQG` is its minimum over
admissible policies.
DECISION: the model is `IsGaussMarkov` (Ch. 25); admissibility is the `IsLQGAdmissible`
(stated: its unfolding); `J` is Ch. 23's `stochCost`, `J⋆_LQG` Ch. 23's `lqsMinCost` over
`IsLQGAdmissible` (a real `sInf`; "the admissible policy that minimizes" is a name, existence is
l26:thm:separation). -/
private theorem problem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin
    n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u ↔
      ∃ π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
        ∀ t < N, HasFiniteSecondMoments (u t) ∧
          ∀ ω, u t ω = π t (fun j => C *ᵥ stochTraj A B 0 x₀ w u j ω + v j ω)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      sInf {J | ∃ u, IsLQGAdmissible A B C N x₀ w v u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
  LinearSystems.lqgProblem_spec A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- `l26:lem:feedback` (part: errors) Run the Kalman filter with the inputs actually applied. For
every `t`: `x̃(t ∣ t) = (I - M_tC)x̃(t ∣ t-1) - M_tv(t)`, `x̃(t+1 ∣ t) = Ax̃(t ∣ t) + w(t)`,
`e(t) = Cx̃(t ∣ t-1) + v(t)`, `x̃(0 ∣ -1) = x(0) - μ₀`; these are the same functions of the noises
as with `u ≡ 0`, whatever the policy; and the filter's covariances and matrices involve only
`(A, C, W, V, Σ₀)`.
DECISION: the identities hold for every sample `ω` (the filter is run pathwise, `lqgPred`,
`lqgFilt`); "for every `t`" is `t ≤ N` (`t < N` for `x̃(t+1 ∣ t)`); "same functions as with
`u ≡ 0`" is equality with the errors and innovations of the zero input; "involve only
`(A, C, W, V, Σ₀)`" is: the covariance component of Ch. 25's `kfPred` along the loop is
`kfPredCov A C W V Σ₀` and the matrices are `kfGain C V (kfPredCov … t)`. -/
private theorem feedback_errors [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (kfPredCov A C W V S₀ t)
    let err : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    let errf : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u' t ω
    let inn : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin p → ℝ := fun u' t ω =>
      gmOutput C (stochTraj A B 0 x₀ w u') v t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    (∀ t ≤ N, ∀ ω, errf u t ω = (1 - M t * C) *ᵥ err u t ω - M t *ᵥ v t ω) ∧
    (∀ t < N, ∀ ω, err u (t + 1) ω = A *ᵥ errf u t ω + w t ω) ∧
    (∀ t ≤ N, ∀ ω, inn u t ω = C *ᵥ err u t ω + v t ω) ∧
    (∀ ω, err u 0 ω = x₀ ω - μ₀) ∧
    (∀ t ≤ N, ∀ ω, err u t ω = err (fun _ _ => 0) t ω ∧ errf u t ω = errf (fun _ _ => 0) t ω ∧
      inn u t ω = inn (fun _ _ => 0) t ω) ∧
    (∀ t ω, (kfPred A B C W V (fun j => u j ω) μ₀ S₀
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).2 = kfPredCov A C W V S₀ t) :=
  LinearSystems.lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:lem:feedback` (part: information) `x̂(t ∣ t-1)` is a function of `Y_{t-1}`, `x̂(t ∣ t)` is
a function of `Y_t`, and `Y_t` and `(e(0), …, e(t))` are functions of each other.
DECISION: "a function of" is a Borel measurable function, with pointwise equality for every
sample; records are functions `Fin k → ℝᵖ`; `t ≤ N`. -/
private theorem feedback_information [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    ∀ t ≤ N,
      (∃ f : (Fin t → Fin p → ℝ) → Fin n → ℝ, Measurable f ∧
        ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω = f (fun j => y j ω)) ∧
      (∃ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g ∧
        ∀ ω, lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = g (fun j => y j ω)) ∧
      (∃ h : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable h ∧
        ∀ ω, (fun j : Fin (t + 1) => e j ω) = h (fun j => y j ω)) ∧
      (∃ k : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable k ∧
        ∀ ω, (fun j : Fin (t + 1) => y j ω) = k (fun j => e j ω)) :=
  LinearSystems.lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:lem:feedback` (part: distributions) (iii) `e(0), e(1), …` are independent,
`e(t) ~ 𝒩(0, Σ_e(t))`, `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`, and `e(t+1)` is independent of `Y_t`;
(iv) `x̃(t ∣ t) ~ 𝒩(0, Σ(t ∣ t))` and `x̃(t+1 ∣ t) ~ 𝒩(0, Σ(t+1 ∣ t))` are independent of `Y_t`;
(v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`, `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`, with error covariances
`Σ(t ∣ t)`, `Σ(t+1 ∣ t)`, the same for every admissible policy.
DECISION: on the horizon, `e(0), …, e(N)` (`Fin (N + 1)`), `t ≤ N` and `t < N` for the
`t + 1` quantities; conditional expectations are Ch. 25's `condEst` (a.e. equality), the error
covariances its `condErrCov`; "the same for every policy" is that they equal the policy-free
`kfFiltCov`, `kfPredCov`. -/
private theorem feedback_distributions [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ xp t ω
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    iIndepFun (fun t : Fin (N + 1) => e t) ∧
    (∀ t ≤ N, IsGaussianVec (e t) 0 (C * kfPredCov A C W V S₀ t * Cᵀ + V)) ∧
    (∀ t < N, IndepFun (e (t + 1)) (Y t)) ∧
    (∀ t ≤ N, HasLaw (fun ω => x t ω - xf t ω) (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t))
        volume ∧
      IndepFun (fun ω => x t ω - xf t ω) (Y t)) ∧
    (∀ t < N, HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
        (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t)) ∧
    (∀ t ≤ N, xf t =ᵐ[volume] condEst x y t (t + 1) ∧
      condErrCov x y t (t + 1) = kfFiltCov A C W V S₀ t) ∧
    (∀ t < N, xp (t + 1) =ᵐ[volume] condEst x y (t + 1) (t + 1) ∧
      condErrCov x y (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1)) :=
  LinearSystems.lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:pro:cost` Under any admissible policy, for `t = 0, …, N`,
`E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))`, likewise with `Q_f`; consequently
`J = E[∑_{t<N} (x̂(t ∣ t)ᵀQx̂(t ∣ t) + u(t)ᵀRu(t)) + x̂(N ∣ N)ᵀQ_fx̂(N ∣ N)]
  + ∑_{t<N} Tr(QΣ(t ∣ t)) + Tr(Q_fΣ(N ∣ N))`.
DECISION: under the weights of l26:def:problem. -/
private theorem cost [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sf := kfFiltCov A C W V S₀
    (∀ t ≤ N, ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) + trace (Q * Sf t)) ∧
    (∀ t ≤ N,
      ∫ ω, x t ω ⬝ᵥ (Qf *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Qf *ᵥ xf t ω)) + trace (Qf * Sf t)) ∧
    stochCost Q R Qf 0 N x u =
      (∫ ω, ((∑ t ∈ Finset.range N, (xf t ω ⬝ᵥ (Q *ᵥ xf t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))) +
      (∑ t ∈ Finset.range N, trace (Q * Sf t)) + trace (Qf * Sf N) :=
  LinearSystems.lqg_cost_decomposition A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:pro:estimate` Under any admissible policy, `x̂(0 ∣ 0) = μ₀ + ε(0)` and
`x̂(t+1 ∣ t+1) = Ax̂(t ∣ t) + Bu(t) + ε(t+1)`, `ε(t) = M_te(t)`. The `ε(t)` are independent,
`ε(t) ~ 𝒩(0, W̃_t)`, `W̃_t = M_tΣ_e(t)M_tᵀ = Σ(t ∣ t-1) - Σ(t ∣ t) ≥ 0`, and `ε(t+1)` is independent
of `Y_t`, hence of `x̂(j ∣ j)` and `u(j)` for all `j ≤ t`.
DECISION: on the horizon (`ε(0), …, ε(N)`; `t < N` for `t + 1`); the identities hold for every
sample. -/
private theorem estimate [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Se : ℕ → Matrix (Fin p) (Fin p) ℝ := fun t => C * Sp t * Cᵀ + V
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * Se t * (M t)ᵀ
    let ε : ℕ → Ω → Fin n → ℝ := fun t ω => M t *ᵥ (y t ω - C *ᵥ xp t ω)
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    (∀ ω, xf 0 ω = μ₀ + ε 0 ω) ∧
    (∀ t < N, ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + ε (t + 1) ω) ∧
    iIndepFun (fun t : Fin (N + 1) => ε t) ∧
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume ∧
      Wt t = Sp t - kfFiltCov A C W V S₀ t ∧
      (Wt t).PosSemidef) ∧
    (∀ t < N, IndepFun (ε (t + 1)) (Y t) ∧
      ∀ j ≤ t, IndepFun (ε (t + 1)) (xf j) ∧ IndepFun (ε (t + 1)) (u j)) :=
  LinearSystems.lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:def:value` `𝒱_N(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ(N ∣ N))` and, for `t = N-1, …, 0`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ(t ∣ t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))])`.
DECISION: the `lqgEstValue` (stated: its unfolding), with the filtered covariances `Σ_f`
and the corrections `ε` as arguments (l26:thm:dp instantiates them). -/
private theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) :
    (∀ z, lqgEstValue A B Q R Qf Sf ε N N z = z ⬝ᵥ (Qf *ᵥ z) + trace (Qf * Sf N)) ∧
    ∀ t < N, ∀ z, lqgEstValue A B Q R Qf Sf ε N t z =
      z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) +
        ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
          ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω)) :=
  LinearSystems.lqgEstValue_spec A B Q Qf R Sf ε N

/-- `l26:thm:dp` With `P_t`, `K_t`, `S_t = R + BᵀP_{t+1}B` of l20:thm:riccati,
`γ_N = Tr(Q_fΣ(N ∣ N))`,
`γ_t = γ_{t+1} + Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1})`: (i) `𝒱_t(ẑ) = ẑᵀP_tẑ + γ_t`, `t ≤ N`, and the
infimum is attained uniquely at `v = K_tẑ`; (ii) every admissible policy has
`J = E[𝒱_0(x̂(0 ∣ 0))] + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, with
`E[𝒱_0(x̂(0 ∣ 0))] = Tr(P_0X̂_0) + γ_0`, `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0`.
DECISION: `𝒱` is `lqgEstValue` with `Σ_f = kfFiltCov …` and corrections `ε` that are any random
vectors with `ε(t) ~ 𝒩(0, W̃_t)`, `t ≤ N` (only their laws enter); `γ_t` is written in closed form
`Tr(Q_fΣ(N ∣ N)) + ∑_{t ≤ j < N} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))` (the recursion's solution).
-/
private theorem dp [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let 𝒱 := lqgEstValue A B Q R Qf Sf ε N
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v' =>
      v' ⬝ᵥ (R *ᵥ v') + ∫ ω, 𝒱 (t + 1) (A *ᵥ z + B *ᵥ v' + ε (t + 1) ω)
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume) →
    (∀ t ≤ N, ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t) ∧
    (∀ t < N, ∀ z, G t z (K t *ᵥ z) = ⨅ v', G t z v' ∧
      ∀ v', G t z v' = ⨅ v'', G t z v'' → v' = K t *ᵥ z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        (∫ ω, 𝒱 0 (xf 0 ω)) +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω)) ∧
      (∫ ω, 𝒱 0 (xf 0 ω)) = trace (P 0 * secondMomentMat (xf 0)) + γ 0 ∧
      secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0) :=
  LinearSystems.lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm ε

/-- `l26:thm:separation` (i) `u(t) = K_tx̂(t ∣ t)` is optimal, and every optimal admissible policy
has `u(t) = K_tx̂(t ∣ t)` a.s. for each `t`; (ii)
`J⋆_LQG = Tr(P_0X̂_0) + γ_0 = μ₀ᵀP_0μ₀ + Tr(P_0W̃_0)
+ Tr(Q_fΣ(N ∣ N)) + ∑_{t<N} (Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1}))`; (iii) the gains come from the
backward Riccati recursion of `(A, B, Q, R, Q_f)` and the filter matrices from the forward one of
`(A, C, W, V, Σ₀)`; (iv) the optimal controller is `x̂(t ∣ t) = (I - M_tC)x̂(t ∣ t-1) + M_ty(t)`,
`u(t) = K_tx̂(t ∣ t)`, `x̂(t+1 ∣ t) = (A + BK_t)x̂(t ∣ t)` from `x̂(0 ∣ -1) = μ₀`, with direct
feedthrough `K_tM_t` from `y(t)` to `u(t)`.
DECISION: "the policy" is every input process with `u(t) = K_tx̂(t ∣ t)` for `t < N` along its own
closed loop (one exists, stated); "optimal" is admissible with `J = J⋆_LQG`; `X̂_0` is
`μ₀μ₀ᵀ + W̃_0` (l26:thm:dp); (iii) is stated as the defining equalities of `K_t` and `M_t` (their
data are visible in the statement; "completed before any output is observed" is that neither
depends on `y`); in (iv) the feedthrough is `u(t) = K_t(I - M_tC)x̂(t ∣ t-1) + K_tM_ty(t)`. -/
private theorem separation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n)
    ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v)
    let IsLQGCtrl : (ℕ → Ω → Fin m → ℝ) → Prop := fun u =>
      ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω
    (∃ u, IsLQGCtrl u) ∧
    (∀ u, IsLQGCtrl u → IsLQGAdmissible A B C N x₀ w v u ∧
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u, IsLQGAdmissible A B C N x₀ w v u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) ∧
    Jstar = trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 ∧
    trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 =
      μ₀ ⬝ᵥ (P 0 *ᵥ μ₀) + trace (P 0 * Wt 0) + trace (Qf * Sf N) +
        ∑ t ∈ Finset.range N, (trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1))) ∧
    (∀ t, K t = lqrGain A B R
        (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1)) ∧
      M t = kfGain C V (kfPredCov A C W V S₀ t)) ∧
    (∀ u, IsLQGCtrl u →
      let y := gmOutput C (stochTraj A B 0 x₀ w u) v
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      (∀ ω, xp 0 ω = μ₀) ∧
      ∀ t < N, ∀ ω, xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω ∧
        u t ω = K t *ᵥ xf t ω ∧ xp (t + 1) ω = (A + B * K t) *ᵥ xf t ω ∧
        u t ω = (K t * (1 - M t * C)) *ᵥ xp t ω + (K t * M t) *ᵥ y t ω) :=
  LinearSystems.lqg_separation A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- `l26:thm:three` With `c_0 = ∑_{t=1}^N Tr(WP_t)` and `X = Σ₀ + μ₀μ₀ᵀ`, every admissible policy
has
`J = Tr(XP_0) + c_0 + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))
  + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`; consequently
`J⋆_LQG = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t) + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))`. The first two terms are
the full-information optimum `J⋆` of l23:thm:solution, and `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t`.
DECISION: `J⋆` of l23:thm:solution is Ch. 23's `lqsMinCost` over `IsNonanticipativeInput 0 N x₀ w`
for the same `x₀`, `w`; the identity is for `t < N`; the under-braced names are not formalized. -/
private theorem three [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sf := kfFiltCov A C W V S₀
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let E : ℝ := ∑ t ∈ Finset.range N, trace ((K t)ᵀ * S t * K t * Sf t)
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        trace (X * P 0) + c₀ + E +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) = trace (X * P 0) + c₀ + E ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) = trace (X * P 0) + c₀ ∧
    ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t :=
  LinearSystems.lqg_cost_three_terms A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- `l26:pro:perstep` Let `P` solve the DARE for `(A, B, Q, R)` with `A_K = A + BK` Schur,
`K = -(R + BᵀPB)⁻¹BᵀPA`, `S = R + BᵀPB`; let `Σ̂` be the stabilizing solution of the filter ARE,
`Σ_e = CΣ̂Cᵀ + V`, `M = Σ̂CᵀΣ_e⁻¹`, `Σ̂_f = Σ̂ - MCΣ̂`, `W̃ = Σ̂ - Σ̂_f = MΣ_eMᵀ`; and let `Ξ` be
the
unique solution of `Ξ = A_KΞA_Kᵀ + W̃`. Then
`Tr((Q + KᵀRK)Ξ) + Tr(QΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f) = Tr(WP) + Tr(KᵀSKΣ̂_f)`.
DECISION: the weights and noise covariances of l26:def:problem (`Q ≥ 0`, `R > 0`, `W ≥ 0`, `V > 0`);
the DARE is Ch. 21's `IsDARESolution`, `K = lqrGain A B R P`; the filter ARE is Ch. 25's
`IsStabilizingFilterARE`, `M = kfGain C V Σ̂`; "`W̃ = MΣ_eMᵀ`" and "the unique solution" are stated
claims. -/
private theorem perstep {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (_hW : W.PosSemidef) (_hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsDARESolution A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let AK := A + B * K
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    Wt = M * (C * Sh * Cᵀ + V) * Mᵀ ∧
    (∃! Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt) ∧
    ∀ Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt →
      trace ((Q + Kᵀ * R * K) * Ξ) + trace (Q * Shf) = trace (P * Wt) + trace (Q * Shf) ∧
      trace (P * Wt) + trace (Q * Shf) = trace (W * P) + trace (Kᵀ * S * K * Shf) :=
  LinearSystems.lqg_stationary_perstep A B C Q R W V _hQ _hR _hW _hV P _hP _hPs Sh _hSh

omit [MeasureSpace Ω] in
/-- `l26:def:stationary` With `P` the stabilizing DARE solution, `K = -(R + BᵀPB)⁻¹BᵀPA`, and `Σ̂`
the stabilizing filter-ARE solution, `M = Σ̂CᵀΣ_e⁻¹`, the stationary LQG controller is
`x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t+1 ∣ t) = Ax̂(t ∣ t) + Bu(t)` from an arbitrary `x̂(0 ∣ -1)`; its closed loop is its
interconnection with the plant.
DECISION: the `IsStationaryLQGInput` (stated: it holds iff some controller-state sequence
from `ξ = x̂(0 ∣ -1)` obeys the three equations along the closed loop); the closed loop is a name.
-/
private theorem stationary_spec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsStabilizingDARESolution A B Q R P) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsStabilizingFilterARE A C W V Sh) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    IsStationaryLQGInput A B C K M ξ x₀ w v u ↔
      ∃ xh : ℕ → Ω → Fin n → ℝ, (∀ ω, xh 0 ω = ξ) ∧
        ∀ t ω, u t ω = K *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) ∧
          xh (t + 1) ω = A *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) + B *ᵥ u t ω :=
  LinearSystems.isStationaryLQGInput_spec A B C Q R W V P _hP Sh _hSh ξ x₀ w v u

/-- `l26:pro:closedloop` With `x̂_f(t) = x̂(t ∣ t)`, `x̃_f(t) = x(t) - x̂(t ∣ t)`:
`x = x̂_f + x̃_f`,
`u = Kx̂_f`, and
`(x̂_f, x̃_f)(t+1) = [A + BK, MCA; 0, (I - MC)A](x̂_f, x̃_f)(t) + G_cl(w(t), v(t+1))`,
`G_cl = [MC, M; I - MC, -M]`; the noise `(w(t), v(t+1))` has covariance `diag(W, V)`, is
independent of the closed-loop state at `t`, and independent across `t`. The closed-loop matrix
has spectrum `σ(A + BK) ∪ σ((I - MC)A) = σ(A + BK) ∪ σ(A - LC)`, `L = AM`, with multiplicity. If
`(A, B)` is stabilizable, `(A, C_Q)` detectable (`Q = C_QᵀC_Q`), `(A, C)` detectable and `(A, G)`
stabilizable (`W = GGᵀ`), the closed-loop matrix is Schur, and the closed-loop covariance converges,
from every initial condition and covariance, to the unique solution of the closed-loop Stein
equation.
DECISION: under l26:def:stationary's hypotheses and the model `IsGaussMarkov`; `x̂(t ∣ t)` is the
controller's correction of Ch. 25's `observerPred` with `L = AM`; block matrices are `fromBlocks`
on `Fin n ⊕ Fin n`, stacked vectors `Sum.elim`; "covariance `diag(W, V)`" is `cov w(t) = W`,
`cov v(t+1) = V`, cross-covariance `0`; "spectrum with multiplicity" is the factorization of the
characteristic polynomial; Schur and the covariance use the matrix moved to `Fin (n + n)` by
`finSumFinEquiv`; "every initial condition and covariance" is every `ξ` and every prior
`(μ₀, Σ₀)` of the model (both are arguments). -/
private theorem closedloop [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    let Dn : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fromBlocks W 0 0 V
    let e := finSumFinEquiv (m := n) (n := n)
    IsStationaryLQGInput A B C K M ξ x₀ w v u →
    (∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω)) ∧
    (∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧ crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω))) ∧
    iIndepFun (fun t ω => (w t ω, v (t + 1) ω)) ∧
    Acl.charpoly = (A + B * K).charpoly * ((1 - M * C) * A).charpoly ∧
    ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly ∧
    ∀ (CQ : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ),
      Q = CQᵀ * CQ → W = G * Gᵀ → IsStabilizableDT A B → IsDetectableDT A CQ →
      IsDetectableDT A C → IsStabilizableDT A G →
      IsSchur (reindex e e Acl) ∧
      ∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ)) :=
  LinearSystems.lqg_stationary_closedloop A B C Q R _hQ _hR W V P _hP Sh _hSh μ₀ S₀ x₀ w v _hgm ξ u

/-- `l26:thm:average` Under l26:pro:closedloop's hypotheses, with `P`, `K`, `S = R + BᵀPB`, `Σ̂`,
`M`,
`Σ̂_f` as in l26:pro:perstep and `J_av` the average cost of l23:def:average over admissible policies
`u(t) = π_t(Y_t)`, `t ≥ 0`: (i) every admissible policy has `J_av ≥ Tr(WP) + Tr(KᵀSKΣ̂_f)`; (ii) the
stationary LQG controller, from any `x̂(0 ∣ -1)` and any prior, has `J_av = Tr(WP) + Tr(KᵀSKΣ̂_f)`
and its running average converges; (iii) `J⋆_av = Tr(WP) + Tr(KᵀSKΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)`,
independent of the prior, and the optimal controller depends on neither `μ₀` nor `Σ₀`.
DECISION: admissible on the infinite horizon is `∀ N, IsLQGAdmissible …`; the stationary
controller is `IsStationaryLQGInput` (stated also to be admissible); `J⋆_av` is the `sInf` of
`avgCost` over admissible policies; "independent of the prior" and "depends on neither" are the
form of the statement (the value, `K` and `M` do not involve `μ₀`, `Σ₀`, which are arguments). -/
private theorem average [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (CQ G : Matrix (Fin n) (Fin n) ℝ) (_hQC : Q = CQᵀ * CQ) (_hWG : W = G * Gᵀ)
    (_hAB : IsStabilizableDT A B) (_hACQ : IsDetectableDT A CQ) (_hAC : IsDetectableDT A C)
    (_hAG : IsStabilizableDT A G)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    let Jav : ℝ := trace (W * P) + trace (Kᵀ * S * K * Shf)
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      (Jav : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav)) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = (Jav : EReal) ∧
    Jav = trace (P * Wt) + trace (Q * Shf) :=
  LinearSystems.lqg_average_cost_optimal A B C Q R _hQ _hR W V CQ G _hQC _hWG _hAB _hACQ _hAC _hAG P
    _hP Sh _hSh μ₀ S₀ x₀ w v _hgm

/-- `l26:pro:placement` The stationary LQG controller is the current-observer-based controller of
l18:def:dt(ii) with feedback gain `K` and `M` in place of the observer gain, and its closed loop has
error matrix `(I - MC)A`. If `m = p = 1`, `(A, B)` controllable and `(A, C)` observable, then `K` is
the unique gain placing the eigenvalues of `A + BK` where the LQG regulator puts them, and `L = AM`
the unique gain placing those of `A - LC` where the LQG filter puts them.
DECISION: "is the current-observer-based controller" is: along the closed loop,
`x̂(t+1 ∣ t+1) = x̄(t+1) + M(y(t+1) - Cx̄(t+1))`, `x̄(t+1) = Ax̂(t ∣ t) + Bu(t)`,
`u(t) = Kx̂(t ∣ t)`;
the closed loop with error matrix `(I - MC)A` is l26:pro:closedloop (the exercise is not
formalized); "places the eigenvalues where … puts them, with multiplicity" is equality of
characteristic polynomials; controllable / observable are the discrete-time rank conditions; the
Ackermann sentence restates the uniqueness and is not formalized separately. -/
private theorem placement [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    (∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
      ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
        let y := gmOutput C (stochTraj A B 0 x₀ w u) v
        let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
          (fun j => y j ω) t
        let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
        ∀ t ω, u t ω = K *ᵥ xf t ω ∧
          xf (t + 1) ω = (A *ᵥ xf t ω + B *ᵥ u t ω) +
            M *ᵥ (y (t + 1) ω - C *ᵥ (A *ᵥ xf t ω + B *ᵥ u t ω))) ∧
    (m = 1 → p = 1 → (controllabilityMatrix A B).rank = n → (observabilityMatrix A C).rank = n →
      (∀ K' : Matrix (Fin m) (Fin n) ℝ, (A + B * K').charpoly = (A + B * K).charpoly → K' = K) ∧
      ∀ L' : Matrix (Fin n) (Fin p) ℝ, (A - L' * C).charpoly = (A - A * M * C).charpoly →
        L' = A * M) :=
  LinearSystems.lqg_placement A B C Q R _hQ _hR W V P _hP Sh _hSh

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

/-! ## The chapter 26 results, one theorem per part (the LQG problem, estimation under
feedback)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Lemma 26.1, in its three pieces `lqg_feedback_errors` (wrapped by
`feedback_errors`), `lqg_feedback_information` (wrapped by `feedback_information`) and
`lqg_feedback_distributions` (wrapped by `feedback_distributions`).

Not restated here.
* Definition 26.1 (`lqgProblem_spec`, wrapped by `problem_spec`) has no part theorem: the
  characterization of an admissible policy is the definition of `IsLQGAdmissible` and `gmOutput`
  (`Iff.rfl`), the formula for the expected cost is the definition of `stochCost` and `lqrCost`
  (with `Finset.range_eq_Ico`), and `J⋆_LQG` as an infimum is the definition of `lqsMinCost`
  (`rfl`). The definition `IsLQGAdmissible` carries the blueprint node of Definition 26.1.
* Lemma 26.1 (i): the initial prediction error `x̃(0 ∣ -1) = x(0) - μ₀` holds by definition of
  `stochTraj` and `kfPred` (`rfl`); "the filter's covariances involve only `(A, C, W, V, Σ₀)`" is
  George's helper `kfPred_snd_eq_kfPredCov` (no probability hypothesis, any inputs and outputs),
  which carries its own blueprint node.

The error and innovation identities (i) hold for every sample and every time, whatever the input;
they are stated, as George states them, for an admissible policy of a Gauss–Markov model and
`t ≤ N` (`t < N` for the time update).

Conventions: `Ω` carries a probability measure (`volume`); random vectors are maps `Ω → ℝⁿ`; the
model is `IsGaussMarkov W V μ₀ S₀ x₀ w v`, the policy `u` satisfies
`IsLQGAdmissible A B C N x₀ w v u`, the states are `x = stochTraj A B 0 x₀ w u` and the
outputs `y = gmOutput C x v`; the Kalman filter run along the loop is `lqgPred` (`x̂(t ∣ t-1)`)
and `lqgFilt` (`x̂(t ∣ t)`), its covariances are
`kfPredCov` (`Σ(t ∣ t-1)`) and `kfFiltCov` (`Σ(t ∣ t)`), its gains
`M_t = kfGain C V (kfPredCov A C W V S₀ t)`; the innovations are `e(t) = y(t) - Cx̂(t ∣ t-1)` and
the output record is `Y_t = (y(0), …, y(t))`, a function `Fin (t + 1) → ℝᵖ`; the zero input is
`fun _ _ => 0`. -/

/-! ### Estimation under feedback: the error recursions (Lemma 26.1 (i)) -/

-- The filtered error
/-- Along an admissible LQG closed loop, the filtered error obeys
`x̃(t ∣ t) = (I - M_tC)x̃(t ∣ t-1) - M_tv(t)` at every sample, for `t ≤ N`, where
`M_t = kfGain C V Σ(t ∣ t-1)` and `Σ(t ∣ t-1) = kfPredCov A C W V Σ₀ t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgFilt-error-eq"
  (title := "Estimation under feedback: the filtered error")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and let
    $\hat x(t\mid t-1)$ and $\hat x(t\mid t)$ be the Kalman filter run along this closed loop
    (\cref{def:lqgPred}, \cref{def:lqgFilt}), with prediction covariances $\Sigma(t\mid t-1)$
    (\cref{def:kfPredCov}) and gains
    $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V)^{-1}$
    (\cref{def:kfGain}). Then for every $t \le N$ and every sample $\omega \in \Omega$,
    \[
    x(t) - \hat x(t\mid t) = (I - M_tC)\bigl(x(t) - \hat x(t\mid t-1)\bigr) - M_tv(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- The covariance carried by the filter along the loop is $\Sigma(t\mid t-1)$
    (\cref{thm:kfPred-snd-eq-kfPredCov}), so its measurement update is
    $\hat x(t\mid t) = \hat x(t\mid t-1) + M_t(y(t) - C\hat x(t\mid t-1))$ with
    $y(t) = Cx(t) + v(t)$. Subtracting it from $x(t)$,
    \[
    x(t) - \hat x(t\mid t) = \tilde x(t\mid t-1) - M_t\bigl(Cx(t) + v(t) - C\hat x(t\mid t-1)\bigr)
    = (I - M_tC)\tilde x(t\mid t-1) - M_tv(t) .
    \] -/)]
theorem lqgFilt_error_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) :
    let x := stochTraj A B 0 x₀ w u
    let M := kfGain C V (kfPredCov A C W V S₀ t)
    x t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω =
      (1 - M * C) *ᵥ (x t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) - M *ᵥ v t ω :=
  (lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).1 t ht ω

-- The prediction error
/-- Along an admissible LQG closed loop, the prediction error obeys
`x̃(t+1 ∣ t) = Ax̃(t ∣ t) + w(t)` at every sample, for `t < N`: the input cancels.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgPred-error-succ"
  (title := "Estimation under feedback: the prediction error")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and let
    $\hat x(t\mid t-1)$ and $\hat x(t\mid t)$ be the Kalman filter run along this closed loop
    (\cref{def:lqgPred}, \cref{def:lqgFilt}). Then for every $t < N$ and every sample
    $\omega \in \Omega$,
    \[
    x(t+1) - \hat x(t+1\mid t) = A\bigl(x(t) - \hat x(t\mid t)\bigr) + w(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- Subtract the filter's time update $\hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t)$
    from the state equation:
    $Ax(t) + Bu(t) + w(t) - A\hat x(t\mid t) - Bu(t) = A\tilde x(t\mid t) + w(t)$; the input
    cancels. -/)]
theorem lqgPred_error_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N)
    (ω : Ω) :
    let x := stochTraj A B 0 x₀ w u
    x (t + 1) ω - lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) ω =
      A *ᵥ (x t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) + w t ω :=
  (lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.1 t ht ω

-- The innovation in terms of the prediction error
/-- Along an admissible LQG closed loop, the innovation is `e(t) = Cx̃(t ∣ t-1) + v(t)` at every
sample, for `t ≤ N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqg-innovation-eq"
  (title := "Estimation under feedback: the innovation")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t-1)$ be the Kalman
    filter predictions run along this closed loop (\cref{def:lqgPred}). Then for every
    $t \le N$ and every sample $\omega \in \Omega$, the innovation satisfies
    \[
    e(t) = y(t) - C\hat x(t\mid t-1) = C\bigl(x(t) - \hat x(t\mid t-1)\bigr) + v(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- $e(t) = Cx(t) + v(t) - C\hat x(t\mid t-1) = C\tilde x(t\mid t-1) + v(t)$. -/)]
theorem lqg_innovation_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      C *ᵥ (x t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) + v t ω :=
  (lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.1 t ht ω

-- The prediction error does not depend on the policy
/-- Along an admissible LQG closed loop, the prediction error `x̃(t ∣ t-1)` is, at every sample and
for `t ≤ N`, the prediction error of the same model run with the zero input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgPred-error-eq-zeroInput"
  (title := "The prediction error does not depend on the policy")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and let
    $\hat x(t\mid t-1)$ be the Kalman filter predictions run along this closed loop
    (\cref{def:lqgPred}). Let $x^0(t)$ and $\hat x^0(t\mid t-1)$ be the same states and
    predictions for the zero input $u \equiv 0$. Then for every $t \le N$ and every sample
    $\omega \in \Omega$,
    \[
    x(t) - \hat x(t\mid t-1) = x^0(t) - \hat x^0(t\mid t-1) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By induction on $t$. Both errors start at $x(0) - \mu_0$. By
    \cref{thm:lqgFilt-error-eq} and \cref{thm:lqgPred-error-succ}, which hold for every input,
    $\tilde x(t+1\mid t) = A\bigl((I - M_tC)\tilde x(t\mid t-1) - M_tv(t)\bigr) + w(t)$ for both
    inputs, and the gains $M_t$ do not depend on the input. -/)]
theorem lqgPred_error_eq_zeroInput [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) :
    stochTraj A B 0 x₀ w u t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      stochTraj A B 0 x₀ w (fun _ _ => 0) t ω -
        lqgPred A B C W V μ₀ S₀ x₀ w v (fun _ _ => 0) t ω :=
  ((lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.1 t ht ω).1

-- The filtered error does not depend on the policy
/-- Along an admissible LQG closed loop, the filtered error `x̃(t ∣ t)` is, at every sample and for
`t ≤ N`, the filtered error of the same model run with the zero input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgFilt-error-eq-zeroInput"
  (title := "The filtered error does not depend on the policy")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), and let
    $\hat x(t\mid t)$ be the Kalman filter estimates run along this closed loop
    (\cref{def:lqgFilt}). Let $x^0(t)$ and $\hat x^0(t\mid t)$ be the same states and estimates
    for the zero input $u \equiv 0$. Then for every $t \le N$ and every sample
    $\omega \in \Omega$,
    \[
    x(t) - \hat x(t\mid t) = x^0(t) - \hat x^0(t\mid t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgFilt-error-eq}, which holds for every input,
    $\tilde x(t\mid t) = (I - M_tC)\tilde x(t\mid t-1) - M_tv(t)$ for both inputs, and the
    prediction errors agree by \cref{thm:lqgPred-error-eq-zeroInput}. -/)]
theorem lqgFilt_error_eq_zeroInput [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) :
    stochTraj A B 0 x₀ w u t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω =
      stochTraj A B 0 x₀ w (fun _ _ => 0) t ω -
        lqgFilt A B C W V μ₀ S₀ x₀ w v (fun _ _ => 0) t ω :=
  ((lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.1 t ht ω).2.1

-- The innovation does not depend on the policy
/-- Along an admissible LQG closed loop, the innovation `e(t) = y(t) - Cx̂(t ∣ t-1)` is, at every
sample and for `t ≤ N`, the innovation of the same model run with the zero input.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqg-innovation-eq-zeroInput"
  (title := "The innovations do not depend on the policy")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t-1)$ be the Kalman
    filter predictions run along this closed loop (\cref{def:lqgPred}). Let $y^0(t)$ and
    $\hat x^0(t\mid t-1)$ be the same outputs and predictions for the zero input $u \equiv 0$.
    Then for every $t \le N$ and every sample $\omega \in \Omega$,
    \[
    y(t) - C\hat x(t\mid t-1) = y^0(t) - C\hat x^0(t\mid t-1) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqg-innovation-eq}, which holds for every input,
    $e(t) = C\tilde x(t\mid t-1) + v(t)$ for both inputs, and the prediction errors agree by
    \cref{thm:lqgPred-error-eq-zeroInput}. -/)]
theorem lqg_innovation_eq_zeroInput [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N)
    (ω : Ω) :
    gmOutput C (stochTraj A B 0 x₀ w u) v t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      gmOutput C (stochTraj A B 0 x₀ w (fun _ _ => 0)) v t ω -
        C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v (fun _ _ => 0) t ω :=
  ((lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.1 t ht ω).2.2

/-! ### Estimation under feedback: the information (Lemma 26.1 (ii)) -/

-- The prediction is a function of the past outputs
/-- Along an admissible LQG closed loop, for `t ≤ N` the prediction `x̂(t ∣ t-1)` is a Borel
measurable function of the past outputs `Y_{t-1} = (y(0), …, y(t-1))`, at every sample.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:exists-measurable-lqgPred-eq"
  (title := "The prediction is a function of the past outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t-1)$ be the Kalman
    filter predictions run along this closed loop (\cref{def:lqgPred}). Then for every
    $t \le N$ there is a Borel measurable $f : (\mathbb{R}^p)^t \to \mathbb{R}^n$ with
    \[
    \hat x(t\mid t-1)(\omega) = f\bigl(y(0)(\omega), \dots, y(t-1)(\omega)\bigr)
    \quad \text{for every } \omega \in \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- Write $u(t) = \pi_t(Y_t)$ with Borel $\pi_t$. Define $F_0 = \mu_0$ and
    $F_{t+1}(Y_t) = A\bigl(F_t(Y_{t-1}) + M_t(y(t) - CF_t(Y_{t-1}))\bigr) + B\pi_t(Y_t)$, where
    $M_t$ are the gains of the prediction covariances (\cref{thm:kfPred-snd-eq-kfPredCov}).
    Each $F_t$ is Borel, built from measurable maps, and by induction on $t \le N$,
    $\hat x(t\mid t-1) = F_t(Y_{t-1})$ at every sample. -/)]
theorem exists_measurable_lqgPred_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    ∃ f : (Fin t → Fin p → ℝ) → Fin n → ℝ, Measurable f ∧
      ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω = f (fun j => y j ω) :=
  (lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v hgm u hu t ht).1

-- The filtered estimate is a function of the outputs
/-- Along an admissible LQG closed loop, for `t ≤ N` the filtered estimate `x̂(t ∣ t)` is a Borel
measurable function of the outputs `Y_t = (y(0), …, y(t))`, at every sample.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:exists-measurable-lqgFilt-eq"
  (title := "The filtered estimate is a function of the outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t)$ be the Kalman filter
    estimates run along this closed loop (\cref{def:lqgFilt}). Then for every $t \le N$ there
    is a Borel measurable $g : (\mathbb{R}^p)^{t+1} \to \mathbb{R}^n$ with
    \[
    \hat x(t\mid t)(\omega) = g\bigl(y(0)(\omega), \dots, y(t)(\omega)\bigr)
    \quad \text{for every } \omega \in \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- With $\hat x(t\mid t-1) = F_t(Y_{t-1})$ as in the proof of
    \cref{thm:exists-measurable-lqgPred-eq}, take
    $g(Y_t) = F_t(Y_{t-1}) + M_t\bigl(y(t) - CF_t(Y_{t-1})\bigr)$, the measurement update. -/)]
theorem exists_measurable_lqgFilt_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    ∃ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g ∧
      ∀ ω, lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = g (fun j => y j ω) :=
  (lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v hgm u hu t ht).2.1

-- The innovations are a function of the outputs
/-- Along an admissible LQG closed loop, for `t ≤ N` the innovations `(e(0), …, e(t))` are a Borel
measurable function of the outputs `Y_t = (y(0), …, y(t))`, at every sample.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:exists-measurable-lqg-innovations-eq"
  (title := "The innovations are a function of the outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), let $\hat x(t\mid t-1)$ be the Kalman filter
    predictions run along this closed loop (\cref{def:lqgPred}), and let
    $e(t) = y(t) - C\hat x(t\mid t-1)$. Then for every $t \le N$ there is a Borel measurable
    $h : (\mathbb{R}^p)^{t+1} \to (\mathbb{R}^p)^{t+1}$ with
    \[
    \bigl(e(0)(\omega), \dots, e(t)(\omega)\bigr) = h\bigl(y(0)(\omega), \dots, y(t)(\omega)\bigr)
    \quad \text{for every } \omega \in \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- With $\hat x(j\mid j-1) = F_j(Y_{j-1})$ as in the proof of
    \cref{thm:exists-measurable-lqgPred-eq}, take $h(Y_t)_j = y(j) - CF_j(Y_{j-1})$ for
    $j \le t$. -/)]
theorem exists_measurable_lqg_innovations_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    ∃ h : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable h ∧
      ∀ ω, (fun j : Fin (t + 1) => e j ω) = h (fun j => y j ω) :=
  (lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v hgm u hu t ht).2.2.1

-- The outputs are a function of the innovations
/-- Along an admissible LQG closed loop, for `t ≤ N` the outputs `Y_t = (y(0), …, y(t))` are a
Borel measurable function of the innovations `(e(0), …, e(t))`, at every sample.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:exists-measurable-lqg-outputs-eq"
  (title := "The outputs are a function of the innovations")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), let $\hat x(t\mid t-1)$ be the Kalman filter
    predictions run along this closed loop (\cref{def:lqgPred}), and let
    $e(t) = y(t) - C\hat x(t\mid t-1)$. Then for every $t \le N$ there is a Borel measurable
    $k : (\mathbb{R}^p)^{t+1} \to (\mathbb{R}^p)^{t+1}$ with
    \[
    \bigl(y(0)(\omega), \dots, y(t)(\omega)\bigr) = k\bigl(e(0)(\omega), \dots, e(t)(\omega)\bigr)
    \quad \text{for every } \omega \in \Omega .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- With $\hat x(j\mid j-1) = F_j(Y_{j-1})$ as in the proof of
    \cref{thm:exists-measurable-lqgPred-eq}, $y(j) = e(j) + CF_j(Y_{j-1})$. Define the outputs
    from the innovations by strong recursion on $j$ through this identity; each is a measurable
    function of $e(0), \dots, e(j)$, and by strong induction it equals $y(j)$ for $j \le t$. -/)]
theorem exists_measurable_lqg_outputs_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    ∃ k : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable k ∧
      ∀ ω, (fun j : Fin (t + 1) => y j ω) = k (fun j => e j ω) :=
  (lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v hgm u hu t ht).2.2.2

/-! ### Estimation under feedback: the distributions (Lemma 26.1 (iii)–(v)) -/

-- The innovations are independent
/-- Along an admissible LQG closed loop, the innovations `e(0), …, e(N)` are independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:iIndepFun-lqg-innovations"
  (title := "The innovations under feedback are independent")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), let $\hat x(t\mid t-1)$ be the Kalman filter
    predictions run along this closed loop (\cref{def:lqgPred}), and let
    $e(t) = y(t) - C\hat x(t\mid t-1)$. Then the innovations $e(0), \dots, e(N)$ are
    independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqg-innovation-eq-zeroInput} the innovations coincide with those of
    the model with $u \equiv 0$, which are independent by Proposition~25.8. -/)]
theorem iIndepFun_lqg_innovations [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    iIndepFun (fun t : Fin (N + 1) => e t) :=
  (lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).1

-- The innovations are Gaussian
/-- Along an admissible LQG closed loop, for `t ≤ N` the innovation is Gaussian,
`e(t) ~ 𝒩(0, Σ_e(t))` with `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:isGaussianVec-lqg-innovation"
  (title := "The innovations under feedback are Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), let $\hat x(t\mid t-1)$ be the Kalman filter
    predictions run along this closed loop (\cref{def:lqgPred}), with prediction covariances
    $\Sigma(t\mid t-1)$ (\cref{def:kfPredCov}), and let $e(t) = y(t) - C\hat x(t\mid t-1)$. Then
    for every $t \le N$ (\cref{def:isGaussianVec})
    \[
    e(t) \sim \mathcal{N}\bigl(0, C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqg-innovation-eq-zeroInput} the innovation coincides with that of
    the model with $u \equiv 0$, which has this law by Proposition~25.8. -/)]
theorem isGaussianVec_lqg_innovation [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    IsGaussianVec (e t) 0 (C * kfPredCov A C W V S₀ t * Cᵀ + V) :=
  (lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.1 t ht

-- The next innovation is independent of the outputs
/-- Along an admissible LQG closed loop, for `t < N` the innovation `e(t+1)` is independent of the
outputs `Y_t = (y(0), …, y(t))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:indepFun-lqg-innovation-succ-outputs"
  (title := "The next innovation is independent of the past outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), let $\hat x(t\mid t-1)$ be the Kalman filter
    predictions run along this closed loop (\cref{def:lqgPred}), and let
    $e(t) = y(t) - C\hat x(t\mid t-1)$. Then for every $t < N$ the innovation $e(t+1)$ is
    independent of $Y_t = (y(0), \dots, y(t))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:iIndepFun-lqg-innovations}, $e(t+1)$ is independent of
    $(e(0), \dots, e(t))$, hence of every measurable function of it, and $Y_t$ is one by
    \cref{thm:exists-measurable-lqg-outputs-eq}. -/)]
theorem indepFun_lqg_innovation_succ_outputs [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    IndepFun (e (t + 1)) (Y t) :=
  (lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.1 t ht

-- The law of the filtered error
/-- Along an admissible LQG closed loop, for `t ≤ N` the filtered error is Gaussian,
`x̃(t ∣ t) ~ 𝒩(0, Σ(t ∣ t))`, possibly degenerate, with `Σ(t ∣ t) = kfFiltCov A C W V Σ₀ t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:hasLaw-lqgFilt-error"
  (title := "The filtered error under feedback is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), let $\hat x(t\mid t)$ be
    the Kalman filter estimates run along this closed loop (\cref{def:lqgFilt}), and let
    $\Sigma(t\mid t)$ be the filtered covariances (\cref{def:kfFiltCov}). Then for every
    $t \le N$ the law of $x(t) - \hat x(t\mid t)$ is the Gaussian law
    $\mathcal{N}(0, \Sigma(t\mid t))$ (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgFilt-error-eq-zeroInput} the error coincides with that of the
    model with $u \equiv 0$, which has this law by Theorem~25.1 and Proposition~25.5. -/)]
theorem hasLaw_lqgFilt_error [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    HasLaw (fun ω => x t ω - xf t ω) (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t)) volume :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t ht).1

-- The filtered error is independent of the outputs
/-- Along an admissible LQG closed loop, for `t ≤ N` the filtered error `x̃(t ∣ t)` is independent
of the outputs `Y_t = (y(0), …, y(t))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:indepFun-lqgFilt-error-outputs"
  (title := "The filtered error is independent of the outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t)$ be the Kalman filter
    estimates run along this closed loop (\cref{def:lqgFilt}). Then for every $t \le N$ the
    error $x(t) - \hat x(t\mid t)$ is independent of $Y_t = (y(0), \dots, y(t))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgFilt-error-eq-zeroInput} the error coincides with that of the
    model with $u \equiv 0$, which is independent of the zero-input record $Y^0_t$ (Theorem~25.1,
    Proposition~25.5). By Proposition~25.8(ii) $Y^0_t$ is an invertible affine function of
    $(e(0), \dots, e(t))$, and the innovations do not depend on the policy
    (\cref{thm:lqg-innovation-eq-zeroInput}); so the error is independent of
    $(e(0), \dots, e(t))$, hence of $Y_t$, a measurable function of them
    (\cref{thm:exists-measurable-lqg-outputs-eq}). -/)]
theorem indepFun_lqgFilt_error_outputs [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    IndepFun (fun ω => x t ω - xf t ω) (Y t) :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t ht).2

-- The law of the prediction error
/-- Along an admissible LQG closed loop, for `t < N` the prediction error is Gaussian,
`x̃(t+1 ∣ t) ~ 𝒩(0, Σ(t+1 ∣ t))`, possibly degenerate, with
`Σ(t+1 ∣ t) = kfPredCov A C W V Σ₀ (t + 1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:hasLaw-lqgPred-error-succ"
  (title := "The prediction error under feedback is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), let $\hat x(t\mid t-1)$
    be the Kalman filter predictions run along this closed loop (\cref{def:lqgPred}), and let
    $\Sigma(t\mid t-1)$ be the prediction covariances (\cref{def:kfPredCov}). Then for every
    $t < N$ the law of $x(t+1) - \hat x(t+1\mid t)$ is the Gaussian law
    $\mathcal{N}(0, \Sigma(t+1\mid t))$ (\cref{def:gaussianMeasurePSD}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgPred-error-eq-zeroInput} the error coincides with that of the
    model with $u \equiv 0$, which has this law by Theorem~25.1 and Proposition~25.5. -/)]
theorem hasLaw_lqgPred_error_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let x := stochTraj A B 0 x₀ w u
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
      (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.1 t ht).1

-- The prediction error is independent of the outputs
/-- Along an admissible LQG closed loop, for `t < N` the prediction error `x̃(t+1 ∣ t)` is
independent of the outputs `Y_t = (y(0), …, y(t))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:indepFun-lqgPred-error-succ-outputs"
  (title := "The prediction error is independent of the outputs")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t-1)$ be the Kalman
    filter predictions run along this closed loop (\cref{def:lqgPred}). Then for every $t < N$
    the error $x(t+1) - \hat x(t+1\mid t)$ is independent of $Y_t = (y(0), \dots, y(t))$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- As for \cref{thm:indepFun-lqgFilt-error-outputs}, with
    \cref{thm:lqgPred-error-eq-zeroInput} in place of \cref{thm:lqgFilt-error-eq-zeroInput}. -/)]
theorem indepFun_lqgPred_error_succ_outputs [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t) :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.1 t ht).2

-- The filtered estimate is the conditional mean
/-- Along an admissible LQG closed loop, for `t ≤ N` the filtered estimate is the conditional
mean, `x̂(t ∣ t) = E[x(t) ∣ Y_t]` almost surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgFilt-ae-eq-condEst"
  (title := "Under feedback the filtered estimate is the conditional mean")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t)$ be the Kalman filter
    estimates run along this closed loop (\cref{def:lqgFilt}). Then for every $t \le N$, almost
    surely (\cref{def:condEst}),
    \[
    \hat x(t\mid t) = \mathbb{E}\bigl[x(t) \bigm| Y_t\bigr] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- Write $x(t) = \hat x(t\mid t) + \tilde x(t\mid t)$. The first term is a
    measurable function of $Y_t$ (\cref{thm:exists-measurable-lqgFilt-eq}); the second is
    independent of $Y_t$ (\cref{thm:indepFun-lqgFilt-error-outputs}) with mean zero
    (\cref{thm:hasLaw-lqgFilt-error}). Hence
    $\mathbb{E}[x(t)\mid Y_t] = \hat x(t\mid t) + \mathbb{E}[\tilde x(t\mid t)]
    = \hat x(t\mid t)$. -/)]
theorem lqgFilt_ae_eq_condEst [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    lqgFilt A B C W V μ₀ S₀ x₀ w v u t =ᵐ[volume] condEst x y t (t + 1) :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.2.1 t ht).1

-- The filtered error covariance does not depend on the policy
/-- Along an admissible LQG closed loop, for `t ≤ N` the error covariance of the conditional
estimate `E[x(t) ∣ Y_t]` is `Σ(t ∣ t) = kfFiltCov A C W V Σ₀ t`, the same for every admissible
policy.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:condErrCov-lqgFilt-eq-kfFiltCov"
  (title := "Under feedback the filtered error covariance is policy-free")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Then for every $t \le N$ the error covariance
    of $\mathbb{E}[x(t)\mid Y_t]$ (\cref{def:condErrCov}) is the filtered covariance of the
    Kalman filter (\cref{def:kfFiltCov}),
    \[
    \mathbb{E}\Bigl[\bigl(x(t) - \mathbb{E}[x(t)\mid Y_t]\bigr)
    \bigl(x(t) - \mathbb{E}[x(t)\mid Y_t]\bigr)^{\mathsf{T}}\Bigr] = \Sigma(t\mid t) ,
    \]
    which involves only $(A, C, W, V, \Sigma_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgFilt-ae-eq-condEst} the error is $\tilde x(t\mid t)$ almost
    surely, whose law is $\mathcal{N}(0, \Sigma(t\mid t))$ (\cref{thm:hasLaw-lqgFilt-error});
    its second-moment matrix is therefore $\Sigma(t\mid t)$. -/)]
theorem condErrCov_lqgFilt_eq_kfFiltCov [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    condErrCov x y t (t + 1) = kfFiltCov A C W V S₀ t :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.2.1 t ht).2

-- The prediction is the conditional mean
/-- Along an admissible LQG closed loop, for `t < N` the prediction is the conditional mean,
`x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]` almost surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:lqgPred-succ-ae-eq-condEst"
  (title := "Under feedback the prediction is the conditional mean")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}), and let $\hat x(t\mid t-1)$ be the Kalman
    filter predictions run along this closed loop (\cref{def:lqgPred}). Then for every $t < N$,
    almost surely (\cref{def:condEst}),
    \[
    \hat x(t+1\mid t) = \mathbb{E}\bigl[x(t+1) \bigm| Y_t\bigr] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- Write $x(t+1) = \hat x(t+1\mid t) + \tilde x(t+1\mid t)$. The first term is a
    measurable function of $Y_t$ (\cref{thm:exists-measurable-lqgPred-eq} at $t+1$); the second
    is independent of $Y_t$ (\cref{thm:indepFun-lqgPred-error-succ-outputs}) with mean zero
    (\cref{thm:hasLaw-lqgPred-error-succ}). Hence $\mathbb{E}[x(t+1)\mid Y_t]
    = \hat x(t+1\mid t)$. -/)]
theorem lqgPred_succ_ae_eq_condEst [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) =ᵐ[volume] condEst x y (t + 1) (t + 1) :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.2.2 t ht).1

-- The prediction error covariance does not depend on the policy
/-- Along an admissible LQG closed loop, for `t < N` the error covariance of the conditional
estimate `E[x(t+1) ∣ Y_t]` is `Σ(t+1 ∣ t) = kfPredCov A C W V Σ₀ (t + 1)`, the same for every
admissible policy.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 26.1. -/
@[blueprint "thm:condErrCov-lqgPred-succ-eq-kfPredCov"
  (title := "Under feedback the prediction error covariance is policy-free")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible policy on the horizon $N$ (\cref{def:isLQGAdmissible}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Then for every $t < N$ the error covariance
    of $\mathbb{E}[x(t+1)\mid Y_t]$ (\cref{def:condErrCov}) is the prediction covariance of the
    Kalman filter (\cref{def:kfPredCov}),
    \[
    \mathbb{E}\Bigl[\bigl(x(t+1) - \mathbb{E}[x(t+1)\mid Y_t]\bigr)
    \bigl(x(t+1) - \mathbb{E}[x(t+1)\mid Y_t]\bigr)^{\mathsf{T}}\Bigr] = \Sigma(t+1\mid t) ,
    \]
    which involves only $(A, C, W, V, \Sigma_0)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgPred-succ-ae-eq-condEst} the error is $\tilde x(t+1\mid t)$
    almost surely, whose law is $\mathcal{N}(0, \Sigma(t+1\mid t))$
    (\cref{thm:hasLaw-lqgPred-error-succ}); its second-moment matrix is therefore
    $\Sigma(t+1\mid t)$. -/)]
theorem condErrCov_lqgPred_succ_eq_kfPredCov [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    condErrCov x y (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1) :=
  ((lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2.2.2 t ht).2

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

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial ProbabilityTheory
open scoped Matrix

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 26 results, one theorem per part (the cost and the dynamics of the estimate,
the value function on the estimate)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Proposition 26.1 (`lqg_cost_decomposition`, wrapped by `cost`), Proposition 26.2
(`lqg_estimate_dynamics`, wrapped by `estimate`) and Theorem 26.1 (`lqgEstValue_riccati`, wrapped
by `dp`). Some parts get no theorem, or a merged one:
- Definition 26.2 (`lqgEstValue_spec`, wrapped by `value_spec`) is the unfolding of the definition
  `lqgEstValue` (its two defining equations): no theorem; the definition is tagged in
  `attrs_B.lean`;
- of Proposition 26.1, `E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))` and the same
  identity with `Q_f` are one theorem, stated for any weight `Q ≥ 0`
  (`integral_quad_stochTraj_eq_lqgFilt_add_trace`); it drops the unused `R > 0` and the second
  weight;
- of Theorem 26.1, `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0` does not involve the weights nor
  the corrections `ε` of the value recursion, and is stated without them
  (`secondMomentMat_lqgFilt_zero`; proved from George's theorem at `Q = Q_f = 0`, `R = I` and the
  corrections of Proposition 26.2).

Conventions: `Ω` carries a probability measure (`volume`); the model is
`IsGaussMarkov W V μ₀ S₀ x₀ w v`, the policy `u` is admissible on `{0, …, N}`
(`IsLQGAdmissible`), the states are `stochTraj A B 0 x₀ w u` and the outputs
`y = gmOutput C x v`; `x̂(t ∣ t-1)`, `x̂(t ∣ t)` are the Kalman filter run along the closed loop
(`lqgPred`, `lqgFilt`), `Σ(t ∣ t-1) = kfPredCov A C W V S₀ t`, `Σ(t ∣ t) = kfFiltCov A C W V S₀ t`,
`M_t = kfGain C V Σ(t ∣ t-1)`; `P_t` is chapter 20's `riccatiSeq` of the constant data and
`K_t = lqrGain A B R P_{t+1}`. -/

/-! ### The cost in terms of the estimate (Proposition 26.1) -/

-- A quadratic state cost through the filtered estimate
/-- Under any admissible policy in the linear Gauss–Markov model, for every weight `Q ≥ 0` and
every `t ≤ N`, `E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))`, where `x̂(t ∣ t)` is the
filtered estimate (`lqgFilt`) and `Σ(t ∣ t)` its error covariance (`kfFiltCov`). The book's
statement is this for `Q` and for `Q_f`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.1. -/
@[blueprint "thm:integral-quad-stochTraj-eq-lqgFilt-add-trace"
  (title := "A quadratic state cost through the filtered estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $N \in \mathbb{N}$, and let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a
    linear Gauss--Markov model with these data (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible output-feedback policy on $\{0, \dots, N\}$ (\cref{def:isLQGAdmissible}), let
    $x(t)$ be the states of the closed loop from $x(0)$ (\cref{def:stochTraj}), let
    $\hat x(t\mid t)$ be the filtered estimates of the Kalman filter run along the closed loop
    (\cref{def:lqgFilt}) and $\Sigma(t\mid t)$ the filtered error covariances
    (\cref{def:kfFiltCov}). Let $Q = Q^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$. Then for
    every $t \le N$,
    \[
    \mathbb{E}\bigl[x(t)^{\mathsf{T}} Qx(t)\bigr]
    = \mathbb{E}\bigl[\hat x(t\mid t)^{\mathsf{T}} Q\hat x(t\mid t)\bigr]
    + \operatorname{tr}\bigl(Q\Sigma(t\mid t)\bigr) .
    \]
    In particular the same holds with $Q_f$ in place of $Q$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.1.
  -/)
  (proof := /-- With $\hat x = \hat x(t\mid t)$ and $\tilde x = x(t) - \hat x(t\mid t)$,
    $x(t)^{\mathsf{T}} Qx(t) = \hat x^{\mathsf{T}} Q\hat x + 2\hat x^{\mathsf{T}} Q\tilde x
    + \tilde x^{\mathsf{T}} Q\tilde x$. By Lemma~26.1(iv) the error $\tilde x$ is independent
    of $Y_t$, hence of $\hat x(t\mid t)$, which is a function of $Y_t$ (Lemma~26.1(ii)); it has
    mean zero, and both factors have finite second moments, so
    $\mathbb{E}[\hat x^{\mathsf{T}} Q\tilde x] = \mathbb{E}[\hat x]^{\mathsf{T}} Q\,
    \mathbb{E}[\tilde x] = 0$. The second-moment matrix of $\tilde x$ is $\Sigma(t\mid t)$, so
    $\mathbb{E}[\tilde x^{\mathsf{T}} Q\tilde x] = \operatorname{tr}(Q\Sigma(t\mid t))$
    (Proposition~23.3). -/)]
theorem integral_quad_stochTraj_eq_lqgFilt_add_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosSemidef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) =
      (∫ ω, xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) + trace (Q * kfFiltCov A C W V S₀ t) :=
  (lqg_cost_decomposition A B C Q Q 1 hQ hQ Matrix.PosDef.one N W V μ₀ S₀ x₀ w v hgm u
    hu).1 t ht

-- The LQG cost through the filtered estimate
/-- Under any admissible policy in the linear Gauss–Markov model, with `Q, Q_f ≥ 0` and `R > 0`,
the expected cost (`stochCost`) is the cost of the filtered estimate plus the filtered error
covariances:
`J = E[∑_{t<N} (x̂(t ∣ t)ᵀQx̂(t ∣ t) + u(t)ᵀRu(t)) + x̂(N ∣ N)ᵀQ_fx̂(N ∣ N)]
  + ∑_{t<N} Tr(QΣ(t ∣ t)) + Tr(Q_fΣ(N ∣ N))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.1. -/
@[blueprint "thm:stochCost-eq-lqgFilt-cost-add-trace"
  (title := "The LQG cost through the filtered estimate")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:integral-quad-stochTraj-eq-lqgFilt-add-trace},
    let $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$ and $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$. Then the
    expected cost of the policy (\cref{def:stochCost}) is
    \[
    \begin{aligned}
    J &= \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(\hat x(t\mid t)^{\mathsf{T}} Q\hat x(t\mid t) +
    u(t)^{\mathsf{T}} Ru(t)\bigr)
    + \hat x(N\mid N)^{\mathsf{T}} Q_f\hat x(N\mid N)\Bigr]\\
    &\qquad + \sum_{t=0}^{N-1}\operatorname{tr}\bigl(Q\Sigma(t\mid t)\bigr) +
    \operatorname{tr}\bigl(Q_f\Sigma(N\mid N)\bigr) .
    \end{aligned}
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.1.
  -/)
  (proof := /-- Expand the expectation of the sum term by term and apply
    \cref{thm:integral-quad-stochTraj-eq-lqgFilt-add-trace} to each term
    $\mathbb{E}[x(t)^{\mathsf{T}} Qx(t)]$, $t < N$, and to
    $\mathbb{E}[x(N)^{\mathsf{T}} Q_fx(N)]$; all terms are integrable because the states, the
    estimates and the inputs have finite second moments. Collect the traces. -/)]
theorem stochCost_eq_lqgFilt_cost_add_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sf := kfFiltCov A C W V S₀
    stochCost Q R Qf 0 N x u =
      (∫ ω, ((∑ t ∈ Finset.range N, (xf t ω ⬝ᵥ (Q *ᵥ xf t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))) +
      (∑ t ∈ Finset.range N, trace (Q * Sf t)) + trace (Qf * Sf N) :=
  (lqg_cost_decomposition A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm u hu).2.2

/-! ### The dynamics of the estimate (Proposition 26.2) -/

-- The first filtered estimate is the mean plus the first correction
/-- Under any admissible policy in the linear Gauss–Markov model, the first filtered estimate is
`x̂(0 ∣ 0) = μ₀ + ε(0)` at every sample, where `ε(t) = M_te(t)` is the correction made by the
`t`-th measurement, `e(t) = y(t) - Cx̂(t ∣ t-1)` the innovation and
`M_t = kfGain C V Σ(t ∣ t-1)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:lqgFilt-zero-eq-add-correction"
  (title := "The first filtered estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $N \in \mathbb{N}$, and let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a
    linear Gauss--Markov model with these data (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible output-feedback policy on $\{0, \dots, N\}$ (\cref{def:isLQGAdmissible}), let
    $x(t)$ be the states of the closed loop from $x(0)$ (\cref{def:stochTraj}) and
    $y(t) = Cx(t) + v(t)$ its outputs (\cref{def:gmOutput}). Let $\hat x(t\mid t-1)$ and
    $\hat x(t\mid t)$ be the predicted and filtered estimates of the Kalman filter run along the
    closed loop (\cref{def:lqgPred}, \cref{def:lqgFilt}), $\Sigma(t\mid t-1)$ the predicted error
    covariances (\cref{def:kfPredCov}),
    $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}) and
    \[
    \varepsilon(t) = M_t\bigl(y(t) - C\hat x(t\mid t-1)\bigr)
    \]
    the correction made by the $t$th measurement. Then for every outcome
    \[
    \hat x(0\mid 0) = \mu_0 + \varepsilon(0) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- The filter starts from $\hat x(0\mid {-1}) = \mu_0$, and its measurement update
    is $\hat x(0\mid 0) = \hat x(0\mid {-1}) + M_0\bigl(y(0) - C\hat x(0\mid {-1})\bigr)
    = \mu_0 + \varepsilon(0)$. -/)]
theorem lqgFilt_zero_eq_add_correction [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    ∀ ω, xf 0 ω = μ₀ + ε 0 ω :=
  (lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).1

-- The filtered estimate evolves like the plant, driven by the corrections
/-- Under any admissible policy in the linear Gauss–Markov model, the filtered estimate obeys
`x̂(t+1 ∣ t+1) = Ax̂(t ∣ t) + Bu(t) + ε(t+1)` at every sample for `t < N`, where
`ε(t) = M_te(t)` is the correction made by the `t`-th measurement.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:lqgFilt-succ-eq-add-correction"
  (title := "The filtered estimate is driven by the corrections")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, for every
    $t < N$ and every outcome
    \[
    \hat x(t+1\mid t+1) = A\hat x(t\mid t) + Bu(t) + \varepsilon(t+1) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- By the time update and then the measurement update of the filter,
    $\hat x(t+1\mid t+1) = \hat x(t+1\mid t) + M_{t+1}\bigl(y(t+1) - C\hat x(t+1\mid t)\bigr)
    = A\hat x(t\mid t) + Bu(t) + \varepsilon(t+1)$. -/)]
theorem lqgFilt_succ_eq_add_correction [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + ε (t + 1) ω :=
  (lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.1 t ht

-- The corrections are independent
/-- Under any admissible policy in the linear Gauss–Markov model, the corrections
`ε(0), …, ε(N)` of the filtered estimate are independent.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:iIndepFun-lqgFilt-correction"
  (title := "The corrections are independent")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, the random
    vectors $\varepsilon(0), \varepsilon(1), \dots, \varepsilon(N)$ are independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- By Lemma~26.1(iii) the innovations $e(0), \dots, e(N)$ are independent, and
    $\varepsilon(t) = M_te(t)$ is a measurable function of $e(t)$ alone; functions of
    independent random vectors, one each, are independent. -/)]
theorem iIndepFun_lqgFilt_correction [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    iIndepFun (fun t : Fin (N + 1) => ε t) :=
  (lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.1

-- Each correction is a centred Gaussian
/-- Under any admissible policy in the linear Gauss–Markov model, for `t ≤ N` the correction
`ε(t)` has law `𝒩(0, W̃_t)` (possibly degenerate), `W̃_t = M_tΣ_e(t)M_tᵀ`, with
`Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V` the innovation covariance.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:hasLaw-lqgFilt-correction"
  (title := "The law of a correction")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, let
    $\Sigma_e(t) = C\Sigma(t\mid t-1)C^{\mathsf{T}} + V$ and
    $\widetilde W_t = M_t\Sigma_e(t)M_t^{\mathsf{T}}$. Then for every $t \le N$
    \[
    \varepsilon(t) \sim \mathcal{N}\bigl(0, \widetilde W_t\bigr) ,
    \]
    the Gaussian law of \cref{def:gaussianMeasurePSD} (possibly degenerate).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- By Lemma~26.1(iii), $e(t) \sim \mathcal{N}(0, \Sigma_e(t))$, and a linear image
    of a Gaussian vector is Gaussian: $M_te(t) \sim \mathcal{N}(0, M_t\Sigma_e(t)M_t^{\mathsf{T}})$
    (Proposition~23.2). -/)]
theorem hasLaw_lqgFilt_correction [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Se : ℕ → Matrix (Fin p) (Fin p) ℝ := fun s => C * Sp s * Cᵀ + V
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * Se s * (M s)ᵀ
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume :=
  ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t ht).1

-- The covariance of a correction is the drop in error covariance
/-- In the linear Gauss–Markov model (under any admissible policy), for `t ≤ N` the covariance
of the correction `ε(t)` is the drop in error covariance of the measurement update:
`M_tΣ_e(t)M_tᵀ = Σ(t ∣ t-1) - Σ(t ∣ t)`, with `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:kfGain-mul-innovCov-mul-transpose-eq-kfPredCov-sub-kfFiltCov"
  (title := "The covariance of a correction")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, let
    $\Sigma(t\mid t)$ be the filtered error covariances (\cref{def:kfFiltCov}) and
    $\Sigma_e(t) = C\Sigma(t\mid t-1)C^{\mathsf{T}} + V$. Then for every $t \le N$
    \[
    M_t\Sigma_e(t)M_t^{\mathsf{T}} = \Sigma(t\mid t-1) - \Sigma(t\mid t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- With $\Sigma = \Sigma(t\mid t-1)$, which is symmetric, and $\Sigma_e(t)$
    symmetric and invertible ($V > 0$),
    $M_t\Sigma_e(t)M_t^{\mathsf{T}} = \Sigma C^{\mathsf{T}}\Sigma_e(t)^{-1}\Sigma_e(t)
    \Sigma_e(t)^{-1}C\Sigma = \Sigma C^{\mathsf{T}}\Sigma_e(t)^{-1}C\Sigma = M_tC\Sigma$, and the
    measurement update reads $\Sigma(t\mid t) = \Sigma - M_tC\Sigma$. -/)]
theorem kfGain_mul_innovCov_mul_transpose_eq_kfPredCov_sub_kfFiltCov
    [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let Sp := kfPredCov A C W V S₀
    let M : Matrix (Fin n) (Fin p) ℝ := kfGain C V (Sp t)
    let Se : Matrix (Fin p) (Fin p) ℝ := C * Sp t * Cᵀ + V
    M * Se * Mᵀ = Sp t - kfFiltCov A C W V S₀ t :=
  ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t ht).2.1

-- The covariance of a correction is positive semidefinite
/-- In the linear Gauss–Markov model (under any admissible policy), for `t ≤ N` the covariance
`W̃_t = M_tΣ_e(t)M_tᵀ` of the correction `ε(t)` is positive semidefinite.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:kfGain-mul-innovCov-mul-transpose-posSemidef"
  (title := "The covariance of a correction is positive semidefinite")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, let
    $\Sigma_e(t) = C\Sigma(t\mid t-1)C^{\mathsf{T}} + V$ and
    $\widetilde W_t = M_t\Sigma_e(t)M_t^{\mathsf{T}}$. Then for every $t \le N$
    \[
    \widetilde W_t = \widetilde W_t^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- $\Sigma_e(t)$ is positive semidefinite, as the sum of
    $C\Sigma(t\mid t-1)C^{\mathsf{T}} \ge 0$ and $V > 0$, and a congruence
    $M_t\Sigma_e(t)M_t^{\mathsf{T}}$ of a positive semidefinite matrix is positive
    semidefinite. -/)]
theorem kfGain_mul_innovCov_mul_transpose_posSemidef [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t ≤ N) :
    let Sp := kfPredCov A C W V S₀
    let M : Matrix (Fin n) (Fin p) ℝ := kfGain C V (Sp t)
    let Se : Matrix (Fin p) (Fin p) ℝ := C * Sp t * Cᵀ + V
    (M * Se * Mᵀ).PosSemidef :=
  ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t ht).2.2

-- The next correction is independent of the outputs so far
/-- Under any admissible policy in the linear Gauss–Markov model, for `t < N` the correction
`ε(t+1)` is independent of the record `Y_t = (y(0), …, y(t))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:indepFun-lqgFilt-correction-outputs"
  (title := "The next correction is independent of the outputs so far")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, let
    $Y_t = (y(0), \dots, y(t))$. Then for every $t < N$ the random vectors
    $\varepsilon(t+1)$ and $Y_t$ are independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- By Lemma~26.1(iii) the innovation $e(t+1)$ is independent of $Y_t$, and
    $\varepsilon(t+1) = M_{t+1}e(t+1)$ is a measurable function of it. -/)]
theorem indepFun_lqgFilt_correction_outputs [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    let Y : (s : ℕ) → Ω → Fin (s + 1) → Fin p → ℝ := fun s ω j => y j ω
    IndepFun (ε (t + 1)) (Y t) :=
  ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2 t ht).1

-- The next correction is independent of the past filtered estimates
/-- Under any admissible policy in the linear Gauss–Markov model, for `j ≤ t < N` the correction
`ε(t+1)` is independent of the filtered estimate `x̂(j ∣ j)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:indepFun-lqgFilt-correction-lqgFilt"
  (title := "The next correction is independent of the past estimates")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, for every
    $j \le t < N$ the random vectors $\varepsilon(t+1)$ and $\hat x(j\mid j)$ are independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- By Lemma~26.1(ii), $\hat x(j\mid j)$ is a measurable function of $Y_j$, hence of
    $Y_t$, and $\varepsilon(t+1)$ is independent of $Y_t$
    (\cref{thm:indepFun-lqgFilt-correction-outputs}). -/)]
theorem indepFun_lqgFilt_correction_lqgFilt [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N)
    (j : ℕ) (hj : j ≤ t) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    IndepFun (ε (t + 1)) (xf j) :=
  (((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2 t ht).2 j hj).1

-- The next correction is independent of the past inputs
/-- Under any admissible policy in the linear Gauss–Markov model, for `j ≤ t < N` the correction
`ε(t+1)` is independent of the input `u(j)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.2. -/
@[blueprint "thm:indepFun-lqgFilt-correction-input"
  (title := "The next correction is independent of the past inputs")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:lqgFilt-zero-eq-add-correction}, for every
    $j \le t < N$ the random vectors $\varepsilon(t+1)$ and $u(j)$ are independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.2.
  -/)
  (proof := /-- The policy is admissible, so $u(j) = \pi_j(Y_j)$ with $\pi_j$ Borel; thus $u(j)$
    is a measurable function of $Y_t$, and $\varepsilon(t+1)$ is independent of $Y_t$
    (\cref{thm:indepFun-lqgFilt-correction-outputs}). -/)]
theorem indepFun_lqgFilt_correction_input [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) (t : ℕ) (ht : t < N)
    (j : ℕ) (hj : j ≤ t) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let ε : ℕ → Ω → Fin n → ℝ := fun s ω => M s *ᵥ (y s ω - C *ᵥ xp s ω)
    IndepFun (ε (t + 1)) (u j) :=
  (((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.2 t ht).2 j hj).2

/-! ### The value function on the estimate (Theorem 26.1) -/

-- The value function on the estimate is quadratic
/-- For the LQG problem (`Q, Q_f ≥ 0`, `R > 0`, linear Gauss–Markov model), let `ε(t)` be any
random vectors with `ε(t) ~ 𝒩(0, W̃_t)` for `t ≤ N`, `W̃_t = M_t(CΣ(t ∣ t-1)Cᵀ + V)M_tᵀ`, and let
`𝒱` be the Bellman recursion on the estimate (`lqgEstValue`) with `Σ_f = Σ(· ∣ ·)` and these
corrections. Then `𝒱_t(ẑ) = ẑᵀP_tẑ + γ_t` for `t ≤ N`, with `P_t` the backward Riccati
recursion (`riccatiSeq`, `P_N = Q_f`) and
`γ_t = Tr(Q_fΣ(N ∣ N)) + ∑_{t ≤ j < N} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:lqgEstValue-eq-riccatiSeq"
  (title := "LQG: the value function on the estimate")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $Q = Q^{\mathsf{T}} \ge 0$ and
    $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$, $W \in \mathbb{R}^{n\times n}$, $V \in \mathbb{R}^{p\times p}$,
    $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$ and $N \in \mathbb{N}$, and
    let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model
    with these data (\cref{def:isGaussMarkov}). Let $P_t$ be the backward Riccati recursion of
    the constant data $A, B, Q, R$ with $P_N = Q_f$ (\cref{def:riccatiSeq}), let
    $\Sigma(t\mid t-1)$ and $\Sigma(t\mid t)$ be the predicted and filtered error covariances
    of the Kalman filter (\cref{def:kfPredCov}, \cref{def:kfFiltCov}),
    $M_t = \Sigma(t\mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}),
    $\widetilde W_t = M_t\bigl(C\Sigma(t\mid t-1)C^{\mathsf{T}} + V\bigr)M_t^{\mathsf{T}}$ and
    \[
    \gamma_t = \operatorname{tr}\bigl(Q_f\Sigma(N\mid N)\bigr) + \sum_{j=t}^{N-1}
    \Bigl(\operatorname{tr}\bigl(Q\Sigma(j\mid j)\bigr) +
    \operatorname{tr}\bigl(P_{j+1}\widetilde W_{j+1}\bigr)\Bigr) .
    \]
    Let $\varepsilon(0), \varepsilon(1), \ldots : \Omega \to \mathbb{R}^n$ be random vectors
    with $\varepsilon(t) \sim \mathcal{N}(0, \widetilde W_t)$ for $t \le N$
    (\cref{def:gaussianMeasurePSD}), and let $\mathcal V_t$ be the Bellman recursion on the
    estimate with the covariances $\Sigma(t\mid t)$ and the corrections $\varepsilon$
    (\cref{def:lqgEstValue}). Then for every $t \le N$ and $\hat z \in \mathbb{R}^n$,
    \[
    \mathcal V_t(\hat z) = \hat z^{\mathsf{T}} P_t\hat z + \gamma_t .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- By backward induction on $t$. For $t = N$ this is the definition. Suppose
    $\mathcal V_{t+1}(\hat z) = \hat z^{\mathsf{T}} P_{t+1}\hat z + \gamma_{t+1}$. For fixed
    $\hat z$ and $v$, with $\varepsilon = \varepsilon(t+1)$, mean zero and second moment
    $\widetilde W_{t+1}$,
    \[
    \mathbb{E}\bigl[\mathcal V_{t+1}(A\hat z + Bv + \varepsilon)\bigr]
    = (A\hat z + Bv)^{\mathsf{T}} P_{t+1}(A\hat z + Bv)
    + \operatorname{tr}\bigl(P_{t+1}\widetilde W_{t+1}\bigr) + \gamma_{t+1}
    \]
    (Proposition~23.3). Lemma~23.1 with $P' = P_{t+1}$ writes
    $\hat z^{\mathsf{T}} Q\hat z + v^{\mathsf{T}} Rv + (A\hat z + Bv)^{\mathsf{T}} P_{t+1}
    (A\hat z + Bv)$ as $\hat z^{\mathsf{T}} P_t\hat z + (v - K_t\hat z)^{\mathsf{T}}
    S_t(v - K_t\hat z)$ with $S_t = R + B^{\mathsf{T}} P_{t+1}B > 0$, whose infimum over $v$ is
    $\hat z^{\mathsf{T}} P_t\hat z$. Adding the constants gives
    $\mathcal V_t(\hat z) = \hat z^{\mathsf{T}} P_t\hat z + \gamma_t$. -/)]
theorem lqgEstValue_eq_riccatiSeq [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) (t : ℕ) (ht : t ≤ N) (z : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * (C * Sp s * Cᵀ + V) * (M s)ᵀ
    let γ : ℕ → ℝ := fun s => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico s N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    (∀ s ≤ N, HasLaw (ε s) (gaussianMeasurePSD 0 (Wt s)) volume) →
    lqgEstValue A B Q R Qf Sf ε N t z = z ⬝ᵥ (P t *ᵥ z) + γ t := by
  intro P Sp Sf M Wt γ hε
  exact (lqgEstValue_riccati A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm ε hε).1 t ht z

-- The LQR gain attains the infimum of the Bellman step
/-- In the setting of `lqgEstValue_eq_riccatiSeq`, for `t < N` and every `ẑ`, the infimum over
`v` of `vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))]` in the Bellman recursion on the estimate is
attained at `v = K_tẑ`, `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A` (`lqrGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:lqgEstValue-step-lqrGain-eq-iInf"
  (title := "LQG: the Riccati gain attains the Bellman infimum")
  (statement := /-- In the setting of \cref{thm:lqgEstValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}). Suppose $\varepsilon(s) \sim \mathcal{N}(0, \widetilde W_s)$ for
    $s \le N$. Let $t < N$ and $\hat z \in \mathbb{R}^n$, and put
    \[
    G(v) = v^{\mathsf{T}} Rv + \mathbb{E}\bigl[\mathcal V_{t+1}(A\hat z + Bv +
    \varepsilon(t+1))\bigr] , \qquad v \in \mathbb{R}^m .
    \]
    Then
    \[
    G(K_t\hat z) = \inf_{v \in \mathbb{R}^m} G(v) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgEstValue-eq-riccatiSeq} at $t + 1$ and the computation in its
    proof, $G(v) = (v - K_t\hat z)^{\mathsf{T}} S_t(v - K_t\hat z)$ plus a constant independent
    of $v$, with $S_t = R + B^{\mathsf{T}} P_{t+1}B > 0$; the quadratic term is nonnegative and
    vanishes at $v = K_t\hat z$. -/)]
theorem lqgEstValue_step_lqrGain_eq_iInf [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) (t : ℕ) (ht : t < N) (z : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * (C * Sp s * Cᵀ + V) * (M s)ᵀ
    let K : Matrix (Fin m) (Fin n) ℝ := lqrGain A B R (P (t + 1))
    let G : (Fin m → ℝ) → ℝ := fun v' =>
      v' ⬝ᵥ (R *ᵥ v') + ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v' + ε (t + 1) ω)
    (∀ s ≤ N, HasLaw (ε s) (gaussianMeasurePSD 0 (Wt s)) volume) →
    G (K *ᵥ z) = ⨅ v', G v' := by
  intro P Sp Sf M Wt K G hε
  exact ((lqgEstValue_riccati A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm ε hε).2.1 t ht
    z).1

-- The LQR gain is the only minimiser of the Bellman step
/-- In the setting of `lqgEstValue_eq_riccatiSeq`, for `t < N` and every `ẑ`, every `v` attaining
the infimum of `vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))]` is `v = K_tẑ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:eq-lqrGain-of-lqgEstValue-step-eq-iInf"
  (title := "LQG: the Bellman minimiser is unique")
  (statement := /-- In the setting of \cref{thm:lqgEstValue-step-lqrGain-eq-iInf} (with
    $\varepsilon(s) \sim \mathcal{N}(0, \widetilde W_s)$ for $s \le N$, $t < N$,
    $\hat z \in \mathbb{R}^n$ and $G$ as there), every $v \in \mathbb{R}^m$ with
    $G(v) = \inf_{v'} G(v')$ is
    \[
    v = K_t\hat z .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- As in \cref{thm:lqgEstValue-step-lqrGain-eq-iInf}, $G(v)$ is
    $(v - K_t\hat z)^{\mathsf{T}} S_t(v - K_t\hat z)$ plus a constant, and the infimum is that
    constant. So $G(v) = \inf G$ forces $(v - K_t\hat z)^{\mathsf{T}} S_t(v - K_t\hat z) = 0$,
    hence $v = K_t\hat z$ because $S_t > 0$. -/)]
theorem eq_lqrGain_of_lqgEstValue_step_eq_iInf [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) (t : ℕ) (ht : t < N) (z : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * (C * Sp s * Cᵀ + V) * (M s)ᵀ
    let K : Matrix (Fin m) (Fin n) ℝ := lqrGain A B R (P (t + 1))
    let G : (Fin m → ℝ) → ℝ := fun v' =>
      v' ⬝ᵥ (R *ᵥ v') + ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v' + ε (t + 1) ω)
    (∀ s ≤ N, HasLaw (ε s) (gaussianMeasurePSD 0 (Wt s)) volume) →
    ∀ v', G v' = ⨅ v'', G v'' → v' = K *ᵥ z := by
  intro P Sp Sf M Wt K G hε v' hv'
  exact ((lqgEstValue_riccati A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm ε hε).2.1 t ht
    z).2 v' hv'

-- The LQG cost through the value function on the estimate
/-- In the setting of `lqgEstValue_eq_riccatiSeq`, every admissible policy has
`J = E[𝒱_0(x̂(0 ∣ 0))] + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, with
`S_t = R + BᵀP_{t+1}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:stochCost-eq-integral-lqgEstValue-add"
  (title := "LQG: the cost of a policy through the value function")
  (statement := /-- In the setting of \cref{thm:lqgEstValue-eq-riccatiSeq}, let
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}) and $S_t = R + B^{\mathsf{T}} P_{t+1}B$. Let $u$ be an admissible
    output-feedback policy on $\{0, \dots, N\}$ (\cref{def:isLQGAdmissible}), $x(t)$ the states
    of the closed loop from $x(0)$ (\cref{def:stochTraj}) and $\hat x(t\mid t)$ the filtered
    estimates of the Kalman filter run along it (\cref{def:lqgFilt}). Suppose
    $\varepsilon(t) \sim \mathcal{N}(0, \widetilde W_t)$ for $t \le N$. Then the expected cost of
    the policy (\cref{def:stochCost}) is
    \[
    J = \mathbb{E}\bigl[\mathcal V_0(\hat x(0\mid 0))\bigr]
    + \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(u(t) - K_t\hat x(t\mid t)\bigr)^{\mathsf{T}}
    S_t\bigl(u(t) - K_t\hat x(t\mid t)\bigr)\Bigr] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- Fix $j < N$ and write $\hat x = \hat x(j\mid j)$, $u = u(j)$,
    $\varepsilon = \varepsilon(j+1)$ for the correction of
    \cref{thm:lqgFilt-succ-eq-add-correction}, so that
    $\hat x(j+1\mid j+1) = A\hat x + Bu + \varepsilon$. In
    $\mathbb{E}[\hat x(j+1\mid j+1)^{\mathsf{T}} P_{j+1}\hat x(j+1\mid j+1)]$ the cross term
    vanishes, since $\varepsilon$ is independent of $(\hat x, u)$ with mean zero
    (\cref{thm:indepFun-lqgFilt-correction-outputs}), and the last term is
    $\operatorname{tr}(P_{j+1}\widetilde W_{j+1})$. Lemma~23.1 rewrites the first term as
    $\hat x^{\mathsf{T}} P_j\hat x - \hat x^{\mathsf{T}} Q\hat x - u^{\mathsf{T}} Ru
    + (u - K_j\hat x)^{\mathsf{T}} S_j(u - K_j\hat x)$, and
    \cref{thm:integral-quad-stochTraj-eq-lqgFilt-add-trace} replaces
    $\mathbb{E}[\hat x^{\mathsf{T}} Q\hat x]$ by
    $\mathbb{E}[x(j)^{\mathsf{T}} Qx(j)] - \operatorname{tr}(Q\Sigma(j\mid j))$. Summing over
    $j < N$, the left side telescopes, and the same lemma at $t = N$ with $Q_f$ gives
    $J = \mathbb{E}[\hat x(0\mid 0)^{\mathsf{T}} P_0\hat x(0\mid 0)] + \gamma_0
    + \mathbb{E}\bigl[\sum_j (u(j) - K_j\hat x)^{\mathsf{T}} S_j(u(j) - K_j\hat x)\bigr]$. The
    first two terms are $\mathbb{E}[\mathcal V_0(\hat x(0\mid 0))]$ by
    \cref{thm:lqgEstValue-eq-riccatiSeq}. -/)]
theorem stochCost_eq_integral_lqgEstValue_add [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun s => lqrGain A B R (P (s + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun s => R + Bᵀ * P (s + 1) * B
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * (C * Sp s * Cᵀ + V) * (M s)ᵀ
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    (∀ s ≤ N, HasLaw (ε s) (gaussianMeasurePSD 0 (Wt s)) volume) →
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      (∫ ω, lqgEstValue A B Q R Qf Sf ε N 0 (xf 0 ω)) +
        ∫ ω, ∑ t ∈ Finset.range N,
          (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω)) := by
  intro P K S Sp Sf M Wt xf hε
  exact ((lqgEstValue_riccati A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm ε hε).2.2 u hu).1

-- The expected initial value
/-- In the setting of `lqgEstValue_eq_riccatiSeq`, under any admissible policy,
`E[𝒱_0(x̂(0 ∣ 0))] = Tr(P_0X̂_0) + γ_0`, where `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ]` (`secondMomentMat`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:integral-lqgEstValue-lqgFilt-zero"
  (title := "LQG: the expected initial value")
  (statement := /-- In the setting of \cref{thm:lqgEstValue-eq-riccatiSeq}, let $u$ be an
    admissible output-feedback policy on $\{0, \dots, N\}$ (\cref{def:isLQGAdmissible}),
    $\hat x(t\mid t)$ the filtered estimates of the Kalman filter run along its closed loop
    (\cref{def:lqgFilt}) and
    $\widehat X_0 = \mathbb{E}\bigl[\hat x(0\mid 0)\hat x(0\mid 0)^{\mathsf{T}}\bigr]$ its
    second-moment matrix at $t = 0$ (\cref{def:secondMomentMat}). Suppose
    $\varepsilon(t) \sim \mathcal{N}(0, \widetilde W_t)$ for $t \le N$. Then
    \[
    \mathbb{E}\bigl[\mathcal V_0(\hat x(0\mid 0))\bigr]
    = \operatorname{tr}\bigl(P_0\widehat X_0\bigr) + \gamma_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgEstValue-eq-riccatiSeq} at $t = 0$,
    $\mathcal V_0(\hat x(0\mid 0)) = \hat x(0\mid 0)^{\mathsf{T}} P_0\hat x(0\mid 0) + \gamma_0$.
    The estimate $\hat x(0\mid 0) = \mu_0 + \varepsilon(0)$ has finite second moments, so
    $\mathbb{E}[\hat x(0\mid 0)^{\mathsf{T}} P_0\hat x(0\mid 0)] =
    \operatorname{tr}(P_0\widehat X_0)$ (Proposition~23.3). -/)]
theorem integral_lqgEstValue_lqgFilt_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun s => kfGain C V (Sp s)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun s => M s * (C * Sp s * Cᵀ + V) * (M s)ᵀ
    let γ : ℕ → ℝ := fun s => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico s N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    (∀ s ≤ N, HasLaw (ε s) (gaussianMeasurePSD 0 (Wt s)) volume) →
    (∫ ω, lqgEstValue A B Q R Qf Sf ε N 0 (xf 0 ω)) =
      trace (P 0 * secondMomentMat (xf 0)) + γ 0 := by
  intro P Sp Sf M Wt γ xf hε
  exact ((lqgEstValue_riccati A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm ε hε).2.2 u
    hu).2.1

-- The second moment of the first filtered estimate
/-- Under any admissible policy in the linear Gauss–Markov model, the second-moment matrix of the
first filtered estimate is `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0`, with
`W̃_0 = M_0(CΣ₀Cᵀ + V)M_0ᵀ` and `M_0 = Σ₀Cᵀ(CΣ₀Cᵀ + V)⁻¹` (`kfGain`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.1. -/
@[blueprint "thm:secondMomentMat-lqgFilt-zero"
  (title := "The second moment of the first filtered estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $W \in \mathbb{R}^{n\times n}$,
    $V \in \mathbb{R}^{p\times p}$, $\mu_0 \in \mathbb{R}^n$, $\Sigma_0 \in \mathbb{R}^{n\times n}$
    and $N \in \mathbb{N}$, and let $x(0)$, $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a
    linear Gauss--Markov model with these data (\cref{def:isGaussMarkov}). Let $u$ be an
    admissible output-feedback policy on $\{0, \dots, N\}$ (\cref{def:isLQGAdmissible}) and
    $\hat x(0\mid 0)$ the first filtered estimate of the Kalman filter run along its closed loop
    (\cref{def:lqgFilt}). Let
    $M_0 = \Sigma_0C^{\mathsf{T}}\bigl(C\Sigma_0C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}) and
    $\widetilde W_0 = M_0\bigl(C\Sigma_0C^{\mathsf{T}} + V\bigr)M_0^{\mathsf{T}}$. Then the
    second-moment matrix of $\hat x(0\mid 0)$ (\cref{def:secondMomentMat}) is
    \[
    \widehat X_0 = \mathbb{E}\bigl[\hat x(0\mid 0)\hat x(0\mid 0)^{\mathsf{T}}\bigr]
    = \mu_0\mu_0^{\mathsf{T}} + \widetilde W_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.1.
  -/)
  (proof := /-- By \cref{thm:lqgFilt-zero-eq-add-correction},
    $\hat x(0\mid 0) = \mu_0 + \varepsilon(0)$, and by \cref{thm:hasLaw-lqgFilt-correction}
    (with $\Sigma(0\mid {-1}) = \Sigma_0$) $\varepsilon(0) \sim \mathcal{N}(0, \widetilde W_0)$,
    which has mean zero and second moment $\widetilde W_0$. Expanding,
    $\mathbb{E}[(\mu_0 + \varepsilon(0))(\mu_0 + \varepsilon(0))^{\mathsf{T}}]
    = \mu_0\mu_0^{\mathsf{T}} + \widetilde W_0$. -/)]
theorem secondMomentMat_lqgFilt_zero [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let M : Matrix (Fin n) (Fin p) ℝ := kfGain C V S₀
    secondMomentMat (lqgFilt A B C W V μ₀ S₀ x₀ w v u 0) =
      vecMulVec μ₀ μ₀ + M * (C * S₀ * Cᵀ + V) * Mᵀ :=
  ((lqgEstValue_riccati A B C 0 0 1 Matrix.PosSemidef.zero Matrix.PosSemidef.zero
      Matrix.PosDef.one N W V μ₀ S₀ x₀ w v hgm
      (fun t ω => kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (gmOutput C (stochTraj A B 0 x₀ w u) v t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω))
      (fun t ht => ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm u hu).2.2.2.1 t
        ht).1)).2.2 u hu).2.2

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

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial ProbabilityTheory
open scoped Matrix

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 26 results, one theorem per part (the separation theorem, the
three-term cost, the per-step cost in steady state)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Theorem 26.2 (`lqg_separation`, wrapped by `separation`), Theorem 26.3
(`lqg_cost_three_terms`, wrapped by `three`) and Proposition 26.3 (`lqg_stationary_perstep`,
wrapped by `perstep`).

Not restated here:
- Theorem 26.2: that some input follows `u(t) = K_tx̂(t ∣ t)` along its own closed loop is
  George's helper `exists_lqgCtrl` (for every gain sequence and every `t`), and that such an
  input is admissible is his helper `lqgCtrl_admissible` (for every gain sequence); both are
  tagged in `attrs_C.lean`. Part (iii), `K_t = lqrGain A B R P_{t+1}` and
  `M_t = kfGain C V Σ(t ∣ t-1)`, is the definition of the two gains (`rfl`). In part (iv),
  `x̂(0 ∣ -1) = μ₀` is the definition of `kfPred` at `0` (`rfl`), and `u(t) = K_tx̂(t ∣ t)` is the
  hypothesis on `u`.
- Theorem 26.3: the full-information optimum
  `J⋆ = Tr((Σ₀ + μ₀μ₀ᵀ)P₀) + ∑_{t=1}^N Tr(WP_t)` is chapter 23's
  `lqsMinCost_eq_trace_secondMomentMat` (Theorem 23.2), applied through
  `isLinStochSystem_of_isGaussMarkov` and `secondMomentMat_eq_covMat_add_vecMulVec`
  (`E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`).
- Proposition 26.3: that `Ξ = A_KΞA_Kᵀ + W̃` has exactly one solution is chapter 23's
  Proposition 23.7 (`tsum_pow_mul_mul_transpose_pow_eq`, `eq_tsum_pow_mul_mul_transpose_pow_of_eq`)
  at `A_K` Schur and `W̃ = MΣ_eMᵀ ≥ 0` (`sub_filtCov_eq_kfGain_mul_mul_transpose` below).

The identity `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t` of Theorem 26.3 uses none of the probabilistic
data and is stated without them (George's proof). The second equality of Proposition 26.3 does not
involve `Ξ` and is stated without it.

Conventions: `Ω` carries a probability measure (`volume`); the plant is the linear Gauss–Markov
model `IsGaussMarkov W V μ₀ S₀ x₀ w v` on the horizon `{0, …, N}`, in closed loop with an input
process `u`: states `stochTraj A B 0 x₀ w u`, outputs `y = gmOutput C x v`, Kalman filter
estimates `x̂(t ∣ t-1) = lqgPred …` and `x̂(t ∣ t) = lqgFilt …`; `P_t` is chapter 20's
`riccatiSeq` of the constant data, `K_t = lqrGain A B R P_{t+1}`, `Σ(t ∣ t-1) = kfPredCov …`,
`Σ(t ∣ t) = kfFiltCov …`, `M_t = kfGain C V Σ(t ∣ t-1)`; `J⋆_LQG` is `lqsMinCost` over
`IsLQGAdmissible`. -/

/-! ### The separation theorem (Theorem 26.2) -/

-- The LQG controller is optimal
/-- For the LQG problem, every input that follows `u(t) = K_tx̂(t ∣ t)` along its own closed loop
for `t < N` (`lqgFilt`, `K_t = lqrGain A B R P_{t+1}`) has expected cost (`stochCost`) equal to
the optimal cost `J⋆_LQG` (`lqsMinCost` over `IsLQGAdmissible`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:stochCost-lqgCtrl-eq-lqsMinCost"
  (title := "Separation principle: the LQG controller is optimal")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$, $Q = Q^{\mathsf{T}} \ge 0$
    and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$, and let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ be the random data of a linear Gauss--Markov model with parameters $W$,
    $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). For an input process $u$, let $x$ be the
    states driven by $u$ from $x(0)$ (\cref{def:stochTraj}), $y(t) = Cx(t) + v(t)$ the outputs
    (\cref{def:gmOutput}), and $\hat x(t \mid t)$ the filtered estimate of the Kalman filter run
    along this closed loop (\cref{def:lqgFilt}). Let $P_0, \dots, P_N$ be the backward Riccati
    recursion of the constant data $A, B, Q, R$ with $P_N = Q_f$ (\cref{def:riccatiSeq}),
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}), and $J^\star_{\rm LQG}$ the minimum expected cost over admissible
    policies (\cref{def:lqsMinCost}, \cref{def:isLQGAdmissible}). Then every input $u$ with
    $u(t) = K_t\hat x(t \mid t)$ for every $t < N$ and every outcome has expected cost
    (\cref{def:stochCost})
    \[
    \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}} Ru(t)\bigr)
    + x(N)^{\mathsf{T}} Q_fx(N)\Bigr] = J^\star_{\rm LQG} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- By Theorem~26.1 every admissible policy costs
    $\operatorname{tr}(P_0\widehat X_0) + \gamma_0$ plus the expectation of the nonnegative
    penalty
    $\sum_{t<N}(u(t) - K_t\hat x(t \mid t))^{\mathsf{T}} S_t(u(t) - K_t\hat x(t \mid t))$,
    $S_t = R + B^{\mathsf{T}} P_{t+1}B > 0$. An input with $u(t) = K_t\hat x(t \mid t)$ exists
    (\cref{thm:exists-lqgCtrl}), is admissible (\cref{thm:lqgCtrl-admissible}) and makes the
    penalty zero, so it attains the lower bound, which is therefore the minimum
    $J^\star_{\rm LQG}$. -/)]
theorem stochCost_lqgCtrl_eq_lqsMinCost [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) := by
  intro _ _ u hu
  exact ((lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.1 u hu).2

-- Every optimal policy is the LQG controller almost surely
/-- For the LQG problem, every admissible policy (`IsLQGAdmissible`) whose expected cost equals
the optimal cost `J⋆_LQG` satisfies `u(t) = K_tx̂(t ∣ t)` with probability one, for each `t < N`,
where `x̂(t ∣ t)` is the filtered estimate along its own closed loop (`lqgFilt`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:ae-eq-lqgCtrl-of-stochCost-eq-lqsMinCost"
  (title := "Separation principle: optimal policies are the LQG controller")
  (statement := /-- In the setting of \cref{thm:stochCost-lqgCtrl-eq-lqsMinCost}, let $u$ be an
    admissible policy (\cref{def:isLQGAdmissible}) whose expected cost (\cref{def:stochCost})
    equals $J^\star_{\rm LQG}$. Then for every $t < N$,
    \[
    u(t) = K_t\hat x(t \mid t) \quad\text{with probability one,}
    \]
    where $\hat x(t \mid t)$ is the filtered estimate along the closed loop driven by $u$
    (\cref{def:lqgFilt}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- By Theorem~26.1 the cost of $u$ is $J^\star_{\rm LQG}$
    (\cref{thm:lqsMinCost-lqg-eq-trace-add}) plus the expectation of the sum of the nonnegative
    terms $(u(t) - K_t\hat x(t \mid t))^{\mathsf{T}} S_t(u(t) - K_t\hat x(t \mid t))$,
    $S_t = R + B^{\mathsf{T}} P_{t+1}B$. That expectation is zero, so each term is zero with
    probability one, and since $S_t > 0$ this means $u(t) = K_t\hat x(t \mid t)$ with
    probability one. -/)]
theorem ae_eq_lqgCtrl_of_stochCost_eq_lqsMinCost [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u)
    (hopt : stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v))
    (t : ℕ) (ht : t < N) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun s => lqrGain A B R (P (s + 1))
    ∀ᵐ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω :=
  (lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.2.1 u hu hopt t ht

-- The optimal LQG cost: J⋆_LQG = Tr(P₀X̂₀) + γ₀
/-- For the LQG problem, the optimal cost is `J⋆_LQG = Tr(P₀X̂₀) + γ₀`, where
`X̂₀ = μ₀μ₀ᵀ + W̃₀`, `W̃_t = M_t(CΣ(t ∣ t-1)Cᵀ + V)M_tᵀ` and
`γ_t = Tr(Q_fΣ(N ∣ N)) + ∑_{j=t}^{N-1} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqsMinCost-lqg-eq-trace-add"
  (title := "Separation principle: the optimal LQG cost")
  (statement := /-- In the setting of \cref{thm:stochCost-lqgCtrl-eq-lqsMinCost}, let
    $\Sigma(t \mid t-1)$ and $\Sigma(t \mid t)$ be the prediction and filtered error covariances
    of the Kalman filter for $(A, C, W, V, \Sigma_0)$ (\cref{def:kfPredCov},
    \cref{def:kfFiltCov}),
    $M_t = \Sigma(t \mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t \mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}),
    $\widetilde W_t = M_t\bigl(C\Sigma(t \mid t-1)C^{\mathsf{T}} + V\bigr)M_t^{\mathsf{T}}$ and
    \[
    \gamma_t = \operatorname{tr}\bigl(Q_f\Sigma(N \mid N)\bigr) + \sum_{j=t}^{N-1}
    \Bigl(\operatorname{tr}\bigl(Q\Sigma(j \mid j)\bigr) +
    \operatorname{tr}\bigl(P_{j+1}\widetilde W_{j+1}\bigr)\Bigr) .
    \]
    Then
    \[
    J^\star_{\rm LQG} = \operatorname{tr}\bigl(P_0(\mu_0\mu_0^{\mathsf{T}} + \widetilde W_0)\bigr)
    + \gamma_0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- By Theorem~26.1 every admissible policy costs
    $\operatorname{tr}(P_0\widehat X_0) + \gamma_0$, with
    $\widehat X_0 = \mu_0\mu_0^{\mathsf{T}} + \widetilde W_0$ the second-moment matrix of
    $\hat x(0 \mid 0)$, plus the expectation of a nonnegative penalty. The LQG controller exists
    (\cref{thm:exists-lqgCtrl}), is admissible (\cref{thm:lqgCtrl-admissible}) and makes the
    penalty zero, so this lower bound is attained and equals the infimum
    $J^\star_{\rm LQG}$. -/)]
theorem lqsMinCost_lqg_eq_trace_add [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 :=
  (lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.2.2.1

-- The optimal LQG cost, expanded
/-- For the LQG problem, the optimal cost is
`J⋆_LQG = μ₀ᵀP₀μ₀ + Tr(P₀W̃₀) + Tr(Q_fΣ(N ∣ N)) + ∑_{t<N} (Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1}))`,
with `W̃_t = M_t(CΣ(t ∣ t-1)Cᵀ + V)M_tᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqsMinCost-lqg-eq-sum-trace"
  (title := "Separation principle: the optimal LQG cost, expanded")
  (statement := /-- In the setting of \cref{thm:lqsMinCost-lqg-eq-trace-add},
    \[
    J^\star_{\rm LQG} = \mu_0^{\mathsf{T}} P_0\mu_0 +
    \operatorname{tr}\bigl(P_0\widetilde W_0\bigr) +
    \operatorname{tr}\bigl(Q_f\Sigma(N \mid N)\bigr) + \sum_{t=0}^{N-1}
    \Bigl(\operatorname{tr}\bigl(Q\Sigma(t \mid t)\bigr) +
    \operatorname{tr}\bigl(P_{t+1}\widetilde W_{t+1}\bigr)\Bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- By \cref{thm:lqsMinCost-lqg-eq-trace-add},
    $J^\star_{\rm LQG} = \operatorname{tr}(P_0(\mu_0\mu_0^{\mathsf{T}} + \widetilde W_0)) +
    \gamma_0$. Expand: $\operatorname{tr}(P_0\mu_0\mu_0^{\mathsf{T}}) =
    \mu_0^{\mathsf{T}} P_0\mu_0$, and $\gamma_0$ is the stated sum from $t = 0$. -/)]
theorem lqsMinCost_lqg_eq_sum_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      μ₀ ⬝ᵥ (P 0 *ᵥ μ₀) + trace (P 0 * Wt 0) + trace (Qf * Sf N) +
        ∑ t ∈ Finset.range N, (trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1))) := by
  intro _ _ _ _ _
  have h := lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm
  exact h.2.2.2.1.trans h.2.2.2.2.1

-- The LQG controller: the measurement update
/-- For the LQG problem, along the closed loop of an input with `u(t) = K_tx̂(t ∣ t)` for `t < N`,
the filtered estimate is `x̂(t ∣ t) = (I - M_tC)x̂(t ∣ t-1) + M_ty(t)` for every `t < N` and every
outcome (`lqgFilt`, `lqgPred`, `M_t = kfGain C V Σ(t ∣ t-1)`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqgCtrl-lqgFilt-eq-measurementUpdate"
  (title := "The LQG controller: measurement update")
  (statement := /-- In the setting of \cref{thm:stochCost-lqgCtrl-eq-lqsMinCost}, let
    $\Sigma(t \mid t-1)$ be the prediction error covariances of the Kalman filter for
    $(A, C, W, V, \Sigma_0)$ (\cref{def:kfPredCov}) and
    $M_t = \Sigma(t \mid t-1)C^{\mathsf{T}}\bigl(C\Sigma(t \mid t-1)C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}). Let $u$ be an input with $u(t) = K_t\hat x(t \mid t)$ for every
    $t < N$ and every outcome, and let $y$ be the outputs and $\hat x(t \mid t-1)$,
    $\hat x(t \mid t)$ the predicted and filtered estimates along the closed loop driven by $u$
    (\cref{def:gmOutput}, \cref{def:lqgPred}, \cref{def:lqgFilt}). Then for every $t < N$ and
    every outcome,
    \[
    \hat x(t \mid t) = (I - M_tC)\,\hat x(t \mid t-1) + M_ty(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- The filtered estimate is the measurement update
    $\hat x(t \mid t) = \hat x(t \mid t-1) + M_t\bigl(y(t) - C\hat x(t \mid t-1)\bigr)$ of the
    prediction, with the gain computed from $\Sigma(t \mid t-1)$; expand the product. -/)]
theorem lqgCtrl_lqgFilt_eq_measurementUpdate [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) →
      let y := gmOutput C (stochTraj A B 0 x₀ w u) v
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t < N, ∀ ω, xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω := by
  intro _ _ _ _ u hu _ _ _ t ht ω
  exact (((lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.2.2.2.2.2
    u hu).2 t ht ω).1

-- The LQG controller: the time update
/-- For the LQG problem, along the closed loop of an input with `u(t) = K_tx̂(t ∣ t)` for `t < N`,
the next prediction is `x̂(t+1 ∣ t) = (A + BK_t)x̂(t ∣ t)` for every `t < N` and every outcome
(`lqgPred`, `lqgFilt`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqgCtrl-lqgPred-succ-eq-closedLoop"
  (title := "The LQG controller: time update")
  (statement := /-- In the setting of \cref{thm:stochCost-lqgCtrl-eq-lqsMinCost}, let $u$ be an
    input with $u(t) = K_t\hat x(t \mid t)$ for every $t < N$ and every outcome, and let
    $\hat x(t \mid t-1)$, $\hat x(t \mid t)$ be the predicted and filtered estimates along the
    closed loop driven by $u$ (\cref{def:lqgPred}, \cref{def:lqgFilt}). Then for every $t < N$
    and every outcome,
    \[
    \hat x(t+1 \mid t) = (A + BK_t)\,\hat x(t \mid t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- The time update of the filter along the closed loop is
    $\hat x(t+1 \mid t) = A\hat x(t \mid t) + Bu(t)$; substitute
    $u(t) = K_t\hat x(t \mid t)$. -/)]
theorem lqgCtrl_lqgPred_succ_eq_closedLoop [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) →
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t < N, ∀ ω, xp (t + 1) ω = (A + B * K t) *ᵥ xf t ω := by
  intro _ _ u hu _ _ t ht ω
  exact (((lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.2.2.2.2.2
    u hu).2 t ht ω).2.2.1

-- The LQG controller: direct feedthrough K_tM_t
/-- For the LQG problem, along the closed loop of an input with `u(t) = K_tx̂(t ∣ t)` for `t < N`,
the control is `u(t) = K_t(I - M_tC)x̂(t ∣ t-1) + K_tM_ty(t)` for every `t < N` and every outcome:
the map from `y(t)` to `u(t)` has the direct feedthrough `K_tM_t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.2. -/
@[blueprint "thm:lqgCtrl-eq-feedthrough"
  (title := "The LQG controller: direct feedthrough")
  (statement := /-- In the setting of \cref{thm:lqgCtrl-lqgFilt-eq-measurementUpdate}, for every
    $t < N$ and every outcome,
    \[
    u(t) = K_t(I - M_tC)\,\hat x(t \mid t-1) + K_tM_t\,y(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.2.
  -/)
  (proof := /-- Substitute the measurement update
    $\hat x(t \mid t) = (I - M_tC)\hat x(t \mid t-1) + M_ty(t)$
    (\cref{thm:lqgCtrl-lqgFilt-eq-measurementUpdate}) into $u(t) = K_t\hat x(t \mid t)$. -/)]
theorem lqgCtrl_eq_feedthrough [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) →
      let y := gmOutput C (stochTraj A B 0 x₀ w u) v
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      ∀ t < N, ∀ ω, u t ω = (K t * (1 - M t * C)) *ᵥ xp t ω + (K t * M t) *ᵥ y t ω := by
  intro _ _ _ _ u hu _ _ t ht ω
  exact (((lqg_separation A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.2.2.2.2.2
    u hu).2 t ht ω).2.2.2

/-! ### The three-term cost (Theorem 26.3) -/

-- Every admissible policy: the three-term cost plus the penalty
/-- For the LQG problem, every admissible policy (`IsLQGAdmissible`) has expected cost
`J = Tr(XP₀) + c₀ + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))
  + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, where `X = Σ₀ + μ₀μ₀ᵀ`,
`c₀ = ∑_{t=1}^N Tr(WP_t)` and `S_t = R + BᵀP_{t+1}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.3. -/
@[blueprint "thm:stochCost-lqg-eq-three-terms"
  (title := "The three-term cost of an admissible policy")
  (statement := /-- In the setting of \cref{thm:stochCost-lqgCtrl-eq-lqsMinCost}, let
    $S_t = R + B^{\mathsf{T}} P_{t+1}B$, let $\Sigma(t \mid t)$ be the filtered error covariances
    of the Kalman filter for $(A, C, W, V, \Sigma_0)$ (\cref{def:kfFiltCov}),
    $c_0 = \sum_{t=1}^{N}\operatorname{tr}(WP_t)$ and $X = \Sigma_0 + \mu_0\mu_0^{\mathsf{T}}$.
    Then every admissible policy $u$ (\cref{def:isLQGAdmissible}) has expected cost
    (\cref{def:stochCost})
    \[
    \begin{aligned}
    J &= \operatorname{tr}(XP_0) + c_0 + \sum_{t=0}^{N-1}\operatorname{tr}\bigl(K_t^{\mathsf{T}}
    S_tK_t\,\Sigma(t \mid t)\bigr)\\
    &\qquad + \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(u(t) - K_t\hat x(t \mid t)\bigr)^{\mathsf{T}}
    S_t\bigl(u(t) - K_t\hat x(t \mid t)\bigr)\Bigr] ,
    \end{aligned}
    \]
    where $\hat x(t \mid t)$ is the filtered estimate along the closed loop driven by $u$
    (\cref{def:lqgFilt}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.3.
  -/)
  (proof := /-- By Theorem~26.1 the cost of $u$ is $J^\star_{\rm LQG}$ plus the expected
    penalty, and $J^\star_{\rm LQG} = \operatorname{tr}(XP_0) + c_0 +
    \sum_{t<N}\operatorname{tr}(K_t^{\mathsf{T}} S_tK_t\Sigma(t \mid t))$
    (\cref{thm:lqsMinCost-lqg-eq-three-terms}). -/)]
theorem stochCost_lqg_eq_three_terms [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (hu : IsLQGAdmissible A B C N x₀ w v u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sf := kfFiltCov A C W V S₀
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let E : ℝ := ∑ t ∈ Finset.range N, trace ((K t)ᵀ * S t * K t * Sf t)
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      trace (X * P 0) + c₀ + E +
        ∫ ω, ∑ t ∈ Finset.range N,
          (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω)) :=
  (lqg_cost_three_terms A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).1 u hu

-- The optimal LQG cost in three terms
/-- For the LQG problem, the optimal cost is
`J⋆_LQG = Tr(XP₀) + ∑_{t=1}^N Tr(WP_t) + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))`: initial state, process
noise and estimation error, with `X = Σ₀ + μ₀μ₀ᵀ` and `S_t = R + BᵀP_{t+1}B`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.3. -/
@[blueprint "thm:lqsMinCost-lqg-eq-three-terms"
  (title := "The three-term optimal LQG cost")
  (statement := /-- In the setting of \cref{thm:stochCost-lqg-eq-three-terms},
    \[
    J^\star_{\rm LQG} = \operatorname{tr}(XP_0) + \sum_{t=1}^{N}\operatorname{tr}(WP_t) +
    \sum_{t=0}^{N-1}\operatorname{tr}\bigl(K_t^{\mathsf{T}} S_tK_t\,\Sigma(t \mid t)\bigr) .
    \]
    The first two terms are the full-information optimum $J^\star$ of Theorem~23.2
    (\cref{thm:lqsMinCost-eq-trace-secondMomentMat}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.3.
  -/)
  (proof := /-- Start from
    $J^\star_{\rm LQG} = \operatorname{tr}(P_0(\mu_0\mu_0^{\mathsf{T}} + \widetilde W_0)) +
    \gamma_0$ (\cref{thm:lqsMinCost-lqg-eq-trace-add}), where
    $\widetilde W_t = \Sigma(t \mid t-1) - \Sigma(t \mid t)$. For each $t < N$ use
    $K_t^{\mathsf{T}} S_tK_t = Q + A^{\mathsf{T}} P_{t+1}A - P_t$
    (\cref{thm:transpose-lqrGain-mul-mul-lqrGain-eq-sub}) and the time update
    $\Sigma(t+1 \mid t) = A\Sigma(t \mid t)A^{\mathsf{T}} + W$, which give
    \[
    \operatorname{tr}(Q\Sigma(t \mid t)) + \operatorname{tr}(P_{t+1}\widetilde W_{t+1}) =
    \operatorname{tr}(WP_{t+1}) + \operatorname{tr}(K_t^{\mathsf{T}} S_tK_t\Sigma(t \mid t)) +
    \operatorname{tr}(P_t\Sigma(t \mid t)) - \operatorname{tr}(P_{t+1}\Sigma(t+1 \mid t+1)) .
    \]
    The last two terms telescope; with $P_N = Q_f$ and $\Sigma(0 \mid -1) = \Sigma_0$ the sum
    is the stated formula. -/)]
theorem lqsMinCost_lqg_eq_three_terms [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sf := kfFiltCov A C W V S₀
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let E : ℝ := ∑ t ∈ Finset.range N, trace ((K t)ᵀ * S t * K t * Sf t)
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) = trace (X * P 0) + c₀ + E :=
  (lqg_cost_three_terms A B C Q Qf R hQ hQf hR N W V μ₀ S₀ x₀ w v hgm).2.1

-- The estimation-error weight: K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t
/-- For the backward Riccati recursion `P_t` of the constant data (`riccatiSeq`, `Q, Q_f ≥ 0`,
`R > 0`), the LQR gain `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A` (`lqrGain`) and
`S_t = R + BᵀP_{t+1}B` satisfy `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t` for every `t < N`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.3. -/
@[blueprint "thm:transpose-lqrGain-mul-mul-lqrGain-eq-sub"
  (title := "The estimation-error weight of the Riccati recursion")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $Q = Q^{\mathsf{T}} \ge 0$ and $Q_f = Q_f^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{n\times n}$,
    $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $N \in \mathbb{N}$. Let
    $P_0, \dots, P_N$ be the backward Riccati recursion of the constant data $A, B, Q, R$ with
    $P_N = Q_f$ (\cref{def:riccatiSeq}),
    $K_t = -\bigl(R + B^{\mathsf{T}} P_{t+1}B\bigr)^{-1}B^{\mathsf{T}} P_{t+1}A$
    (\cref{def:lqrGain}) and $S_t = R + B^{\mathsf{T}} P_{t+1}B$. Then for every $t < N$,
    \[
    K_t^{\mathsf{T}} S_tK_t = Q + A^{\mathsf{T}} P_{t+1}A - P_t .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.3.
  -/)
  (proof := /-- Write $P = P_{t+1}$, $K = K_t$, $S = S_t$. Since $S > 0$
    (\cref{thm:riccatiSeq-gain-posDef}) it is invertible and $SK = -B^{\mathsf{T}} PA$;
    transposing, using that $P$ and $S$ are symmetric, $A^{\mathsf{T}} PB = -K^{\mathsf{T}} S$.
    By \cref{thm:riccatiSeq-eq-closedLoop}, $P_t = Q + A^{\mathsf{T}} PA + A^{\mathsf{T}} PBK =
    Q + A^{\mathsf{T}} PA - K^{\mathsf{T}} SK$. -/)]
theorem transpose_lqrGain_mul_mul_lqrGain_eq_sub (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t := by
  intro P K S
  have hPs : ∀ t ≤ N, (P t)ᵀ = P t := fun t ht =>
    transpose_eq_of_posSemidef (riccatiSeq_posSemidef (fun _ => hQ) (fun _ => hR) hQf t ht)
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef hR.posSemidef
  intro t ht
  have hSpd : (S t).PosDef := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
    (fun _ => hQ) (fun _ => hR) hQf ht
  have hSs : (S t)ᵀ = S t := by
    simp only [S, transpose_add, transpose_mul, transpose_transpose, hRs, hPs (t + 1) ht,
      Matrix.mul_assoc]
  obtain ⟨hSK, hstep, -⟩ := riccatiStep_eq_gain A B Q R (P (t + 1))
    (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
  have hPt : P t = riccatiStep A B Q R (P (t + 1)) := riccatiSeq_of_lt _ _ _ _ _ _ ht
  have hT : Aᵀ * P (t + 1) * B = -((K t)ᵀ * S t) := by
    have h : (S t * K t)ᵀ = (-(Bᵀ * P (t + 1) * A))ᵀ := congrArg Matrix.transpose hSK
    rw [transpose_mul, hSs, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
      hPs (t + 1) ht] at h
    rw [h, neg_neg, Matrix.mul_assoc]
  rw [hPt, hstep]
  change (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - (Q + Aᵀ * P (t + 1) * (A + B * K t))
  rw [Matrix.mul_add (Aᵀ * P (t + 1)), ← Matrix.mul_assoc (Aᵀ * P (t + 1)) B, hT,
    Matrix.neg_mul]
  abel

/-! ### The per-step cost in steady state (Proposition 26.3) -/

-- The correction covariance: W̃ = Σ̂ - Σ̂_f = MΣ_eMᵀ
/-- With `P` a solution of the DARE (`IsDARESolution`) whose gain `K = lqrGain A B R P` makes
`A + BK` Schur, and `Σ̂` a stabilizing solution of the filter ARE (`IsStabilizingFilterARE`),
`M = Σ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹` (`kfGain`) and `Σ̂_f = Σ̂ - MCΣ̂`, the correction covariance is
`W̃ = Σ̂ - Σ̂_f = MΣ_eMᵀ` with `Σ_e = CΣ̂Cᵀ + V`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.3. -/
@[blueprint "thm:sub-filtCov-eq-kfGain-mul-mul-transpose"
  (title := "The steady-state correction covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q = Q^{\mathsf{T}} \ge 0$ and $W = W^{\mathsf{T}} \ge 0$ in
    $\mathbb{R}^{n\times n}$, $R = R^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and
    $V = V^{\mathsf{T}} > 0$ in $\mathbb{R}^{p\times p}$. Let $P$ be a solution of the DARE for
    $(A, B, Q, R)$ (\cref{def:isDARESolution}) whose gain
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}) makes
    $A + BK$ Schur (\cref{def:stability-isSchur}), and let $\hat\Sigma$ be a stabilizing
    solution of the filter algebraic Riccati equation for $(A, C, W, V)$
    (\cref{def:isStabilizingFilterARE}). Let $\Sigma_e = C\hat\Sigma C^{\mathsf{T}} + V$,
    $M = \hat\Sigma C^{\mathsf{T}}\Sigma_e^{-1}$ (\cref{def:kfGain}),
    $\hat\Sigma_f = \hat\Sigma - MC\hat\Sigma$ and $\widetilde W = \hat\Sigma - \hat\Sigma_f$.
    Then
    \[
    \widetilde W = M\Sigma_eM^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.3.
  -/)
  (proof := /-- $\widetilde W = MC\hat\Sigma$. Since $\hat\Sigma$ and $V$ are symmetric, so is
    $\Sigma_e$, and $\Sigma_e > 0$ is invertible; hence
    $M\Sigma_eM^{\mathsf{T}} = \hat\Sigma C^{\mathsf{T}}\Sigma_e^{-1}\Sigma_e\Sigma_e^{-1}
    C\hat\Sigma = \hat\Sigma C^{\mathsf{T}}\Sigma_e^{-1}C\hat\Sigma = MC\hat\Sigma$. -/)]
theorem sub_filtCov_eq_kfGain_mul_mul_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hW : W.PosSemidef) (hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) (hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh) :
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    Wt = M * (C * Sh * Cᵀ + V) * Mᵀ :=
  (lqg_stationary_perstep A B C Q R W V hQ hR hW hV P hP hPs Sh hSh).1

-- The first trace identity: Tr((Q + KᵀRK)Ξ) + Tr(QΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)
/-- In the setting of Proposition 26.3, every solution `Ξ` of the Stein equation
`Ξ = A_KΞA_Kᵀ + W̃`, `A_K = A + BK`, satisfies
`Tr((Q + KᵀRK)Ξ) + Tr(QΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.3. -/
@[blueprint "thm:trace-stein-add-trace-filtCov-eq"
  (title := "Per-step cost in steady state: the regulation term")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:sub-filtCov-eq-kfGain-mul-mul-transpose}, let
    $A_K = A + BK$. Then every $\Xi \in \mathbb{R}^{n\times n}$ with
    $\Xi = A_K\Xi A_K^{\mathsf{T}} + \widetilde W$ satisfies
    \[
    \operatorname{tr}\bigl((Q + K^{\mathsf{T}} RK)\Xi\bigr) +
    \operatorname{tr}\bigl(Q\hat\Sigma_f\bigr)
    = \operatorname{tr}\bigl(P\widetilde W\bigr) + \operatorname{tr}\bigl(Q\hat\Sigma_f\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.3.
  -/)
  (proof := /-- A solution of the DARE satisfies the Stein equation
    $P = A_K^{\mathsf{T}} PA_K + Q + K^{\mathsf{T}} RK$. The dual trace identity
    (\cref{thm:stein-dual-trace}) with $F = A_K$, $\tilde Q = Q + K^{\mathsf{T}} RK$ and the
    noise $\widetilde W$ gives $\operatorname{tr}((Q + K^{\mathsf{T}} RK)\Xi) =
    \operatorname{tr}(\widetilde WP) = \operatorname{tr}(P\widetilde W)$. -/)]
theorem trace_stein_add_trace_filtCov_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hW : W.PosSemidef) (hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) (hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let AK := A + B * K
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    ∀ Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt →
      trace ((Q + Kᵀ * R * K) * Ξ) + trace (Q * Shf) = trace (P * Wt) + trace (Q * Shf) := by
  intro _ _ _ _ _ Ξ hΞ
  exact ((lqg_stationary_perstep A B C Q R W V hQ hR hW hV P hP hPs Sh hSh).2.2 Ξ hΞ).1

-- The second trace identity: Tr(PW̃) + Tr(QΣ̂_f) = Tr(WP) + Tr(KᵀSKΣ̂_f)
/-- In the setting of Proposition 26.3, with `S = R + BᵀPB`,
`Tr(PW̃) + Tr(QΣ̂_f) = Tr(WP) + Tr(KᵀSKΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.3. -/
@[blueprint "thm:trace-mul-add-trace-filtCov-eq-trace-add"
  (title := "Per-step cost in steady state: the noise and estimation terms")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:sub-filtCov-eq-kfGain-mul-mul-transpose}, let
    $S = R + B^{\mathsf{T}} PB$. Then
    \[
    \operatorname{tr}\bigl(P\widetilde W\bigr) + \operatorname{tr}\bigl(Q\hat\Sigma_f\bigr)
    = \operatorname{tr}(WP) + \operatorname{tr}\bigl(K^{\mathsf{T}} SK\hat\Sigma_f\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.3.
  -/)
  (proof := /-- Use $K^{\mathsf{T}} SK = Q + A^{\mathsf{T}} PA - P$ (the steady-state form of
    \cref{thm:transpose-lqrGain-mul-mul-lqrGain-eq-sub}) and
    $\hat\Sigma = A\hat\Sigma_fA^{\mathsf{T}} + W$ (the filter ARE):
    \[
    \begin{aligned}
    \operatorname{tr}(WP) + \operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)
    &= \operatorname{tr}(WP) + \operatorname{tr}(Q\hat\Sigma_f) +
    \operatorname{tr}(A^{\mathsf{T}} PA\hat\Sigma_f) - \operatorname{tr}(P\hat\Sigma_f)\\
    &= \operatorname{tr}(Q\hat\Sigma_f) + \operatorname{tr}\bigl(P(W +
    A\hat\Sigma_fA^{\mathsf{T}})\bigr) - \operatorname{tr}(P\hat\Sigma_f)\\
    &= \operatorname{tr}(Q\hat\Sigma_f) + \operatorname{tr}(P\hat\Sigma) -
    \operatorname{tr}(P\hat\Sigma_f)
    = \operatorname{tr}(Q\hat\Sigma_f) + \operatorname{tr}(P\widetilde W) .
    \end{aligned}
    \] -/)]
theorem trace_mul_add_trace_filtCov_eq_trace_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hW : W.PosSemidef) (hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) (hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    trace (P * Wt) + trace (Q * Shf) = trace (W * P) + trace (Kᵀ * S * K * Shf) := by
  intro _ _ _ _ _
  have h := lqg_stationary_perstep A B C Q R W V hQ hR hW hV P hP hPs Sh hSh
  obtain ⟨Ξ, hΞ, -⟩ := h.2.1
  exact (h.2.2 Ξ hΞ).2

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

/-! ## The chapter 26 results, one theorem per part (the stationary LQG controller, its
closed loop and its average cost)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 26.3 (`isStationaryLQGInput_spec`, wrapped by `stationary_spec`),
Proposition 26.4 (`lqg_stationary_closedloop`, wrapped by `closedloop`, through George's helper
`closedloop_any`, which states the same parts for any gains `K`, `M`) and Theorem 26.4
(`lqg_average_cost_optimal`, wrapped by `average`, and its helper `average_ii`).

Not restated here.
* Definition 26.3: the characterization of the stationary LQG input is
  `isStationaryLQGInput_iff_exists` below, George's `isStationaryLQGInput_spec` with the initial
  condition written as a set binder (one `∧` instead of two). The definition
  `IsStationaryLQGInput` carries the blueprint node of Definition 26.3 (`attrs_D.lean`).
* Proposition 26.4: `x = x̂_f + x̃_f` is `x̃_f = x - x̂_f` read backwards (Mathlib's
  `add_sub_cancel`); `u(t) = Kx̂_f(t)` is the definition of `IsStationaryLQGInput` (the
  hypothesis `hu t ω`); `Cov w(t) = W` and `Cov v(t + 1) = V` are Proposition 24.5 applied to the
  model's clauses `hgm.2.1 t` and `hgm.2.2.1 (t + 1)` (ControlLib's `isGaussianVecPSD_moments`
  in `KalmanFilter.lean`, and George's `isGaussianVec_moments`; for the law, Mathlib's
  `covariance_eval_multivariateGaussian`); the
  factorization `χ_{A_cl} = χ_{A+BK} χ_{(I-MC)A}` is Mathlib's
  `Matrix.charpoly_fromBlocks_zero₂₁`, and `χ_{(I-MC)A} = χ_{A-AMC}` is Mathlib's
  `Matrix.charpoly_mul_comm` with `mul_sub`, `mul_one`, `mul_assoc`.
* Theorem 26.4 (iii), the second form `Tr(WP) + Tr(KᵀSKΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)` of the value, is
  Proposition 26.3 (lane C's `trace_mul_add_trace_filtCov_eq_trace_add`, read backwards, with
  `W = GGᵀ ≥ 0` and `V > 0` from the model); "independent of the prior" and "the controller
  depends on neither `μ₀` nor `Σ₀`" are the form of the statements (`K`, `M` and the value do not
  involve `μ₀`, `Σ₀`).
* Proposition 26.5 (`lqg_placement`, wrapped by `placement`): `u(t) = Kx̂(t ∣ t)` is the
  definition of `IsStationaryLQGInput`; the current-observer form
  `x̂(t+1 ∣ t+1) = x̄ + M(y(t+1) - Cx̄)`, `x̄ = Ax̂(t ∣ t) + Bu(t)`, is the recursion of
  `observerPred` with gain `AM` together with ControlLib's `currentObserver_update_eq`
  (Definition 18.5); the uniqueness of `K` and of `L = AM` for `m = p = 1` is ControlLib's
  `ackermann_unique` (Corollary 17.1) and `observer_ackermann_unique`, applied with
  `χ_d = χ_{A+BK}` and `χ_d = χ_{A-AMC}` (monic of degree `n`).

Hypotheses dropped (parts that never use them):
* Proposition 26.4, the closed-loop dynamics and the independence of the noise from the state:
  they hold for any gains `K`, `M` (George's `closedloop_any`), so `Q`, `R`, `P`, `Σ̂` and their
  hypotheses are dropped; the covariance and independence of the noise pairs
  `(w(t), v(t + 1))` involve the model only, so the controller is dropped too.
* Proposition 26.4, the closed-loop matrix is Schur: it uses only that `P` and `Σ̂` are stabilizing
  (George's proof); the probabilistic data, `Q ≥ 0`, `R > 0`, and the stabilizability and
  detectability hypotheses (which George's statement assumes and his proof ignores) are dropped.
  The covariance convergence likewise drops `Q ≥ 0`, `R > 0` and those four hypotheses.
* Theorem 26.4 (ii): admissibility, the average cost and the convergence of the running average
  of the stationary controller use neither `Q = C_QᵀC_Q` nor the stabilizability and
  detectability hypotheses (George's helper `average_ii`); they are dropped.

Conventions: `Ω` carries a probability measure (`volume`); the model is
`IsGaussMarkov W V μ₀ S₀ x₀ w v`; the stationary LQG controller with gains `K`, `M` from
`x̂(0 ∣ -1) = ξ` is `IsStationaryLQGInput A B C K M ξ x₀ w v u`, with states
`x = stochTraj A B 0 x₀ w u`, outputs `y = gmOutput C x v`, predictions
`x̂(t ∣ t-1) = observerPred A B C (A * M) u ξ y t` (pathwise), filtered estimates
`x̂_f(t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))` and errors `x̃_f(t) = x(t) - x̂_f(t)`; the
stationary LQG gains are `K = lqrGain A B R P` and `M = kfGain C V Σ̂` for `P` a stabilizing
solution of the DARE and `Σ̂` a stabilizing solution of the filter ARE; block matrices are
`fromBlocks` on `Fin n ⊕ Fin n`, stacked vectors `Sum.elim`, and the Schur property and the
covariance of the closed-loop state use the matrix moved to `Fin (n + n)` by `finSumFinEquiv`. -/

/-! ### The stationary LQG controller (Definition 26.3) -/

omit [MeasureSpace Ω] in
-- The stationary LQG input in terms of a controller state
/-- With `P` a stabilizing solution of the DARE, `K = lqrGain A B R P`, `Σ̂` a stabilizing
solution of the filter ARE and `M = kfGain C V Σ̂`, an input `u` is the input of the stationary
LQG controller from `x̂(0 ∣ -1) = ξ` (`IsStationaryLQGInput`) if and only if some controller-state
sequence `x̂(t ∣ t-1)` with `x̂(0 ∣ -1) = ξ` obeys, at every time and sample,
`u(t) = K(x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1)))` and
`x̂(t+1 ∣ t) = A(x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))) + Bu(t)` along the closed loop.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 26.3. -/
@[blueprint "thm:isStationaryLQGInput-iff-exists"
  (title := "The stationary LQG controller")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a set, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $Q, W \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and
    $V \in \mathbb{R}^{p\times p}$. Let $P$ be a stabilizing solution of the DARE for
    $(A, B, Q, R)$ (\cref{def:isStabilizingDARESolution}) with gain
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}), and let
    $\hat\Sigma$ be a stabilizing solution of the filter algebraic Riccati equation for
    $(A, C, W, V)$ (\cref{def:isStabilizingFilterARE}) with
    $M = \hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}). Let $\xi \in \mathbb{R}^n$, let $x(0)$, $w(0), w(1), \ldots$,
    $v(0), v(1), \ldots$ and $u(0), u(1), \ldots$ be maps from $\Omega$ to $\mathbb{R}^n$,
    $\mathbb{R}^n$, $\mathbb{R}^p$ and $\mathbb{R}^m$, let $x(t)$ be the states of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}) and
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}). Then $u$ is the input of the stationary LQG
    controller with gains $K$, $M$ from $\hat x(0\mid -1) = \xi$
    (\cref{def:isStationaryLQGInput}) if and only if there are maps
    $\hat x(t\mid t-1) : \Omega \to \mathbb{R}^n$, $t \ge 0$, with $\hat x(0\mid -1) = \xi$
    such that for every $t$ and every sample, with
    $\hat x(t\mid t) = \hat x(t\mid t-1) + M\bigl(y(t) - C\hat x(t\mid t-1)\bigr)$,
    \[
    u(t) = K\hat x(t\mid t) \quad\text{and}\quad \hat x(t+1\mid t) = A\hat x(t\mid t) + Bu(t) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~26.3.
  -/)
  (proof := /-- If $u$ is the stationary LQG input, take for $\hat x(t\mid t-1)$ the
    predictions of the observer with gain $AM$ (\cref{def:observerPred}); its recursion
    $\hat x(t+1\mid t) = A\hat x(t\mid t-1) + Bu(t) + AM\bigl(y(t) - C\hat x(t\mid t-1)\bigr)$ is
    $A\hat x(t\mid t) + Bu(t)$. Conversely, the same computation shows by induction on $t$ that
    any such sequence is the sequence of observer predictions, so $u(t) = K\hat x(t\mid t)$ is
    the defining equation of the stationary LQG input. -/)]
theorem isStationaryLQGInput_iff_exists (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsStabilizingDARESolution A B Q R P) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (hSh : IsStabilizingFilterARE A C W V Sh) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    IsStationaryLQGInput A B C K M ξ x₀ w v u ↔
      ∃ xh ∈ {z : ℕ → Ω → Fin n → ℝ | ∀ ω, z 0 ω = ξ}, ∀ t ω,
        u t ω = K *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) ∧
          xh (t + 1) ω = A *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) + B *ᵥ u t ω :=
  isStationaryLQGInput_spec A B C Q R W V P hP Sh hSh ξ x₀ w v u

/-! ### The closed loop (Proposition 26.4) -/

-- The closed-loop dynamics of estimate and error
/-- Along the closed loop of the stationary LQG controller with any gains `K`, `M`
(`IsStationaryLQGInput`) and a Gauss–Markov model, the filtered estimate
`x̂_f(t) = x̂(t ∣ t)` and the error `x̃_f(t) = x(t) - x̂_f(t)` obey, at every time and sample,
`(x̂_f, x̃_f)(t+1) = [A + BK, MCA; 0, (I - MC)A](x̂_f, x̃_f)(t) + G_cl(w(t), v(t+1))` with
`G_cl = [MC, M; I - MC, -M]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:stationaryLQG-closedLoop-succ"
  (title := "The LQG closed loop: dynamics")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $K \in \mathbb{R}^{m\times n}$ and $M \in \mathbb{R}^{n\times p}$, and let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with
    parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Let $\xi \in
    \mathbb{R}^n$ and let $u$ be the input of the stationary LQG controller with gains $K$, $M$
    from $\hat x(0\mid -1) = \xi$ (\cref{def:isStationaryLQGInput}), with states $x(t)$ of
    $x(t+1) = Ax(t) + Bu(t) + w(t)$ from $x(0)$ (\cref{def:stochTraj}), outputs
    $y(t) = Cx(t) + v(t)$ (\cref{def:gmOutput}) and predictions $\hat x(t\mid t-1)$ of the
    observer with gain $AM$ from $\xi$ (\cref{def:observerPred}). Let
    $\hat x_f(t) = \hat x(t\mid t-1) + M\bigl(y(t) - C\hat x(t\mid t-1)\bigr)$ and
    $\tilde x_f(t) = x(t) - \hat x_f(t)$. Then for every $t \in \mathbb{N}$ and every sample,
    \[
    \begin{bmatrix}\hat x_f(t+1)\\ \tilde x_f(t+1)\end{bmatrix}
    = \begin{bmatrix}A + BK & MCA\\ 0 & (I - MC)A\end{bmatrix}
    \begin{bmatrix}\hat x_f(t)\\ \tilde x_f(t)\end{bmatrix}
    + \begin{bmatrix}MC & M\\ I - MC & -M\end{bmatrix}
    \begin{bmatrix}w(t)\\ v(t+1)\end{bmatrix} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- The observer recursion gives $\hat x(t+1\mid t) = A\hat x_f(t) + Bu(t)$, and
    $u(t) = K\hat x_f(t)$. Subtracting from the state equation,
    $\tilde x(t+1\mid t) = x(t+1) - \hat x(t+1\mid t) = A\tilde x_f(t) + w(t)$. With
    $y(t+1) = Cx(t+1) + v(t+1)$,
    \[
    \begin{aligned}
    \hat x_f(t+1) &= \hat x(t+1\mid t) + M\bigl(C\tilde x(t+1\mid t) + v(t+1)\bigr)
    = (A + BK)\hat x_f(t) + MCA\tilde x_f(t) + MCw(t) + Mv(t+1) ,\\
    \tilde x_f(t+1) &= (I - MC)\tilde x(t+1\mid t) - Mv(t+1)
    = (I - MC)A\tilde x_f(t) + (I - MC)w(t) - Mv(t+1) .
    \end{aligned}
    \] -/)]
theorem stationaryLQG_closedLoop_succ [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (hu : IsStationaryLQGInput A B C K M ξ x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    ∀ t ω, Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
      Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω) := by
  intro _ _ _ _ _ _ _ t ω
  exact ((closedloop_any A B C 0 0 W V K M μ₀ S₀ x₀ w v hgm ξ u hu).1 t ω).2.2

-- The process noise and the next measurement noise are uncorrelated
/-- In a linear Gauss–Markov model (`IsGaussMarkov`), the process noise `w(t)` and the next
measurement noise `v(t + 1)` are uncorrelated: their cross-covariance (`crossCovMat`) is `0`.
Together with `Cov w(t) = W` and `Cov v(t + 1) = V` this says that the noise vector
`(w(t), v(t + 1))` driving the LQG closed loop has covariance `diag(W, V)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:gaussMarkov-crossCovMat-processNoise-measNoise-succ"
  (title := "The LQG closed loop: the noise covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x(0)$, $w(0), w(1), \ldots$
    and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with parameters $W$, $V$,
    $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Then for every $t \in \mathbb{N}$ the
    cross-covariance (\cref{def:crossCovMat}) of $w(t)$ and $v(t+1)$ vanishes:
    \[
    \mathbb{E}\Bigl[\bigl(w(t) - \mathbb{E}w(t)\bigr)\bigl(v(t+1) -
    \mathbb{E}v(t+1)\bigr)^{\mathsf{T}}\Bigr] = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- In the model, $w(t)$ and $v(t+1)$ are independent, and as Gaussian vectors they
    have finite second moments; independent random vectors with finite second moments are
    uncorrelated. -/)]
theorem gaussMarkov_crossCovMat_processNoise_measNoise_succ
    [IsProbabilityMeasure (volume : Measure Ω)]
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (t : ℕ) :
    crossCovMat (w t) (v (t + 1)) = 0 := by
  obtain ⟨u, hu⟩ := exists_stationary_input (0 : Matrix (Fin n) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin n) ℝ) 0 0 0 x₀ w v
  exact ((closedloop_any (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 0) ℝ)
    (0 : Matrix (Fin p) (Fin n) ℝ) 0 0 W V 0 0 μ₀ S₀ x₀ w v hgm 0 u hu).2.1 t).2.2.1

-- The noise at time t is independent of the closed-loop state at time t
/-- Along the closed loop of the stationary LQG controller with any gains `K`, `M` and a
Gauss–Markov model, the noise vector `(w(t), v(t + 1))` is independent of the closed-loop state
`(x̂_f(t), x̃_f(t))`, for every `t`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:stationaryLQG-indepFun-noise-state"
  (title := "The LQG closed loop: the noise is independent of the state")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:stationaryLQG-closedLoop-succ}, for every
    $t \in \mathbb{N}$ the noise vector $\bigl(w(t), v(t+1)\bigr)$ is independent of the
    closed-loop state $\bigl(\hat x_f(t), \tilde x_f(t)\bigr)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- The closed-loop state at time $t$ is a measurable function of $x(0)$,
    $w(0), \dots, w(t-1)$ and $v(0), \dots, v(t)$, and in the model these are independent of
    $\bigl(w(t), v(t+1)\bigr)$, since the two groups involve disjoint sets of the independent
    variables $x(0)$, $w(s)$, $v(s)$. -/)]
theorem stationaryLQG_indepFun_noise_state [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (hu : IsStationaryLQGInput A B C K M ξ x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    ∀ t, IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω)) := by
  intro _ _ _ _ _ t
  exact ((closedloop_any A B C 0 0 W V K M μ₀ S₀ x₀ w v hgm ξ u hu).2.1 t).2.2.2

-- The noise pairs are independent across time
/-- In a linear Gauss–Markov model (`IsGaussMarkov`), the noise vectors `(w(t), v(t + 1))`,
`t ∈ ℕ`, that drive the LQG closed loop are mutually independent (`iIndepFun`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:gaussMarkov-iIndepFun-processNoise-measNoise-succ"
  (title := "The LQG closed loop: the noise is white")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space and let $x(0)$, $w(0), w(1), \ldots$
    and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with parameters $W$, $V$,
    $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Then the random vectors
    \[
    \bigl(w(0), v(1)\bigr),\ \bigl(w(1), v(2)\bigr),\ \bigl(w(2), v(3)\bigr),\ \ldots
    \]
    are mutually independent.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- The $\sigma$-algebras generated by $x(0)$, the $w(s)$ and the $v(s)$ are
    independent (\cref{def:isGaussMarkov}). The pairs $\bigl(w(t), v(t+1)\bigr)$ for different
    $t$ involve pairwise disjoint sets of these variables, so the $\sigma$-algebras they
    generate are independent. -/)]
theorem gaussMarkov_iIndepFun_processNoise_measNoise_succ
    [IsProbabilityMeasure (volume : Measure Ω)]
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    iIndepFun (fun t ω => (w t ω, v (t + 1) ω)) := by
  obtain ⟨u, hu⟩ := exists_stationary_input (0 : Matrix (Fin n) (Fin n) ℝ)
    (0 : Matrix (Fin n) (Fin 0) ℝ) (0 : Matrix (Fin p) (Fin n) ℝ) 0 0 0 x₀ w v
  exact (closedloop_any (0 : Matrix (Fin n) (Fin n) ℝ) (0 : Matrix (Fin n) (Fin 0) ℝ)
    (0 : Matrix (Fin p) (Fin n) ℝ) 0 0 W V 0 0 μ₀ S₀ x₀ w v hgm 0 u hu).2.2.1

-- The closed-loop matrix is Schur
/-- With `P` a stabilizing solution of the DARE, `K = lqrGain A B R P`, `Σ̂` a stabilizing
solution of the filter ARE and `M = kfGain C V Σ̂`, the closed-loop matrix
`[A + BK, MCA; 0, (I - MC)A]` of the stationary LQG controller is Schur.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:isSchur-stationaryLQG-closedLoop"
  (title := "The LQG closed loop is Schur")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$, $B \in \mathbb{R}^{n\times m}$,
    $C \in \mathbb{R}^{p\times n}$, $Q, W \in \mathbb{R}^{n\times n}$,
    $R \in \mathbb{R}^{m\times m}$ and $V \in \mathbb{R}^{p\times p}$. Let $P$ be a stabilizing
    solution of the DARE for $(A, B, Q, R)$ (\cref{def:isStabilizingDARESolution}) with gain
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}), and let
    $\hat\Sigma$ be a stabilizing solution of the filter algebraic Riccati equation for
    $(A, C, W, V)$ (\cref{def:isStabilizingFilterARE}) with
    $M = \hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}). Then the $2n\times 2n$ matrix
    \[
    A_{\rm cl} = \begin{bmatrix}A + BK & MCA\\ 0 & (I - MC)A\end{bmatrix}
    \]
    is Schur (\cref{def:stability-isSchur}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- $A_{\rm cl}$ is block upper triangular, so its characteristic polynomial is the
    product of those of $A + BK$ and $(I - MC)A$, and its eigenvalues are those of the two
    diagonal blocks. Since $\det(\lambda I - EH) = \det(\lambda I - HE)$ for square $E$, $H$,
    $(I - MC)A$ has the characteristic polynomial of $A(I - MC) = A - AMC$. The matrix $A + BK$
    is Schur because $P$ is stabilizing, and $A - AMC$ is Schur because $\hat\Sigma$ is
    stabilizing. So every eigenvalue of $A_{\rm cl}$ has modulus less than one. -/)]
theorem isSchur_stationaryLQG_closedLoop (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let e := finSumFinEquiv (m := n) (n := n)
    IsSchur (reindex e e Acl) := by
  intro K M Acl e
  have h5 : ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (complexify Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : complexify Z = Z.map Complex.ofRealHom := by ext i k; simp [complexify]
    rw [this, Matrix.charpoly_map]
  rw [isSchur_iff_forall_mem_spectrum]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul, h5] at hμ
  rcases hμ with h | h
  · exact (isSchur_iff_forall_mem_spectrum _).1 hP.2 μ (by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  · exact (isSchur_iff_forall_mem_spectrum _).1 hSh.2 μ (by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)

-- The closed-loop covariance converges to the solution of the Stein equation
/-- Along the closed loop of the stationary LQG controller (gains `K = lqrGain A B R P`,
`M = kfGain C V Σ̂` from stabilizing solutions `P`, `Σ̂`) with a Gauss–Markov model, exactly one
matrix `Ξ` both solves the closed-loop Stein equation `Ξ = A_clΞA_clᵀ + G_cl diag(W, V) G_clᵀ`
and is the limit of the covariances of the closed-loop state `(x̂_f(t), x̃_f(t))`; this holds
from every `x̂(0 ∣ -1) = ξ` and every prior `(μ₀, Σ₀)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 26.4. -/
@[blueprint "thm:stationaryLQG-existsUnique-stein-tendsto-covMat"
  (title := "The LQG closed loop: the covariance converges")
  (latexEnv := "lemma")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $Q, W \in \mathbb{R}^{n\times n}$, $R \in \mathbb{R}^{m\times m}$ and
    $V \in \mathbb{R}^{p\times p}$, and let $P$, $K$, $\hat\Sigma$, $M$ and $A_{\rm cl}$ be as
    in \cref{thm:isSchur-stationaryLQG-closedLoop}. Let $x(0)$, $w(0), w(1), \ldots$ and
    $v(0), v(1), \ldots$ form a linear Gauss--Markov model with parameters $W$, $V$, $\mu_0$,
    $\Sigma_0$ (\cref{def:isGaussMarkov}), let $\xi \in \mathbb{R}^n$, let $u$ be the input of
    the stationary LQG controller with gains $K$, $M$ from $\hat x(0\mid -1) = \xi$
    (\cref{def:isStationaryLQGInput}), and let $\hat x_f(t)$, $\tilde x_f(t)$ be as in
    \cref{thm:stationaryLQG-closedLoop-succ}. Let
    $G_{\rm cl} = \begin{bmatrix}MC & M\\ I - MC & -M\end{bmatrix}$ and
    $D = \operatorname{diag}(W, V)$. Then there is exactly one $\Xi \in \mathbb{R}^{2n\times 2n}$
    such that
    \[
    \Xi = A_{\rm cl}\Xi A_{\rm cl}^{\mathsf{T}} + G_{\rm cl}DG_{\rm cl}^{\mathsf{T}}
    \quad\text{and}\quad
    \operatorname{Cov}\bigl(\hat x_f(t), \tilde x_f(t)\bigr) \to \Xi \quad (t \to \infty) ,
    \]
    where $\operatorname{Cov}$ is the covariance (\cref{def:covMat}) of the stacked vector in
    $\mathbb{R}^{2n}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~26.4.
  -/)
  (proof := /-- By \cref{thm:stationaryLQG-closedLoop-succ} the closed-loop state obeys
    $\xi(t+1) = A_{\rm cl}\xi(t) + G_{\rm cl}\nu(t)$ with $\nu(t) = (w(t), v(t+1))$, where the
    $\nu(t)$ are independent (\cref{thm:gaussMarkov-iIndepFun-processNoise-measNoise-succ}),
    independent of $\xi(t)$ (\cref{thm:stationaryLQG-indepFun-noise-state}) and have
    covariance $D$ (\cref{thm:gaussMarkov-crossCovMat-processNoise-measNoise-succ}). Hence
    $\operatorname{Cov}\xi(t+1) = A_{\rm cl}\operatorname{Cov}\xi(t)A_{\rm cl}^{\mathsf{T}} +
    G_{\rm cl}DG_{\rm cl}^{\mathsf{T}}$. Since $A_{\rm cl}$ is Schur
    (\cref{thm:isSchur-stationaryLQG-closedLoop}) and $G_{\rm cl}DG_{\rm cl}^{\mathsf{T}} \ge 0$,
    the Stein equation has exactly one solution and the covariance recursion converges to it
    from every initial covariance (Proposition~23.7). -/)]
theorem stationaryLQG_existsUnique_stein_tendsto_covMat
    [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    let Dn : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fromBlocks W 0 0 V
    let e := finSumFinEquiv (m := n) (n := n)
    IsStationaryLQGInput A B C K M ξ x₀ w v u →
      ∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ)) := by
  intro K M _ _ _ _ _ _ _ _ _ hu
  exact ((closedloop_any A B C Q R W V K M μ₀ S₀ x₀ w v hgm ξ u hu).2.2.2.2.2
    (isSchur_stationaryLQG_closedLoop A B C Q R W V P hP Sh hSh)).1

/-! ### Optimality of the stationary controller (Theorem 26.4) -/

-- Every admissible policy has J_av ≥ Tr(WP) + Tr(KᵀSKΣ̂_f)
/-- On the infinite horizon, with `Q = C_QᵀC_Q ≥ 0`, `R > 0`, `W = GGᵀ`, `(A, B)` stabilizable,
`(A, C_Q)` detectable, `(A, C)` detectable, `(A, G)` stabilizable, `P` a stabilizing solution of
the DARE (`K = lqrGain A B R P`, `S = R + BᵀPB`), `Σ̂` a stabilizing solution of the filter ARE
(`M = kfGain C V Σ̂`, `Σ̂_f = Σ̂ - MCΣ̂`) and a Gauss–Markov model, every policy that is admissible
on every horizon (`IsLQGAdmissible`) has average cost (`avgCost`)
`J_av ≥ Tr(WP) + Tr(KᵀSKΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.4. -/
@[blueprint "thm:trace-le-avgCost-lqg"
  (title := "Average-cost LQG: the lower bound")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $Q \in \mathbb{R}^{n\times n}$ positive semidefinite, $R \in \mathbb{R}^{m\times m}$
    positive definite, $V \in \mathbb{R}^{p\times p}$ and $C_Q, G \in \mathbb{R}^{n\times n}$
    with $Q = C_Q^{\mathsf{T}} C_Q$ and $W = GG^{\mathsf{T}}$. Assume $(A, B)$ and $(A, G)$ are
    stabilizable (\cref{def:isStabilizableDT}) and $(A, C_Q)$ and $(A, C)$ are detectable
    (\cref{def:isDetectableDT}). Let $P$ be a stabilizing solution of the DARE for
    $(A, B, Q, R)$ (\cref{def:isStabilizingDARESolution}),
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}) and
    $S = R + B^{\mathsf{T}} PB$; let $\hat\Sigma$ be a stabilizing solution of the filter
    algebraic Riccati equation for $(A, C, W, V)$ (\cref{def:isStabilizingFilterARE}),
    $M = \hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}) and $\hat\Sigma_f = \hat\Sigma - MC\hat\Sigma$. Let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with
    parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}). Then every policy $u$
    that is admissible on every horizon $N$ (\cref{def:isLQGAdmissible}) has average cost
    (\cref{def:avgCost})
    \[
    J_{\rm av} \ge \operatorname{tr}(WP) + \operatorname{tr}\bigl(K^{\mathsf{T}}
    SK\hat\Sigma_f\bigr) ,
    \]
    where $x$ is the state of the system driven by $u$ (\cref{def:stochTraj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.4.
  -/)
  (proof := /-- Fix $N$ and consider the $N$-step LQG problem with $Q_f = 0$. Its regulator
    matrices are the iterates $P^{(N-t)}$ of the DARE from $0$, with gains $K^{(N-1-t)}$ and
    $S^{(N-1-t)}$, and its filter covariances $\Sigma(t\mid t)$ do not depend on $N$. The
    three-term decomposition of the cost (Theorem~26.3, \cref{thm:stochCost-lqg-eq-three-terms})
    with the nonnegative terms dropped gives
    \[
    \mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) + u(t)^{\mathsf{T}}
    Ru(t)\bigr)\Bigr] \ge \sum_{j=0}^{N-1}\operatorname{tr}\bigl(WP^{(j)}\bigr)
    + \sum_{t=0}^{N-1}\operatorname{tr}\bigl(\Gamma_{N-1-t}\Sigma(t\mid t)\bigr) ,
    \]
    $\Gamma_j = K^{(j)\mathsf{T}}S^{(j)}K^{(j)}$. Divide by $N$. Since $P^{(j)} \to P$
    (Theorem~21.1), the first average tends to $\operatorname{tr}(WP)$. Since
    $\Gamma_j \to K^{\mathsf{T}} SK$ and $\Sigma(t\mid t) \to \hat\Sigma_f$ (Theorem~25.3 and
    the continuity of the measurement update), the second average, whose two indices run in
    opposite directions, tends to $\operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)$ by a
    two-sided averaging argument. Hence the $\limsup$ of the running averages is at least
    $\operatorname{tr}(WP) + \operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)$. -/)]
theorem trace_le_avgCost_lqg [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (CQ G : Matrix (Fin n) (Fin n) ℝ) (hQC : Q = CQᵀ * CQ) (hWG : W = G * Gᵀ)
    (hAB : IsStabilizableDT A B) (hACQ : IsDetectableDT A CQ) (hAC : IsDetectableDT A C)
    (hAG : IsStabilizableDT A G)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      ((trace (W * P) + trace (Kᵀ * S * K * Shf) : ℝ) : EReal) ≤
        avgCost Q R (stochTraj A B 0 x₀ w u) u :=
  (lqg_average_cost_optimal A B C Q R hQ hR W V CQ G hQC hWG hAB hACQ hAC hAG P hP Sh hSh μ₀ S₀
    x₀ w v hgm).1

-- The stationary LQG controller is admissible
/-- With `Q ≥ 0`, `R > 0`, `W = GGᵀ`, `P` a stabilizing solution of the DARE
(`K = lqrGain A B R P`), `Σ̂` a stabilizing solution of the filter ARE (`M = kfGain C V Σ̂`) and a
Gauss–Markov model, the input of the stationary LQG controller from any `x̂(0 ∣ -1) = ξ`
(`IsStationaryLQGInput`) is admissible on every horizon (`IsLQGAdmissible`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.4. -/
@[blueprint "thm:isLQGAdmissible-of-isStationaryLQGInput"
  (title := "The stationary LQG controller is admissible")
  (latexEnv := "lemma")
  (statement := /-- In the setting of \cref{thm:avgCost-stationaryLQG-eq-trace}, let
    $\xi \in \mathbb{R}^n$ and let $u$ be the input of the stationary LQG controller with gains
    $K$, $M$ from $\hat x(0\mid -1) = \xi$ (\cref{def:isStationaryLQGInput}). Then $u$ is
    admissible on every horizon $N$ (\cref{def:isLQGAdmissible}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.4.
  -/)
  (proof := /-- The controller computes $u(t)$ from the output record $y(0), \dots, y(t)$ by a
    fixed affine recursion, so $u(t) = \pi_t(Y_t)$ with $\pi_t$ continuous, hence Borel. The
    closed-loop state is a linear function of $x(0)$, the $w(s)$ and the $v(s)$, which have
    finite second moments, so $u(t) = K\hat x_f(t)$ has finite second moments. -/)]
theorem isLQGAdmissible_of_isStationaryLQGInput [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hWG : W = G * Gᵀ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      ∀ N, IsLQGAdmissible A B C N x₀ w v u := by
  intro K M ξ u hu
  exact stationary_admissible A B C K M ξ x₀ w v u hu
    ((average_ii A B C Q R hQ hR W V G hWG P hP Sh hSh μ₀ S₀ x₀ w v hgm).1 ξ u hu).1

-- The stationary LQG controller has J_av = Tr(WP) + Tr(KᵀSKΣ̂_f)
/-- With `Q ≥ 0`, `R > 0`, `W = GGᵀ`, `P` a stabilizing solution of the DARE
(`K = lqrGain A B R P`, `S = R + BᵀPB`), `Σ̂` a stabilizing solution of the filter ARE
(`M = kfGain C V Σ̂`, `Σ̂_f = Σ̂ - MCΣ̂`) and a Gauss–Markov model, the stationary LQG controller,
from any `x̂(0 ∣ -1) = ξ` and for any prior, has average cost (`avgCost`)
`J_av = Tr(WP) + Tr(KᵀSKΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.4. -/
@[blueprint "thm:avgCost-stationaryLQG-eq-trace"
  (title := "Average cost of the stationary LQG controller")
  (statement := /-- Let $\Omega$ be a probability space, $A \in \mathbb{R}^{n\times n}$,
    $B \in \mathbb{R}^{n\times m}$, $C \in \mathbb{R}^{p\times n}$,
    $Q \in \mathbb{R}^{n\times n}$ positive semidefinite, $R \in \mathbb{R}^{m\times m}$
    positive definite, $V \in \mathbb{R}^{p\times p}$ and $G \in \mathbb{R}^{n\times n}$ with
    $W = GG^{\mathsf{T}}$. Let $P$ be a stabilizing solution of the DARE for $(A, B, Q, R)$
    (\cref{def:isStabilizingDARESolution}),
    $K = -\bigl(R + B^{\mathsf{T}} PB\bigr)^{-1}B^{\mathsf{T}} PA$ (\cref{def:lqrGain}) and
    $S = R + B^{\mathsf{T}} PB$; let $\hat\Sigma$ be a stabilizing solution of the filter
    algebraic Riccati equation for $(A, C, W, V)$ (\cref{def:isStabilizingFilterARE}),
    $M = \hat\Sigma C^{\mathsf{T}}\bigl(C\hat\Sigma C^{\mathsf{T}} + V\bigr)^{-1}$
    (\cref{def:kfGain}) and $\hat\Sigma_f = \hat\Sigma - MC\hat\Sigma$. Let $x(0)$,
    $w(0), w(1), \ldots$ and $v(0), v(1), \ldots$ form a linear Gauss--Markov model with
    parameters $W$, $V$, $\mu_0$, $\Sigma_0$ (\cref{def:isGaussMarkov}), let
    $\xi \in \mathbb{R}^n$ and let $u$ be the input of the stationary LQG controller with gains
    $K$, $M$ from $\hat x(0\mid -1) = \xi$ (\cref{def:isStationaryLQGInput}). Then its average
    cost (\cref{def:avgCost}) is
    \[
    J_{\rm av} = \operatorname{tr}(WP) + \operatorname{tr}\bigl(K^{\mathsf{T}}
    SK\hat\Sigma_f\bigr) ,
    \]
    where $x$ is the state of the system driven by $u$ (\cref{def:stochTraj}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.4.
  -/)
  (proof := /-- The closed-loop matrix is Schur (\cref{thm:isSchur-stationaryLQG-closedLoop}),
    so the covariance of the closed-loop state $(\hat x_f(t), \tilde x_f(t))$ converges to the
    solution $\Xi_{\rm cl}$ of the closed-loop Stein equation
    (\cref{thm:stationaryLQG-existsUnique-stein-tendsto-covMat}) and its mean converges to $0$.
    The stage cost is $x^{\mathsf{T}} Qx + u^{\mathsf{T}} Ru = \xi^{\mathsf{T}} T^{\mathsf{T}}
    \operatorname{diag}(Q, R)T\xi$ with $T = \left[\begin{smallmatrix}I & I\\ K &
    0\end{smallmatrix}\right]$, so its expectation, and with it the running average, converges
    to $\operatorname{tr}(T^{\mathsf{T}}\operatorname{diag}(Q, R)T\,\Xi_{\rm cl})$. The limit
    $\Xi_{\rm cl}$ does not depend on the start; started at $\hat x(0\mid -1) = \mu_0$ with
    prior covariance $\hat\Sigma$, the controller is the exact Kalman filter, and
    Lemma~26.1 and Proposition~26.2 give
    $\Xi_{\rm cl} = \operatorname{diag}(\Xi, \hat\Sigma_f)$ with
    $\Xi = A_K\Xi A_K^{\mathsf{T}} + \widetilde W$. Hence the limit is
    $\operatorname{tr}((Q + K^{\mathsf{T}} RK)\Xi) + \operatorname{tr}(Q\hat\Sigma_f)$, which
    is $\operatorname{tr}(WP) + \operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)$ by
    Proposition~26.3 (\cref{thm:trace-stein-add-trace-filtCov-eq},
    \cref{thm:trace-mul-add-trace-filtCov-eq-trace-add}). -/)]
theorem avgCost_stationaryLQG_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hWG : W = G * Gᵀ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      avgCost Q R (stochTraj A B 0 x₀ w u) u =
        ((trace (W * P) + trace (Kᵀ * S * K * Shf) : ℝ) : EReal) := by
  intro _ _ _ _ ξ u hu
  exact ((average_ii A B C Q R hQ hR W V G hWG P hP Sh hSh μ₀ S₀ x₀ w v hgm).1 ξ u hu).2.1

-- The running average of the stationary LQG controller converges
/-- In the setting of `avgCost_stationaryLQG_eq_trace`, for the stationary LQG controller from any
`x̂(0 ∣ -1) = ξ` the running average `(1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]` converges to
`Tr(WP) + Tr(KᵀSKΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.4. -/
@[blueprint "thm:tendsto-avgStageCost-stationaryLQG"
  (title := "The running average of the stationary LQG controller converges")
  (statement := /-- In the setting of \cref{thm:avgCost-stationaryLQG-eq-trace}, let
    $\xi \in \mathbb{R}^n$ and let $u$ be the input of the stationary LQG controller with gains
    $K$, $M$ from $\hat x(0\mid -1) = \xi$ (\cref{def:isStationaryLQGInput}), and $x$ the state
    of the system driven by $u$ (\cref{def:stochTraj}). Then
    \[
    \frac1N\,\mathbb{E}\Bigl[\sum_{t=0}^{N-1}\bigl(x(t)^{\mathsf{T}} Qx(t) +
    u(t)^{\mathsf{T}} Ru(t)\bigr)\Bigr] \longrightarrow \operatorname{tr}(WP) +
    \operatorname{tr}\bigl(K^{\mathsf{T}} SK\hat\Sigma_f\bigr) \qquad (N \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.4.
  -/)
  (proof := /-- As in \cref{thm:avgCost-stationaryLQG-eq-trace}, the expected stage cost
    converges to $\operatorname{tr}(WP) + \operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)$,
    and the running averages of a convergent sequence converge to the same limit. -/)]
theorem tendsto_avgStageCost_stationaryLQG [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hWG : W = G * Gᵀ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P) + trace (Kᵀ * S * K * Shf))) := by
  intro _ _ _ _ ξ u hu
  exact ((average_ii A B C Q R hQ hR W V G hWG P hP Sh hSh μ₀ S₀ x₀ w v hgm).1 ξ u hu).2.2

-- The optimal average LQG cost
/-- On the infinite horizon, in the setting of `trace_le_avgCost_lqg`, the optimal average cost,
the infimum of `J_av` over the policies admissible on every horizon, is
`J⋆_av = Tr(WP) + Tr(KᵀSKΣ̂_f)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 26.4. -/
@[blueprint "thm:sInf-avgCost-lqg-eq-trace"
  (title := "The optimal average LQG cost")
  (statement := /-- In the setting of \cref{thm:trace-le-avgCost-lqg}, the optimal average
    cost, the infimum in $[-\infty, \infty]$ of $J_{\rm av}$ (\cref{def:avgCost}) over the
    policies $u$ that are admissible on every horizon $N$ (\cref{def:isLQGAdmissible}), with
    $x$ the state of the system driven by $u$ (\cref{def:stochTraj}), is
    \[
    J_{\rm av}^\star = \operatorname{tr}(WP) + \operatorname{tr}\bigl(K^{\mathsf{T}}
    SK\hat\Sigma_f\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~26.4.
  -/)
  (proof := /-- Every such policy has
    $J_{\rm av} \ge \operatorname{tr}(WP) + \operatorname{tr}(K^{\mathsf{T}} SK\hat\Sigma_f)$
    (\cref{thm:trace-le-avgCost-lqg}). A stationary LQG input exists (from
    $\hat x(0\mid -1) = 0$), is admissible on every horizon
    (\cref{thm:isLQGAdmissible-of-isStationaryLQGInput}) and attains the bound
    (\cref{thm:avgCost-stationaryLQG-eq-trace}), so the infimum is attained. -/)]
theorem sInf_avgCost_lqg_eq_trace [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (CQ G : Matrix (Fin n) (Fin n) ℝ) (hQC : Q = CQᵀ * CQ) (hWG : W = G * Gᵀ)
    (hAB : IsStabilizableDT A B) (hACQ : IsDetectableDT A CQ) (hAC : IsDetectableDT A C)
    (hAG : IsStabilizableDT A G)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} =
        ((trace (W * P) + trace (Kᵀ * S * K * Shf) : ℝ) : EReal) :=
  (lqg_average_cost_optimal A B C Q R hQ hR W V CQ G hQC hWG hAB hACQ hAC hAG P hP Sh hSh μ₀ S₀
    x₀ w v hgm).2.2.1

end PartsD

end PartsD

end LinearSystems
