/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.StochasticLQ
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.ConditionalExpectation
public import Architect

/-!
# Linear estimation

Chapter 24 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*:
mean-square error; linear measurements and the minimum-variance linear estimator, its error
covariance and the orthogonality principle; the information form; regularized least squares and
ridge regression as limits; Gaussian random vectors, their affine images and confidence
ellipsoids; the minimum mean-square-error estimator as the conditional mean; Gaussian
conditioning; sequential estimation.

George Pappas's statements and proofs, copied from LinearSystems. See the book-port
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

/-- `l24:lem:schur` For `Σ = [Σ_x, Σ_xy; Σ_yx, Σ_y]` symmetric positive definite, `L = Σ_xyΣ_y⁻¹`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`: `Σ = [I, L; 0, I][Λ, 0; 0, Σ_y][I, 0; Lᵀ, I]`, `Λ > 0`,
`det Σ = det Λ det Σ_y`, and `Σ⁻¹ = [Λ⁻¹, -Λ⁻¹L; -LᵀΛ⁻¹, Σ_y⁻¹ + LᵀΛ⁻¹L]`.
DECISION: symmetry is `Σ_yx = Σ_xyᵀ`, so `Σ = fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`, positive definite. -/
private theorem fromBlocks_schur_factorization (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ) (_hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    let L := Sxy * Sy⁻¹
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    fromBlocks Sx Sxy Sxyᵀ Sy = fromBlocks 1 L 0 1 * fromBlocks Λ 0 0 Sy * fromBlocks 1 0 Lᵀ 1 ∧
    Λ.PosDef ∧ (fromBlocks Sx Sxy Sxyᵀ Sy).det = Λ.det * Sy.det ∧
    (fromBlocks Sx Sxy Sxyᵀ Sy)⁻¹ = fromBlocks Λ⁻¹ (-(Λ⁻¹ * L)) (-(Lᵀ * Λ⁻¹))
      (Sy⁻¹ + Lᵀ * Λ⁻¹ * L) := by
  intro L Λ
  have hSy : Sy.PosDef := by
    have := _hS.submatrix (e := (Sum.inr : Fin m → Fin n ⊕ Fin m)) Sum.inr_injective
    convert this using 1
    ext i j; rfl
  have hSyt : Syᵀ = Sy := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSy.isHermitian.eq
  let : Invertible Sy := invertibleOfIsUnitDet Sy (isUnit_iff_ne_zero.mpr hSy.det_pos.ne')
  have hinv : ⅟Sy = Sy⁻¹ := invOf_eq_nonsing_inv Sy
  have hLt : Lᵀ = Sy⁻¹ * Sxyᵀ := by
    simp only [L, transpose_mul, transpose_nonsing_inv, hSyt]
  have hfac : fromBlocks Sx Sxy Sxyᵀ Sy =
      fromBlocks 1 L 0 1 * fromBlocks Λ 0 0 Sy * fromBlocks 1 0 Lᵀ 1 := by
    have := fromBlocks_eq_of_invertible₂₂ Sx Sxy Sxyᵀ Sy
    rw [hinv] at this; rw [this, hLt]
  -- conjugate by Q = P⁻¹
  set Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks 1 (-L) 0 1
  have hQP : Q * fromBlocks 1 L 0 1 = 1 := by
    simp [Q, fromBlocks_multiply, fromBlocks_one]
  have hPQ : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Lᵀ 1 * Qᵀ = 1 := by
    simp [Q, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have hD : (fromBlocks Λ 0 0 Sy) = Q * fromBlocks Sx Sxy Sxyᵀ Sy * Qᵀ := by
    rw [hfac]
    simp only [← Matrix.mul_assoc]
    rw [hQP, Matrix.one_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hQinj : Function.Injective (Qᵀ).mulVec := by
    intro u v huv
    have := congrArg (fun z => fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Lᵀ 1 *ᵥ z) huv
    simpa [mulVec_mulVec, hPQ] using this
  have hDpd : (fromBlocks Λ 0 0 Sy).PosDef := by
    rw [hD]
    have := _hS.conjTranspose_mul_mul_same hQinj
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hΛ : Λ.PosDef := by
    have := hDpd.submatrix (e := (Sum.inl : Fin n → Fin n ⊕ Fin m)) Sum.inl_injective
    convert this using 1
    ext i j; rfl
  let : Invertible Λ := invertibleOfIsUnitDet Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  refine ⟨hfac, hΛ, ?_, ?_⟩
  · rw [det_fromBlocks₂₂, hinv, mul_comm]
  · let : Invertible (fromBlocks Sx Sxy Sxyᵀ Sy) :=
      invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr _hS.det_pos.ne')
    let : Invertible (Sx - Sxy * ⅟Sy * Sxyᵀ) := by rw [hinv]; infer_instance
    rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq]
    simp only [invOf_eq_nonsing_inv, hLt]
    simp only [L, Λ, Matrix.mul_assoc]

end S0

/-! ## From `Foundations/Numerics.lean` -/

section S6

open Finset

/-- Helper (no book label, l24:ex:beacons): `|√v - t| < ε` from `(t - ε)² < v < (t + ε)²`,
`0 < ε ≤ t`. -/
theorem abs_sqrt_sub_lt {v t ε : ℝ} (hε : 0 < ε) (h0 : 0 ≤ t - ε) (h1 : (t - ε) ^ 2 < v)
    (h2 : v < (t + ε) ^ 2) : |Real.sqrt v - t| < ε := by
  have l : t - ε < Real.sqrt v := (Real.lt_sqrt h0).2 h1
  have u : Real.sqrt v < t + ε := (Real.sqrt_lt' (by linarith)).2 h2
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Helper (no book label, l24:ex:beacons): interval bounds on `m₁₁m₂₂ - p²` from enclosures of
positive `m₁₁`, `m₂₂`, `p`. -/
theorem det_bounds {m11 m22 p l1 u1 l2 u2 lp up : ℝ} (h1 : l1 < m11) (h2 : m11 < u1)
    (h3 : l2 < m22) (h4 : m22 < u2) (h5 : lp < p) (h6 : p < up) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hlp : 0 < lp) :
    l1 * l2 - up ^ 2 < m11 * m22 - p ^ 2 ∧ m11 * m22 - p ^ 2 < u1 * u2 - lp ^ 2 := by
  constructor <;> nlinarith [mul_lt_mul'' h1 h3 hl1.le hl2.le,
    mul_lt_mul'' h2 h4 (by linarith) (by linarith), mul_lt_mul'' h5 h5 hlp.le hlp.le,
    mul_lt_mul'' h6 h6 (by linarith) (by linarith)]

/-- Helper (no book label, l24:ex:beacons): `|x / d - t| < ε` from
`(t - ε) d < x < (t + ε) d`, `d > 0`. -/
theorem abs_div_sub_lt {x d t ε : ℝ} (hd : 0 < d) (h1 : (t - ε) * d < x)
    (h2 : x < (t + ε) * d) : |x / d - t| < ε := by
  rw [abs_sub_lt_iff]; constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith
  · rw [sub_lt_comm, lt_div_iff₀ hd]; linarith

end S6

/-! ## From `Foundations/Probability.lean` -/

section S7

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
each component of a vector with finite second moments is integrable. -/
lemma HasFiniteSecondMoments.integrable_apply [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) :
    Integrable (fun ω => x ω i) := (hx i).integrable one_le_two

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Fx + c` has finite second moments when `x` does. -/
lemma HasFiniteSecondMoments.affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) : HasFiniteSecondMoments (fun ω => F *ᵥ x ω + c) := by
  intro i
  simp only [Pi.add_apply, mulVec, dotProduct]
  have h1 : MemLp (fun ω => ∑ k, F i k * x ω k) 2 :=
    memLp_finsetSum _ fun k _ => (hx k).const_mul (F i k)
  exact h1.add (memLp_const (c i))

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`E[Fx + c] = FE[x] + c`. -/
lemma meanVec_affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) : meanVec (fun ω => F *ᵥ x ω + c) = F *ᵥ meanVec x + c := by
  funext i
  simp only [meanVec, Pi.add_apply, mulVec, dotProduct]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hx.integrable_apply k).const_mul _)
    (integrable_const _), integral_finsetSum _ fun k _ => (hx.integrable_apply k).const_mul _]
  simp [MeasureTheory.integral_const_mul]

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Cov(Fx + c, Gy + d) = F Cov(x, y) Gᵀ`. -/
lemma crossCovMat_affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ)
    (G : Matrix (Fin q) (Fin m) ℝ) (d : Fin q → ℝ) :
    crossCovMat (fun ω => F *ᵥ x ω + c) (fun ω => G *ᵥ y ω + d) =
      F * crossCovMat x y * Gᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [crossCovMat, meanVec_affine hx, meanVec_affine hy, of_apply, transpose_apply]
  have e : ∀ ω, ((F *ᵥ x ω + c) i - (F *ᵥ meanVec x + c) i) *
      ((G *ᵥ y ω + d) j - (G *ᵥ meanVec y + d) j) =
      ∑ k, ∑ l, F i k * G j l * ((x ω k - meanVec x k) * (y ω l - meanVec y l)) := by
    intro ω
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, mulVec, dotProduct,
      ← Finset.sum_sub_distrib,
      ← mul_sub, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  have hint : ∀ k l, Integrable (fun ω => (x ω k - meanVec x k) * (y ω l - meanVec y l)) :=
    fun k l => ((hx k).sub (memLp_const _)).integrable_mul ((hy l).sub (memLp_const _))
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hint _ l).const_mul _, MeasureTheory.integral_const_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
the cross-covariance is additive in its first argument. -/
lemma crossCovMat_add_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x x' : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hx' : HasFiniteSecondMoments x') (hy : HasFiniteSecondMoments y) :
    crossCovMat (x + x') y = crossCovMat x y + crossCovMat x' y := by
  have hm : meanVec (x + x') = meanVec x + meanVec x' := by
    funext i; simp only [meanVec, Pi.add_apply]
    exact integral_add (hx.integrable_apply i) (hx'.integrable_apply i)
  ext i j
  rw [Matrix.add_apply]
  simp only [crossCovMat, hm, of_apply, Pi.add_apply]
  have hint : ∀ (z : Ω → Fin n → ℝ), HasFiniteSecondMoments z →
      Integrable (fun ω => (z ω i - meanVec z i) * (y ω j - meanVec y j)) :=
    fun z hz => ((hz i).sub (memLp_const _)).integrable_mul ((hy j).sub (memLp_const _))
  rw [← integral_add (hint x hx) (hint x' hx')]
  congr 1; funext ω; ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Cov(y, x) = Cov(x, y)ᵀ`. -/
lemma crossCovMat_comm (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) :
    crossCovMat y x = (crossCovMat x y)ᵀ := by
  ext i j; simp only [crossCovMat, of_apply, transpose_apply]; congr 1; funext ω; ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Σ_x = Cov(x, x)`. -/
lemma covMat_eq_crossCovMat (x : Ω → Fin n → ℝ) : covMat x = crossCovMat x x := rfl

/-- Helper (no book label, Ch. 24 moment algebra):
`x + y` has finite second moments when `x`, `y` do. -/
lemma HasFiniteSecondMoments.add' {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)

/-- Helper (no book label, Ch. 24 moment algebra):
`E[x + y] = E[x] + E[y]`. -/
lemma meanVec_add' [IsProbabilityMeasure (volume : Measure Ω)] {x y : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    meanVec (fun ω => x ω + y ω) = meanVec x + meanVec y := by
  funext i; simp only [meanVec, Pi.add_apply]
  exact integral_add (hx.integrable_apply i) (hy.integrable_apply i)

/-- Helper (no book label, Ch. 24 moment algebra):
`Cov(Fx + c, y) = F Cov(x, y)`. -/
lemma crossCovMat_affine_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    crossCovMat (fun ω => F *ᵥ x ω + c) y = F * crossCovMat x y := by
  have := crossCovMat_affine hx hy F c (1 : Matrix (Fin m) (Fin m) ℝ) 0
  simp only [one_mulVec, add_zero, transpose_one, Matrix.mul_one] at this
  exact this

/-- Helper (no book label, Ch. 24 moment algebra):
`Cov(x, Gy + d) = Cov(x, y) Gᵀ`. -/
lemma crossCovMat_affine_right [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (G : Matrix (Fin q) (Fin m) ℝ) (d : Fin q → ℝ) :
    crossCovMat x (fun ω => G *ᵥ y ω + d) = crossCovMat x y * Gᵀ := by
  have := crossCovMat_affine hx hy (1 : Matrix (Fin n) (Fin n) ℝ) 0 G d
  simp only [one_mulVec, add_zero, Matrix.one_mul] at this
  exact this

/-- Helper (no book label, Ch. 24 moment algebra):
additivity of the cross-covariance in its first argument (pointwise sum). -/
lemma crossCovMat_add_left' [IsProbabilityMeasure (volume : Measure Ω)]
    {x x' : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hx' : HasFiniteSecondMoments x') (hy : HasFiniteSecondMoments y) :
    crossCovMat (fun ω => x ω + x' ω) y = crossCovMat x y + crossCovMat x' y :=
  crossCovMat_add_left hx hx' hy

/-- Helper (no book label, Ch. 24 moment algebra):
additivity of the cross-covariance in its second argument. -/
lemma crossCovMat_add_right' [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y y' : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hy' : HasFiniteSecondMoments y') :
    crossCovMat x (fun ω => y ω + y' ω) = crossCovMat x y + crossCovMat x y' := by
  rw [crossCovMat_comm, crossCovMat_add_left' hy hy' hx, transpose_add, ← crossCovMat_comm,
    ← crossCovMat_comm]

/-- Helper (no book label, Ch. 24 moment algebra):
`Σ_{x+y} = Σ_x + Cov(x, y) + Cov(y, x) + Σ_y`. -/
lemma covMat_add' [IsProbabilityMeasure (volume : Measure Ω)] {x y : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    covMat (fun ω => x ω + y ω) = covMat x + crossCovMat x y + crossCovMat y x + covMat y := by
  rw [covMat_eq_crossCovMat, crossCovMat_add_left' hx hy (hx.add' hy),
    crossCovMat_add_right' hx hx hy, crossCovMat_add_right' hy hx hy]
  simp only [covMat_eq_crossCovMat]; abel

/-- Helper (no book label, Ch. 24 moment algebra):
`Σ_xᵀ = Σ_x`. -/
lemma covMat_transpose (x : Ω → Fin n → ℝ) : (covMat x)ᵀ = covMat x :=
  (crossCovMat_comm x x).symm

/-- Helper (no book label, Ch. 24 moment algebra):
a covariance matrix is positive semidefinite. -/
lemma covMat_posSemidef [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) : (covMat x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using covMat_transpose x
  · simp only [star_trivial]
    have h := crossCovMat_affine hx hx (Matrix.of fun (_ : Fin 1) j => v j) 0
      (Matrix.of fun (_ : Fin 1) j => v j) 0
    have h00 := congrFun (congrFun h 0) 0
    have hl : (Matrix.of fun (_ : Fin 1) j => v j) * crossCovMat x x *
        (Matrix.of fun (_ : Fin 1) j => v j)ᵀ = Matrix.of fun _ _ => v ⬝ᵥ (covMat x *ᵥ v) := by
      ext a b
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [of_apply, transpose_apply, dotProduct, mulVec, covMat_eq_crossCovMat,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hl] at h00
    simp only [of_apply] at h00
    rw [← h00]
    simp only [crossCovMat, of_apply]
    exact integral_nonneg fun ω => mul_self_nonneg _

/-- Helper (no book label, Ch. 23 moment results):
`vᵀΣ_xv = E[(vᵀx - E[vᵀx])²]`. -/
lemma dotProduct_covMat_mulVec [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    v ⬝ᵥ (covMat x *ᵥ v) = ∫ ω, (v ⬝ᵥ x ω - ∫ ω', v ⬝ᵥ x ω') ^ 2 := by
  have h := crossCovMat_affine hx hx (Matrix.of fun (_ : Fin 1) j => v j) 0
    (Matrix.of fun (_ : Fin 1) j => v j) 0
  have h00 := congrFun (congrFun h 0) 0
  have hl : (Matrix.of fun (_ : Fin 1) j => v j) * crossCovMat x x *
      (Matrix.of fun (_ : Fin 1) j => v j)ᵀ = Matrix.of fun _ _ => v ⬝ᵥ (covMat x *ᵥ v) := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [of_apply, transpose_apply, dotProduct, mulVec, covMat_eq_crossCovMat,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hl] at h00
  simp only [of_apply] at h00
  rw [← h00]
  simp only [crossCovMat, of_apply, pow_two, meanVec, add_zero]
  rfl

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

/-- `gaussianPdf μ Σ v`: the Gaussian density
`(2π)^{-n/2} (det Σ)^{-1/2} exp(-½ (v - μ)ᵀ Σ⁻¹ (v - μ))` on `ι → ℝ`, `n = |ι|`. It is the density
of `𝒩(μ, Σ)` when `Σ = Σᵀ > 0`, the only case in which it is used.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.2. -/
@[blueprint "def:gaussianPdf"
  (title := "Gaussian density")
  (statement := /-- Let $\iota$ be a finite index set with $n$ elements, $\mu \in
    \mathbb{R}^\iota$ and $\Sigma \in \mathbb{R}^{\iota\times\iota}$. The \emph{Gaussian
    density} with parameters $\mu$ and $\Sigma$ is the function
    $p : \mathbb{R}^\iota \to \mathbb{R}$,
    \[
    p(v) = (2\pi)^{-n/2}(\det\Sigma)^{-1/2}
    \exp\Bigl(-\tfrac12(v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu)\Bigr) .
    \]
    It is used only for $\Sigma = \Sigma^{\mathsf{T}} > 0$, where it is the density of
    $\mathcal{N}(\mu, \Sigma)$ (\cref{def:gaussianMeasure}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.2.
  -/)]
noncomputable def gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ))))

/-- `gaussianMeasure μ Σ`: the law `𝒩(μ, Σ)`, Lebesgue measure on `ι → ℝ` with density
`gaussianPdf μ Σ`. For `Σ = Σᵀ > 0` it is a probability measure.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.2. -/
@[blueprint "def:gaussianMeasure"
  (title := "Gaussian law")
  (statement := /-- Let $\iota$ be a finite index set, $\mu \in \mathbb{R}^\iota$ and
    $\Sigma \in \mathbb{R}^{\iota\times\iota}$. The \emph{Gaussian law}
    $\mathcal{N}(\mu, \Sigma)$ is the measure on $\mathbb{R}^\iota$ with density the Gaussian
    density $p$ of \cref{def:gaussianPdf} with respect to Lebesgue measure:
    \[
    \mathcal{N}(\mu, \Sigma)(A) = \int_A \max\bigl(p(v), 0\bigr)\,dv
    \]
    for measurable $A \subseteq \mathbb{R}^\iota$. For $\Sigma = \Sigma^{\mathsf{T}} > 0$,
    $p > 0$ and $\mathcal{N}(\mu, \Sigma)$ is a probability measure.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.2.
  -/)]
noncomputable def gaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)

/-- `IsGaussianVec x μ Σ`: `x ~ 𝒩(μ, Σ)`, that is `Σ = Σᵀ > 0`, `x` is measurable, and its law
is `gaussianMeasure μ Σ` (`x` has the density `gaussianPdf μ Σ`). A vector with
`IsGaussianVec w 0 1` is called standard.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.2. -/
@[blueprint "def:isGaussianVec"
  (title := "Gaussian random vector")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\iota$ a finite index set,
    $\mu \in \mathbb{R}^\iota$ and $\Sigma \in \mathbb{R}^{\iota\times\iota}$. A random vector
    $x : \Omega \to \mathbb{R}^\iota$ is \emph{Gaussian} with parameters $\mu$ and $\Sigma$,
    written $x \sim \mathcal{N}(\mu, \Sigma)$, if $\Sigma = \Sigma^{\mathsf{T}} > 0$, $x$ is
    measurable, and the law of $x$ is the Gaussian law of \cref{def:gaussianMeasure},
    $P \circ x^{-1} = \mathcal{N}(\mu, \Sigma)$; that is, $x$ has the density
    \[
    p_x(v) = (2\pi)^{-n/2}(\det\Sigma)^{-1/2}
    \exp\Bigl(-\tfrac12(v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu)\Bigr)
    \]
    of \cref{def:gaussianPdf}, $n = |\iota|$. A vector $w \sim \mathcal{N}(0, I)$ is called
    \emph{standard}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.2.
  -/)]
def IsGaussianVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Ω → ι → ℝ) (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Prop :=
  Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧ volume.map x = gaussianMeasure μ S

/-- `gaussianMeasurePSD μ Σ`: the possibly degenerate Gaussian law `𝒩(μ, Σ)` for `Σ ≥ 0`, the
image of the standard Gaussian measure under `v ↦ μ + Σ^{1/2}v` (Mathlib's `multivariateGaussian`,
moved from `EuclideanSpace ℝ ι` to `ι → ℝ`). It has no density when `Σ` is singular. Used only for
`Σ ≥ 0` (it is the point mass at `μ` otherwise).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "def:gaussianMeasurePSD"
  (title := "Degenerate Gaussian law")
  (statement := /-- Let $\iota$ be a finite index set, $\mu \in \mathbb{R}^\iota$ and
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ in $\mathbb{R}^{\iota\times\iota}$, with positive
    semidefinite square root $\Sigma^{1/2}$. The (possibly degenerate) \emph{Gaussian law}
    $\mathcal{N}(\mu, \Sigma)$ on $\mathbb{R}^\iota$ is the image of the standard Gaussian
    measure on $\mathbb{R}^\iota$ (the law of a vector of independent $\mathcal{N}(0, 1)$
    components) under the map $v \mapsto \mu + \Sigma^{1/2}v$. When $\Sigma$ is singular it has
    no density on $\mathbb{R}^\iota$; for $\Sigma > 0$ it is the law of \cref{def:gaussianMeasure}
    (\cref{thm:gaussianMeasurePSD-eq-gaussianMeasure}). (For $\Sigma$ not positive semidefinite
    the definition gives the point mass at $\mu$; it is not used there.)

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)]
noncomputable def gaussianMeasurePSD {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- `IsGaussianVecPSD x μ Σ`: `x ~ 𝒩(μ, Σ)` in the extended sense for `Σ ≥ 0`, possibly
degenerate: `Σ = Σᵀ ≥ 0` and `x = μ + Gw` for some `G ∈ ℝ^{|ι|×k}` with `GGᵀ = Σ` and some
standard `w ~ 𝒩(0, I_k)` (`IsGaussianVec w 0 1`) on the same probability space; `x = μ + Gw`
holds for every outcome `ω`, and `k` is arbitrary.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "def:isGaussianVecPSD"
  (title := "Degenerate Gaussian random vector")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\iota$ a finite index set,
    $\mu \in \mathbb{R}^\iota$ and $\Sigma \in \mathbb{R}^{\iota\times\iota}$. A random vector
    $x : \Omega \to \mathbb{R}^\iota$ is Gaussian with parameters $\mu$ and $\Sigma$ \emph{in
    the extended sense}, also written $x \sim \mathcal{N}(\mu, \Sigma)$, if
    $\Sigma = \Sigma^{\mathsf{T}} \ge 0$ and there are $k \in \mathbb{N}$, a matrix
    $G \in \mathbb{R}^{\iota\times k}$ with $GG^{\mathsf{T}} = \Sigma$ and a standard
    $w : \Omega \to \mathbb{R}^k$, $w \sim \mathcal{N}(0, I_k)$ (\cref{def:isGaussianVec}), with
    \[
    x(\omega) = \mu + Gw(\omega) \qquad \text{for every } \omega \in \Omega .
    \]
    When $\Sigma$ is singular such an $x$ is called a \emph{degenerate} Gaussian vector.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)]
def IsGaussianVecPSD {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Ω → ι → ℝ) (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Prop :=
  Sᵀ = S ∧ S.PosSemidef ∧ ∃ (k : ℕ) (G : Matrix ι (Fin k) ℝ) (w : Ω → Fin k → ℝ),
    G * Gᵀ = S ∧ IsGaussianVec w 0 1 ∧ ∀ ω, x ω = μ + G *ᵥ w ω

/-- `l24:def:gaussian` For `μ ∈ ℝⁿ` and `Σ = Σᵀ > 0`, `x ~ 𝒩(μ, Σ)` if it has the density
`p_x(v) = (2π)^{-n/2}(det Σ)^{-1/2} exp(-½(v - μ)ᵀΣ⁻¹(v - μ))`; `w ~ 𝒩(0, I)` is standard.
DECISION: the `IsGaussianVec x μ Σ` (`x` measurable with law `gaussianMeasure μ Σ`, Lebesgue
measure with density `gaussianPdf μ Σ`), stated as its unfolding; standard is
`IsGaussianVec w 0 1`. -/
private theorem isGaussianVec_spec (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n)
    ℝ) :
    (IsGaussianVec x μ S ↔ Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧
      volume.map x = volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)) ∧
    ∀ v, gaussianPdf μ S v = (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)))) := by
  refine ⟨Iff.rfl, fun v => ?_⟩
  simp only [gaussianPdf, Fintype.card_fin]

set_option backward.isDefEq.respectTransparency false in
/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
Fubini–Tonelli for a product of functions of separate coordinates. -/
lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _),
            ← lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_prod _ fun i _ =>
              (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
a product of measures with densities has the product density. -/
lemma pi_withDensity_eq {n : ℕ} (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i => volume.withDensity (f i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, f i (x i)) := by
  refine (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  rw [lintegral_fin_nat_prod_eq_prod f hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the standard Gaussian density is a product of standard normal densities. -/
lemma gaussianPdf_zero_one (n : ℕ) (v : Fin n → ℝ) :
    gaussianPdf (0 : Fin n → ℝ) 1 v = ∏ i, gaussianPDFReal 0 1 (v i) := by
  simp only [gaussianPdf, det_one, Real.one_rpow, mul_one, inv_one, one_mulVec, sub_zero,
    gaussianPDFReal, NNReal.coe_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
`𝒩(0, I)` is the product of `n` standard normal laws. -/
lemma gaussianMeasure_zero_one (n : ℕ) :
    gaussianMeasure (0 : Fin n → ℝ) 1 = Measure.pi (fun _ => gaussianReal 0 1) := by
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← hg]; infer_instance
  simp_rw [hg]
  rw [pi_withDensity_eq (fun _ => gaussianPDF 0 1) (fun _ => measurable_gaussianPDF 0 1),
    gaussianMeasure]
  congr 1
  funext v
  rw [gaussianPdf_zero_one, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  rfl

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the density of `𝒩(μ, GGᵀ)` in terms of the standard density. -/
lemma gaussianPdf_affine {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ v : Fin n → ℝ) :
    gaussianPdf μ (G * Gᵀ) v = |(G.det)⁻¹| * gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ)) := by
  have hd : G.det ≠ 0 := hG.ne_zero
  have hdet : (G * Gᵀ).det ^ (-(1 : ℝ) / 2) = |(G.det)⁻¹| := by
    rw [det_mul, det_transpose, ← sq, ← sq_abs, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), abs_inv]
    norm_num
    exact Real.rpow_neg_one _
  have hq : (v - μ) ⬝ᵥ ((G * Gᵀ)⁻¹ *ᵥ (v - μ)) =
      (G⁻¹ *ᵥ (v - μ)) ⬝ᵥ (G⁻¹ *ᵥ (v - μ)) := by
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  simp only [gaussianPdf, det_one, Real.one_rpow, mul_one, inv_one, one_mulVec, sub_zero, hdet,
    hq]
  ring

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the Gaussian density is measurable. -/
lemma measurable_ofReal_gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) :
    Measurable fun u : ι → ℝ => ENNReal.ofReal (gaussianPdf μ S u) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  have h1 : Continuous fun u : ι → ℝ => S⁻¹ *ᵥ (u - μ) :=
    (Matrix.toLin' S⁻¹).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have h2 : Continuous fun u : ι → ℝ => (u - μ) ⬝ᵥ (S⁻¹ *ᵥ (u - μ)) :=
    (continuous_id.sub continuous_const).dotProduct h1
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h2))

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
Lebesgue measure under `w ↦ Gw + μ` (`G` invertible). -/
lemma map_affine_volume {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ : Fin n → ℝ) :
    (volume : Measure (Fin n → ℝ)).map (fun w => G *ᵥ w + μ) =
      ENNReal.ofReal |(G.det)⁻¹| • volume := by
  have hd : LinearMap.det (Matrix.toLin' G) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hG.ne_zero
  have hL := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin n → ℝ)))
    (f := Matrix.toLin' G) hd
  rw [LinearMap.det_toLin'] at hL
  have hLm : Measurable (Matrix.toLin' G) :=
    (Matrix.toLin' G).continuous_of_finiteDimensional.measurable
  have : (fun w => G *ᵥ w + μ) = (· + μ) ∘ (Matrix.toLin' G) := by
    funext w; simp
  rw [this, ← Measure.map_map (measurable_add_const μ) hLm, hL, Measure.map_smul,
    map_add_right_eq_self]
  exact (measurable_add_const μ).aemeasurable

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the image of `𝒩(0, I)` under `w ↦ Gw + μ` is `𝒩(μ, GGᵀ)`. -/
lemma map_affine_gaussianMeasure_zero_one {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : IsUnit G.det) (μ : Fin n → ℝ) :
    (gaussianMeasure (0 : Fin n → ℝ) 1).map (fun w => G *ᵥ w + μ) = gaussianMeasure μ (G * Gᵀ) := by
  have hem : Measurable fun w : Fin n → ℝ => G *ᵥ w + μ :=
    ((Matrix.toLin' G).continuous_of_finiteDimensional.add continuous_const).measurable
  have heinvm : Measurable fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ) :=
    ((Matrix.toLin' G⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).measurable
  have hinv : ∀ w, G⁻¹ *ᵥ ((G *ᵥ w + μ) - μ) = w := fun w => by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  have hp0m := measurable_ofReal_gaussianPdf (0 : Fin n → ℝ) 1
  have hm2 : Measurable fun v => ENNReal.ofReal (gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ))) :=
    hp0m.comp heinvm
  ext s hs
  rw [Measure.map_apply hem hs, gaussianMeasure, gaussianMeasure, withDensity_apply _ hs,
    withDensity_apply _ (hem hs)]
  symm
  calc ∫⁻ v in s, ENNReal.ofReal (gaussianPdf μ (G * Gᵀ) v)
      = ∫⁻ v in s, ENNReal.ofReal (gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ)))
          ∂(ENNReal.ofReal |(G.det)⁻¹| • volume) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          ← lintegral_const_mul _ hm2]
        refine lintegral_congr fun v => ?_
        rw [gaussianPdf_affine G hG, ENNReal.ofReal_mul (abs_nonneg _)]
    _ = ∫⁻ w in (fun w => G *ᵥ w + μ) ⁻¹' s, ENNReal.ofReal (gaussianPdf 0 1 w) := by
        rw [← map_affine_volume G hG μ, setLIntegral_map hs hm2 hem]
        simp only [hinv]

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
`GGᵀ > 0` for invertible `G`. -/
lemma posDef_mul_transpose_of_isUnit {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) :
    (G * Gᵀ).PosDef := by
  have h := PosDef.mul_conjTranspose_self G
    (vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det G).mpr hG))
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- For invertible `G` and any `μ`, a measurable `x` satisfies `x ~ 𝒩(μ, GGᵀ)` if and only if
`w = G⁻¹(x - μ)` is standard, `w ~ 𝒩(0, I)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.2. -/
@[blueprint "thm:isGaussianVec-affine-iff"
  (title := "Standardization of a Gaussian vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a measure space, let $G \in \mathbb{R}^{n\times n}$ be
    invertible, $\mu \in \mathbb{R}^n$, and let $x : \Omega \to \mathbb{R}^n$ be measurable. Then
    $x \sim \mathcal{N}(\mu, GG^{\mathsf{T}})$ (\cref{def:isGaussianVec}) if and only if
    \[
    w = G^{-1}(x - \mu) \sim \mathcal{N}(0, I) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.2.
  -/)
  (proof := /-- Put $\Sigma = GG^{\mathsf{T}}$. It is symmetric, and positive definite because
    $v^{\mathsf{T}}\Sigma v = \lVert G^{\mathsf{T}} v\rVert_2^2 > 0$ for $v \ne 0$; moreover
    \[
    \det\Sigma = (\det G)^2, \qquad
    (v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu) = \lVert G^{-1}(v - \mu)\rVert_2^2 ,
    \]
    so the density of $\mathcal{N}(\mu, \Sigma)$ (\cref{def:gaussianPdf}) is
    $\lvert\det G\rvert^{-1}$ times the standard density at $G^{-1}(v - \mu)$. Lebesgue measure
    under $w \mapsto Gw + \mu$ is $\lvert\det G\rvert^{-1}$ times Lebesgue measure, so this change
    of variables maps $\mathcal{N}(0, I)$ to $\mathcal{N}(\mu, \Sigma)$
    (\cref{def:gaussianMeasure}). If $w$ is standard, $x = Gw + \mu$ therefore has law
    $\mathcal{N}(\mu, \Sigma)$; conversely, if $x$ has law $\mathcal{N}(\mu, \Sigma)$, the
    inverse map $v \mapsto G^{-1}(v - \mu)$ sends it back to $\mathcal{N}(0, I)$, the law of
    $w$. -/)]
lemma isGaussianVec_affine_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ) (hx : Measurable x) :
    IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1 := by
  have hem : Measurable fun w : Fin n → ℝ => G *ᵥ w + μ :=
    ((Matrix.toLin' G).continuous_of_finiteDimensional.add continuous_const).measurable
  have heinvm : Measurable fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ) :=
    ((Matrix.toLin' G⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).measurable
  have hwm : Measurable fun ω => G⁻¹ *ᵥ (x ω - μ) := heinvm.comp hx
  have hxw : x = (fun w => G *ᵥ w + μ) ∘ fun ω => G⁻¹ *ᵥ (x ω - μ) := by
    funext ω; simp [mulVec_mulVec, mul_nonsing_inv _ hG]
  have hwx : (fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ)) ∘ (fun w => G *ᵥ w + μ) = id := by
    funext w; simp [mulVec_mulVec, nonsing_inv_mul _ hG]
  simp only [IsGaussianVec, transpose_mul, transpose_transpose, transpose_one, true_and,
    posDef_mul_transpose_of_isUnit hG, PosDef.one, hx, hwm]
  rw [← map_affine_gaussianMeasure_zero_one G hG μ]
  constructor
  · intro h
    rw [show (fun ω => G⁻¹ *ᵥ (x ω - μ)) = (fun v => G⁻¹ *ᵥ (v - μ)) ∘ x from rfl,
      ← Measure.map_map heinvm hx, h, Measure.map_map heinvm hem, hwx, Measure.map_id]
  · intro h
    rw [hxw, ← Measure.map_map hem hwm, h]

open scoped MatrixOrder in
/-- Helper (no book label, l24:pro:moments):
a symmetric invertible square root `R` with `RRᵀ = Σ` (`R = Σ^{1/2}`). -/
lemma exists_sqrt_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R ∧ IsUnit R.det ∧ R * Rᵀ = S := by
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    have := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨CFC.sqrt S, hRt, ?_, by rw [hRt, hRR]⟩
  have hd : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by rw [← det_mul, hRR]
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, zero_mul] at hd
  exact hS.det_pos.ne' hd.symm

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

/-- Helper (no book label, l24:pro:ellipsoid): `n` orthonormal vectors `uᵢ ∈ ℝⁿ` are the
columns of an orthogonal `Q` (`QᵀQ = QQᵀ = I`), and `∑ λᵢuᵢuᵢᵀ = Q diag(λ) Qᵀ`. -/
lemma orthonormal_matrix_spectral (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (lam : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) :
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ S = Q * diagonal lam * Qᵀ := by
  intro Q
  have h1 : Qᵀ * Q = 1 := by
    ext i j
    rw [show (Qᵀ * Q) i j = u i ⬝ᵥ u j from rfl, hu]; rfl
  refine ⟨h1, mul_eq_one_comm.mp h1, ?_⟩
  rw [hS]; ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Q, mul_diagonal, vecMulVec]
  ring

/-- `l24:pro:ellipsoid` For `x ~ 𝒩(μ, Σ)` with spectral decomposition `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal
`uᵢ`, `λᵢ > 0`) and `E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`: (i) `E_α` is the ellipsoid with center
`μ` and semi-axes `√(αλᵢ)` along `uᵢ`; for a unit `c`, `cᵀx` has variance `cᵀΣc`, smallest
(`= λ_min`) along its eigenvector and largest (`= λ_max`) along its eigenvector;
(ii) `Pr(x ∈ E_α) = Pr(‖w‖₂² ≤ α)` for a standard `w`, the chi-square distribution function with
`n` degrees of freedom at `α`, independent of `μ` and `Σ`.
DECISION: `α > 0`; "the ellipsoid with center `μ` and semi-axes `√(αλᵢ)` along `uᵢ`" is
`{μ + ∑ sᵢuᵢ : ∑ (sᵢ/√(αλᵢ))² ≤ 1}`; `λ_min`/`λ_max` are any `λᵢ` below/above all others, attained
at `uᵢ`; `Pr(‖w‖₂² ≤ α)` is the `𝒩(0, I)` measure of `{v : vᵀv ≤ α}`, the chi-square distribution
function by definition (no chi-square object), and the same for every standard `w` on `Ω`. -/
private theorem gaussian_confidence_ellipsoid [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) (lam : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) (_hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (_hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (_hlam : ∀ i, 0 < lam i) (α : ℝ)
    (_hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    -- (i)
    E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} ∧
    (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c)) ∧
    (∀ i, (∀ j, lam i ≤ lam j) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → lam i ≤ c ⬝ᵥ (S *ᵥ c)) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    (∀ i, (∀ j, lam j ≤ lam i) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → c ⬝ᵥ (S *ᵥ c) ≤ lam i) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    -- (ii)
    volume (x ⁻¹' E) = gaussianMeasure (0 : Fin n → ℝ) 1 {v | v ⬝ᵥ v ≤ α} ∧
    ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 → volume (x ⁻¹' E) = volume {ω | w ω ⬝ᵥ w ω ≤ α} := by
  intro E
  obtain ⟨hQQ, hQQ', hSQ⟩ := orthonormal_matrix_spectral u _hu lam S _hS
  set Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j with hQ
  have hSinv : S⁻¹ = Q * diagonal lam⁻¹ * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSQ, show Q * diagonal lam * Qᵀ * (Q * diagonal lam⁻¹ * Qᵀ) =
      Q * (diagonal lam * (Qᵀ * Q) * diagonal lam⁻¹) * Qᵀ by simp only [Matrix.mul_assoc],
      hQQ, Matrix.mul_one, diagonal_mul_diagonal,
      show (fun i => lam i * lam⁻¹ i) = fun _ => (1 : ℝ) from
        funext fun i => by simp [(_hlam i).ne'],
      diagonal_one, Matrix.mul_one, hQQ']
  -- dot products through Q
  have hdotQ : ∀ s t : Fin n → ℝ, (Q *ᵥ s) ⬝ᵥ (Q *ᵥ t) = s ⬝ᵥ t := by
    intro s t
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQQ, one_mulVec]
  have hQQt : ∀ v, Q *ᵥ (Qᵀ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hQQ', one_mulVec]
  have hQs : ∀ s, Qᵀ *ᵥ (Q *ᵥ s) = s := fun s => by rw [mulVec_mulVec, hQQ, one_mulVec]
  have hquadInv : ∀ s, (Q *ᵥ s) ⬝ᵥ (S⁻¹ *ᵥ (Q *ᵥ s)) = ∑ i, s i ^ 2 / lam i := by
    intro s
    rw [hSinv, ← mulVec_mulVec, ← mulVec_mulVec, hQs, hdotQ]
    simp only [dotProduct, mulVec_diagonal, Pi.inv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hquad : ∀ t, (Q *ᵥ t) ⬝ᵥ (S *ᵥ (Q *ᵥ t)) = ∑ i, lam i * t i ^ 2 := by
    intro t
    rw [hSQ, ← mulVec_mulVec, ← mulVec_mulVec, hQs, hdotQ]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : ∀ s : Fin n → ℝ, ∑ i, s i • u i = Q *ᵥ s := by
    intro s; funext j
    simp [Q, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hscale : ∀ s : Fin n → ℝ,
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 = (∑ i, s i ^ 2 / lam i) / α := by
    intro s
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (mul_pos _hα (_hlam i)).le]
    field_simp
  have hEq : E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} := by
    ext v
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro hv
      refine ⟨Qᵀ *ᵥ (v - μ), by rw [hsum, hQQt]; abel, ?_⟩
      rw [hscale, div_le_one _hα, ← hquadInv, hQQt]
      exact hv
    · rintro ⟨s, rfl, hs⟩
      rw [hscale, div_le_one _hα] at hs
      rw [hsum, add_sub_cancel_left, hquadInv]
      exact hs
  obtain ⟨hfm, -, hcov⟩ := isGaussianVec_moments x μ S _hx
  have hxm := _hx.2.2.1
  have hvar : ∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 →
      variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c) := by
    intro c _
    rw [variance_eq_integral (X := fun ω => c ⬝ᵥ x ω)
      (((continuous_const.dotProduct continuous_id).measurable).comp hxm).aemeasurable,
      ← hcov, dotProduct_covMat_mulVec hfm]
  have hray : ∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 →
      c ⬝ᵥ (S *ᵥ c) = ∑ j, lam j * (Qᵀ *ᵥ c) j ^ 2 ∧ ∑ j, (Qᵀ *ᵥ c) j ^ 2 = 1 := by
    intro c hc
    constructor
    · rw [← hquad, hQQt]
    · rw [← hc]
      conv_rhs => rw [← hQQt c]
      rw [hdotQ]; simp only [dotProduct, sq]
  have hui : ∀ i, u i ⬝ᵥ (S *ᵥ u i) = lam i := by
    intro i
    have : u i = Q *ᵥ Pi.single i 1 := by
      rw [← hsum]; simp [Pi.single_apply]
    rw [this, hquad]
    simp [Pi.single_apply]
  -- (ii)
  obtain ⟨R, -, hRu, hRR⟩ := exists_sqrt_of_posDef _hx.2.1
  set w' : Ω → Fin n → ℝ := fun ω => R⁻¹ *ᵥ (x ω - μ) with hw'
  have hw : IsGaussianVec w' 0 1 :=
    (isGaussianVec_affine_iff R hRu μ x hxm).mp (by rw [hRR]; exact _hx)
  have hkey : ∀ ω, (x ω - μ) ⬝ᵥ (S⁻¹ *ᵥ (x ω - μ)) = w' ω ⬝ᵥ w' ω := by
    intro ω
    have hx' : x ω - μ = R *ᵥ w' ω := by
      rw [hw', mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
    have hRt : IsUnit Rᵀ.det := by rwa [det_transpose]
    have h1 : (Rᵀ⁻¹ * R⁻¹) *ᵥ (R *ᵥ w' ω) = Rᵀ⁻¹ *ᵥ w' ω := by
      rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hRu, Matrix.mul_one]
    rw [hx', ← hRR, Matrix.mul_inv_rev, h1, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hRt, one_mulVec, dotProduct_comm]
  set B : Set (Fin n → ℝ) := {v | v ⬝ᵥ v ≤ α}
  have hB : MeasurableSet B :=
    measurableSet_le (continuous_id.dotProduct continuous_id).measurable measurable_const
  have hstd : ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 →
      volume {ω | w ω ⬝ᵥ w ω ≤ α} = gaussianMeasure (0 : Fin n → ℝ) 1 B := by
    intro w hw
    rw [← hw.2.2.2, Measure.map_apply hw.2.2.1 hB]; rfl
  have hpre : x ⁻¹' E = {ω | w' ω ⬝ᵥ w' ω ≤ α} := by
    ext ω; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hkey]
  refine ⟨hEq, hvar, fun i hi => ⟨fun c hc => ?_, hui i⟩, fun i hi => ⟨fun c hc => ?_, hui i⟩,
    by rw [hpre, hstd w' hw], fun w hw2 => by rw [hpre, hstd w' hw, hstd w hw2]⟩
  · obtain ⟨h1, h2⟩ := hray c hc
    rw [h1]
    calc lam i = ∑ j, lam i * (Qᵀ *ᵥ c) j ^ 2 := by rw [← Finset.mul_sum, h2, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
  · obtain ⟨h1, h2⟩ := hray c hc
    rw [h1]
    calc ∑ j, lam j * (Qᵀ *ᵥ c) j ^ 2 ≤ ∑ j, lam i * (Qᵀ *ᵥ c) j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
      _ = lam i := by rw [← Finset.mul_sum, h2, mul_one]

open scoped MatrixOrder in
/-- For `Σ > 0` the extended law `gaussianMeasurePSD μ Σ` (Mathlib's `multivariateGaussian`) is
the density law `gaussianMeasure μ Σ`: the possibly degenerate `𝒩(μ, Σ)` has the density `p_x`
of Definition 24.2.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "thm:gaussianMeasurePSD-eq-gaussianMeasure"
  (title := "For positive definite covariance the two Gaussian laws agree")
  (latexEnv := "lemma")
  (statement := /-- Let $\mu \in \mathbb{R}^n$ and $\Sigma = \Sigma^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$. Then the possibly degenerate Gaussian law
    $\mathcal{N}(\mu, \Sigma)$ of \cref{def:gaussianMeasurePSD} is the Gaussian law with density
    of \cref{def:gaussianMeasure}.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)
  (proof := /-- Let $R = \Sigma^{1/2}$; it is symmetric, $R^2 = \Sigma$, and invertible since
    $(\det R)^2 = \det\Sigma > 0$. The law $\mathcal{N}(0, I)$ of \cref{def:gaussianMeasure} has
    density $\prod_i (2\pi)^{-1/2}e^{-v_i^2/2}$, so it is the product of $n$ standard normal
    laws, which is the standard Gaussian measure. By the change of variables in the proof of
    \cref{thm:isGaussianVec-affine-iff}, its image under $w \mapsto Rw + \mu$ is
    $\mathcal{N}(\mu, RR^{\mathsf{T}}) = \mathcal{N}(\mu, \Sigma)$ of
    \cref{def:gaussianMeasure}. By definition, the same image is the law of
    \cref{def:gaussianMeasurePSD}. -/)]
lemma gaussianMeasurePSD_eq_gaussianMeasure {n : ℕ} (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    gaussianMeasurePSD μ S = gaussianMeasure μ S := by
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  set R := CFC.sqrt S with hRdef
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS0
  have hRt : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit R.det := by
    have hd : R.det * R.det = S.det := by rw [← det_mul, hRR]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at hd
    exact hS.det_pos.ne' hd.symm
  have hG : gaussianMeasure μ S = gaussianMeasure μ (R * Rᵀ) := by rw [hRt, hRR]
  rw [hG, ← map_affine_gaussianMeasure_zero_one R hu μ, gaussianMeasure_zero_one,
    gaussianMeasurePSD, multivariateGaussian, ← map_pi_eq_stdGaussian]
  rw [Measure.map_map, Measure.map_map]
  · congr 1
    funext w
    simp [toEuclideanCLM_toLp, hRdef, add_comm]
  · exact (WithLp.measurable_ofLp _ _).comp (measurable_const.add
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable)
  · exact WithLp.measurable_toLp _ _
  · exact WithLp.measurable_ofLp _ _
  · exact measurable_const.add (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable

/-- Helper (no book label, remark after l24:thm:affine): the image of the standard Gaussian on
`ℝᵏ` under `v ↦ μ + Gv` (any `G ∈ ℝ^{n×k}`) is Mathlib's `multivariateGaussian μ (GGᵀ)`. -/
lemma map_affine_multivariateGaussian_zero_one {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)).map
      (fun v => μ + LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) v) =
      multivariateGaussian μ (G * Gᵀ) := by
  set L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) with hL
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose G
  rw [multivariateGaussian_zero_one, show (fun v => μ + L v) = (fun x => μ + x) ∘ L from rfl,
    ← Measure.map_map (measurable_const_add μ) L.continuous.measurable]
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    simp only [id_eq]
    rw [integral_map (measurable_const_add μ).aemeasurable (by fun_prop)]
    rw [integral_add (f := fun _ => μ) (g := fun x => x) (integrable_const _)
      IsGaussian.integrable_id, MeasureTheory.integral_const]
    have := L.integral_id_map (μ := stdGaussian (EuclideanSpace ℝ (Fin k))) IsGaussian.integrable_id
    rw [this, integral_id_stdGaussian]
    simp
  · ext u v
    rw [covarianceBilin_map_const_add, covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, covarianceBilin_multivariateGaussian hPSD, innerSL_apply_apply]
    rw [hL, ← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct]
    simp only [conjTranspose_eq_transpose_of_trivial, ofLp_toLpLin, toLin'_apply, star_trivial]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm]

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

/-- For `Σ = Σᵀ > 0` the extended convention agrees with the definition: `x = μ + Gw` for some
`G` with `GGᵀ = Σ` and some standard `w` (`IsGaussianVecPSD`) if and only if `x ~ 𝒩(μ, Σ)`
(`IsGaussianVec`), with `w` on the same probability space as `x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "thm:isGaussianVecPSD-iff-isGaussianVec"
  (title := "For positive definite covariance the two Gaussian notions agree")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\mu \in \mathbb{R}^n$ and
    $\Sigma = \Sigma^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$. A random vector
    $x : \Omega \to \mathbb{R}^n$ satisfies $x \sim \mathcal{N}(\mu, \Sigma)$ in the extended
    sense (\cref{def:isGaussianVecPSD}) if and only if $x \sim \mathcal{N}(\mu, \Sigma)$
    (\cref{def:isGaussianVec}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)
  (proof := /-- If $x = \mu + Gw$ with $GG^{\mathsf{T}} = \Sigma$ and $w$ standard, then $x$ is
    measurable (\cref{thm:isGaussianVecPSD-measurable}) with law the $\mathcal{N}(\mu, \Sigma)$
    of \cref{def:gaussianMeasurePSD} (\cref{thm:isGaussianVecPSD-map-eq-gaussianMeasurePSD}),
    which for $\Sigma > 0$ is the law of \cref{def:gaussianMeasure}
    (\cref{thm:gaussianMeasurePSD-eq-gaussianMeasure}). Conversely, if
    $x \sim \mathcal{N}(\mu, \Sigma)$, let $R = \Sigma^{1/2}$, symmetric and invertible with
    $RR^{\mathsf{T}} = \Sigma$. By \cref{thm:isGaussianVec-affine-iff},
    $w = R^{-1}(x - \mu)$ is standard, and $x = \mu + Rw$ with $k = n$ and $G = R$. -/)]
theorem isGaussianVecPSD_iff_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosDef) (_hSt : Sᵀ = S) :
    IsGaussianVecPSD x μ S ↔ IsGaussianVec x μ S := by
  constructor
  · intro h
    obtain ⟨hm, hmap⟩ := (isGaussianVecPSD_law x μ S).1 h
    exact ⟨_hSt, _hS, hm, by rw [hmap, gaussianMeasurePSD_eq_gaussianMeasure μ S _hS]⟩
  · intro h
    obtain ⟨R, -, hu, hRS⟩ := exists_sqrt_of_posDef _hS
    refine ⟨_hSt, _hS.posSemidef, n, R, fun ω => R⁻¹ *ᵥ (x ω - μ), hRS,
      (isGaussianVec_affine_iff R hu μ x h.2.2.1).mp (hRS ▸ h), fun ω => ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, add_sub_cancel]

/-- Helper (no book label, l24:pro:uncorr): `𝒩(μ, Σ)` under a relabeling `e : ι ≃ κ` of the
coordinates is `𝒩(μ ∘ e⁻¹, Σ` reindexed`)`. -/
lemma map_piCongrLeft_gaussianMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ)
    (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianMeasure μ S).map (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) =
      gaussianMeasure (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e μ) (S.reindex e e) := by
  set E := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hE : ∀ v : ι → ℝ, E v = fun k => v (e.symm k) := by
    intro v; funext k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hpdf : ∀ v, gaussianPdf (E μ) (S.reindex e e) (E v) = gaussianPdf μ S v := by
    intro v
    simp only [gaussianPdf, hE, Fintype.card_congr e, det_reindex_self, inv_reindex]
    congr 3
    simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Pi.sub_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun k => by
      congr 1
      exact Fintype.sum_equiv e.symm _ _ (fun j => rfl))
  ext s hs
  rw [Measure.map_apply E.measurable hs, gaussianMeasure, gaussianMeasure,
    withDensity_apply _ (E.measurable hs), withDensity_apply _ hs,
    ← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).setLIntegral_comp_preimage hs]
  · exact setLIntegral_congr_fun (E.measurable hs) fun v _ => by rw [← hpdf v]
  · exact measurable_ofReal_gaussianPdf _ _

/-- Helper (no book label, l24:ex:condplane): relabeling the coordinates of `x ~ 𝒩(μ, Σ)` by
`e : ι ≃ κ` gives `𝒩(μ ∘ e⁻¹, Σ` reindexed`)`. -/
lemma IsGaussianVec.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {x : Ω → ι → ℝ} {μ : ι → ℝ} {S : Matrix ι ι ℝ} (hx : IsGaussianVec x μ S) (e : ι ≃ κ) :
    IsGaussianVec (fun ω k => x ω (e.symm k)) (fun k => μ (e.symm k)) (S.reindex e e) := by
  obtain ⟨hSt, hS, hxm, hlaw⟩ := hx
  set E := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hE : ∀ (v : ι → ℝ), E v = fun k => v (e.symm k) := by
    intro v; funext k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  refine ⟨by rw [transpose_reindex, hSt], hS.submatrix e.symm.injective, ?_, ?_⟩
  · have : (fun ω k => x ω (e.symm k)) = E ∘ x := by funext ω; rw [Function.comp_apply, hE]
    rw [this]; exact E.measurable.comp hxm
  · have : (fun ω k => x ω (e.symm k)) = E ∘ x := by funext ω; rw [Function.comp_apply, hE]
    rw [this, ← Measure.map_map E.measurable hxm, hlaw, map_piCongrLeft_gaussianMeasure, hE]

open scoped MatrixOrder in
/-- Helper (no book label, l24:pro:uncorr): for `Σ > 0`, `gaussianMeasure μ Σ` is Gaussian in
Mathlib's sense (`IsGaussian`), for any finite index type. -/
lemma isGaussian_gaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    IsGaussian (gaussianMeasure μ S) := by
  set e := Fintype.equivFin ι
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have h1 : gaussianMeasure μ S = (gaussianMeasure (E μ) (S.reindex e e)).map E.symm := by
    rw [← map_piCongrLeft_gaussianMeasure, MeasurableEquiv.map_symm_map]
  have hS' : (S.reindex e e).PosDef := hS.submatrix e.symm.injective
  rw [h1, ← gaussianMeasurePSD_eq_gaussianMeasure _ _ hS', gaussianMeasurePSD,
    Measure.map_map E.symm.measurable (WithLp.measurable_ofLp _ _)]
  let L : EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.funLeft ℝ ℝ e) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card ι) → ℝ)).toLinearMap)
  have hL : (E.symm ∘ WithLp.ofLp) = ⇑L := by
    funext v i
    simp [L, E, MeasurableEquiv.piCongrLeft, LinearMap.funLeft]
  rw [hL]
  infer_instance

/-- `l24:pro:uncorr` If `(x, y)` is jointly Gaussian with positive definite joint covariance and
`x`, `y` are uncorrelated (`Σ_xy = 0`), they are independent.
DECISION: jointly Gaussian is `IsGaussianVec` of `Sum.elim (x ω) (y ω)` (which includes the
positive definite covariance). -/
private theorem indepFun_of_gaussian_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μ : Fin n ⊕ Fin m → ℝ) (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) μ S) (_hc : crossCovMat x y = 0) :
    IndepFun x y := by
  obtain ⟨-, hS, hzm, hlaw⟩ := _hxy
  have : IsGaussian (volume.map fun ω => Sum.elim (x ω) (y ω)) :=
    hlaw ▸ isGaussian_gaussianMeasure μ S hS
  have hz : HasGaussianLaw (fun ω => Sum.elim (x ω) (y ω)) volume :=
    IsGaussian.hasGaussianLaw hzm.aemeasurable
  let P : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)).prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j))
  have hpair : HasGaussianLaw (fun ω => (fun i => x ω i, fun j => y ω j)) volume :=
    hz.map_fun P
  exact hpair.indepFun_of_covariance_eval (X := fun i ω => x ω i) (Y := fun j ω => y ω j)
    fun i j => congrFun (congrFun _hc i) j

/-- Conditioning on an independent error: if `y ∈ ℝᵐ` and `ẽ ∈ ℝⁿ` are measurable, independent
and have densities `p_y`, `p_ẽ` (measurable, nonnegative, with laws `p_y dη` and `p_ẽ dv`),
`g` is measurable and `x = g(y) + ẽ`, then for almost every `η` (law of `y`) the conditional
distribution of `x` given `y = η` has density `p_{x|y}(v | η) = p_ẽ(v - g(η))`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.4. -/
@[blueprint "thm:condDistrib-add-indep-density"
  (title := "Conditioning on an independent error")
  (latexEnv := "lemma")
  (statement := /-- Let $y \in \mathbb{R}^m$ and $\tilde e \in \mathbb{R}^n$ be measurable,
    independent random vectors on a probability space with densities $p_y$ and $p_{\tilde e}$:
    measurable functions $p_y, p_{\tilde e} \ge 0$ such that the law of $y$ is
    $p_y(\eta)\,\mathrm{d}\eta$ and the law of $\tilde e$ is $p_{\tilde e}(v)\,\mathrm{d}v$. Let
    $g : \mathbb{R}^m \to \mathbb{R}^n$ be measurable and $x = g(y) + \tilde e$. Then for almost
    every $\eta$ (with respect to the law of $y$) the conditional distribution of $x$ given
    $y = \eta$ has the density
    \[
    p_{x\mid y}(v \mid \eta) = p_{\tilde e}\bigl(v - g(\eta)\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.4.
  -/)
  (proof := /-- By independence the joint law of $(y, \tilde e)$ is the product of the two laws,
    so the joint law of $(y, x) = (y, g(y) + \tilde e)$ is the law of $y$ composed with the
    kernel $\eta \mapsto$ (law of $g(\eta) + \tilde e$). The conditional distribution of $x$
    given $y$ is the almost everywhere unique such kernel, so for almost every $\eta$ it is the
    law of $\tilde e$ translated by $g(\eta)$. Lebesgue measure is translation invariant, so this
    translate has density $v \mapsto p_{\tilde e}(v - g(\eta))$. -/)]
theorem condDistrib_add_indep_density [IsProbabilityMeasure (volume : Measure Ω)]
    (y : Ω → Fin m → ℝ)
    (e : Ω → Fin n → ℝ) (_hy : Measurable y) (_he : Measurable e) (_hind : IndepFun y e)
    (py : (Fin m → ℝ) → ℝ) (pe : (Fin n → ℝ) → ℝ) (_hpy : Measurable py) (_hpe : Measurable pe)
    (_hpy0 : ∀ v, 0 ≤ py v) (_hpe0 : ∀ v, 0 ≤ pe v)
    (_hlawy : volume.map y = volume.withDensity fun v => ENNReal.ofReal (py v))
    (_hlawe : volume.map e = volume.withDensity fun v => ENNReal.ofReal (pe v))
    (g : (Fin m → ℝ) → Fin n → ℝ) (_hg : Measurable g) :
    let x : Ω → Fin n → ℝ := fun ω => g (y ω) + e ω
    ∀ᵐ η ∂(volume.map y),
      condDistrib x y volume η = volume.withDensity fun v => ENNReal.ofReal (pe (v - g η)) := by
  intro x
  set νe : Measure (Fin n → ℝ) := volume.map e with hνe
  let κ : ProbabilityTheory.Kernel (Fin m → ℝ) (Fin n → ℝ) :=
    Kernel.map (Kernel.deterministic g _hg ×ₖ Kernel.const _ νe) (fun p => p.1 + p.2)
  have hκ : ∀ η, κ η = νe.map (fun u => g η + u) := by
    intro η
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
    rfl
  have : IsProbabilityMeasure νe :=
    (Measure.isProbabilityMeasure_map_iff _he.aemeasurable).mpr inferInstance
  have hxm : Measurable x := (_hg.comp _hy).add _he
  have hjoint : volume.map (fun ω => (y ω, x ω)) = volume.map y ⊗ₘ κ := by
    have hh : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1, g p.1 + p.2) :=
      measurable_fst.prodMk ((_hg.comp measurable_fst).add measurable_snd)
    have e1 : (fun ω => (y ω, x ω)) =
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1, g p.1 + p.2)) ∘ fun ω => (y ω, e ω) := rfl
    rw [e1, ← Measure.map_map hh (_hy.prodMk _he),
      (indepFun_iff_map_prod_eq_prod_map_map _hy.aemeasurable _he.aemeasurable).mp _hind]
    ext s hs
    rw [Measure.map_apply hh hs, Measure.prod_apply (hh hs), Measure.compProd_apply hs]
    refine lintegral_congr fun η => ?_
    rw [hκ, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
    rfl
  have hcd :=
    condDistrib_ae_eq_of_measure_eq_compProd _hy.aemeasurable hxm.aemeasurable hjoint
  filter_upwards [hcd] with η hη
  rw [hη, hκ, _hlawe]
  ext t ht
  rw [Measure.map_apply (measurable_const_add _) ht,
    withDensity_apply _ ((measurable_const_add _) ht), withDensity_apply _ ht]
  have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (g η)
  rw [← hmp.setLIntegral_comp_preimage ht]
  · simp
  · exact ENNReal.measurable_ofReal.comp (_hpe.comp (measurable_id.sub_const _))

/-- Helper (no book label, l24:thm:condgauss): the block moments of a jointly Gaussian `(x, y)`:
`E x = μx`, `E y = μy`, `Σ_x`, `Σ_y`, `Σ_xy` are the blocks of the joint covariance. -/
lemma isGaussianVec_sum_moments [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Syx : Matrix (Fin m) (Fin n) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (h : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Syx Sy)) :
    HasFiniteSecondMoments x ∧ HasFiniteSecondMoments y ∧ meanVec x = μx ∧ meanVec y = μy ∧
      covMat x = Sx ∧ covMat y = Sy ∧ crossCovMat x y = Sxy := by
  obtain ⟨hSt, hS, hzm, hlaw⟩ := h
  set e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => ℝ) e
  have hE : ∀ (v : Fin n ⊕ Fin m → ℝ) k, E v k = v (e.symm k) := by
    intro v k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  set z' : Ω → Fin (n + m) → ℝ := fun ω => E (Sum.elim (x ω) (y ω)) with hz'
  have hG : IsGaussianVec z' (E (Sum.elim μx μy)) ((fromBlocks Sx Sxy Syx Sy).reindex e e) := by
    refine ⟨by rw [transpose_reindex, hSt], hS.submatrix e.symm.injective,
      E.measurable.comp hzm, ?_⟩
    rw [hz', show (fun ω => E (Sum.elim (x ω) (y ω))) =
        E ∘ fun ω => Sum.elim (x ω) (y ω) from rfl,
      ← Measure.map_map E.measurable hzm, hlaw, map_piCongrLeft_gaussianMeasure]
  obtain ⟨hfm, hmean, hcov⟩ := isGaussianVec_moments z' _ _ hG
  have hx' : ∀ ω i, x ω i = z' ω (e (Sum.inl i)) := by intro ω i; simp [z', hE]
  have hy' : ∀ ω j, y ω j = z' ω (e (Sum.inr j)) := by intro ω j; simp [z', hE]
  have hmx : ∀ i, meanVec x i = meanVec z' (e (Sum.inl i)) := by
    intro i; simp only [meanVec, hx']
  have hmy : ∀ j, meanVec y j = meanVec z' (e (Sum.inr j)) := by
    intro j; simp only [meanVec, hy']
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx'] using hfm (e (Sum.inl i))
  · simpa only [hy'] using hfm (e (Sum.inr j))
  · funext i; rw [hmx, hmean, hE]; simp
  · funext j; rw [hmy, hmean, hE]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inl i))) (e (Sum.inl j))
    simp only [covMat, of_apply, hmx, hx'] at this ⊢
    rw [this]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inr i))) (e (Sum.inr j))
    simp only [covMat, of_apply, hmy, hy'] at this ⊢
    rw [this]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inl i))) (e (Sum.inr j))
    simp only [covMat, crossCovMat, of_apply, hmx, hmy, hx', hy'] at this ⊢
    rw [this]; simp

open scoped RealInnerProductSpace in
/-- Helper (no book label, l24:thm:condgauss): a vector with a Gaussian law (Mathlib's
`HasGaussianLaw`), mean `μ` and covariance `Σ > 0` has law `𝒩(μ, Σ)`. -/
lemma map_eq_gaussianMeasure_of_hasGaussianLaw [IsProbabilityMeasure (volume : Measure Ω)]
    {v : Ω → Fin n → ℝ}
    (hv : HasGaussianLaw v volume) (hm : Measurable v) (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hmean : meanVec v = μ)
    (hcov : covMat v = S) :
    volume.map v = gaussianMeasure μ S := by
  have hfm : HasFiniteSecondMoments v := fun i =>
    (hv.map_fun (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).memLp_two
  let T : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (v ω)
  have hTm : Measurable T := (WithLp.measurable_toLp _ _).comp hm
  have hT : HasGaussianLaw T volume :=
    hv.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hlawT : volume.map T = multivariateGaussian (WithLp.toLp 2 μ) S := by
    apply Measure.ext_of_charFun
    funext t
    rw [hT.charFun_map_eq, charFun_multivariateGaussian hS.posSemidef]
    have hin : (fun ω => ⟪t, T ω⟫) = fun ω => ∑ i, t i * v ω i := by
      funext ω; simp [T, PiLp.inner_apply, mul_comm]
    have hmeanT : (∫ ω, ⟪t, T ω⟫) = ⟪t, WithLp.toLp 2 μ⟫ := by
      rw [hin, integral_finsetSum _ fun i _ => ((hfm.integrable i).const_mul (t i))]
      simp only [MeasureTheory.integral_const_mul, PiLp.inner_apply, ← hmean, meanVec]
      simp [mul_comm]
    have hvarT : Var[fun ω => ⟪t, T ω⟫; volume] = t ⬝ᵥ S *ᵥ t := by
      rw [variance_eq_integral (by fun_prop), ← hcov, dotProduct_covMat_mulVec hfm]
      have hin' : ∀ ω, ⟪t, T ω⟫ = ∑ i, t i * v ω i := congrFun hin
      simp only [hin', dotProduct]
    rw [hmeanT, hvarT]
  rw [← gaussianMeasurePSD_eq_gaussianMeasure μ S hS, gaussianMeasurePSD, ← hlawT,
    Measure.map_map (WithLp.measurable_ofLp _ _) hTm]
  rfl

/-- Helper (no book label, l24:thm:condgauss): for `[Σx Σxy; Σxyᵀ Σy] > 0`: `Σy > 0` and the
Schur complement `Σx - Σxy Σy⁻¹ Σxyᵀ` is symmetric positive definite. -/
lemma fromBlocks_schur_posDef {n m : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ) (hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    Sy.PosDef ∧ (Sx - Sxy * Sy⁻¹ * Sxyᵀ)ᵀ = Sx - Sxy * Sy⁻¹ * Sxyᵀ ∧
      (Sx - Sxy * Sy⁻¹ * Sxyᵀ).PosDef := by
  have hSy : Sy.PosDef := by
    have h := hS.submatrix (e := Sum.inr) Sum.inr_injective
    have he : (fromBlocks Sx Sxy Sxyᵀ Sy).submatrix Sum.inr Sum.inr = Sy := by
      ext i j; simp
    rwa [he] at h
  have hsym := hS.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
    transpose_transpose, fromBlocks_inj] at hsym
  have hSxt : Sxᵀ = Sx := hsym.1
  have hSyt : Syᵀ = Sy := hsym.2.2.2
  have : Invertible Sy := hSy.isUnit.invertible
  have hpsd := (PosDef.fromBlocks₂₂ Sx Sxy hSy).mp (by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.posSemidef)
  simp only [conjTranspose_eq_transpose_of_trivial] at hpsd
  refine ⟨hSy, ?_, hpsd.posDef_iff_isUnit.mpr ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hSyt, hSxt, Matrix.mul_assoc]
  · rw [isUnit_iff_isUnit_det]
    have hd := det_fromBlocks₂₂ Sx Sxy Sxyᵀ Sy
    rw [invOf_eq_nonsing_inv] at hd
    have h0 : (fromBlocks Sx Sxy Sxyᵀ Sy).det ≠ 0 := hS.det_pos.ne'
    rw [hd] at h0
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h0)

/-- Helper (no book label, l24:thm:condgauss): the Gaussian density is measurable. -/
lemma measurable_gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measurable (gaussianPdf μ S) := by
  refine Continuous.measurable ?_
  have h1 : Continuous fun u : ι → ℝ => S⁻¹ *ᵥ (u - μ) :=
    (Matrix.toLin' S⁻¹).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have h2 : Continuous fun u : ι → ℝ => (u - μ) ⬝ᵥ (S⁻¹ *ᵥ (u - μ)) :=
    (continuous_id.sub continuous_const).dotProduct h1
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h2))

/-- Helper (no book label, l24:thm:condgauss): the Gaussian density is nonnegative. -/
lemma gaussianPdf_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) (v : ι → ℝ) : 0 ≤ gaussianPdf μ S v := by
  unfold gaussianPdf
  have := hS.det_pos
  positivity

/-- Helper (no book label, l24:thm:affine): a matrix with full column rank is injective. -/
lemma mulVec_injective_of_rank_eq_width {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (h : A.rank = p) :
    Function.Injective A.mulVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [← Matrix.rank, h, Module.finrank_fin_fun] at hrn
  have hk : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 0 := by omega
  have := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  exact this

/-- If `x ~ 𝒩(μ, Σ)` in `ℝⁿ`, `F ∈ ℝ^{p×n}` has full row rank `p` and `b ∈ ℝᵖ`, then
`Fx + b ~ 𝒩(Fμ + b, FΣFᵀ)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.4. -/
@[blueprint "thm:isGaussianVec-affine"
  (title := "Affine transformations of Gaussian vectors")
  (statement := /-- Let $(\Omega, P)$ be a measure space and let
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $F \in \mathbb{R}^{p\times n}$ have full row rank, $\operatorname{rank} F = p$, and let
    $b \in \mathbb{R}^p$. Then
    \[
    Fx + b \sim \mathcal{N}(F\mu + b,\, F\Sigma F^{\mathsf{T}}) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.4.
  -/)
  (proof := /-- The law of $x$ is the probability measure $\mathcal{N}(\mu, \Sigma)$
    (\cref{def:gaussianMeasure}), so $P$ is a probability measure, and $\mathcal{N}(\mu, \Sigma)$
    is a Gaussian measure: every linear functional of $x$ is a normal random variable. Linear
    images and translates of Gaussian measures are Gaussian, so $z = Fx + b$ has a Gaussian law.
    By Proposition~24.5 and Proposition~23.2, $z$ has mean $F\mu + b$ and covariance
    $F\Sigma F^{\mathsf{T}}$. Since $F$ has full row rank, $F^{\mathsf{T}}$ is injective, so
    $v^{\mathsf{T}} F\Sigma F^{\mathsf{T}} v = (F^{\mathsf{T}} v)^{\mathsf{T}}\Sigma(F^{\mathsf{T}}
    v)
    > 0$ for $v \ne 0$, and $F\Sigma F^{\mathsf{T}}$ is symmetric positive definite. A Gaussian law
    is determined by its mean and covariance, so the law of $z$ is
    $\mathcal{N}(F\mu + b, F\Sigma F^{\mathsf{T}})$, and $z$ is measurable as an affine image of
    $x$. -/)]
theorem isGaussianVec_affine {p : ℕ} (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (_hx : IsGaussianVec x μ S) (F : Matrix (Fin p) (Fin n) ℝ) (_hF : F.rank = p)
    (b : Fin p → ℝ) :
    IsGaussianVec (fun ω => F *ᵥ x ω + b) (F *ᵥ μ + b) (F * S * Fᵀ) := by
  obtain ⟨hSt, hS, hxm, hlaw⟩ := _hx
  have : IsGaussian (volume.map x) := hlaw ▸ isGaussian_gaussianMeasure μ S hS
  have : IsProbabilityMeasure (volume : Measure Ω) :=
    (Measure.isProbabilityMeasure_map_iff hxm.aemeasurable).mp inferInstance
  obtain ⟨hfm, hmean, hcov⟩ := isGaussianVec_moments x μ S ⟨hSt, hS, hxm, hlaw⟩
  have hFt : Function.Injective Fᵀ.mulVec :=
    mulVec_injective_of_rank_eq_width Fᵀ (by rw [rank_transpose, _hF])
  have hPD : (F * S * Fᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hFt
  let L : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin F)
  have hLm : Measurable fun ω => F *ᵥ x ω := L.continuous.measurable.comp hxm
  have hym : Measurable fun ω => F *ᵥ x ω + b := hLm.add_const b
  have hGx : HasGaussianLaw x volume := IsGaussian.hasGaussianLaw hxm.aemeasurable
  have : IsGaussian (volume.map fun ω => F *ᵥ x ω) := (hGx.map_fun L).isGaussian_map
  have hGy : HasGaussianLaw (fun ω => F *ᵥ x ω + b) volume := by
    have : IsGaussian (volume.map fun ω => F *ᵥ x ω + b) := by
      rw [show (fun ω => F *ᵥ x ω + b) = (fun v => v + b) ∘ fun ω => F *ᵥ x ω from rfl,
        ← Measure.map_map (measurable_add_const _) hLm]
      infer_instance
    exact IsGaussian.hasGaussianLaw hym.aemeasurable
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc], hPD,
    hym, map_eq_gaussianMeasure_of_hasGaussianLaw hGy hym _ _ hPD ?_ ?_⟩
  · rw [meanVec_affine hfm, hmean]
  · rw [covMat_eq_crossCovMat, crossCovMat_affine hfm hfm, ← covMat_eq_crossCovMat, hcov]

/-- Helper (no book label, l24:thm:condgauss, l24:cor:gaussmmse): Gaussian conditioning with the
facts about the error `x - x̂`, `x̂ = μx + Σxy Σy⁻¹ (y - μy)`: it is independent of `y`, `𝒩(0, Λ)`,
with mean `0` and covariance `Λ`. -/
lemma gaussian_conditioning_aux [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let xh : Ω → Fin n → ℝ := fun ω => μx + (Sxy * Sy⁻¹) *ᵥ (y ω - μy)
    Λᵀ = Λ ∧ Λ.PosDef ∧ Measurable x ∧ Measurable y ∧ HasFiniteSecondMoments x ∧
      HasFiniteSecondMoments (fun ω => x ω - xh ω) ∧ IndepFun (fun ω => x ω - xh ω) y ∧
      volume.map (fun ω => x ω - xh ω) = gaussianMeasure 0 Λ ∧
      meanVec (fun ω => x ω - xh ω) = 0 ∧ covMat (fun ω => x ω - xh ω) = Λ ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ := by
  intro Λ xh
  obtain ⟨hfx, hfy, hmx, hmy, hcx, hcy, hcxy⟩ :=
    isGaussianVec_sum_moments x y μx μy Sx Sxy Sxyᵀ Sy _hxy
  obtain ⟨-, hS, hzm, hlaw⟩ := _hxy
  obtain ⟨hSy, hΛt, hΛ⟩ := fromBlocks_schur_posDef Sx Sxy Sy hS
  have hSyt : Syᵀ = Sy := by
    have := hSy.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit Sy.det := isUnit_iff_ne_zero.mpr hSy.det_pos.ne'
  have : IsGaussian (volume.map fun ω => Sum.elim (x ω) (y ω)) :=
    hlaw ▸ isGaussian_gaussianMeasure _ _ hS
  have hz : HasGaussianLaw (fun ω => Sum.elim (x ω) (y ω)) volume :=
    IsGaussian.hasGaussianLaw hzm.aemeasurable
  set K := Sxy * Sy⁻¹ with hK
  set c : Fin n → ℝ := μx - K *ᵥ μy with hc
  let P1 : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)
  let P2 : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)
  have hxm : Measurable x := P1.continuous.measurable.comp hzm
  have hym : Measurable y := P2.continuous.measurable.comp hzm
  let Kc : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (-K))
  set e₀ : Ω → Fin n → ℝ := fun ω => x ω + (-K) *ᵥ y ω with he₀
  set e : Ω → Fin n → ℝ := fun ω => e₀ ω + -c with he
  have hpair : HasGaussianLaw (fun ω => (e₀ ω, y ω)) volume :=
    hz.map_fun ((P1 + Kc ∘L P2).prod P2)
  have hfKy : HasFiniteSecondMoments fun ω => (-K) *ᵥ y ω := by
    simpa using hfy.affine (-K) 0
  have hfe₀ : HasFiniteSecondMoments e₀ := hfx.add' hfKy
  have hKy : (fun ω => (-K) *ᵥ y ω) = fun ω => (-K) *ᵥ y ω + 0 := by simp
  have hcross : crossCovMat e₀ y = 0 := by
    rw [he₀, crossCovMat_add_left' hfx hfKy hfy,
      show (fun ω => (-K) *ᵥ y ω) = fun ω => (-K) *ᵥ y ω + 0 by simp,
      crossCovMat_affine_left hfy hfy, ← covMat_eq_crossCovMat, hcy, hcxy, hK, Matrix.neg_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, add_neg_cancel]
  have hind₀ : IndepFun e₀ y :=
    hpair.indepFun_of_covariance_eval (X := fun i ω => e₀ ω i) (Y := fun j ω => y ω j)
      fun i j => congrFun (congrFun hcross i) j
  have he₀m : Measurable e₀ := hxm.add
    ((Matrix.mulVecLin (-K)).continuous_of_finiteDimensional.measurable.comp hym)
  have hem : Measurable e := he₀m.add_const _
  have hind : IndepFun y e := (hind₀.comp (measurable_add_const (-c)) measurable_id).symm
  -- law of e
  have : IsGaussian (volume.map e₀) := hpair.fst.isGaussian_map
  have hGe : HasGaussianLaw e volume := by
    have : IsGaussian (volume.map e) := by
      rw [show e = (fun v => v + -c) ∘ e₀ from rfl,
        ← Measure.map_map (measurable_add_const _) he₀m]
      infer_instance
    exact IsGaussian.hasGaussianLaw hem.aemeasurable
  have hfe : HasFiniteSecondMoments e := by
    simpa [he] using hfe₀.affine 1 (-c)
  have hmeane : meanVec e = 0 := by
    rw [he, meanVec_add' (y := fun _ => -c) hfe₀ (fun _ => memLp_const _), he₀,
      meanVec_add' hfx hfKy, hKy, meanVec_affine hfy, hmx, hmy, hc]
    funext i; simp [meanVec, neg_mulVec]; ring
  have hcove : covMat e = Λ := by
    have h1 : covMat e = covMat e₀ := by
      have := crossCovMat_affine hfe₀ hfe₀ 1 (-c) 1 (-c)
      simp only [one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at this
      rw [covMat_eq_crossCovMat, covMat_eq_crossCovMat, ← this]
    have hKt : Kᵀ = Sy⁻¹ * Sxyᵀ := by
      rw [hK, transpose_mul, transpose_nonsing_inv, hSyt]
    rw [h1, he₀, covMat_add' hfx hfKy, hKy, crossCovMat_affine_right hfx hfy,
      crossCovMat_affine_left hfy hfx, covMat_eq_crossCovMat (fun ω => (-K) *ᵥ y ω + 0),
      crossCovMat_affine hfy hfy, crossCovMat_comm x y, ← covMat_eq_crossCovMat y, hcx, hcxy, hcy,
      transpose_neg, hKt]
    simp only [Λ, hK, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sy⁻¹ Sy, nonsing_inv_mul _ hu, Matrix.one_mul]
    abel
  have hlawe : volume.map e = gaussianMeasure 0 Λ :=
    map_eq_gaussianMeasure_of_hasGaussianLaw hGe hem 0 Λ hΛ hmeane hcove
  have hlawy : volume.map y = gaussianMeasure μy Sy :=
    map_eq_gaussianMeasure_of_hasGaussianLaw (hz.map_fun P2) hym μy Sy hSy hmy hcy
  set g : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + K *ᵥ (η - μy) with hg
  have hgm : Measurable g := measurable_const.add
    ((Matrix.mulVecLin K).continuous_of_finiteDimensional.measurable.comp
      (measurable_id.sub_const _))
  have hxe : x = fun ω => g (y ω) + e ω := by
    funext ω
    simp only [hg, he, he₀, hc, mulVec_sub, neg_mulVec]
    abel
  have hcd := condDistrib_add_indep_density y e hym hem hind (gaussianPdf μy Sy) (gaussianPdf 0 Λ)
    (measurable_gaussianPdf _ _) (measurable_gaussianPdf _ _) (gaussianPdf_nonneg _ _ hSy)
    (gaussianPdf_nonneg _ _ hΛ) hlawy hlawe g hgm
  have hexh : e = fun ω => x ω - xh ω := by
    funext ω
    simp only [he, he₀, hc, xh, hK, mulVec_sub, neg_mulVec]
    abel
  rw [← hexh]
  refine ⟨hΛt, hΛ, hxm, hym, hfx, hfe, hind.symm, hlawe, hmeane, hcove, ?_⟩
  filter_upwards [hcd] with η hη
  rw [hxe]
  refine hη.trans ?_
  simp only [gaussianMeasure, gaussianPdf, sub_zero, hg]

/-- `l24:thm:conditioning` If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and positive
definite covariance `[Σ_x, Σ_xy; Σ_yx, Σ_y]`, then given `y = η`, `x` is Gaussian,
`x | (y = η) ~ 𝒩(μ_x + Σ_xyΣ_y⁻¹(η - μ_y), Σ_x - Σ_xyΣ_y⁻¹Σ_yx)`.
DECISION: jointly Gaussian as in `uncorr`, covariance `fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`; the
conditional distribution is `condDistrib x y volume η` for almost every `η` (law of `y`);
"is Gaussian" includes `Λ = Λᵀ > 0`. -/
private theorem gaussian_conditioning [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n →
    ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    Λᵀ = Λ ∧ Λ.PosDef ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ := by
  intro Λ
  obtain ⟨h1, h2, -, -, -, -, -, -, -, -, h3⟩ :=
    gaussian_conditioning_aux x y μx μy Sx Sxy Sy _hxy
  exact ⟨h1, h2, h3⟩

end S7

/-! ## From `Foundations/Spectrum.lean` -/

section S11

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l04:thm:schur` If `λ₁, …, λₙ` are the eigenvalues of `A`, with repetition, in any order,
there is a unitary `U` (`UᴴU = I`) with `UᴴAU` upper triangular with diagonal `λ₁, …, λₙ` in that
order.
DECISION: "the eigenvalues listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)`. -/
private theorem schur (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
      (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i :=
  schur_triangularization_rclike n A lam hlam

end S11

/-! ## From `Estimation/LinearEstimation.lean` -/

section S33

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix
open ProbabilityTheory
variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): a square real matrix of full rank
has a unit determinant. -/
theorem isUnit_det_of_rank_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (h : B.rank = k) :
    IsUnit B.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  have htop : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop y
  exact ⟨x, hx⟩

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): `u ⬝ (A v) = (Aᵀ u) ⬝ v`. -/
theorem dotProduct_mulVec_eq_transpose_mulVec_dotProduct {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (u : Fin k → ℝ)
    (v : Fin l → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): `v ⬝ v > 0` for `v ≠ 0`. -/
theorem dotProduct_self_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne hnn (Ne.symm fun h => hv (dotProduct_self_eq_zero.mp h))

/-- `l03:cor:rightinv` For `A ∈ ℝ^{m×n}`, `m ≤ n`, of full row rank (`rank A = m`): `AAᵀ` is
invertible; with `A⁺ = Aᵀ(AAᵀ)⁻¹ ∈ ℝ^{n×m}`, for every `y` the vector
`x* = Aᵀ(AAᵀ)⁻¹y = A⁺y` solves `Ax = y` and is its minimum-norm solution (every other solution has
larger Euclidean norm); and `AA⁺ = I_m`. -/
theorem right_inverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hmn : m ≤ n) (hA : A.rank = m) :
    let Ap : Matrix (Fin n) (Fin m) ℝ := Aᵀ * (A * Aᵀ)⁻¹
    IsUnit (A * Aᵀ).det ∧
    (∀ y : Fin m → ℝ, Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) = Ap *ᵥ y ∧ A *ᵥ (Ap *ᵥ y) = y ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = y → x' ≠ Ap *ᵥ y →
        Real.sqrt ((Ap *ᵥ y) ⬝ᵥ (Ap *ᵥ y)) < Real.sqrt (x' ⬝ᵥ x')) ∧
    A * Ap = 1 := by
  -- `hmn` is implied by `hA`; kept as in the approved statement.
  have _ := hmn
  intro Ap
  have hdet : IsUnit (A * Aᵀ).det :=
    isUnit_det_of_rank_eq _ (by rw [Matrix.rank_self_mul_transpose, hA])
  have hAAp : A * Ap = 1 := by
    simp only [Ap]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨hdet, fun y => ⟨?_, ?_, fun x' hx' hne => ?_⟩, hAAp⟩
  · simp only [Ap]
    rw [Matrix.mulVec_mulVec]
  · rw [Matrix.mulVec_mulVec, hAAp, Matrix.one_mulVec]
  · set xs := Ap *ᵥ y
    have hsol : A *ᵥ xs = y := by
      rw [Matrix.mulVec_mulVec, hAAp, Matrix.one_mulVec]
    have horth : xs ⬝ᵥ (x' - xs) = 0 := by
      have hxs : xs = Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) := by
        simp only [xs, Ap]
        rw [Matrix.mulVec_mulVec]
      rw [hxs, ← dotProduct_mulVec_eq_transpose_mulVec_dotProduct, ← hxs, Matrix.mulVec_sub, hx',
          hsol, sub_self,
        dotProduct_zero]
    have hpos := dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hexp : x' ⬝ᵥ x' = xs ⬝ᵥ xs + (x' - xs) ⬝ᵥ (x' - xs) := by
      have hx : x' = xs + (x' - xs) := by abel
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (x' - xs) xs, horth]
      ring
    apply Real.sqrt_lt_sqrt
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (xs i)
    · linarith

/-- `l03:cor:leftinv` For `A ∈ ℝ^{m×n}`, `m ≥ n`, of full column rank (`rank A = n`): `AᵀA` is
invertible; with `A⁺ = (AᵀA)⁻¹Aᵀ ∈ ℝ^{n×m}`, for every `y` the vector `x* = (AᵀA)⁻¹Aᵀy = A⁺y` is the
least-squares solution of `Ax = y` (the unique minimizer of the Euclidean residual norm);
`A⁺A = I_n`; and `P = AA⁺ = A(AᵀA)⁻¹Aᵀ` maps each `y` to `Ax*`, its orthogonal projection onto
`ℛ(A)` (`Py ∈ ℛ(A)` and `y - Py ⊥ ℛ(A)`).
DECISION: "orthogonal projection onto `ℛ(A)`" is stated through the characterization of
`l03:thm:proj` (membership and orthogonality of the residual). -/
theorem left_inverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hmn : n ≤ m) (hA : A.rank = n) :
    let Ap : Matrix (Fin n) (Fin m) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
    let P : Matrix (Fin m) (Fin m) ℝ := A * Ap
    IsUnit (Aᵀ * A).det ∧
    (∀ y : Fin m → ℝ, (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) = Ap *ᵥ y ∧
      ∀ x : Fin n → ℝ, x ≠ Ap *ᵥ y →
        Real.sqrt ((y - A *ᵥ (Ap *ᵥ y)) ⬝ᵥ (y - A *ᵥ (Ap *ᵥ y))) <
          Real.sqrt ((y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x))) ∧
    Ap * A = 1 ∧ P = A * (Aᵀ * A)⁻¹ * Aᵀ ∧
    ∀ y : Fin m → ℝ, P *ᵥ y = A *ᵥ (Ap *ᵥ y) ∧ P *ᵥ y ∈ LinearMap.range A.mulVecLin ∧
      ∀ w ∈ LinearMap.range A.mulVecLin, (y - P *ᵥ y) ⬝ᵥ w = 0 := by
  -- `hmn` is implied by `hA`; kept as in the approved statement.
  have _ := hmn
  intro Ap P
  have hdet : IsUnit (Aᵀ * A).det :=
    isUnit_det_of_rank_eq _ (by rw [Matrix.rank_transpose_mul_self, hA])
  have hApA : Ap * A = 1 := by
    simp only [Ap]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hPy : ∀ y, P *ᵥ y = A *ᵥ (Ap *ᵥ y) := fun y => by
    simp only [P]
    rw [Matrix.mulVec_mulVec]
  -- the residual is annihilated by `Aᵀ`
  have hres : ∀ y, Aᵀ *ᵥ (y - A *ᵥ (Ap *ᵥ y)) = 0 := fun y => by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Ap]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      sub_self]
  have horth : ∀ y v, (y - A *ᵥ (Ap *ᵥ y)) ⬝ᵥ (A *ᵥ v) = 0 := fun y v => by
    rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct, hres, zero_dotProduct]
  refine ⟨hdet, fun y => ⟨?_, fun x hx => ?_⟩, hApA, ?_, fun y => ⟨hPy y, ?_, ?_⟩⟩
  · simp only [Ap]
    rw [Matrix.mulVec_mulVec]
  · set r := y - A *ᵥ (Ap *ᵥ y)
    set d := A *ᵥ (Ap *ᵥ y - x)
    have hd : d ≠ 0 := by
      intro h
      apply hx
      have h2 : Ap *ᵥ d = 0 := by rw [h, Matrix.mulVec_zero]
      simp only [d] at h2
      rw [Matrix.mulVec_mulVec, hApA, Matrix.one_mulVec, sub_eq_zero] at h2
      exact h2.symm
    have hdecomp : y - A *ᵥ x = r + d := by
      simp only [r, d]
      rw [Matrix.mulVec_sub]
      abel
    have hrd : r ⬝ᵥ d = 0 := horth y _
    have hexp : (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) = r ⬝ᵥ r + d ⬝ᵥ d := by
      rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d r, hrd]
      ring
    have hpos := dotProduct_self_pos_of_ne_zero hd
    apply Real.sqrt_lt_sqrt
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    · linarith
  · simp only [P, Ap]
    rw [Matrix.mul_assoc]
  · rw [hPy y]
    exact ⟨Ap *ᵥ y, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [hPy y]
    exact horth y v

/-- `mse φ x y`: the mean-square error `J(φ) = E[‖φ(y) - x‖₂²]` of an estimator
`φ : ℝᵐ → ℝⁿ` of the random vector `x` from the random vector `y`, the squared norm written as
the dot product `(φ(y) - x)ᵀ(φ(y) - x)`. It is `0` (junk value of the integral) when the
squared error is not integrable; for affine estimators of vectors with finite second moments
it is integrable. The error covariance is `covMat` of the error `φ(y) - x`, unbiasedness is
`E[φ(y) - x] = 0` (`meanVec_sub_eq_zero_iff`), and linear estimators are written
`η ↦ Lη + d` (no separate definition).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.1. -/
@[blueprint "def:mse"
  (title := "Mean-square error")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space. The \emph{mean-square error} of an estimator
    $\varphi : \mathbb{R}^m \to \mathbb{R}^n$ of $x$ from $y$ is
    \[
    J(\varphi) = \mathbb{E}\bigl[\lVert\varphi(y) - x\rVert_2^2\bigr]
    = \mathbb{E}\bigl[(\varphi(y) - x)^{\mathsf{T}}(\varphi(y) - x)\bigr] ,
    \]
    with the convention $J(\varphi) = 0$ when $\lVert\varphi(y) - x\rVert_2^2$ is not
    integrable. The \emph{error} of $\varphi$ is $e = \varphi(y) - x$ and its \emph{error
    covariance} is $\operatorname{cov}(e)$ (\cref{def:covMat}); $\varphi$ is \emph{unbiased} if
    $\mathbb{E}[e] = 0$ (\cref{def:meanVec}), equivalently $\mathbb{E}[\varphi(y)] =
    \mathbb{E}[x]$ when $\varphi(y)$ has finite second moments
    (\cref{thm:meanVec-sub-eq-zero-iff}). A \emph{linear estimator} is one of the form
    $\varphi(\eta) = L\eta + d$ with $L \in \mathbb{R}^{n\times m}$ and $d \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.1.
  -/)]
noncomputable def mse (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) : ℝ :=
  ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)

/-- `IsMMSEEstimator φ x y`: `φ : ℝᵐ → ℝⁿ` is a minimum mean-square error (MMSE) estimator of
the random vector `x` from `y`: `φ` is Borel measurable with finite mean-square error
`J(φ) = E[‖φ(y) - x‖₂²]`, and `J(φ) ≤ J(ψ)` for every Borel measurable `ψ` with finite
mean-square error. Borel measurability makes `φ(y)` a random vector; the book's "all functions
for which the expectation is finite" are the Borel `ψ` with `‖ψ(y) - x‖₂²` integrable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.3. -/
@[blueprint "def:isMMSEEstimator"
  (title := "MMSE estimator")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space. A function $\varphi^\star : \mathbb{R}^m \to \mathbb{R}^n$ is a
    \emph{minimum mean-square error} (MMSE) estimator of $x$ from $y$ if $\varphi^\star$ is
    Borel measurable, $\lVert\varphi^\star(y) - x\rVert_2^2$ is integrable, and
    \[
    J(\varphi^\star) \le J(\psi)
    \]
    for every Borel measurable $\psi : \mathbb{R}^m \to \mathbb{R}^n$ with
    $\lVert\psi(y) - x\rVert_2^2$ integrable, where
    $J(\psi) = \mathbb{E}\bigl[\lVert\psi(y) - x\rVert_2^2\bigr]$ is the mean-square error
    (\cref{def:mse}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.3.
  -/)]
def IsMMSEEstimator (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) :
    Prop :=
  Measurable φ ∧ Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) ∧
    ∀ ψ : (Fin m → ℝ) → Fin n → ℝ, Measurable ψ →
      Integrable (fun ω => (ψ (y ω) - x ω) ⬝ᵥ (ψ (y ω) - x ω)) → mse φ x y ≤ mse ψ x y

/-- `l24:def:mse` For random vectors `x ∈ ℝⁿ`, `y ∈ ℝᵐ` with finite second moments, the
mean-square error of an estimator `φ : ℝᵐ → ℝⁿ` is `J(φ) = E[‖φ(y) - x‖₂²]`; its error covariance is
`E[(e - E[e])(e - E[e])ᵀ]`, `e = φ(y) - x`; it is unbiased if `E[e] = 0`, that is, if
`E[φ(y)] = E[x]`; a linear estimator is `φ(y) = Ly + m`.
DECISION: `J` is the `mse` (a dot product); the error covariance is `covMat` of the error;
"unbiased" is `meanVec e = 0`, its equivalence with `E[φ(y)] = E[x]` stated when `φ(y)` has finite
second moments; linear estimators are written `fun η => L *ᵥ η + d` throughout (no definition). -/
private theorem mse_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φ : (Fin m → ℝ) → Fin n → ℝ) :
    let e : Ω → Fin n → ℝ := fun ω => φ (y ω) - x ω
    mse φ x y = ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω) ∧
    (∀ i j, covMat e i j = ∫ ω, (e ω i - meanVec e i) * (e ω j - meanVec e j)) ∧
    (HasFiniteSecondMoments (fun ω => φ (y ω)) →
      (meanVec e = 0 ↔ meanVec (fun ω => φ (y ω)) = meanVec x)) := by
  refine ⟨rfl, fun i j => rfl, fun hφ => ?_⟩
  have key : meanVec (fun ω => φ (y ω) - x ω) =
      meanVec (fun ω => φ (y ω)) - meanVec x := by
    funext i
    simp only [meanVec, Pi.sub_apply]
    exact integral_sub ((hφ i).integrable one_le_two) ((_hx i).integrable one_le_two)
  change meanVec (fun ω => φ (y ω) - x ω) = 0 ↔ _
  rw [key, sub_eq_zero]

/-- `l24:pro:linmeas` If `x ∈ ℝⁿ` (mean `μ_x`, covariance `Σ_x`) and `v ∈ ℝᵐ` (mean `v̄`, covariance
`Σ_v`) are uncorrelated and `y = Cx + v`, then `μ_y = Cμ_x + v̄`, `Σ_xy = Σ_xCᵀ`,
`Σ_y = CΣ_xCᵀ + Σ_v`.
DECISION: `x`, `v` have finite second moments (so that the moments exist). -/
private theorem linearMeasurement_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin
    n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    meanVec y = C *ᵥ meanVec x + meanVec v ∧ crossCovMat x y = covMat x * Cᵀ ∧
      covMat y = C * covMat x * Cᵀ + covMat v := by
  intro y
  have hCx : HasFiniteSecondMoments (fun ω => C *ᵥ x ω + 0) := _hx.affine C 0
  have e : y = fun ω => (C *ᵥ x ω + 0) + v ω := by funext ω; simp [y]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [meanVec_add' hCx _hv, meanVec_affine _hx, add_zero]
  · rw [crossCovMat_add_right' _hx hCx _hv, crossCovMat_affine_right _hx _hx, _hxv, add_zero]
    rfl
  · have hvx : crossCovMat v x = 0 := by rw [crossCovMat_comm, _hxv, transpose_zero]
    rw [covMat_add' hCx _hv, covMat_eq_crossCovMat (fun ω => C *ᵥ x ω + 0),
      crossCovMat_affine _hx _hx, crossCovMat_affine_left _hx _hv, crossCovMat_affine_right _hv _hx,
      _hxv, hvx]
    simp [covMat_eq_crossCovMat]

/-- Helper (no book label, l24:lem:errorcov): moments of the error `Ly + d - x`. -/
lemma covMat_affine_sub [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    HasFiniteSecondMoments (fun ω => L *ᵥ y ω + d - x ω) ∧
    meanVec (fun ω => L *ᵥ y ω + d - x ω) = L *ᵥ meanVec y + d - meanVec x ∧
    covMat (fun ω => L *ᵥ y ω + d - x ω) = L * covMat y * Lᵀ - L * (crossCovMat x y)ᵀ -
      crossCovMat x y * Lᵀ + covMat x := by
  have e : (fun ω => L *ᵥ y ω + d - x ω) =
      fun ω => (L *ᵥ y ω + d) + ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0) := by
    funext ω; simp [neg_mulVec, sub_eq_add_neg]
  have hu := hy.affine L d
  have hw := hx.affine (-1 : Matrix (Fin n) (Fin n) ℝ) 0
  rw [e]
  refine ⟨hu.add' hw, ?_, ?_⟩
  · rw [meanVec_add' hu hw, meanVec_affine hy, meanVec_affine hx]
    simp [neg_mulVec, sub_eq_add_neg]
  · rw [covMat_add' hu hw, covMat_eq_crossCovMat (fun ω => L *ᵥ y ω + d),
      covMat_eq_crossCovMat (fun ω => (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0),
      crossCovMat_affine hy hy, crossCovMat_affine hy hx, crossCovMat_affine hx hy,
      crossCovMat_affine hx hx, crossCovMat_comm x y]
    simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.one_mul, neg_neg, covMat_eq_crossCovMat]
    abel

/-- `l24:lem:errorcov` With `Σ_y > 0` and `L⋆ = Σ_xyΣ_y⁻¹`, the error `e = Ly + m - x` of a linear
estimator has mean `Lμ_y + m - μ_x` and covariance
`(L - L⋆)Σ_y(L - L⋆)ᵀ + Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. -/
private theorem affineEstimator_errorCov [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n
    → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let e : Ω → Fin n → ℝ := fun ω => L *ᵥ y ω + d - x ω
    meanVec e = L *ᵥ meanVec y + d - meanVec x ∧
      covMat e = (L - Ls) * covMat y * (L - Ls)ᵀ +
        (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) := by
  intro Ls e
  obtain ⟨-, hm, hc⟩ := covMat_affine_sub _hx _hy L d
  refine ⟨hm, ?_⟩
  change covMat (fun ω => L *ᵥ y ω + d - x ω) = _
  rw [hc]
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp _hSy.isUnit
  have hSit : (covMat y)⁻¹ᵀ = (covMat y)⁻¹ := by
    rw [transpose_nonsing_inv, covMat_transpose]
  simp only [Ls, transpose_sub, transpose_mul, hSit, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
  abel

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`E[eᵀe] = Tr Σ_e + μ_eᵀμ_e`. -/
lemma integral_dotProduct_self_eq [IsProbabilityMeasure (volume : Measure Ω)]
    {e : Ω → Fin n → ℝ} (he : HasFiniteSecondMoments e) :
    ∫ ω, e ω ⬝ᵥ e ω = trace (covMat e) + meanVec e ⬝ᵥ meanVec e := by
  simp only [dotProduct, trace, diag]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => e ω i * e ω i) := fun i _ => (he i).integrable_mul (he i)
  rw [integral_finsetSum _ hint, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := variance_eq_sub (he i)
  rw [variance_eq_integral (he i).aemeasurable] at hv
  have hc : covMat e i i = ∫ ω, (e ω i - meanVec e i) ^ 2 := by
    simp only [covMat, of_apply, pow_two]
  rw [hc]
  change ∫ a, e a i * e a i = (∫ ω, (e ω i - ∫ x, e x i) ^ 2) + (∫ x, e x i) * ∫ x, e x i
  rw [hv]
  simp only [Pi.pow_apply, pow_two]
  ring

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Tr(MSMᵀ) ≥ 0` for `S ≥ 0`. -/
lemma trace_mul_mul_transpose_nonneg {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ trace (M * S * Mᵀ) := by
  have h := hS.mul_mul_conjTranspose_same M
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.trace_nonneg

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Tr(MSMᵀ) = 0` with `S > 0` forces `M = 0`. -/
lemma eq_zero_of_trace_mul_mul_transpose {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {M : Matrix (Fin n) (Fin m) ℝ} (h : trace (M * S * Mᵀ) = 0) : M = 0 := by
  have hterm : ∀ i, (M * S * Mᵀ) i i = (fun j => M i j) ⬝ᵥ (S *ᵥ fun j => M i j) := by
    intro i
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hnn : ∀ i, 0 ≤ (M * S * Mᵀ) i i := fun i => by
    rw [hterm]; simpa using hS.posSemidef.dotProduct_mulVec_nonneg (fun j => M i j)
  have h0 : ∀ i, (M * S * Mᵀ) i i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp h i (Finset.mem_univ _)
  ext i j
  by_contra hne
  have hr : (fun j => M i j) ≠ 0 := fun hz => hne (congrFun hz j)
  have := hS.dotProduct_mulVec_pos hr
  rw [star_trivial, ← hterm, h0] at this
  exact lt_irrefl _ this

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
mean-square error of an affine estimator. -/
lemma mse_affine_eq [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    mse (fun η => L *ᵥ η + d) x y = trace (covMat fun ω => L *ᵥ y ω + d - x ω) +
      (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) := by
  obtain ⟨he, hm, -⟩ := covMat_affine_sub hx hy L d
  rw [← hm]
  exact integral_dotProduct_self_eq he

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Cov(Ly + d - x, y) = LΣ_y - Σ_xy`. -/
lemma crossCovMat_affine_sub_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    crossCovMat (fun ω => L *ᵥ y ω + d - x ω) y = L * covMat y - crossCovMat x y := by
  have e : (fun ω => L *ᵥ y ω + d - x ω) =
      fun ω => (L *ᵥ y ω + d) + ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0) := by
    funext ω; simp [neg_mulVec, sub_eq_add_neg]
  rw [e, crossCovMat_add_left' (hy.affine L d) (hx.affine _ 0) hy,
    crossCovMat_affine_left hy hy, crossCovMat_affine_left hx hy]
  simp [covMat_eq_crossCovMat, sub_eq_add_neg]

/-- `l24:thm:mvle` For `x`, `y` with finite second moments and `Σ_y > 0`, put `L⋆ = Σ_xyΣ_y⁻¹`,
`x̂ = μ_x + L⋆(y - μ_y)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. (i) `x̂` is unbiased with error covariance `Λ`,
`0 ≤ Λ ≤ Σ_x`; (ii) every linear estimator `Ly + m` has error covariance `≥ Λ`, with equality iff
`L = L⋆`; (iii) `x̂` is the unique minimizer of the mean-square error among linear estimators, and
its mean-square error is `Tr Λ`.
DECISION: `x̂` is the linear estimator `φ⋆(η) = μ_x + L⋆(η - μ_y)`; "unique minimizer among linear
estimators": a linear estimator `η ↦ Lη + d` with the same mean-square error is `φ⋆` (as a
function). -/
private theorem minVarianceLinearEstimator_spec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    let e : Ω → Fin n → ℝ := fun ω => φs (y ω) - x ω
    -- (i)
    (meanVec e = 0 ∧ covMat e = Λ ∧ Λ.PosSemidef ∧ (covMat x - Λ).PosSemidef) ∧
    -- (ii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      (covMat (fun ω => L *ᵥ y ω + d - x ω) - Λ).PosSemidef ∧
      (covMat (fun ω => L *ᵥ y ω + d - x ω) = Λ ↔ L = Ls)) ∧
    -- (iii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      mse φs x y ≤ mse (fun η => L *ᵥ η + d) x y ∧
      (mse (fun η => L *ᵥ η + d) x y = mse φs x y → (fun η => L *ᵥ η + d) = φs)) ∧
    mse φs x y = trace Λ := by
  intro Ls Λ φs e
  set d0 := meanVec x - Ls *ᵥ meanVec y with hd0
  have hφ : φs = fun η => Ls *ᵥ η + d0 := by
    funext η; simp only [φs, d0, mulVec_sub]; abel
  have he : e = fun ω => Ls *ᵥ y ω + d0 - x ω := by
    funext ω; simp only [e, hφ]
  have hcov : ∀ L d, covMat (fun ω => L *ᵥ y ω + d - x ω) =
      (L - Ls) * covMat y * (L - Ls)ᵀ + Λ := fun L d =>
    (affineEstimator_errorCov x y _hx _hy _hSy L d).2
  have hm0 : Ls *ᵥ meanVec y + d0 - meanVec x = 0 := by simp only [d0]; abel
  have hΛ : covMat e = Λ := by rw [he, hcov, sub_self]; simp
  have hmse : ∀ L d, mse (fun η => L *ᵥ η + d) x y =
      trace ((L - Ls) * covMat y * (L - Ls)ᵀ) + trace Λ +
        (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) := by
    intro L d; rw [mse_affine_eq _hx _hy, hcov, trace_add]
  have hmseφ : mse φs x y = trace Λ := by
    rw [hφ, hmse, hm0, sub_self]; simp
  refine ⟨⟨?_, hΛ, ?_, ?_⟩, fun L d => ⟨?_, ?_⟩, fun L d => ⟨?_, ?_⟩, hmseφ⟩
  · rw [he, (covMat_affine_sub _hx _hy Ls d0).2.1, hm0]
  · rw [← hΛ]; exact covMat_posSemidef (he ▸ (covMat_affine_sub _hx _hy Ls d0).1)
  · have : covMat x - Λ = crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ := by
      simp only [Λ, sub_sub_cancel]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSy.inv.posSemidef.mul_mul_conjTranspose_same (crossCovMat x y)
  · rw [hcov, add_sub_cancel_right]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSy.posSemidef.mul_mul_conjTranspose_same (L - Ls)
  · rw [hcov]
    constructor
    · intro h
      have h0 : (L - Ls) * covMat y * (L - Ls)ᵀ = 0 := add_eq_right.mp h
      have := eq_zero_of_trace_mul_mul_transpose _hSy (by rw [h0, trace_zero])
      exact sub_eq_zero.mp this
    · intro h; rw [h, sub_self]; simp
  · rw [hmseφ, hmse, add_assoc]
    have h1 := trace_mul_mul_transpose_nonneg _hSy.posSemidef (L - Ls)
    have h2 := dotProduct_self_nonneg' (L *ᵥ meanVec y + d - meanVec x)
    linarith
  · intro h
    rw [hmseφ, hmse] at h
    have h1 := trace_mul_mul_transpose_nonneg _hSy.posSemidef (L - Ls)
    have h2 := dotProduct_self_nonneg' (L *ᵥ meanVec y + d - meanVec x)
    have ht : trace ((L - Ls) * covMat y * (L - Ls)ᵀ) = 0 := by linarith
    have hd : (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) = 0 := by
      linarith
    have hL : L = Ls := sub_eq_zero.mp (eq_zero_of_trace_mul_mul_transpose _hSy ht)
    have hdd : d = d0 := by
      have := dotProduct_self_eq_zero.mp hd
      rw [hL] at this
      simp only [d0]
      rw [← sub_eq_zero, ← this]; abel
    rw [hφ, hL, hdd]

/-- `l24:pro:orthogonality` The estimator `x̂` of `l24:thm:mvle` is the unique unbiased linear
estimator whose error is uncorrelated with the measurement: `E[(x̂ - x)(y - μ_y)ᵀ] = 0`.
DECISION: hypotheses of `l24:thm:mvle`; uniqueness: an unbiased linear estimator `η ↦ Lη + d` with
`E[(Ly + d - x)(y - μ_y)ᵀ] = 0` is `φ⋆` (as a function). -/
private theorem linearEstimator_orthogonality [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    meanVec (fun ω => φs (y ω) - x ω) = 0 ∧
    Matrix.of (fun i j => ∫ ω, (φs (y ω) - x ω) i * (y ω j - meanVec y j)) = 0 ∧
    ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) = 0 →
      (fun η => L *ᵥ η + d) = φs := by
  intro Ls φs
  set d0 := meanVec x - Ls *ᵥ meanVec y with hd0
  have hφ : φs = fun η => Ls *ᵥ η + d0 := by
    funext η; simp only [φs, d0, mulVec_sub]; abel
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp _hSy.isUnit
  have hof : ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) =
        L * covMat y - crossCovMat x y := by
    intro L d h
    rw [← crossCovMat_affine_sub_left _hx _hy L d]
    ext i j
    simp only [crossCovMat, of_apply, h, Pi.zero_apply, sub_zero]
  have hm : ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = L *ᵥ meanVec y + d - meanVec x :=
    fun L d => (covMat_affine_sub _hx _hy L d).2.1
  have hm0 : meanVec (fun ω => φs (y ω) - x ω) = 0 := by
    simp only [hφ]; rw [hm]; simp only [d0]; abel
  have hfe : (fun ω => φs (y ω) - x ω) = fun ω => Ls *ᵥ y ω + d0 - x ω := by
    funext ω; simp only [hφ]
  refine ⟨hm0, ?_, fun L d h1 h2 => ?_⟩
  · have := hof Ls d0 (hfe ▸ hm0)
    simp only [hφ]
    rw [this]
    simp only [Ls, nonsing_inv_mul_cancel_right _ _ hu, sub_self]
  · rw [hof L d h1, sub_eq_zero] at h2
    have hL : L = Ls := by
      simp only [Ls, ← h2, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    have hdd : d = d0 := by
      rw [hm, hL] at h1
      simp only [d0]
      rw [← sub_eq_zero, ← h1]; abel
    rw [hφ, hL, hdd]

/-- `l24:thm:linmeas` For `x`, `v`, `y = Cx + v` as in `l24:pro:linmeas` with `CΣ_xCᵀ + Σ_v > 0`,
the minimum-variance linear estimator of `x` from `y` is `x̂ = μ_x + L(y - Cμ_x - v̄)`,
`L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, with error covariance
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x ≤ Σ_x`.
DECISION: "is the minimum-variance linear estimator" is: `L` and `Λ` are the `L⋆` and `Λ` of
`l24:thm:mvle` for this pair, and `x̂(y)` is its estimate; the error covariance is stated directly.
"Which holds whenever `Σ_v > 0`" is `linmeas_posDef`. -/
private theorem linearMeasurement_estimator [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω →
    Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ)
    (_hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    let L := covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹
    let Λ := covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x
    let xh : Ω → Fin n → ℝ := fun ω => meanVec x + L *ᵥ (y ω - C *ᵥ meanVec x - meanVec v)
    crossCovMat x y * (covMat y)⁻¹ = L ∧
    covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = Λ ∧
    (∀ ω, meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) = xh ω) ∧
    covMat (fun ω => xh ω - x ω) = Λ ∧ (covMat x - Λ).PosSemidef := by
  intro y L Λ xh
  obtain ⟨hmy0, hxy0, hSy0⟩ := linearMeasurement_moments x v _hx _hv _hxv C
  have hmy : meanVec y = C *ᵥ meanVec x + meanVec v := hmy0
  have hxy : crossCovMat x y = covMat x * Cᵀ := hxy0
  have hSy : covMat y = C * covMat x * Cᵀ + covMat v := hSy0
  have hy : HasFiniteSecondMoments y := by
    have h := (_hx.affine C 0).add' _hv
    simpa [y] using h
  have hSxt : (covMat x)ᵀ = covMat x := covMat_transpose x
  have hN := _hpos
  rw [← hSy] at hN
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp hN.isUnit
  have hSit : (covMat y)⁻¹ᵀ = (covMat y)⁻¹ := by rw [transpose_nonsing_inv, covMat_transpose]
  have h1 : crossCovMat x y * (covMat y)⁻¹ = L := by simp only [L, hxy, hSy]
  have h2 : covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = Λ := by
    simp only [Λ, hxy, hSy, transpose_mul, hSxt, transpose_transpose, Matrix.mul_assoc]
  have h3 : ∀ ω, meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) = xh ω := by
    intro ω; simp only [xh, h1, hmy, sub_add_eq_sub_sub]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have e : (fun ω => xh ω - x ω) = fun ω => L *ᵥ y ω + (meanVec x - L *ᵥ meanVec y) - x ω := by
      funext ω; rw [← h3 ω, ← h1, mulVec_sub]; abel
    rw [e, (covMat_affine_sub _hx hy L _).2.2, ← h2, ← h1]
    simp only [transpose_mul, hSit, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
    abel
  · have : covMat x - Λ = (C * covMat x)ᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * (C * covMat x) := by
      simp only [Λ, transpose_mul, hSxt, Matrix.mul_assoc, sub_sub_cancel]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hpos.inv.posSemidef.conjTranspose_mul_mul_same (C * covMat x)

/-- `l24:thm:linmeas` (part: `Σ_v > 0` suffices) `CΣ_xCᵀ + Σ_v > 0` holds whenever `Σ_v > 0`. -/
private theorem linearMeasurement_estimator_posDef [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSv : (covMat v).PosDef) :
    (C * covMat x * Cᵀ + covMat v).PosDef := by
  have h := (covMat_posSemidef _hx).mul_mul_conjTranspose_same C
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact PosDef.posSemidef_add h _hSv

/-- `l24:pro:information` For `Σ_x > 0`, `Σ_v > 0`, the gain and error covariance of
`l24:thm:linmeas` are `L = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹CᵀΣ_v⁻¹` and `Λ = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹`, so
`Λ⁻¹ = Σ_x⁻¹ + CᵀΣ_v⁻¹C` and `L = ΛCᵀΣ_v⁻¹`.
DECISION: a matrix identity, for any `Σ_x = Σ_xᵀ > 0`, `Σ_v = Σ_vᵀ > 0` (the random vectors only
supply these matrices). -/
private theorem linearMeasurement_information_form (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ ∧ Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ ∧
      Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C ∧ L = Λ * Cᵀ * Sv⁻¹ := by
  intro L Λ
  have hCSC : (C * Sx * Cᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSx.posSemidef.mul_mul_conjTranspose_same C
  have hN : (C * Sx * Cᵀ + Sv).PosDef := PosDef.posSemidef_add hCSC _hSv
  have hSxi : Sx⁻¹.PosDef := _hSx.inv
  have hSvi : Sv⁻¹.PosDef := _hSv.inv
  have hCSvC : (Cᵀ * Sv⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSvi.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * Sv⁻¹ * C + Sx⁻¹).PosDef := PosDef.posSemidef_add hCSvC hSxi
  obtain ⟨_⟩ := _hSx.isUnit.nonempty_invertible
  obtain ⟨_⟩ := _hSv.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hN.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  have hΛ : Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ := by
    have hw := add_mul_mul_inv_eq_sub (A := Sx⁻¹) (U := Cᵀ) (C := Sv⁻¹) (V := C)
      (isUnit_nonsing_inv_iff.mpr _hSx.isUnit) (isUnit_nonsing_inv_iff.mpr _hSv.isUnit)
      (by rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm]; exact hN.isUnit)
    rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm Sv] at hw
    rw [add_comm, hw]
  have hΛi : Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C := by
    rw [hΛ, inv_inv_of_invertible, add_comm]
  have hpush : (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * (Sx * Cᵀ) = Cᵀ * Sv⁻¹ * (C * Sx * Cᵀ + Sv) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, inv_mul_of_invertible,
      Matrix.mul_one, inv_mul_cancel_left_of_invertible]
  have hL : L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ := by
    have : Sx * Cᵀ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * (Cᵀ * Sv⁻¹ * (C * Sx * Cᵀ + Sv)) := by
      rw [← hpush, ← Matrix.mul_assoc, inv_mul_of_invertible, Matrix.one_mul]
    simp only [L]
    rw [this, Matrix.mul_assoc, mul_inv_cancel_right_of_invertible]
    simp only [Matrix.mul_assoc]
  refine ⟨hL, hΛ, hΛi, ?_⟩
  rw [hL, hΛ]

/-- Helper (no book label, l24:thm:regls): for symmetric `P`, `uᵀPv = vᵀPu`. -/
lemma dotProduct_mulVec_comm_of_symm (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (u v : Fin m → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

/-- Helper (no book label, l24:thm:regls): expansion of the quadratic form of a symmetric `P`
at a sum. -/
lemma quadForm_add_of_symm (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P) (u v : Fin m → ℝ) :
    (u + v) ⬝ᵥ (P *ᵥ (u + v)) = u ⬝ᵥ (P *ᵥ u) + 2 * (v ⬝ᵥ (P *ᵥ u)) + v ⬝ᵥ (P *ᵥ v) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_comm_of_symm P hP u v]
  ring

/-- Helper (no book label, l24:thm:regls): expansion of the regularized least-squares cost
`(a - Cz)ᵀP(a - Cz) + (z - μ)ᵀQ(z - μ)` at `z + d`. -/
lemma regLSCost_add (C : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (hQ : Qᵀ = Q) (a : Fin m → ℝ) (μ z d : Fin n → ℝ) :
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (a - C *ᵥ z) ⬝ᵥ (P *ᵥ (a - C *ᵥ z)) + (z - μ) ⬝ᵥ (Q *ᵥ (z - μ))
    J (z + d) = J z + 2 * (d ⬝ᵥ (Q *ᵥ (z - μ) - Cᵀ *ᵥ (P *ᵥ (a - C *ᵥ z)))) +
      d ⬝ᵥ ((Cᵀ * P * C + Q) *ᵥ d) := by
  intro J
  simp only [J]
  have h1 : a - C *ᵥ (z + d) = (a - C *ᵥ z) + -(C *ᵥ d) := by rw [mulVec_add]; abel
  have h2 : z + d - μ = (z - μ) + d := by abel
  rw [h1, h2, quadForm_add_of_symm P hP, quadForm_add_of_symm Q hQ]
  simp only [dotProduct_sub, neg_dotProduct, mulVec_neg, dotProduct_neg, add_mulVec,
    dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec _ Cᵀ, vecMul_transpose]
  ring

/-- `l24:thm:regls` For `Σ_x > 0`, `Σ_v > 0`, the estimate `x̂` of `l24:thm:linmeas` is the unique
minimizer over `z ∈ ℝⁿ` of `J(z) = (y - v̄ - Cz)ᵀΣ_v⁻¹(y - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)`, and
the Hessian of `J` is `2Λ⁻¹`.
DECISION: stated for every measured value `η` of `y` and any `μ_x`, `v̄`, `Σ_x`, `Σ_v > 0`; the
Hessian `H` of the quadratic `J` is given by `J(z + h) + J(z - h) - 2J(z) = hᵀHh` for all `z`,
`h`. -/
private theorem regularizedLeastSquares_estimator (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) (μx : Fin n → ℝ)
    (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    (∀ z, J xh ≤ J z) ∧ (∀ z, J z = J xh → z = xh) ∧
      ∀ z h, J (z + h) + J (z - h) - 2 * J z = h ⬝ᵥ ((2 • Λ⁻¹) *ᵥ h) := by
  intro L Λ xh J
  obtain ⟨hL, -, hΛi, -⟩ := linearMeasurement_information_form Sx Sv C _hSx _hSv
  have hSvt : Sv⁻¹ᵀ = Sv⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using _hSv.inv.isHermitian.eq
  have hSxt : Sx⁻¹ᵀ = Sx⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using _hSx.inv.isHermitian.eq
  have hCSvC : (Cᵀ * Sv⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSv.inv.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * Sv⁻¹ * C + Sx⁻¹).PosDef := PosDef.posSemidef_add hCSvC _hSx.inv
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  have hexp : ∀ z d, J (z + d) = J z + 2 * (d ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx) -
      Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)))) + d ⬝ᵥ ((Cᵀ * Sv⁻¹ * C + Sx⁻¹) *ᵥ d) :=
    fun z d => regLSCost_add C Sv⁻¹ Sx⁻¹ hSvt hSxt (η - vbar) μx z d
  have hML : (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * L = Cᵀ * Sv⁻¹ := by
    change (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) = _
    rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
  have hgrad : Sx⁻¹ *ᵥ (xh - μx) - Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ xh)) = 0 := by
    have e1 : xh - μx = L *ᵥ (η - C *ᵥ μx - vbar) := by simp only [xh]; abel
    have e2 : η - vbar - C *ᵥ xh = (η - C *ᵥ μx - vbar) - C *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)) := by
      simp only [xh, mulVec_add]; abel
    rw [e1, e2]
    have key : Cᵀ *ᵥ (Sv⁻¹ *ᵥ (C *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)))) +
        Sx⁻¹ *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)) = Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ μx - vbar)) := by
      have := congrArg (· *ᵥ (η - C *ᵥ μx - vbar)) hML
      simp only [Matrix.add_mul, add_mulVec, ← mulVec_mulVec] at this
      exact this
    generalize L *ᵥ (η - C *ᵥ μx - vbar) = w at key ⊢
    generalize η - C *ᵥ μx - vbar = r at key ⊢
    rw [mulVec_sub, mulVec_sub, ← key]
    abel
  have hmin : ∀ d, J (xh + d) = J xh + d ⬝ᵥ ((Cᵀ * Sv⁻¹ * C + Sx⁻¹) *ᵥ d) := by
    intro d; rw [hexp, hgrad, dotProduct_zero, mul_zero, add_zero]
  refine ⟨fun z => ?_, fun z hz => ?_, fun z h => ?_⟩
  · have h := hmin (z - xh)
    rw [add_sub_cancel] at h
    have := hM.posSemidef.dotProduct_mulVec_nonneg (z - xh)
    simp only [star_trivial] at this
    linarith
  · have h := hmin (z - xh)
    rw [add_sub_cancel, hz] at h
    by_contra hne
    have := hM.dotProduct_mulVec_pos (x := z - xh) (sub_ne_zero.mpr hne)
    simp only [star_trivial] at this
    linarith
  · have h1 := hexp z h
    have h2 := hexp z (-h)
    rw [← sub_eq_add_neg] at h2
    have hΛM : Λ⁻¹ = Cᵀ * Sv⁻¹ * C + Sx⁻¹ := by rw [hΛi, add_comm]
    rw [h1, h2, hΛM, smul_mulVec, dotProduct_smul]
    simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    ring

/-- `l24:cor:ridge` If `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I`, `Σ_v = β²I`, then
`x̂ = (CᵀC + (β/α)²I)⁻¹Cᵀy`, the minimizer of `‖y - Cz‖₂² + (β/α)²‖z‖₂²`.
DECISION: `α, β > 0` (so that the covariances are positive definite); `x̂` is the formula of
`l24:thm:linmeas` at a measured value `η`; "the minimizer" includes uniqueness. -/
private theorem ridge_estimator (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    xh = (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) ∧
      (∀ z, K xh ≤ K z) ∧ ∀ z, K z = K xh → z = xh := by
  intro Sx Sv xh K
  have ha2 : 0 < α ^ 2 := by positivity
  have hb2 : 0 < β ^ 2 := by positivity
  have hscal : ∀ {k : ℕ} (c : ℝ), c ≠ 0 →
      ((c • 1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • 1 := by
    intro k c hc
    apply inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hc, one_smul]
  have hSx : Sx.PosDef := by
    simpa [Sx] using (PosDef.one (n := Fin n) (R := ℝ)).smul ha2
  have hSv : Sv.PosDef := by
    simpa [Sv] using (PosDef.one (n := Fin m) (R := ℝ)).smul hb2
  obtain ⟨hmin, huniq, -⟩ := regularizedLeastSquares_estimator Sx Sv C hSx hSv 0 0 η
  obtain ⟨hL, -, -, -⟩ := linearMeasurement_information_form Sx Sv C hSx hSv
  have hSxi : Sx⁻¹ = (α ^ 2)⁻¹ • 1 := hscal _ ha2.ne'
  have hSvi : Sv⁻¹ = (β ^ 2)⁻¹ • 1 := hscal _ hb2.ne'
  have hKJ : ∀ z, K z = β ^ 2 * ((η - 0 - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - 0 - C *ᵥ z)) +
      (z - 0) ⬝ᵥ (Sx⁻¹ *ᵥ (z - 0))) := by
    intro z
    simp only [K, hSxi, hSvi, sub_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      div_pow]
    field_simp
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · simp only [xh, zero_add, mulVec_zero, sub_zero]
    rw [hL, hSvi, hSxi, mulVec_mulVec]
    congr 1
    have hM : (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
      have h1 : (Cᵀ * C).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
      exact PosDef.posSemidef_add h1 ((PosDef.one).smul (by positivity))
    have e : Cᵀ * ((β ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C +
        (α ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (β ^ 2)⁻¹ • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [smul_add, smul_smul, div_pow]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 2
      field_simp
    have hinv : ((β ^ 2)⁻¹ • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ =
        β ^ 2 • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM.isUnit),
        mul_inv_cancel₀ hb2.ne', one_smul]
    rw [e, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [inv_mul_cancel₀ hb2.ne', one_smul]
  · have := hmin z
    rw [hKJ, hKJ]
    exact mul_le_mul_of_nonneg_left this hb2.le
  · rw [hKJ, hKJ] at hz
    exact huniq z (mul_left_cancel₀ hb2.ne' hz)

/-- `l24:pro:limits` (part: i, uninformative prior) With `v̄ = 0`, `Σ_v > 0`, `C` of full column
rank and `Σ_x = α²Σ₀`, `Σ₀ > 0`: as `α → ∞`, `x̂ → (CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹y` and `Λ → (CᵀΣ_v⁻¹C)⁻¹`; the
limit is the weighted least-squares solution (minimizer of `(y - Cz)ᵀΣ_v⁻¹(y - Cz)`), and for
`Σ_v = β²I` it is the least-squares solution `(CᵀC)⁻¹Cᵀy`.
DECISION: `x̂`, `Λ` are the formulas of `l24:thm:linmeas` at a measured value `η`, for any prior
mean `μ_x`; "the weighted least-squares solution of Exercise l03:prob:wls" is stated as the
minimizer of the weighted residual; `β ≠ 0`. -/
private theorem linearMeasurement_limit_uninformative (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank
    = n)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ) (_hSv : Sv.PosDef)
    (_hS0 : S0.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun α =>
      μx + ((α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun α =>
      α ^ 2 • S0 - (α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹ * C * (α ^ 2 • S0)
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    Tendsto xh atTop (𝓝 zwls) ∧ Tendsto Λ atTop (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) ∧
    (∀ z, (η - C *ᵥ zwls) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) ≤ (η - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ z))) ∧
    ∀ β : ℝ, β ≠ 0 → Sv = β ^ 2 • 1 → zwls = ((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ η := by
  intro xh Λ zwls
  have hnm : n ≤ m := _hC ▸ C.rank_le_height
  have hCCu : IsUnit (Cᵀ * C).det := (left_inverse C hnm _hC).1
  have hinj : Function.Injective C.mulVec := by
    intro u v huv
    have := congrArg (fun w => (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ w)) huv
    simpa [mulVec_mulVec, nonsing_inv_mul _ hCCu] using this
  have hG : (Cᵀ * Sv⁻¹ * C).PosDef := by
    have := _hSv.inv.conjTranspose_mul_mul_same hinj
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hGu : IsUnit (Cᵀ * Sv⁻¹ * C).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  -- the information form for α ≠ 0
  have hform : ∀ α : ℝ, α ≠ 0 →
      xh α = μx + ((Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) ∧
      Λ α = (Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹ := by
    intro α hα
    have ha : 0 < α ^ 2 := by positivity
    have hSx : (α ^ 2 • S0).PosDef := _hS0.smul ha
    obtain ⟨hL, hΛ, -, -⟩ := linearMeasurement_information_form (α ^ 2 • S0) Sv C hSx _hSv
    have hinvS : (α ^ 2 • S0)⁻¹ = (α ^ 2)⁻¹ • S0⁻¹ := by
      obtain ⟨_⟩ := _hS0.isUnit.nonempty_invertible
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, inv_mul_of_invertible, inv_mul_cancel₀ ha.ne', one_smul]
    rw [hinvS] at hL hΛ
    exact ⟨by simp only [xh]; rw [hL], hΛ⟩
  have ht : Tendsto (fun α : ℝ => (α ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hc : Continuous fun t : ℝ => Cᵀ * Sv⁻¹ * C + t • S0⁻¹ :=
    continuous_const.add (continuous_id.smul
    continuous_const)
  have hinvc : ContinuousAt (fun t : ℝ => (Cᵀ * Sv⁻¹ * C + t • S0⁻¹)⁻¹) 0 := by
    refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']; apply continuousAt_inv₀; simpa using hG.det_pos.ne'
  have hlim : Tendsto (fun α : ℝ => (Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹) atTop
      (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) := by
    have := hinvc.tendsto.comp ht
    simp only [zero_smul, add_zero] at this
    exact this
  have hev : ∀ᶠ α : ℝ in atTop, α ≠ 0 := eventually_ne_atTop 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => (X * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) :=
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mulVec
        continuous_const
    have hcont : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
        μx + (X * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) := continuous_const.add h0
    have h1 := (hcont.tendsto _).comp hlim
    have heq : μx + ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) = zwls := by
      simp only [zwls, mulVec_sub, mulVec_mulVec]
      rw [show (Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹ * C = 1 by
        rw [show (Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹ * C = (Cᵀ * Sv⁻¹ * C)⁻¹ * (Cᵀ * Sv⁻¹ * C) by
          simp only [Matrix.mul_assoc], nonsing_inv_mul _ hGu], one_mulVec]
      abel
    rw [heq] at h1
    exact h1.congr' (hev.mono fun α hα => ((hform α hα).1).symm)
  · exact hlim.congr' (hev.mono fun α hα => ((hform α hα).2).symm)
  · intro z
    have hSvt : Sv⁻¹ᵀ = Sv⁻¹ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using _hSv.inv.isHermitian.eq
    have hM : Cᵀ * (Sv⁻¹ * (C * ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹))) = Cᵀ * Sv⁻¹ := by
      rw [show Cᵀ * (Sv⁻¹ * (C * ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹))) =
          (Cᵀ * Sv⁻¹ * C) * (Cᵀ * Sv⁻¹ * C)⁻¹ * (Cᵀ * Sv⁻¹) by simp only [Matrix.mul_assoc],
        mul_nonsing_inv _ hGu, Matrix.one_mul]
    have hgrad : Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) = 0 := by
      simp only [zwls, mulVec_sub, mulVec_mulVec]
      rw [hM, sub_self]
    have e : η - C *ᵥ z = (η - C *ᵥ zwls) + -(C *ᵥ (z - zwls)) := by
      rw [mulVec_sub]; abel
    rw [e, quadForm_add_of_symm _ hSvt]
    have hcross : -(C *ᵥ (z - zwls)) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) = 0 := by
      rw [neg_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hgrad,
        zero_dotProduct, neg_zero]
    have hnn := _hSv.inv.posSemidef.dotProduct_mulVec_nonneg (-(C *ᵥ (z - zwls)))
    simp only [star_trivial] at hnn
    rw [hcross]; linarith
  · intro β hβ hSv
    have hb : 0 < β ^ 2 := by positivity
    have hSvi : Sv⁻¹ = (β ^ 2)⁻¹ • 1 := by
      rw [hSv]; apply inv_eq_left_inv
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hb.ne', one_smul]
    have hGi : (Cᵀ * Sv⁻¹ * C)⁻¹ = β ^ 2 • (Cᵀ * C)⁻¹ := by
      rw [hSvi]
      apply inv_eq_left_inv
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      rw [inv_mul_cancel₀ hb.ne', one_smul, nonsing_inv_mul _ hCCu]
    simp only [zwls]
    rw [hGi, hSvi]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    rw [inv_mul_cancel₀ hb.ne', one_smul]

/-- `l24:pro:limits` (part: ii, noise-free measurement) With `v̄ = 0`, `C` of full row rank,
`Σ_x > 0`, `Σ_v = β²I`: as `β → 0`, `x̂ → μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(y - Cμ_x)` and
`Λ → Σ_x - Σ_xCᵀ(CΣ_xCᵀ)⁻¹CΣ_x`; the limit satisfies `Cx̂ = y` and minimizes
`(z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` among the solutions of `Cz = y`; for `μ_x = 0`, `Σ_x = I` it is the
minimum-norm solution `Cᵀ(CCᵀ)⁻¹y`.
DECISION: `β → 0` from above (`𝓝[>] 0`); formulas of `l24:thm:linmeas` at a measured value `η`; the
minimum-norm solution of `l03:thm:minnorm` is `Cᵀ(CCᵀ)⁻¹η`. -/
private theorem linearMeasurement_limit_noiseFree (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = m)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun β =>
      μx + (Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun β =>
      Sx - Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * C * Sx
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    Tendsto xh (𝓝[>] 0) (𝓝 zs) ∧
    Tendsto Λ (𝓝[>] 0) (𝓝 (Sx - Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹ * C * Sx)) ∧
    C *ᵥ zs = η ∧
    (∀ z, C *ᵥ z = η → (zs - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) ≤ (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))) ∧
    (μx = 0 → Sx = 1 → zs = (Cᵀ * (C * Cᵀ)⁻¹) *ᵥ η) := by
  intro xh Λ zs
  have hmn : m ≤ n := _hC ▸ C.rank_le_width
  have hCCu : IsUnit (C * Cᵀ).det := (right_inverse C hmn _hC).1
  have hinj : Function.Injective Cᵀ.mulVec := by
    intro u v huv
    have := congrArg (fun w => (C * Cᵀ)⁻¹ *ᵥ (C *ᵥ w)) huv
    simpa [mulVec_mulVec, nonsing_inv_mul _ hCCu] using this
  have hG : (C * Sx * Cᵀ).PosDef := by
    have := _hSx.conjTranspose_mul_mul_same hinj
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hGd : (C * Sx * Cᵀ).det ≠ 0 := hG.det_pos.ne'
  -- continuity of β ↦ (CΣCᵀ + β²I)⁻¹ at 0
  have hc : Continuous fun β : ℝ => C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    continuous_const.add ((continuous_pow 2).smul continuous_const)
  have hinvc : ContinuousAt (fun β : ℝ => (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹)
      0 := by
    refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']; apply continuousAt_inv₀; simpa using hGd
  have hlim : Tendsto (fun β : ℝ => (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 (C * Sx * Cᵀ)⁻¹) := by
    have := hinvc.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hGu : IsUnit (C * Sx * Cᵀ).det := isUnit_iff_ne_zero.mpr hGd
  have hCzs : C *ᵥ zs = η := by
    simp only [zs, mulVec_add, mulVec_mulVec]
    rw [show C * (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) = 1 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu], one_mulVec]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous fun X : Matrix (Fin m) (Fin m) ℝ =>
        μx + (Sx * Cᵀ * X) *ᵥ (η - C *ᵥ μx) :=
      continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mulVec
        continuous_const)
    exact (hcont.tendsto _).comp hlim
  · have h1 : Continuous fun X : Matrix (Fin m) (Fin m) ℝ => Sx * Cᵀ * X * C * Sx :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
        continuous_const
    have hcont : Continuous fun X : Matrix (Fin m) (Fin m) ℝ => Sx - Sx * Cᵀ * X * C * Sx :=
      continuous_const.sub h1
    exact (hcont.tendsto _).comp hlim
  · exact hCzs
  · intro z hz
    have hSxt : Sx⁻¹ᵀ = Sx⁻¹ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using _hSx.inv.isHermitian.eq
    have hd : C *ᵥ (z - zs) = 0 := by
      rw [mulVec_sub, hz, hCzs, sub_self]
    have e : z - μx = (zs - μx) + (z - zs) := by abel
    rw [e, quadForm_add_of_symm _ hSxt]
    have hcross : (z - zs) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) = 0 := by
      have : zs - μx = (Sx * Cᵀ) *ᵥ ((C * Sx * Cᵀ)⁻¹ *ᵥ (η - C *ᵥ μx)) := by
        simp [zs, mulVec_mulVec, Matrix.mul_assoc]
      obtain ⟨_⟩ := _hSx.isUnit.nonempty_invertible
      rw [this, mulVec_mulVec, ← Matrix.mul_assoc, inv_mul_of_invertible, Matrix.one_mul,
        dotProduct_mulVec, vecMul_transpose, hd, zero_dotProduct]
    have hnn := _hSx.inv.posSemidef.dotProduct_mulVec_nonneg (z - zs)
    simp only [star_trivial] at hnn
    rw [hcross]; linarith
  · rintro rfl rfl
    simp [zs]

/-- `l24:def:mmse` For `x`, `y` with finite second moments, an MMSE estimator of `x` from `y` is a
function `φ⋆ : ℝᵐ → ℝⁿ` minimizing `J(φ) = E[‖φ(y) - x‖₂²]` over all `φ` for which the expectation
is finite.
DECISION: the `IsMMSEEstimator`: `φ` ranges over Borel measurable functions with integrable
squared error (so that `φ(y)` is a random vector and `J(φ)` is finite), and `φ⋆` is one of them. -/
private theorem isMMSEEstimator_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φs : (Fin m → ℝ) → Fin n → ℝ) :
    IsMMSEEstimator φs x y ↔ Measurable φs ∧
      Integrable (fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω)) ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y := by
  exact Iff.rfl

/-- Helper (no book label, l24:thm:condmean): `∫ f (g - E[g | m]) = 0` for `m`-measurable
`f ∈ L²` and `g ∈ L²`. -/
lemma integral_mul_sub_condExp_eq_zero [IsProbabilityMeasure (volume : Measure Ω)]
    {mΩ : MeasurableSpace Ω} (hm : mΩ ≤ ‹MeasureSpace Ω›.toMeasurableSpace)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[mΩ] f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    ∫ ω, f ω * (g ω - (condExp mΩ volume g) ω) = 0 := by
  have hce2 : MemLp (condExp mΩ volume g) 2 := hg2.condExp one_le_two
  have hfg : Integrable (f * g) := hf2.integrable_mul hg2
  have hfc : Integrable (fun ω => f ω * (condExp mΩ volume g) ω) := hf2.integrable_mul hce2
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfg (hg2.integrable one_le_two)
  have h1 : ∫ ω, f ω * (condExp mΩ volume g) ω = ∫ ω, f ω * g ω :=
    calc ∫ ω, f ω * (condExp mΩ volume g) ω = ∫ ω, (f * condExp mΩ volume g) ω := rfl
      _ = ∫ ω, (condExp mΩ volume (f * g)) ω := (integral_congr_ae hpull).symm
      _ = ∫ ω, (f * g) ω := integral_condExp hm
      _ = ∫ ω, f ω * g ω := rfl
  have hfg' : Integrable (fun ω => f ω * g ω) := hfg
  simp_rw [mul_sub]
  rw [integral_sub hfg' hfc, h1, sub_self]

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

/-- Helper (no book label, l24:cor:gaussmmse): `𝒩(μ, Σ)` (`Σ > 0`) has mean `μ` and
covariance `Σ`. -/
lemma gaussianMeasure_moments (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    (∀ i, ∫ v, v i ∂(gaussianMeasure μ S) = μ i) ∧
      ∀ i j, ∫ v, (v i - μ i) * (v j - μ j) ∂(gaussianMeasure μ S) = S i j := by
  rw [← gaussianMeasurePSD_eq_gaussianMeasure μ S hS, gaussianMeasurePSD]
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    WithLp.measurable_ofLp _ _
  have hev : ∀ i, Measurable fun x : EuclideanSpace ℝ (Fin n) => x i :=
    fun i => (measurable_pi_apply i).comp hm
  have hmean : ∀ i, ∫ w, w i ∂(multivariateGaussian (WithLp.toLp 2 μ) S) = μ i := by
    intro i
    have h := (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ)
      hS.posSemidef (i := i)).map_eq
    calc ∫ w, w i ∂(multivariateGaussian (WithLp.toLp 2 μ) S)
        = ∫ t, t ∂((multivariateGaussian (WithLp.toLp 2 μ) S).map fun x => x i) :=
          (integral_map (hev i).aemeasurable aestronglyMeasurable_id).symm
      _ = μ i := by rw [h, integral_id_gaussianReal]
  have hcov : ∀ i j,
      ∫ w, (w i - μ i) * (w j - μ j) ∂(multivariateGaussian (WithLp.toLp 2 μ) S) = S i j := by
    intro i j
    have h := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS.posSemidef i j
    rw [covariance] at h
    simpa only [hmean] using h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [integral_map hm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hmean i
  · have hf : Measurable fun v : Fin n → ℝ => (v i - μ i) * (v j - μ j) :=
      ((measurable_pi_apply i).sub_const _).mul ((measurable_pi_apply j).sub_const _)
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact hcov i j

/-- `l24:cor:gaussmmse` Under the hypotheses of `l24:thm:conditioning`, the MMSE estimator is the
minimum-variance linear estimator, `E[x | y] = x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)`; no estimator has
smaller mean-square error than `Tr Λ`; the error `x - x̂` is `𝒩(0, Λ)` and independent of `y`; the
conditional covariance of `x` given `y` is `Λ` whatever the value of `y`.
DECISION: `E[x | y]` is `condExp` given `σ(y)`, equal a.s.; "no estimator of any kind" ranges over
Borel `φ` with finite `J(φ)`; the conditional mean and covariance are those of
`condDistrib x y volume η`, for almost every `η`. -/
private theorem gaussian_mmse_affine [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh ∧
    IsMMSEEstimator φs x y ∧ mse φs x y = trace Λ ∧
    (∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → trace Λ ≤ mse φ x y) ∧
    IsGaussianVec (fun ω => x ω - xh ω) 0 Λ ∧ IndepFun (fun ω => x ω - xh ω) y ∧
    ∀ᵐ η ∂(volume.map y),
      (∀ i, ∫ v, v i ∂(condDistrib x y volume η) = φs η i) ∧
      ∀ i j, ∫ v, (v i - φs η i) * (v j - φs η j) ∂(condDistrib x y volume η) = Λ i j := by
  intro Λ φs xh
  obtain ⟨hΛt, hΛ, hxm, hym, hfx, hfe, hind, hlawe, hmeane, hcove, hcd⟩ :=
    gaussian_conditioning_aux x y μx μy Sx Sxy Sy _hxy
  obtain ⟨-, hfy, -⟩ := isGaussianVec_sum_moments x y μx μy Sx Sxy Sxyᵀ Sy _hxy
  set e : Ω → Fin n → ℝ := fun ω => x ω - xh ω with he
  have hφm : Measurable φs := measurable_const.add
    ((Matrix.mulVecLin (Sxy * Sy⁻¹)).continuous_of_finiteDimensional.measurable.comp
      (measurable_id.sub_const _))
  have hem : Measurable e := hxm.sub (hφm.comp hym)
  have hyc : Measurable[MeasurableSpace.comap y inferInstance] y := Measurable.of_comap_le le_rfl
  have hle : MeasurableSpace.comap y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hym.comap_le
  have hie : Integrable e := integrable_pi_iff.mpr fun i => hfe.integrable i
  have hixh : Integrable xh := integrable_pi_iff.mpr fun i => by
    have : (fun ω => xh ω i) = fun ω => x ω i - e ω i := by funext ω; simp [e]
    rw [this]; exact (hfx.integrable i).sub (hfe.integrable i)
  -- (1) E[x | y] = x̂
  have hce : condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh := by
    have hx_eq : x = xh + e := by funext ω; simp [e]
    have h1 : condExp (MeasurableSpace.comap y inferInstance) volume xh = xh :=
      condExp_of_stronglyMeasurable hle (hφm.comp hyc).stronglyMeasurable hixh
    have h2 : condExp (MeasurableSpace.comap y inferInstance) volume e =ᵐ[volume] fun _ => 0 := by
      refine (condExp_indep_eq hem.comap_le hle
        (Measurable.of_comap_le le_rfl).stronglyMeasurable
        ((IndepFun_iff_Indep _ _ _).mp hind)).trans
        (Filter.Eventually.of_forall fun _ => ?_)
      funext i
      change (∫ ω, e ω) i = 0
      rw [eval_integral (fun i => hfe.integrable i)]
      exact congrFun hmeane i
    rw [hx_eq]
    filter_upwards [condExp_add hixh hie (MeasurableSpace.comap y inferInstance), h2] with ω h h'
    rw [h, Pi.add_apply, h1, h', add_zero]
  -- (2)-(4) MMSE and its error
  obtain ⟨φ0, hφ0m, hφ0ae, hφ0, -⟩ := condExp_isMMSEEstimator x y hfx hfy hxm hym
  have hφae : (fun ω => φ0 (y ω)) =ᵐ[volume] xh := hφ0ae.trans hce
  have hsq : ∀ ω, (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω) = e ω ⬝ᵥ e ω := by
    intro ω
    rw [show φs (y ω) - x ω = -e ω by simp [e, xh], neg_dotProduct_neg]
  have hcongr : (fun ω => (φ0 (y ω) - x ω) ⬝ᵥ (φ0 (y ω) - x ω)) =ᵐ[volume]
      fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω) := by
    filter_upwards [hφae] with ω h
    rw [h]
  have hmse0 : mse φ0 x y = mse φs x y := integral_congr_ae hcongr
  have hmmse : IsMMSEEstimator φs x y := by
    refine ⟨hφm, hφ0.2.1.congr hcongr, fun ψ hψ hψi => ?_⟩
    rw [← hmse0]; exact hφ0.2.2 ψ hψ hψi
  have htr : mse φs x y = trace Λ := by
    rw [mse]
    simp only [hsq]
    simp only [dotProduct]
    rw [MeasureTheory.integral_finsetSum (f := fun i ω => e ω i * e ω i) Finset.univ
      fun i _ => (hfe i).integrable_mul (hfe i)]
    have hΛe : trace Λ = trace (covMat e) := by rw [hcove]
    rw [hΛe, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [covMat, hmeane, e]
  refine ⟨hce, hmmse, htr, fun φ hφ hφi => htr ▸ hmmse.2.2 φ hφ hφi, ⟨hΛt, hΛ, hem, hlawe⟩,
    hind, ?_⟩
  filter_upwards [hcd] with η hη
  rw [hη]
  exact gaussianMeasure_moments _ Λ hΛ

/-- Helper (no book label, l24:thm:sequential): one linear measurement update in information form:
for `P > 0`, `V > 0`, `Λ' = P - LCP` with `L = PCᵀ(CPCᵀ + V)⁻¹` is positive definite,
`Λ'⁻¹ = P⁻¹ + CᵀV⁻¹C`, and `Λ'⁻¹x' = P⁻¹μ + CᵀV⁻¹η` for `x' = μ + L(η - Cμ)`. -/
lemma measurementUpdate_information_form {k : Type*} [Fintype k] [DecidableEq k]
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (C : Matrix k (Fin n) ℝ) (V : Matrix k k ℝ) (hV : V.PosDef)
    (μ : Fin n → ℝ) (η : k → ℝ) :
    let L := P * Cᵀ * (C * P * Cᵀ + V)⁻¹
    (P - L * C * P).PosDef ∧ (P - L * C * P)⁻¹ = P⁻¹ + Cᵀ * V⁻¹ * C ∧
      (P - L * C * P)⁻¹ *ᵥ (μ + L *ᵥ (η - C *ᵥ μ)) = P⁻¹ *ᵥ μ + (Cᵀ * V⁻¹) *ᵥ η := by
  intro L
  have hCVC : (Cᵀ * V⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hV.inv.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * V⁻¹ * C + P⁻¹).PosDef := PosDef.posSemidef_add hCVC hP.inv
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hP.isUnit.nonempty_invertible
  have hN : (C * P * Cᵀ + V).PosDef := by
    have : (C * P * Cᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hP.posSemidef.mul_mul_conjTranspose_same C
    exact PosDef.posSemidef_add this hV
  obtain ⟨_⟩ := hN.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hV.isUnit.nonempty_invertible
  -- information form (general index type)
  have hpush : (Cᵀ * V⁻¹ * C + P⁻¹) * (P * Cᵀ) = Cᵀ * V⁻¹ * (C * P * Cᵀ + V) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, inv_mul_of_invertible,
      Matrix.mul_one, inv_mul_cancel_left_of_invertible]
  have hML : (Cᵀ * V⁻¹ * C + P⁻¹) * L = Cᵀ * V⁻¹ := by
    change _ * (P * Cᵀ * (C * P * Cᵀ + V)⁻¹) = _
    rw [← Matrix.mul_assoc, hpush, Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]
  have hΛ : P - L * C * P = (Cᵀ * V⁻¹ * C + P⁻¹)⁻¹ := by
    have hw := add_mul_mul_inv_eq_sub (A := P⁻¹) (U := Cᵀ) (C := V⁻¹) (V := C)
      (isUnit_nonsing_inv_iff.mpr hP.isUnit) (isUnit_nonsing_inv_iff.mpr hV.isUnit)
      (by rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm]; exact hN.isUnit)
    rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm V] at hw
    rw [add_comm, hw]
  have hΛi : (P - L * C * P)⁻¹ = Cᵀ * V⁻¹ * C + P⁻¹ := by rw [hΛ, inv_inv_of_invertible]
  refine ⟨hΛ ▸ hM.inv, by rw [hΛi, add_comm], ?_⟩
  rw [hΛi, mulVec_add, mulVec_mulVec, hML, mulVec_sub, add_mulVec,
    mulVec_mulVec (M := Cᵀ * V⁻¹) (N := C)]
  abel

/-- Helper (no book label, l24:thm:sequential): `diag(V₁, V₂) > 0` for `V₁, V₂ > 0`. -/
lemma posDef_fromBlocks_zero {m₁ m₂ : ℕ} (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) :
    (fromBlocks V₁ 0 0 V₂).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact IsHermitian.fromBlocks h₁.isHermitian (by simp) h₂.isHermitian
  · rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, star_trivial]
    rw [Sum.elim_comp_inl_inr, dotProduct]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have a := h₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have b := h₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial, dotProduct] at a b
    by_cases h : x ∘ Sum.inl = 0
    · have hr : x ∘ Sum.inr ≠ 0 := by
        intro hr; apply hx; funext i; rcases i with i | i
        · exact congrFun h i
        · exact congrFun hr i
      have := h₂.dotProduct_mulVec_pos hr
      simp only [star_trivial, dotProduct] at this
      simp only [Function.comp] at this a
      linarith
    · have := h₁.dotProduct_mulVec_pos h
      simp only [star_trivial, dotProduct] at this
      simp only [Function.comp] at this b
      linarith

/-- Helper (no book label, l24:thm:sequential): `diag(V₁, V₂)⁻¹ = diag(V₁⁻¹, V₂⁻¹)` for
`V₁, V₂ > 0`. -/
lemma inv_fromBlocks_zero_diag {m₁ m₂ : ℕ} (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) :
    (fromBlocks V₁ 0 0 V₂)⁻¹ = fromBlocks V₁⁻¹ 0 0 V₂⁻¹ := by
  obtain ⟨_⟩ := h₁.isUnit.nonempty_invertible
  obtain ⟨_⟩ := h₂.isUnit.nonempty_invertible
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp [inv_mul_of_invertible, fromBlocks_one]

/-- Helper (no book label, l24:thm:sequential): positive definite matrices with equal inverses
are equal. -/
lemma eq_of_nonsing_inv_eq {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A⁻¹ = B⁻¹) : A = B := by
  rw [← nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), h,
    nonsing_inv_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit)]

/-- `l24:thm:sequential` (part: two measurements) For `y₁ = C₁x + v₁`, `y₂ = C₂x + v₂` (`x`, `v₁`,
`v₂` pairwise uncorrelated, `vᵢ` of mean zero and covariance `Vᵢ > 0`, prior `(μ_x, Σ_x)`,
`Σ_x > 0`), the recursion `x̂₀ = μ_x`, `Λ₀ = Σ_x`, `Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`,
`x̂ᵢ = x̂ᵢ₋₁ + Lᵢ(yᵢ - Cᵢx̂ᵢ₋₁)`, `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁ = (Λᵢ₋₁⁻¹ + CᵢᵀVᵢ⁻¹Cᵢ)⁻¹` gives the
minimum-variance linear estimate `x̂₂` of `x` from `y = (y₁, y₂)` and its error covariance `Λ₂`.
DECISION: stated for measured values `η₁`, `η₂` and the matrices only: the batch estimate and
covariance are the formulas of `l24:thm:linmeas` with `C = [C₁; C₂]` and `Σ_v = diag(V₁, V₂)` (the
covariance of the stacked noise; `v̄ = 0`); `Σ_x`, `Vᵢ` symmetric positive definite. -/
private theorem sequential_estimator {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef)
    (μx : Fin n → ℝ)
    (C₁ : Matrix (Fin m₁) (Fin n) ℝ) (C₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (_hV₁ : V₁.PosDef)
    (_hV₂ : V₂.PosDef) (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) :
    let L₁ := Sx * C₁ᵀ * (C₁ * Sx * C₁ᵀ + V₁)⁻¹
    let x₁ := μx + L₁ *ᵥ (η₁ - C₁ *ᵥ μx)
    let Λ₁ := Sx - L₁ * C₁ * Sx
    let L₂ := Λ₁ * C₂ᵀ * (C₂ * Λ₁ * C₂ᵀ + V₂)⁻¹
    let x₂ := x₁ + L₂ *ᵥ (η₂ - C₂ *ᵥ x₁)
    let Λ₂ := Λ₁ - L₂ * C₂ * Λ₁
    let C : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.fromRows C₁ C₂
    let Sv : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks V₁ 0 0 V₂
    Λ₁ = (Sx⁻¹ + C₁ᵀ * V₁⁻¹ * C₁)⁻¹ ∧ Λ₂ = (Λ₁⁻¹ + C₂ᵀ * V₂⁻¹ * C₂)⁻¹ ∧
    x₂ = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx) ∧
    Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx := by
  intro L₁ x₁ Λ₁ L₂ x₂ Λ₂ C Sv
  have hSv : Sv.PosDef := posDef_fromBlocks_zero V₁ V₂ _hV₁ _hV₂
  obtain ⟨h1pd, h1i, h1x⟩ := measurementUpdate_information_form Sx _hSx C₁ V₁ _hV₁ μx η₁
  obtain ⟨h2pd, h2i, h2x⟩ := measurementUpdate_information_form Λ₁ h1pd C₂ V₂ _hV₂ x₁ η₂
  obtain ⟨hBpd, hBi, hBx⟩ := measurementUpdate_information_form Sx _hSx C Sv hSv μx (Sum.elim η₁ η₂)
  have hSvi : Sv⁻¹ = fromBlocks V₁⁻¹ 0 0 V₂⁻¹ := inv_fromBlocks_zero_diag V₁ V₂ _hV₁ _hV₂
  have hCC : Cᵀ * Sv⁻¹ * C = C₁ᵀ * V₁⁻¹ * C₁ + C₂ᵀ * V₂⁻¹ * C₂ := by
    simp only [C, hSvi, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have hCη : (Cᵀ * Sv⁻¹) *ᵥ Sum.elim η₁ η₂ = (C₁ᵀ * V₁⁻¹) *ᵥ η₁ + (C₂ᵀ * V₂⁻¹) *ᵥ η₂ := by
    simp only [C, hSvi, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mulVec_sumElim]
    simp
  have hinv2 : Λ₂⁻¹ = (Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx)⁻¹ := by
    rw [h2i, h1i, hBi, hCC, add_assoc]
  have hΛ₂ : Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
    eq_of_nonsing_inv_eq h2pd hBpd hinv2
  refine ⟨?_, ?_, ?_, hΛ₂⟩
  · rw [← h1i, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h1pd.isUnit)]
  · rw [← h2i, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h2pd.isUnit)]
  · have hd := (isUnit_iff_isUnit_det _).mp h2pd.isUnit
    have key : Λ₂⁻¹ *ᵥ x₂ =
        Λ₂⁻¹ *ᵥ (μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx)) := by
      rw [h2x, h1x, hinv2, hBx, hCη, add_assoc]
    have := congrArg (fun v => Λ₂ *ᵥ v) key
    have hd' : IsUnit (Λ₂).det := hd
    simp only [mulVec_mulVec] at this
    rwa [mul_nonsing_inv Λ₂ hd', one_mulVec, one_mulVec] at this

/-- Helper (no book label, l24:thm:sequential): for the stacked `C = [C₁; …; C_N]`,
`Cᵀ diag(W₁, …, W_N) C = ∑ᵢ CᵢᵀWᵢCᵢ`. -/
lemma sigma_transpose_blockDiag_mul {N : ℕ} {mi : Fin N → ℕ}
    (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ) (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let B : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Wi
    Cᵀ * B * C = ∑ i, (Ci i)ᵀ * Wi i * Ci i := by
  intro C B
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp_rw [Matrix.mul_apply]
  simp only [C, B, transpose_apply, of_apply, Fintype.sum_sigma, blockDiagonal'_apply]
  simp only [mul_dite, mul_zero, Finset.sum_dite_irrel, Finset.sum_const_zero,
    Finset.sum_dite_eq', Finset.mem_univ, ite_true, cast_eq]

/-- Helper (no book label, l24:thm:sequential): for the stacked `C` and `η`,
`Cᵀ diag(W₁, …, W_N) η = ∑ᵢ CᵢᵀWᵢηᵢ`. -/
lemma sigma_transpose_blockDiag_mulVec {N : ℕ} {mi : Fin N → ℕ}
    (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ) (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ)
    (ηi : ∀ i, Fin (mi i) → ℝ) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let B : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Wi
    (Cᵀ * B) *ᵥ (fun p => ηi p.1 p.2) = ∑ i, ((Ci i)ᵀ * Wi i) *ᵥ ηi i := by
  intro C B
  ext a
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct]
  simp_rw [Matrix.mul_apply]
  simp only [C, B, transpose_apply, of_apply, Fintype.sum_sigma, blockDiagonal'_apply]
  simp only [mul_dite, mul_zero, Finset.sum_dite_irrel, Finset.sum_const_zero,
    Finset.sum_dite_eq', Finset.mem_univ, ite_true, cast_eq]

/-- Helper (no book label, l24:thm:sequential): the `(i, j)` entry of `diag(W₁, …, W_N) x`. -/
lemma blockDiag_mulVec_apply {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (x : (Σ i, Fin (mi i)) → ℝ) (i : Fin N)
    (j : Fin (mi i)) :
    ((blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ) *ᵥ x) ⟨i, j⟩ =
      (Wi i *ᵥ fun k => x ⟨i, k⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hb]
  · simp

/-- Helper (no book label, l24:thm:sequential): `xᵀ diag(W₁, …, W_N) x = ∑ᵢ xᵢᵀWᵢxᵢ`. -/
lemma blockDiag_dotProduct {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (x : (Σ i, Fin (mi i)) → ℝ) :
    x ⬝ᵥ ((blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ) *ᵥ x) =
      ∑ i, (fun j => x ⟨i, j⟩) ⬝ᵥ (Wi i *ᵥ fun j => x ⟨i, j⟩) := by
  rw [dotProduct, Fintype.sum_sigma]
  simp only [blockDiag_mulVec_apply, dotProduct]

/-- Helper (no book label, l24:thm:sequential): `diag(W₁, …, W_N) > 0` when every `Wᵢ > 0`. -/
lemma posDef_blockDiagonal' {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (h : ∀ i, (Wi i).PosDef) :
    (blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, blockDiagonal'_conjTranspose]
    congr 1; funext i; exact (h i).isHermitian.eq
  · simp only [star_trivial]
    rw [blockDiag_dotProduct]
    obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    have hi : (fun j => x ⟨p.1, j⟩) ≠ 0 := fun h0 => hp (congrFun h0 p.2)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨p.1, Finset.mem_univ _, ?_⟩
    · have := (h i).posSemidef.dotProduct_mulVec_nonneg (fun j => x ⟨i, j⟩)
      simpa using this
    · have := (h p.1).dotProduct_mulVec_pos hi
      simpa using this

/-- Helper (no book label, l24:thm:sequential): `diag(W₁, …, W_N)⁻¹ = diag(W₁⁻¹, …, W_N⁻¹)` when
every `Wᵢ > 0`. -/
lemma inv_blockDiagonal' {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (h : ∀ i, (Wi i).PosDef) :
    (blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ)⁻¹ =
      blockDiagonal' fun i => (Wi i)⁻¹ := by
  apply inv_eq_left_inv
  rw [← blockDiagonal'_mul]
  have : (fun i => (Wi i)⁻¹ * Wi i) = fun _ => 1 := by
    funext i; exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h i).isUnit)
  rw [this]; exact blockDiagonal'_one

/-- Helper (no book label, l24:thm:sequential): the sum over the first `k + 1` measurements of
the order `σ` is the sum over the first `k` plus measurement `σ(k)`. -/
lemma sum_ite_lt_succ {N : ℕ} {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin N)) (k : ℕ)
    (hk : k < N) (f : Fin N → M) :
    ∑ i, (if (σ.symm i).val < k + 1 then f i else 0) =
      ∑ i, (if (σ.symm i).val < k then f i else 0) + f (σ ⟨k, hk⟩) := by
  have h : ∀ i, (if (σ.symm i).val < k + 1 then f i else 0) =
      (if (σ.symm i).val < k then f i else 0) + (if i = σ ⟨k, hk⟩ then f i else 0) := by
    intro i
    have e : i = σ ⟨k, hk⟩ ↔ (σ.symm i).val = k := by
      constructor
      · rintro rfl; simp
      · intro h; rw [← Equiv.apply_symm_apply σ i]; congr 1; exact Fin.ext h
    by_cases h1 : (σ.symm i).val < k
    · have : i ≠ σ ⟨k, hk⟩ := fun hi => by rw [e] at hi; omega
      simp [h1, this, show (σ.symm i).val < k + 1 by omega]
    · by_cases h2 : (σ.symm i).val = k
      · simp [e.mpr h2]
      · have : i ≠ σ ⟨k, hk⟩ := fun hi => h2 (e.mp hi)
        simp [h1, this, show ¬ (σ.symm i).val < k + 1 by omega]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `l24:thm:sequential` (part: any number, any order) The same holds for any number `N` of
measurements `yᵢ = Cᵢx + vᵢ` (dimensions `mᵢ`) processed in any order `σ`.
DECISION: the stacked measurement is indexed by `Σ i, Fin (mᵢ)`, with block-diagonal noise
covariance `blockDiagonal' V`; the recursion is any sequence `(x̂ₖ, Λₖ)` satisfying the update of
`l24:thm:sequential` with the measurement `σ(k)` at step `k + 1`. -/
private theorem sequential_estimator_general (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n)
    ℝ)
    (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ)
    (Vi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (_hV : ∀ i, (Vi i).PosDef)
    (ηi : ∀ i, Fin (mi i) → ℝ) (σ : Equiv.Perm (Fin N)) (xh : ℕ → Fin n → ℝ)
    (Λ : ℕ → Matrix (Fin n) (Fin n) ℝ) (_h0 : xh 0 = μx) (_hΛ0 : Λ 0 = Sx)
    (_hstep : ∀ (k : ℕ) (hk : k < N),
      let i := σ ⟨k, hk⟩
      let Lk := Λ k * (Ci i)ᵀ * (Ci i * Λ k * (Ci i)ᵀ + Vi i)⁻¹
      xh (k + 1) = xh k + Lk *ᵥ (ηi i - Ci i *ᵥ xh k) ∧ Λ (k + 1) = Λ k - Lk * Ci i * Λ k) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let Sv : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Vi
    let η : (Σ i, Fin (mi i)) → ℝ := fun p => ηi p.1 p.2
    xh N = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx) ∧
      Λ N = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx := by
  intro C Sv η
  have claim : ∀ k, k ≤ N → (Λ k).PosDef ∧
      (Λ k)⁻¹ = Sx⁻¹ + ∑ i, (if (σ.symm i).val < k then (Ci i)ᵀ * (Vi i)⁻¹ * Ci i else 0) ∧
      (Λ k)⁻¹ *ᵥ xh k = Sx⁻¹ *ᵥ μx +
        ∑ i, (if (σ.symm i).val < k then ((Ci i)ᵀ * (Vi i)⁻¹) *ᵥ ηi i else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [_hΛ0, _h0, _hSx]
    | succ k ih =>
      intro hk1
      have hk : k < N := by omega
      obtain ⟨hpd, hinv, hvec⟩ := ih hk.le
      obtain ⟨hx, hΛ⟩ := _hstep k hk
      obtain ⟨pd', inv', vec'⟩ := measurementUpdate_information_form (Λ k) hpd (Ci (σ ⟨k, hk⟩))
        (Vi (σ ⟨k, hk⟩)) (_hV _) (xh k) (ηi (σ ⟨k, hk⟩))
      rw [hΛ, hx]
      refine ⟨pd', ?_, ?_⟩
      · rw [inv', hinv, sum_ite_lt_succ σ k hk, add_assoc]
      · rw [vec', hvec, sum_ite_lt_succ σ k hk, add_assoc]
  obtain ⟨hpd, hinv, hvec⟩ := claim N le_rfl
  have hall : ∀ i : Fin N, (σ.symm i).val < N := fun i => (σ.symm i).isLt
  simp only [hall, ite_true] at hinv hvec
  have hSv : Sv.PosDef := posDef_blockDiagonal' Vi _hV
  obtain ⟨hBpd, hBi, hBx⟩ := measurementUpdate_information_form Sx _hSx C Sv hSv μx η
  have hSvi : Sv⁻¹ = blockDiagonal' fun i => (Vi i)⁻¹ := inv_blockDiagonal' Vi _hV
  have hCC : Cᵀ * Sv⁻¹ * C = ∑ i, (Ci i)ᵀ * (Vi i)⁻¹ * Ci i := by
    rw [hSvi]; exact sigma_transpose_blockDiag_mul Ci _
  have hCη : (Cᵀ * Sv⁻¹) *ᵥ η = ∑ i, ((Ci i)ᵀ * (Vi i)⁻¹) *ᵥ ηi i := by
    rw [hSvi]; exact sigma_transpose_blockDiag_mulVec Ci _ ηi
  have hinvN : (Λ N)⁻¹ = (Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx)⁻¹ := by
    rw [hinv, hBi, hCC]
  have hΛN := eq_of_nonsing_inv_eq hpd hBpd hinvN
  refine ⟨?_, hΛN⟩
  have hd : IsUnit (Λ N).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have key : (Λ N)⁻¹ *ᵥ xh N =
      (Λ N)⁻¹ *ᵥ (μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)) := by
    rw [hvec, hinvN, hBx, hCη]
  have := congrArg (fun v => Λ N *ᵥ v) key
  simp only [mulVec_mulVec] at this
  rwa [mul_nonsing_inv _ hd, one_mulVec, one_mulVec] at this

end S33

/-! ## From `LinearSystemsBook/Ch24.lean` (the chapter file's own proofs) -/

section SChap

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics ProbabilityTheory
open scoped Matrix
variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]
attribute [-simp] Matrix.transpose_of
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l24:pro:linmeas` If `x ∈ ℝⁿ` (mean `μ_x`, covariance `Σ_x`) and `v ∈ ℝᵐ` (mean `v̄`, covariance
`Σ_v`) are uncorrelated and `y = Cx + v`, then `μ_y = Cμ_x + v̄`, `Σ_xy = Σ_xCᵀ`,
`Σ_y = CΣ_xCᵀ + Σ_v`.
DECISION: `x`, `v` have finite second moments (so that the moments exist). -/
private theorem linmeas_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    meanVec y = C *ᵥ meanVec x + meanVec v ∧ crossCovMat x y = covMat x * Cᵀ ∧
      covMat y = C * covMat x * Cᵀ + covMat v :=
  LinearSystems.linearMeasurement_moments x v _hx _hv _hxv C

/-- `l24:lem:errorcov` With `Σ_y > 0` and `L⋆ = Σ_xyΣ_y⁻¹`, the error `e = Ly + m - x` of a linear
estimator has mean `Lμ_y + m - μ_x` and covariance
`(L - L⋆)Σ_y(L - L⋆)ᵀ + Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. -/
private theorem errorcov [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let e : Ω → Fin n → ℝ := fun ω => L *ᵥ y ω + d - x ω
    meanVec e = L *ᵥ meanVec y + d - meanVec x ∧
      covMat e = (L - Ls) * covMat y * (L - Ls)ᵀ +
        (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) :=
  LinearSystems.affineEstimator_errorCov x y _hx _hy _hSy L d

/-- `l24:thm:mvle` For `x`, `y` with finite second moments and `Σ_y > 0`, put `L⋆ = Σ_xyΣ_y⁻¹`,
`x̂ = μ_x + L⋆(y - μ_y)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. (i) `x̂` is unbiased with error covariance `Λ`,
`0 ≤ Λ ≤ Σ_x`; (ii) every linear estimator `Ly + m` has error covariance `≥ Λ`, with equality iff
`L = L⋆`; (iii) `x̂` is the unique minimizer of the mean-square error among linear estimators, and
its mean-square error is `Tr Λ`.
DECISION: `x̂` is the linear estimator `φ⋆(η) = μ_x + L⋆(η - μ_y)`; "unique minimizer among linear
estimators": a linear estimator `η ↦ Lη + d` with the same mean-square error is `φ⋆` (as a
function). -/
private theorem mvle [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    let e : Ω → Fin n → ℝ := fun ω => φs (y ω) - x ω
    -- (i)
    (meanVec e = 0 ∧ covMat e = Λ ∧ Λ.PosSemidef ∧ (covMat x - Λ).PosSemidef) ∧
    -- (ii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      (covMat (fun ω => L *ᵥ y ω + d - x ω) - Λ).PosSemidef ∧
      (covMat (fun ω => L *ᵥ y ω + d - x ω) = Λ ↔ L = Ls)) ∧
    -- (iii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      mse φs x y ≤ mse (fun η => L *ᵥ η + d) x y ∧
      (mse (fun η => L *ᵥ η + d) x y = mse φs x y → (fun η => L *ᵥ η + d) = φs)) ∧
    mse φs x y = trace Λ :=
  LinearSystems.minVarianceLinearEstimator_spec x y _hx _hy _hSy

/-- `l24:pro:orthogonality` The estimator `x̂` of `l24:thm:mvle` is the unique unbiased linear
estimator whose error is uncorrelated with the measurement: `E[(x̂ - x)(y - μ_y)ᵀ] = 0`.
DECISION: hypotheses of `l24:thm:mvle`; uniqueness: an unbiased linear estimator `η ↦ Lη + d` with
`E[(Ly + d - x)(y - μ_y)ᵀ] = 0` is `φ⋆` (as a function). -/
private theorem orthogonality [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    meanVec (fun ω => φs (y ω) - x ω) = 0 ∧
    Matrix.of (fun i j => ∫ ω, (φs (y ω) - x ω) i * (y ω j - meanVec y j)) = 0 ∧
    ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) = 0 →
      (fun η => L *ᵥ η + d) = φs :=
  LinearSystems.linearEstimator_orthogonality x y _hx _hy _hSy

/-- `l24:thm:linmeas` For `x`, `v`, `y = Cx + v` as in `l24:pro:linmeas` with `CΣ_xCᵀ + Σ_v > 0`,
the minimum-variance linear estimator of `x` from `y` is `x̂ = μ_x + L(y - Cμ_x - v̄)`,
`L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, with error covariance
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x ≤ Σ_x`.
DECISION: "is the minimum-variance linear estimator" is: `L` and `Λ` are the `L⋆` and `Λ` of
`l24:thm:mvle` for this pair, and `x̂(y)` is its estimate; the error covariance is stated directly.
"Which holds whenever `Σ_v > 0`" is `linmeas_posDef`. -/
private theorem linmeas [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ)
    (_hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    let L := covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹
    let Λ := covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x
    let xh : Ω → Fin n → ℝ := fun ω => meanVec x + L *ᵥ (y ω - C *ᵥ meanVec x - meanVec v)
    crossCovMat x y * (covMat y)⁻¹ = L ∧
    covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = Λ ∧
    (∀ ω, meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) = xh ω) ∧
    covMat (fun ω => xh ω - x ω) = Λ ∧ (covMat x - Λ).PosSemidef :=
  LinearSystems.linearMeasurement_estimator x v _hx _hv _hxv C _hpos

/-- `l24:thm:linmeas` (part: `Σ_v > 0` suffices) `CΣ_xCᵀ + Σ_v > 0` holds whenever `Σ_v > 0`. -/
private theorem linmeas_posDef [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSv : (covMat v).PosDef) :
    (C * covMat x * Cᵀ + covMat v).PosDef :=
  LinearSystems.linearMeasurement_estimator_posDef x v _hx _hv C _hSv

/-- `l24:pro:information` For `Σ_x > 0`, `Σ_v > 0`, the gain and error covariance of
`l24:thm:linmeas` are `L = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹CᵀΣ_v⁻¹` and `Λ = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹`, so
`Λ⁻¹ = Σ_x⁻¹ + CᵀΣ_v⁻¹C` and `L = ΛCᵀΣ_v⁻¹`.
DECISION: a matrix identity, for any `Σ_x = Σ_xᵀ > 0`, `Σ_v = Σ_vᵀ > 0` (the random vectors only
supply these matrices). -/
private theorem information (Sx : Matrix (Fin n) (Fin n) ℝ) (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ ∧ Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ ∧
      Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C ∧ L = Λ * Cᵀ * Sv⁻¹ :=
  LinearSystems.linearMeasurement_information_form Sx Sv C _hSx _hSv

/-- `l24:thm:regls` For `Σ_x > 0`, `Σ_v > 0`, the estimate `x̂` of `l24:thm:linmeas` is the unique
minimizer over `z ∈ ℝⁿ` of `J(z) = (y - v̄ - Cz)ᵀΣ_v⁻¹(y - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)`, and
the Hessian of `J` is `2Λ⁻¹`.
DECISION: stated for every measured value `η` of `y` and any `μ_x`, `v̄`, `Σ_x`, `Σ_v > 0`; the
Hessian `H` of the quadratic `J` is given by `J(z + h) + J(z - h) - 2J(z) = hᵀHh` for all `z`,
`h`. -/
private theorem regls (Sx : Matrix (Fin n) (Fin n) ℝ) (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) (μx : Fin n → ℝ)
    (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    (∀ z, J xh ≤ J z) ∧ (∀ z, J z = J xh → z = xh) ∧
      ∀ z h, J (z + h) + J (z - h) - 2 * J z = h ⬝ᵥ ((2 • Λ⁻¹) *ᵥ h) :=
  LinearSystems.regularizedLeastSquares_estimator Sx Sv C _hSx _hSv μx vbar η

/-- `l24:cor:ridge` If `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I`, `Σ_v = β²I`, then
`x̂ = (CᵀC + (β/α)²I)⁻¹Cᵀy`, the minimizer of `‖y - Cz‖₂² + (β/α)²‖z‖₂²`.
DECISION: `α, β > 0` (so that the covariances are positive definite); `x̂` is the formula of
`l24:thm:linmeas` at a measured value `η`; "the minimizer" includes uniqueness. -/
private theorem ridge (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    xh = (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) ∧
      (∀ z, K xh ≤ K z) ∧ ∀ z, K z = K xh → z = xh :=
  LinearSystems.ridge_estimator C α β _hα _hβ η

/-- `l24:pro:limits` (part: i, uninformative prior) With `v̄ = 0`, `Σ_v > 0`, `C` of full column
rank and `Σ_x = α²Σ₀`, `Σ₀ > 0`: as `α → ∞`, `x̂ → (CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹y` and `Λ → (CᵀΣ_v⁻¹C)⁻¹`; the
limit is the weighted least-squares solution (minimizer of `(y - Cz)ᵀΣ_v⁻¹(y - Cz)`), and for
`Σ_v = β²I` it is the least-squares solution `(CᵀC)⁻¹Cᵀy`.
DECISION: `x̂`, `Λ` are the formulas of `l24:thm:linmeas` at a measured value `η`, for any prior
mean `μ_x`; "the weighted least-squares solution of Exercise l03:prob:wls" is stated as the
minimizer of the weighted residual; `β ≠ 0`. -/
private theorem limits_prior (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = n)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ) (_hSv : Sv.PosDef)
    (_hS0 : S0.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun α =>
      μx + ((α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun α =>
      α ^ 2 • S0 - (α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹ * C * (α ^ 2 • S0)
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    Tendsto xh atTop (𝓝 zwls) ∧ Tendsto Λ atTop (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) ∧
    (∀ z, (η - C *ᵥ zwls) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) ≤ (η - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ z))) ∧
    ∀ β : ℝ, β ≠ 0 → Sv = β ^ 2 • 1 → zwls = ((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ η :=
  LinearSystems.linearMeasurement_limit_uninformative C _hC Sv S0 _hSv _hS0 μx η

/-- `l24:pro:limits` (part: ii, noise-free measurement) With `v̄ = 0`, `C` of full row rank,
`Σ_x > 0`, `Σ_v = β²I`: as `β → 0`, `x̂ → μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(y - Cμ_x)` and
`Λ → Σ_x - Σ_xCᵀ(CΣ_xCᵀ)⁻¹CΣ_x`; the limit satisfies `Cx̂ = y` and minimizes
`(z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` among the solutions of `Cz = y`; for `μ_x = 0`, `Σ_x = I` it is the
minimum-norm solution `Cᵀ(CCᵀ)⁻¹y`.
DECISION: `β → 0` from above (`𝓝[>] 0`); formulas of `l24:thm:linmeas` at a measured value `η`; the
minimum-norm solution of `l03:thm:minnorm` is `Cᵀ(CCᵀ)⁻¹η`. -/
private theorem limits_noisefree (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = m)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun β =>
      μx + (Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun β =>
      Sx - Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * C * Sx
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    Tendsto xh (𝓝[>] 0) (𝓝 zs) ∧
    Tendsto Λ (𝓝[>] 0) (𝓝 (Sx - Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹ * C * Sx)) ∧
    C *ᵥ zs = η ∧
    (∀ z, C *ᵥ z = η → (zs - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) ≤ (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))) ∧
    (μx = 0 → Sx = 1 → zs = (Cᵀ * (C * Cᵀ)⁻¹) *ᵥ η) :=
  LinearSystems.linearMeasurement_limit_noiseFree C _hC Sx _hSx μx η

/-- `l24:def:gaussian` For `μ ∈ ℝⁿ` and `Σ = Σᵀ > 0`, `x ~ 𝒩(μ, Σ)` if it has the density
`p_x(v) = (2π)^{-n/2}(det Σ)^{-1/2} exp(-½(v - μ)ᵀΣ⁻¹(v - μ))`; `w ~ 𝒩(0, I)` is standard.
DECISION: the `IsGaussianVec x μ Σ` (`x` measurable with law `gaussianMeasure μ Σ`, Lebesgue
measure with density `gaussianPdf μ Σ`), stated as its unfolding; standard is
`IsGaussianVec w 0 1`. -/
private theorem gaussian_spec (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVec x μ S ↔ Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧
      volume.map x = volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)) ∧
    ∀ v, gaussianPdf μ S v = (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)))) :=
  LinearSystems.isGaussianVec_spec x μ S

/-- `l24:lem:standard` (i) `w ~ 𝒩(0, Iₙ)` iff its components are independent `𝒩(0, 1)`; (ii) for
invertible `G` and `μ`, `x ~ 𝒩(μ, GGᵀ)` iff `w = G⁻¹(x - μ) ~ 𝒩(0, I)`; in particular
`x ~ 𝒩(μ, Σ)` iff `Σ^{-1/2}(x - μ)` is standard.
DECISION: `w`, `x` measurable; `𝒩(0, 1)` is Mathlib's `gaussianReal 0 1`; `Σ^{-1/2}` is `R⁻¹` for
the symmetric positive definite square root `R` of `Σ` (`R * R = Σ`), quantified over such `R`. -/
private theorem standard [IsProbabilityMeasure (volume : Measure Ω)] :
    (∀ w : Ω → Fin n → ℝ, Measurable w →
      (IsGaussianVec w 0 1 ↔ iIndepFun (fun i ω => w ω i) ∧
        ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1)) ∧
    (∀ (G : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), IsUnit G.det →
      Measurable x →
      (IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1)) ∧
    ∀ (S R : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), Rᵀ = R → R.PosDef →
      R * R = S → Measurable x →
      (IsGaussianVec x μ S ↔ IsGaussianVec (fun ω => R⁻¹ *ᵥ (x ω - μ)) 0 1) :=
  LinearSystems.isGaussianVec_standard

/-- `l24:pro:moments` If `x ~ 𝒩(μ, Σ)` then `x` has finite second moments, mean `μ` and
covariance `Σ`. -/
private theorem moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ) (μ : Fin n
    → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S :=
  LinearSystems.isGaussianVec_moments x μ S _hx

/-- `l24:pro:ellipsoid` For `x ~ 𝒩(μ, Σ)` with spectral decomposition `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal
`uᵢ`, `λᵢ > 0`) and `E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`: (i) `E_α` is the ellipsoid with center
`μ` and semi-axes `√(αλᵢ)` along `uᵢ`; for a unit `c`, `cᵀx` has variance `cᵀΣc`, smallest
(`= λ_min`) along its eigenvector and largest (`= λ_max`) along its eigenvector;
(ii) `Pr(x ∈ E_α) = Pr(‖w‖₂² ≤ α)` for a standard `w`, the chi-square distribution function with
`n` degrees of freedom at `α`, independent of `μ` and `Σ`.
DECISION: `α > 0`; "the ellipsoid with center `μ` and semi-axes `√(αλᵢ)` along `uᵢ`" is
`{μ + ∑ sᵢuᵢ : ∑ (sᵢ/√(αλᵢ))² ≤ 1}`; `λ_min`/`λ_max` are any `λᵢ` below/above all others, attained
at `uᵢ`; `Pr(‖w‖₂² ≤ α)` is the `𝒩(0, I)` measure of `{v : vᵀv ≤ α}`, the chi-square distribution
function by definition (no chi-square object), and the same for every standard `w` on `Ω`. -/
private theorem ellipsoid [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) (lam : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) (_hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (_hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (_hlam : ∀ i, 0 < lam i) (α : ℝ)
    (_hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    -- (i)
    E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} ∧
    (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c)) ∧
    (∀ i, (∀ j, lam i ≤ lam j) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → lam i ≤ c ⬝ᵥ (S *ᵥ c)) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    (∀ i, (∀ j, lam j ≤ lam i) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → c ⬝ᵥ (S *ᵥ c) ≤ lam i) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    -- (ii)
    volume (x ⁻¹' E) = gaussianMeasure (0 : Fin n → ℝ) 1 {v | v ⬝ᵥ v ≤ α} ∧
    ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 → volume (x ⁻¹' E) = volume {ω | w ω ⬝ᵥ w ω ≤ α} :=
  LinearSystems.gaussian_confidence_ellipsoid x μ S _hx lam u _hu _hS _hlam α _hα

/-- `l24:thm:affine` If `x ~ 𝒩(μ, Σ)` in `ℝⁿ`, `F ∈ ℝ^{p×n}` has full row rank `p` and `b ∈ ℝᵖ`,
then `Fx + b ~ 𝒩(Fμ + b, FΣFᵀ)`. -/
private theorem affine_gaussian {p : ℕ} (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n)
    (Fin n) ℝ)
    (_hx : IsGaussianVec x μ S) (F : Matrix (Fin p) (Fin n) ℝ) (_hF : F.rank = p)
    (b : Fin p → ℝ) :
    IsGaussianVec (fun ω => F *ᵥ x ω + b) (F *ᵥ μ + b) (F * S * Fᵀ) :=
  LinearSystems.isGaussianVec_affine x μ S _hx F _hF b

/-- `l24:def:gaussian` (part: degenerate extension, the remark after `l24:thm:affine`) For
`Σ = Σᵀ > 0` the extended convention agrees with the definition:
`x = μ + Gw` for some `G` with `GGᵀ = Σ` and some standard `w` iff `x ~ 𝒩(μ, Σ)`.
DECISION: the book's remark extends `𝒩(μ, Σ)` to `Σ ≥ 0` (`IsGaussianVecPSD`); Ch. 25–26 use this
sense. This lemma states that the two senses agree when `Σ > 0` (with `w` on the same probability
space as `x`). -/
private theorem gaussianPSD_iff [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosDef) (_hSt : Sᵀ = S) :
    IsGaussianVecPSD x μ S ↔ IsGaussianVec x μ S :=
  LinearSystems.isGaussianVecPSD_iff_isGaussianVec x μ S _hS _hSt

/-- `l24:def:gaussian` (part: degenerate law, the remark after `l24:thm:affine`) The convention is
well posed: if `x = μ + Gw` with `GGᵀ = Σ ≥ 0` and `w` standard, the
law of `x` is `𝒩(μ, Σ)` (`gaussianMeasurePSD μ Σ`), whatever `G`; for `Σ > 0` this law is the one
of Definition `l24:def:gaussian` (density `p_x`).
DECISION: the possibly degenerate law is Mathlib's `multivariateGaussian` (`gaussianMeasurePSD`);
"depends on `G` only through `Σ`" is stated as: the law is `gaussianMeasurePSD μ Σ` for every
admissible `G`, `w`. -/
private theorem gaussianPSD_law [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVecPSD x μ S → Measurable x ∧ volume.map x = gaussianMeasurePSD μ S) ∧
    (S.PosDef → gaussianMeasurePSD μ S = gaussianMeasure μ S) :=
  LinearSystems.isGaussianVecPSD_law x μ S

/-- `l24:pro:uncorr` If `(x, y)` is jointly Gaussian with positive definite joint covariance and
`x`, `y` are uncorrelated (`Σ_xy = 0`), they are independent.
DECISION: jointly Gaussian is `IsGaussianVec` of `Sum.elim (x ω) (y ω)` (which includes the
positive definite covariance). -/
private theorem uncorr [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μ : Fin n ⊕ Fin m → ℝ) (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) μ S) (_hc : crossCovMat x y = 0) :
    IndepFun x y :=
  LinearSystems.indepFun_of_gaussian_uncorrelated x y μ S _hxy _hc

/-- `l24:def:mmse` For `x`, `y` with finite second moments, an MMSE estimator of `x` from `y` is a
function `φ⋆ : ℝᵐ → ℝⁿ` minimizing `J(φ) = E[‖φ(y) - x‖₂²]` over all `φ` for which the expectation
is finite.
DECISION: the `IsMMSEEstimator`: `φ` ranges over Borel measurable functions with integrable
squared error (so that `φ(y)` is a random vector and `J(φ)` is finite), and `φ⋆` is one of them. -/
private theorem mmse_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φs : (Fin m → ℝ) → Fin n → ℝ) :
    IsMMSEEstimator φs x y ↔ Measurable φs ∧
      Integrable (fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω)) ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y :=
  LinearSystems.isMMSEEstimator_spec x y _hx _hy φs

/-- `l24:thm:condmean` The MMSE estimator is `φ⋆(y) = E[x | y]`: for every estimator `φ`,
`J(φ) = E[‖φ(y) - E[x | y]‖₂²] + E[‖E[x | y] - x‖₂²] ≥ J(φ⋆)`, with equality iff
`φ(y) = E[x | y]` with probability one.
DECISION: `x`, `y` measurable with finite second moments; `E[x | y]` is `condExp` given `σ(y)`;
`φ⋆` is a Borel function with `φ⋆(y) = E[x | y]` a.s. (Doob–Dynkin), asserted to exist and to be an
MMSE estimator; "every estimator" ranges over Borel `φ` with finite `J(φ)`. -/
private theorem condmean [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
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
        (mse φ x y = mse φs x y ↔ (fun ω => φ (y ω)) =ᵐ[volume] ce) :=
  LinearSystems.condExp_isMMSEEstimator x y _hx _hy _hxm _hym

/-- `l24:lem:conddens` If `y ∈ ℝᵐ`, `ẽ ∈ ℝⁿ` are independent with densities `p_y`, `p_ẽ`, `g` is
measurable and `x = g(y) + ẽ`, then the conditional density of `x` given `y = η` is
`p_{x|y}(v | η) = p_ẽ(v - g(η))`.
DECISION: `y`, `ẽ` measurable; a density is a measurable `p ≥ 0` with law `= volume.withDensity p`;
the conditional density is the density of the regular conditional distribution
`condDistrib x y volume η`, for almost every `η` (law of `y`). -/
private theorem conddens [IsProbabilityMeasure (volume : Measure Ω)] (y : Ω → Fin m → ℝ)
    (e : Ω → Fin n → ℝ) (_hy : Measurable y) (_he : Measurable e) (_hind : IndepFun y e)
    (py : (Fin m → ℝ) → ℝ) (pe : (Fin n → ℝ) → ℝ) (_hpy : Measurable py) (_hpe : Measurable pe)
    (_hpy0 : ∀ v, 0 ≤ py v) (_hpe0 : ∀ v, 0 ≤ pe v)
    (_hlawy : volume.map y = volume.withDensity fun v => ENNReal.ofReal (py v))
    (_hlawe : volume.map e = volume.withDensity fun v => ENNReal.ofReal (pe v))
    (g : (Fin m → ℝ) → Fin n → ℝ) (_hg : Measurable g) :
    let x : Ω → Fin n → ℝ := fun ω => g (y ω) + e ω
    ∀ᵐ η ∂(volume.map y),
      condDistrib x y volume η = volume.withDensity fun v => ENNReal.ofReal (pe (v - g η)) :=
  LinearSystems.condDistrib_add_indep_density y e _hy _he _hind py pe _hpy _hpe _hpy0 _hpe0 _hlawy
    _hlawe g _hg

/-- `l24:thm:conditioning` If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and positive
definite covariance `[Σ_x, Σ_xy; Σ_yx, Σ_y]`, then given `y = η`, `x` is Gaussian,
`x | (y = η) ~ 𝒩(μ_x + Σ_xyΣ_y⁻¹(η - μ_y), Σ_x - Σ_xyΣ_y⁻¹Σ_yx)`.
DECISION: jointly Gaussian as in `uncorr`, covariance `fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`; the
conditional distribution is `condDistrib x y volume η` for almost every `η` (law of `y`);
"is Gaussian" includes `Λ = Λᵀ > 0`. -/
private theorem conditioning [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    Λᵀ = Λ ∧ Λ.PosDef ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ :=
  LinearSystems.gaussian_conditioning x y μx μy Sx Sxy Sy _hxy

/-- `l24:cor:gaussmmse` Under the hypotheses of `l24:thm:conditioning`, the MMSE estimator is the
minimum-variance linear estimator, `E[x | y] = x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)`; no estimator has
smaller mean-square error than `Tr Λ`; the error `x - x̂` is `𝒩(0, Λ)` and independent of `y`; the
conditional covariance of `x` given `y` is `Λ` whatever the value of `y`.
DECISION: `E[x | y]` is `condExp` given `σ(y)`, equal a.s.; "no estimator of any kind" ranges over
Borel `φ` with finite `J(φ)`; the conditional mean and covariance are those of
`condDistrib x y volume η`, for almost every `η`. -/
private theorem gaussmmse [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh ∧
    IsMMSEEstimator φs x y ∧ mse φs x y = trace Λ ∧
    (∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → trace Λ ≤ mse φ x y) ∧
    IsGaussianVec (fun ω => x ω - xh ω) 0 Λ ∧ IndepFun (fun ω => x ω - xh ω) y ∧
    ∀ᵐ η ∂(volume.map y),
      (∀ i, ∫ v, v i ∂(condDistrib x y volume η) = φs η i) ∧
      ∀ i j, ∫ v, (v i - φs η i) * (v j - φs η j) ∂(condDistrib x y volume η) = Λ i j :=
  LinearSystems.gaussian_mmse_affine x y μx μy Sx Sxy Sy _hxy

/-- `l24:thm:sequential` (part: two measurements) For `y₁ = C₁x + v₁`, `y₂ = C₂x + v₂` (`x`, `v₁`,
`v₂` pairwise uncorrelated, `vᵢ` of mean zero and covariance `Vᵢ > 0`, prior `(μ_x, Σ_x)`,
`Σ_x > 0`), the recursion `x̂₀ = μ_x`, `Λ₀ = Σ_x`, `Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`,
`x̂ᵢ = x̂ᵢ₋₁ + Lᵢ(yᵢ - Cᵢx̂ᵢ₋₁)`, `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁ = (Λᵢ₋₁⁻¹ + CᵢᵀVᵢ⁻¹Cᵢ)⁻¹` gives the
minimum-variance linear estimate `x̂₂` of `x` from `y = (y₁, y₂)` and its error covariance `Λ₂`.
DECISION: stated for measured values `η₁`, `η₂` and the matrices only: the batch estimate and
covariance are the formulas of `l24:thm:linmeas` with `C = [C₁; C₂]` and `Σ_v = diag(V₁, V₂)` (the
covariance of the stacked noise; `v̄ = 0`); `Σ_x`, `Vᵢ` symmetric positive definite. -/
private theorem sequential {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef) (μx : Fin
    n → ℝ)
    (C₁ : Matrix (Fin m₁) (Fin n) ℝ) (C₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (_hV₁ : V₁.PosDef)
    (_hV₂ : V₂.PosDef) (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) :
    let L₁ := Sx * C₁ᵀ * (C₁ * Sx * C₁ᵀ + V₁)⁻¹
    let x₁ := μx + L₁ *ᵥ (η₁ - C₁ *ᵥ μx)
    let Λ₁ := Sx - L₁ * C₁ * Sx
    let L₂ := Λ₁ * C₂ᵀ * (C₂ * Λ₁ * C₂ᵀ + V₂)⁻¹
    let x₂ := x₁ + L₂ *ᵥ (η₂ - C₂ *ᵥ x₁)
    let Λ₂ := Λ₁ - L₂ * C₂ * Λ₁
    let C : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.fromRows C₁ C₂
    let Sv : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks V₁ 0 0 V₂
    Λ₁ = (Sx⁻¹ + C₁ᵀ * V₁⁻¹ * C₁)⁻¹ ∧ Λ₂ = (Λ₁⁻¹ + C₂ᵀ * V₂⁻¹ * C₂)⁻¹ ∧
    x₂ = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx) ∧
    Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  LinearSystems.sequential_estimator Sx _hSx μx C₁ C₂ V₁ V₂ _hV₁ _hV₂ η₁ η₂

/-- `l24:thm:sequential` (part: any number, any order) The same holds for any number `N` of
measurements `yᵢ = Cᵢx + vᵢ` (dimensions `mᵢ`) processed in any order `σ`.
DECISION: the stacked measurement is indexed by `Σ i, Fin (mᵢ)`, with block-diagonal noise
covariance `blockDiagonal' V`; the recursion is any sequence `(x̂ₖ, Λₖ)` satisfying the update of
`l24:thm:sequential` with the measurement `σ(k)` at step `k + 1`. -/
private theorem sequential_general (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ)
    (Vi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (_hV : ∀ i, (Vi i).PosDef)
    (ηi : ∀ i, Fin (mi i) → ℝ) (σ : Equiv.Perm (Fin N)) (xh : ℕ → Fin n → ℝ)
    (Λ : ℕ → Matrix (Fin n) (Fin n) ℝ) (_h0 : xh 0 = μx) (_hΛ0 : Λ 0 = Sx)
    (_hstep : ∀ (k : ℕ) (hk : k < N),
      let i := σ ⟨k, hk⟩
      let Lk := Λ k * (Ci i)ᵀ * (Ci i * Λ k * (Ci i)ᵀ + Vi i)⁻¹
      xh (k + 1) = xh k + Lk *ᵥ (ηi i - Ci i *ᵥ xh k) ∧ Λ (k + 1) = Λ k - Lk * Ci i * Λ k) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let Sv : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Vi
    let η : (Σ i, Fin (mi i)) → ℝ := fun p => ηi p.1 p.2
    xh N = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx) ∧
      Λ N = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  LinearSystems.sequential_estimator_general N mi Sx _hSx μx Ci Vi _hV ηi σ xh Λ _h0 _hΛ0 _hstep

end SChap

section PartsA

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

variable {n m p : ℕ}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [-simp] Matrix.transpose_of
open Polynomial

section PartsA

open Matrix MeasureTheory
open scoped Matrix

variable {n m : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 24 results, one theorem per part (linear estimation)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Definition 24.1 (`mse_spec`), Proposition 24.1 (`linearMeasurement_moments`,
wrapped by `linmeas_moments`), Lemma 24.1 (`affineEstimator_errorCov`, wrapped by `errorcov`),
Theorem 24.1 (`minVarianceLinearEstimator_spec`, wrapped by `mvle`), Proposition 24.2
(`linearEstimator_orthogonality`, wrapped by `orthogonality`) and Theorem 24.2
(`linearMeasurement_estimator`, wrapped by `linmeas`).

Not restated here: in Definition 24.1 the mean-square error and the entries of the error
covariance are the definitions of `mse` and `covMat`. The unbiasedness of `x̂` in
Proposition 24.2 is `minVarianceLinearEstimator_unbiased` (Theorem 24.1 (i)). The remark of
Theorem 24.2 that `CΣ_xCᵀ + Σ_v > 0` whenever `Σ_v > 0` (`linearMeasurement_estimator_posDef`,
wrapped by `linmeas_posDef`) is Mathlib's `Matrix.PosDef.posSemidef_add` applied to
`Matrix.PosSemidef.mul_mul_conjTranspose_same` and `covMat_posSemidef`.

Conventions: random vectors are functions `Ω → ℝⁿ` on a probability space; "finite second
moments" is `HasFiniteSecondMoments` (each component in `L²`); `μ_x`, `Σ_x`, `Σ_xy` are
`meanVec x`, `covMat x`, `crossCovMat x y`, and the book's `Σ_yx` is written `Σ_xyᵀ`. A linear
estimator is `η ↦ Lη + d` (the book's `Ly + m`; here `m` is a dimension). -/

/-! ### Unbiased estimators (Definition 24.1) -/

-- An estimator is unbiased iff its mean is the mean of x
/-- For random vectors `x`, `y` with finite second moments and an estimator `φ` such that
`φ(y)` has finite second moments, the error `e = φ(y) - x` has mean zero if and only if
`E[φ(y)] = E[x]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 24.1. -/
@[blueprint "thm:meanVec-sub-eq-zero-iff"
  (title := "An estimator is unbiased iff its mean is the mean of $x$")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), and let
    $\varphi : \mathbb{R}^m \to \mathbb{R}^n$ be an estimator (\cref{def:mse}) such that
    $\varphi(y)$ has finite second moments. Then the error $e = \varphi(y) - x$ has mean
    (\cref{def:meanVec}) zero if and only if
    \[
    \mathbb{E}[\varphi(y)] = \mathbb{E}[x] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~24.1.
  -/)
  (proof := /-- The components of $\varphi(y)$ and of $x$ are square integrable, hence
    integrable on the probability space, so by linearity of the integral
    $\mathbb{E}[e] = \mathbb{E}[\varphi(y)] - \mathbb{E}[x]$. -/)]
theorem meanVec_sub_eq_zero_iff [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (φ : (Fin m → ℝ) → Fin n → ℝ)
    (hφ : HasFiniteSecondMoments (fun ω => φ (y ω))) :
    meanVec (fun ω => φ (y ω) - x ω) = 0 ↔ meanVec (fun ω => φ (y ω)) = meanVec x :=
  (mse_spec x y hx hy φ).2.2 hφ

/-! ### Moments of a linear measurement (Proposition 24.1) -/

-- The mean of a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments and `y = Cx + v`,
then `μ_y = Cμ_x + v̄`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.1. -/
@[blueprint "thm:meanVec-linearMeasurement"
  (title := "The mean of a linear measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), let $C \in \mathbb{R}^{m\times n}$ and let
    $y = Cx + v$. Then, with $\bar v = \mathbb{E}[v]$ (\cref{def:meanVec}),
    \[
    \mu_y = C\mu_x + \bar v .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.1.
  -/)
  (proof := /-- The components of $x$ and $v$ are integrable, so by linearity of the integral
    $\mathbb{E}[Cx + v] = C\,\mathbb{E}[x] + \mathbb{E}[v]$. -/)]
theorem meanVec_linearMeasurement [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    meanVec (fun ω => C *ᵥ x ω + v ω) = C *ᵥ meanVec x + meanVec v :=
  (linearMeasurement_moments x v hx hv hxv C).1

-- The cross-covariance of the state and a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments and `y = Cx + v`,
then `Σ_xy = Σ_xCᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.1. -/
@[blueprint "thm:crossCovMat-linearMeasurement"
  (title := "The cross-covariance of the state and a linear measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), let $C \in \mathbb{R}^{m\times n}$ and let
    $y = Cx + v$. Then, with $\Sigma_x$ the covariance of $x$ (\cref{def:covMat}),
    \[
    \Sigma_{xy} = \Sigma_xC^{\mathsf{T}} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.1.
  -/)
  (proof := /-- The cross-covariance is additive in its second argument and
    $\Sigma_{x, Cx} = \Sigma_xC^{\mathsf{T}}$, so
    $\Sigma_{xy} = \Sigma_xC^{\mathsf{T}} + \Sigma_{xv} = \Sigma_xC^{\mathsf{T}}$. -/)]
theorem crossCovMat_linearMeasurement [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    crossCovMat x (fun ω => C *ᵥ x ω + v ω) = covMat x * Cᵀ :=
  (linearMeasurement_moments x v hx hv hxv C).2.1

-- The covariance of a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments and `y = Cx + v`,
then `Σ_y = CΣ_xCᵀ + Σ_v`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.1. -/
@[blueprint "thm:covMat-linearMeasurement"
  (title := "The covariance of a linear measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), let $C \in \mathbb{R}^{m\times n}$ and let
    $y = Cx + v$. Then, with $\Sigma_x$, $\Sigma_v$, $\Sigma_y$ the covariances
    (\cref{def:covMat}),
    \[
    \Sigma_y = C\Sigma_xC^{\mathsf{T}} + \Sigma_v .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.1.
  -/)
  (proof := /-- Expanding the covariance of the sum $Cx + v$,
    \[
    \Sigma_y = C\Sigma_xC^{\mathsf{T}} + C\Sigma_{xv} + \Sigma_{vx}C^{\mathsf{T}} + \Sigma_v ,
    \]
    and the two middle terms vanish since $\Sigma_{vx} = \Sigma_{xv}^{\mathsf{T}} = 0$. -/)]
theorem covMat_linearMeasurement [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    covMat (fun ω => C *ᵥ x ω + v ω) = C * covMat x * Cᵀ + covMat v :=
  (linearMeasurement_moments x v hx hv hxv C).2.2

/-! ### The error of a linear estimator (Lemma 24.1) -/

-- The mean of the error of a linear estimator
/-- For random vectors `x`, `y` with finite second moments, the error `e = Ly + d - x` of the
linear estimator `Ly + d` has mean `Lμ_y + d - μ_x`. The hypothesis `Σ_y > 0` of Lemma 24.1 is
not needed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.1. -/
@[blueprint "thm:meanVec-affine-sub"
  (title := "The mean of the error of a linear estimator")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) and means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), and let $L \in \mathbb{R}^{n\times m}$, $d \in \mathbb{R}^n$. The error
    $e = Ly + d - x$ of the linear estimator $Ly + d$ has mean
    \[
    \mathbb{E}[e] = L\mu_y + d - \mu_x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.1.
  -/)
  (proof := /-- The components of $x$ and $y$ are integrable, so by linearity of the integral
    $\mathbb{E}[Ly + d - x] = L\mu_y + d - \mu_x$. -/)]
theorem meanVec_affine_sub [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    meanVec (fun ω => L *ᵥ y ω + d - x ω) = L *ᵥ meanVec y + d - meanVec x :=
  (covMat_affine_sub hx hy L d).2.1

-- The covariance of the error of a linear estimator
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, put
`L⋆ = Σ_xyΣ_y⁻¹`. The error `e = Ly + d - x` of the linear estimator `Ly + d` has covariance
`(L - L⋆)Σ_y(L - L⋆)ᵀ + Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.1. -/
@[blueprint "thm:covMat-affine-sub-eq-completed-square"
  (title := "The covariance of the error of a linear estimator")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), covariances $\Sigma_x$,
    $\Sigma_y$ (\cref{def:covMat}) and cross-covariance $\Sigma_{xy}$ (\cref{def:crossCovMat}),
    with $\Sigma_y > 0$, and put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$. For
    $L \in \mathbb{R}^{n\times m}$ and $d \in \mathbb{R}^n$ the error $e = Ly + d - x$ of the
    linear estimator $Ly + d$ has covariance
    \[
    \operatorname{cov}(e) = (L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}}
    + \bigl(\Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.1.
  -/)
  (proof := /-- Expanding the covariance of $Ly + d - x$ by bilinearity,
    \[
    \operatorname{cov}(e) = L\Sigma_yL^{\mathsf{T}} - L\Sigma_{xy}^{\mathsf{T}}
    - \Sigma_{xy}L^{\mathsf{T}} + \Sigma_x .
    \]
    Since $\Sigma_y^{-1}$ is symmetric, $L^\star\Sigma_y = \Sigma_{xy}$ and
    $\Sigma_y(L^\star)^{\mathsf{T}} = \Sigma_{xy}^{\mathsf{T}}$, so
    \[
    (L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}} = L\Sigma_yL^{\mathsf{T}}
    - L\Sigma_{xy}^{\mathsf{T}} - \Sigma_{xy}L^{\mathsf{T}}
    + \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}} ;
    \]
    adding $\Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$ gives
    $\operatorname{cov}(e)$. -/)]
theorem covMat_affine_sub_eq_completed_square [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    covMat (fun ω => L *ᵥ y ω + d - x ω) = (L - Ls) * covMat y * (L - Ls)ᵀ +
      (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) :=
  (affineEstimator_errorCov x y hx hy hSy L d).2

/-! ### The minimum-variance linear estimator (Theorem 24.1) -/

-- The minimum-variance linear estimator is unbiased
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, the estimator
`x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`, is unbiased: `E[x̂(y) - x] = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:minVarianceLinearEstimator-unbiased"
  (title := "The minimum-variance linear estimator is unbiased")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariance $\Sigma_y > 0$ (\cref{def:covMat}) and cross-covariance
    $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$ for $\eta \in \mathbb{R}^m$. Then
    \[
    \mathbb{E}[\hat x(y) - x] = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- $\hat x(y) - x = L^\star y + d_0 - x$ with $d_0 = \mu_x - L^\star\mu_y$, so by
    \cref{thm:meanVec-affine-sub} its mean is
    $L^\star\mu_y + \mu_x - L^\star\mu_y - \mu_x = 0$. -/)]
theorem minVarianceLinearEstimator_unbiased [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    meanVec (fun ω => φs (y ω) - x ω) = 0 :=
  (minVarianceLinearEstimator_spec x y hx hy hSy).1.1

-- The error covariance of the minimum-variance linear estimator is Λ
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, the error of the
estimator `x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`, has covariance
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:covMat-minVarianceLinearEstimator-error"
  (title := "The error covariance of the minimum-variance linear estimator")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariances $\Sigma_x$, $\Sigma_y$ (\cref{def:covMat}) with
    $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put
    $L^\star = \Sigma_{xy}\Sigma_y^{-1}$,
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$ and
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. Then
    \[
    \operatorname{cov}\bigl(\hat x(y) - x\bigr) = \Lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- $\hat x(y) - x$ is the error of the linear estimator $L^\star y + d_0$,
    $d_0 = \mu_x - L^\star\mu_y$. By \cref{thm:covMat-affine-sub-eq-completed-square} with
    $L = L^\star$ the first term $(L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}}$ vanishes,
    leaving $\Lambda$. -/)]
theorem covMat_minVarianceLinearEstimator_error [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    covMat (fun ω => φs (y ω) - x ω) = Λ :=
  (minVarianceLinearEstimator_spec x y hx hy hSy).1.2.1

-- The minimum error covariance is positive semidefinite
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:minVarianceLinearEstimator-errorCov-posSemidef"
  (title := "The minimum error covariance is positive semidefinite")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), covariances $\Sigma_x$,
    $\Sigma_y$ (\cref{def:covMat}) with $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$
    (\cref{def:crossCovMat}). Then
    \[
    \Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}} \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- By \cref{thm:covMat-minVarianceLinearEstimator-error}, $\Lambda$ is the
    covariance of the error $\hat x(y) - x$, which has finite second moments. A covariance
    matrix is positive semidefinite: $v^{\mathsf{T}}\operatorname{cov}(e)v =
    \mathbb{E}\bigl[(v^{\mathsf{T}}(e - \mathbb{E}[e]))^2\bigr] \ge 0$. -/)]
theorem minVarianceLinearEstimator_errorCov_posSemidef
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    Λ.PosSemidef :=
  (minVarianceLinearEstimator_spec x y hx hy hSy).1.2.2.1

-- The minimum error covariance is at most the prior covariance
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ ≤ Σ_x`, that is, `Σ_x - Λ ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:minVarianceLinearEstimator-errorCov-le"
  (title := "The minimum error covariance is at most the prior covariance")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), covariances $\Sigma_x$,
    $\Sigma_y$ (\cref{def:covMat}) with $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$
    (\cref{def:crossCovMat}), and put
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. Then
    \[
    \Lambda \le \Sigma_x , \quad\text{that is,}\quad \Sigma_x - \Lambda \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- $\Sigma_x - \Lambda = \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$, and
    $\Sigma_y^{-1} > 0$ since $\Sigma_y > 0$, so for every $v$,
    $v^{\mathsf{T}}\Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}v =
    w^{\mathsf{T}}\Sigma_y^{-1}w \ge 0$ with $w = \Sigma_{xy}^{\mathsf{T}}v$. -/)]
theorem minVarianceLinearEstimator_errorCov_le [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    (covMat x - Λ).PosSemidef :=
  (minVarianceLinearEstimator_spec x y hx hy hSy).1.2.2.2

-- Every linear estimator has error covariance at least Λ
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, every linear
estimator `Ly + d` has error covariance `cov(Ly + d - x) ≥ Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:minVarianceLinearEstimator-errorCov-le-affine"
  (title := "Every linear estimator has error covariance at least $\\Lambda$")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), covariances $\Sigma_x$,
    $\Sigma_y$ (\cref{def:covMat}) with $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$
    (\cref{def:crossCovMat}), and put
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. For every
    $L \in \mathbb{R}^{n\times m}$ and $d \in \mathbb{R}^n$,
    \[
    \operatorname{cov}(Ly + d - x) \ge \Lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- By \cref{thm:covMat-affine-sub-eq-completed-square},
    $\operatorname{cov}(Ly + d - x) - \Lambda = (L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}}$
    with $L^\star = \Sigma_{xy}\Sigma_y^{-1}$, and $MS M^{\mathsf{T}} \ge 0$ whenever
    $S \ge 0$. -/)]
theorem minVarianceLinearEstimator_errorCov_le_affine
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    (covMat (fun ω => L *ᵥ y ω + d - x ω) - Λ).PosSemidef :=
  ((minVarianceLinearEstimator_spec x y hx hy hSy).2.1 L d).1

-- A linear estimator attains Λ exactly when its gain is L⋆
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, a linear estimator
`Ly + d` has error covariance exactly `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ` if and only if
`L = L⋆ = Σ_xyΣ_y⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:covMat-affine-sub-eq-iff"
  (title := "A linear estimator attains $\\Lambda$ exactly when its gain is $L^\\star$")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), covariances $\Sigma_x$,
    $\Sigma_y$ (\cref{def:covMat}) with $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$
    (\cref{def:crossCovMat}), and put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. For
    $L \in \mathbb{R}^{n\times m}$ and $d \in \mathbb{R}^n$,
    \[
    \operatorname{cov}(Ly + d - x) = \Lambda \iff L = L^\star .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- By \cref{thm:covMat-affine-sub-eq-completed-square},
    $\operatorname{cov}(Ly + d - x) = \Lambda$ if and only if
    $(L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}} = 0$. If $L = L^\star$ this holds. Conversely
    its $i$-th diagonal entry is $r_i^{\mathsf{T}}\Sigma_yr_i$, with $r_i^{\mathsf{T}}$ the
    $i$-th row of $L - L^\star$; as $\Sigma_y > 0$ this vanishes only for $r_i = 0$, so
    $L = L^\star$. -/)]
theorem covMat_affine_sub_eq_iff [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    covMat (fun ω => L *ᵥ y ω + d - x ω) = Λ ↔ L = Ls :=
  ((minVarianceLinearEstimator_spec x y hx hy hSy).2.1 L d).2

-- The minimum-variance linear estimator minimizes the mean-square error
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, the estimator
`x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`, has mean-square error `J(x̂) ≤ J(φ)` for every
linear estimator `φ(η) = Lη + d`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:mse-minVarianceLinearEstimator-le"
  (title := "The minimum-variance linear estimator minimizes the mean-square error")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariance $\Sigma_y > 0$ (\cref{def:covMat}) and cross-covariance
    $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$. For every $L \in \mathbb{R}^{n\times m}$ and
    $d \in \mathbb{R}^n$ the mean-square errors (\cref{def:mse}) satisfy
    \[
    J(\hat x) \le J(\eta \mapsto L\eta + d) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- For the error $e = Ly + d - x$, $\mathbb{E}\lVert e\rVert_2^2 =
    \operatorname{tr}\operatorname{cov}(e) + \lVert\mathbb{E}[e]\rVert_2^2$. By
    \cref{thm:covMat-affine-sub-eq-completed-square} and \cref{thm:meanVec-affine-sub},
    \[
    J(\eta \mapsto L\eta + d) = \operatorname{tr}\bigl((L - L^\star)\Sigma_y(L -
    L^\star)^{\mathsf{T}}\bigr) + \operatorname{tr}\Lambda + \lVert L\mu_y + d - \mu_x\rVert_2^2
    \ge \operatorname{tr}\Lambda ,
    \]
    the trace of a positive semidefinite matrix being nonnegative; and
    $\operatorname{tr}\Lambda = J(\hat x)$ by \cref{thm:mse-minVarianceLinearEstimator}. -/)]
theorem mse_minVarianceLinearEstimator_le [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    mse φs x y ≤ mse (fun η => L *ᵥ η + d) x y :=
  ((minVarianceLinearEstimator_spec x y hx hy hSy).2.2.1 L d).1

-- The minimizer of the mean-square error among linear estimators is unique
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, a linear estimator
`φ(η) = Lη + d` with the same mean-square error as `x̂(η) = μ_x + L⋆(η - μ_y)`,
`L⋆ = Σ_xyΣ_y⁻¹`, is `x̂`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:eq-minVarianceLinearEstimator-of-mse-eq"
  (title := "The mean-square error has a unique minimizer among linear estimators")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariance $\Sigma_y > 0$ (\cref{def:covMat}) and cross-covariance
    $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$. If $L \in \mathbb{R}^{n\times m}$ and
    $d \in \mathbb{R}^n$ satisfy $J(\eta \mapsto L\eta + d) = J(\hat x)$ (\cref{def:mse}), then
    \[
    L\eta + d = \hat x(\eta) \quad\text{for all } \eta \in \mathbb{R}^m .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- In the decomposition of the proof of
    \cref{thm:mse-minVarianceLinearEstimator-le}, equality forces both nonnegative terms to
    vanish. A zero trace of $(L - L^\star)\Sigma_y(L - L^\star)^{\mathsf{T}}$ forces
    $L = L^\star$ as $\Sigma_y > 0$ (each diagonal entry is $r_i^{\mathsf{T}}\Sigma_yr_i \ge 0$),
    and $L\mu_y + d - \mu_x = 0$ then gives $d = \mu_x - L^\star\mu_y$, so
    $L\eta + d = \hat x(\eta)$. -/)]
theorem eq_minVarianceLinearEstimator_of_mse_eq [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    mse (fun η => L *ᵥ η + d) x y = mse φs x y → (fun η => L *ᵥ η + d) = φs :=
  ((minVarianceLinearEstimator_spec x y hx hy hSy).2.2.1 L d).2

-- The minimum mean-square error among linear estimators is tr Λ
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, the estimator
`x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`, has mean-square error `J(x̂) = tr Λ`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.1. -/
@[blueprint "thm:mse-minVarianceLinearEstimator"
  (title := "The mean-square error of the minimum-variance linear estimator")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariances $\Sigma_x$, $\Sigma_y$ (\cref{def:covMat}) with
    $\Sigma_y > 0$, and cross-covariance $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put
    $L^\star = \Sigma_{xy}\Sigma_y^{-1}$,
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$ and
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. Then the
    mean-square error (\cref{def:mse}) of $\hat x$ is
    \[
    J(\hat x) = \operatorname{tr}\Lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.1.
  -/)
  (proof := /-- For an error $e$ with finite second moments,
    $\mathbb{E}\lVert e\rVert_2^2 = \operatorname{tr}\operatorname{cov}(e) +
    \lVert\mathbb{E}[e]\rVert_2^2$. The error of $\hat x$ has mean $0$
    (\cref{thm:minVarianceLinearEstimator-unbiased}) and covariance $\Lambda$
    (\cref{thm:covMat-minVarianceLinearEstimator-error}). -/)]
theorem mse_minVarianceLinearEstimator [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    mse φs x y = trace Λ :=
  (minVarianceLinearEstimator_spec x y hx hy hSy).2.2.2

/-! ### The orthogonality principle (Proposition 24.2) -/

-- The error of the minimum-variance linear estimator is uncorrelated with y
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, the error of the
estimator `x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`, is uncorrelated with the measurement:
`E[(x̂(y) - x)(y - μ_y)ᵀ] = 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.2. -/
@[blueprint "thm:minVarianceLinearEstimator-error-uncorrelated"
  (title := "Orthogonality: the error is uncorrelated with the measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariance $\Sigma_y > 0$ (\cref{def:covMat}) and cross-covariance
    $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$. Then
    \[
    \mathbb{E}\bigl[(\hat x(y) - x)(y - \mu_y)^{\mathsf{T}}\bigr] = 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.2.
  -/)
  (proof := /-- The error $e = \hat x(y) - x = L^\star(y - \mu_y) - (x - \mu_x)$ has mean zero,
    so $\mathbb{E}[e(y - \mu_y)^{\mathsf{T}}]$ is its cross-covariance with $y$, which is
    $L^\star\Sigma_y - \Sigma_{xy} = \Sigma_{xy}\Sigma_y^{-1}\Sigma_y - \Sigma_{xy} = 0$. -/)]
theorem minVarianceLinearEstimator_error_uncorrelated
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    Matrix.of (fun i j => ∫ ω, (φs (y ω) - x ω) i * (y ω j - meanVec y j)) = 0 :=
  (linearEstimator_orthogonality x y hx hy hSy).2.1

-- An unbiased linear estimator with error uncorrelated with y is the minimum-variance one
/-- For random vectors `x`, `y` with finite second moments and `Σ_y > 0`, an unbiased linear
estimator `Ly + d` whose error is uncorrelated with `y`, `E[(Ly + d - x)(y - μ_y)ᵀ] = 0`, is
the estimator `x̂(η) = μ_x + L⋆(η - μ_y)`, `L⋆ = Σ_xyΣ_y⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.2. -/
@[blueprint "thm:eq-minVarianceLinearEstimator-of-uncorrelated"
  (title := "Orthogonality characterizes the minimum-variance linear estimator")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}), means $\mu_x$, $\mu_y$
    (\cref{def:meanVec}), covariance $\Sigma_y > 0$ (\cref{def:covMat}) and cross-covariance
    $\Sigma_{xy}$ (\cref{def:crossCovMat}). Put $L^\star = \Sigma_{xy}\Sigma_y^{-1}$ and
    $\hat x(\eta) = \mu_x + L^\star(\eta - \mu_y)$. If $L \in \mathbb{R}^{n\times m}$ and
    $d \in \mathbb{R}^n$ satisfy $\mathbb{E}[Ly + d - x] = 0$ and
    $\mathbb{E}\bigl[(Ly + d - x)(y - \mu_y)^{\mathsf{T}}\bigr] = 0$, then
    \[
    L\eta + d = \hat x(\eta) \quad\text{for all } \eta \in \mathbb{R}^m .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.2.
  -/)
  (proof := /-- The error $e = Ly + d - x$ has mean zero, so
    $\mathbb{E}[e(y - \mu_y)^{\mathsf{T}}]$ is its cross-covariance with $y$, namely
    $L\Sigma_y - \Sigma_{xy}$. Its vanishing gives $L = \Sigma_{xy}\Sigma_y^{-1} = L^\star$, and
    unbiasedness, $L\mu_y + d - \mu_x = 0$ (\cref{thm:meanVec-affine-sub}), gives
    $d = \mu_x - L^\star\mu_y$. -/)]
theorem eq_minVarianceLinearEstimator_of_uncorrelated
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hSy : (covMat y).PosDef)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ)
    (h₁ : meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0)
    (h₂ : Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) = 0) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    (fun η => L *ᵥ η + d) = φs :=
  (linearEstimator_orthogonality x y hx hy hSy).2.2 L d h₁ h₂

/-! ### The linear measurement estimator (Theorem 24.2) -/

-- The optimal gain for a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments, `y = Cx + v` and
`CΣ_xCᵀ + Σ_v > 0`, the gain `L⋆ = Σ_xyΣ_y⁻¹` of Theorem 24.1 is
`L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.2. -/
@[blueprint "thm:linearMeasurement-gain"
  (title := "The optimal gain for a linear measurement")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), with covariances $\Sigma_x$, $\Sigma_v$
    (\cref{def:covMat}), let $C \in \mathbb{R}^{m\times n}$ with
    $C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$, and let $y = Cx + v$. Then
    \[
    \Sigma_{xy}\Sigma_y^{-1} = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.2.
  -/)
  (proof := /-- Substitute $\Sigma_{xy} = \Sigma_xC^{\mathsf{T}}$
    (\cref{thm:crossCovMat-linearMeasurement}) and
    $\Sigma_y = C\Sigma_xC^{\mathsf{T}} + \Sigma_v$ (\cref{thm:covMat-linearMeasurement}). -/)]
theorem linearMeasurement_gain [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    crossCovMat x y * (covMat y)⁻¹ = covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ :=
  (linearMeasurement_estimator x v hx hv hxv C hpos).1

-- The minimum error covariance for a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments, `y = Cx + v` and
`CΣ_xCᵀ + Σ_v > 0`, the matrix `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ` of Theorem 24.1 is
`Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.2. -/
@[blueprint "thm:linearMeasurement-errorCov"
  (title := "The minimum error covariance for a linear measurement")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), with covariances $\Sigma_x$, $\Sigma_v$
    (\cref{def:covMat}), let $C \in \mathbb{R}^{m\times n}$ with
    $C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$, and let $y = Cx + v$. Then
    \[
    \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}
    = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.2.
  -/)
  (proof := /-- Substitute $\Sigma_{xy} = \Sigma_xC^{\mathsf{T}}$
    (\cref{thm:crossCovMat-linearMeasurement}), so
    $\Sigma_{xy}^{\mathsf{T}} = C\Sigma_x$ as $\Sigma_x$ is symmetric, and
    $\Sigma_y = C\Sigma_xC^{\mathsf{T}} + \Sigma_v$ (\cref{thm:covMat-linearMeasurement}). -/)]
theorem linearMeasurement_errorCov [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ =
      covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x :=
  (linearMeasurement_estimator x v hx hv hxv C hpos).2.1

-- The minimum-variance estimate from a linear measurement
/-- If `x`, `v` are uncorrelated random vectors with finite second moments, `y = Cx + v` and
`CΣ_xCᵀ + Σ_v > 0`, the minimum-variance linear estimate `μ_x + Σ_xyΣ_y⁻¹(y - μ_y)` of
Theorem 24.1 is `x̂ = μ_x + L(y - Cμ_x - v̄)`, `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, at every outcome.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.2. -/
@[blueprint "thm:linearMeasurement-estimate"
  (title := "The minimum-variance estimate from a linear measurement")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), with means $\mu_x$, $\bar v$
    (\cref{def:meanVec}) and covariances $\Sigma_x$, $\Sigma_v$ (\cref{def:covMat}), let
    $C \in \mathbb{R}^{m\times n}$ with $C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$, let $y = Cx + v$
    and $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$. Then at every
    outcome $\omega$,
    \[
    \mu_x + \Sigma_{xy}\Sigma_y^{-1}\bigl(y(\omega) - \mu_y\bigr)
    = \mu_x + L\bigl(y(\omega) - C\mu_x - \bar v\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.2.
  -/)
  (proof := /-- $\Sigma_{xy}\Sigma_y^{-1} = L$ by \cref{thm:linearMeasurement-gain} and
    $\mu_y = C\mu_x + \bar v$ by \cref{thm:meanVec-linearMeasurement}. -/)]
theorem linearMeasurement_estimate [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (hpos : (C * covMat x * Cᵀ + covMat v).PosDef) (ω : Ω) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    let L := covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹
    meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) =
      meanVec x + L *ᵥ (y ω - C *ᵥ meanVec x - meanVec v) :=
  (linearMeasurement_estimator x v hx hv hxv C hpos).2.2.1 ω

-- The error covariance of the linear measurement estimator
/-- If `x`, `v` are uncorrelated random vectors with finite second moments, `y = Cx + v` and
`CΣ_xCᵀ + Σ_v > 0`, the estimator `x̂ = μ_x + L(y - Cμ_x - v̄)`, `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`,
has error covariance `Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.2. -/
@[blueprint "thm:covMat-linearMeasurement-error"
  (title := "The error covariance of the linear measurement estimator")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), with means $\mu_x$, $\bar v$
    (\cref{def:meanVec}) and covariances $\Sigma_x$, $\Sigma_v$ (\cref{def:covMat}), let
    $C \in \mathbb{R}^{m\times n}$ with $C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$, and let
    $y = Cx + v$. Put $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$,
    $\hat x = \mu_x + L(y - C\mu_x - \bar v)$ and
    $\Lambda = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x$.
    Then
    \[
    \operatorname{cov}(\hat x - x) = \Lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.2.
  -/)
  (proof := /-- By \cref{thm:linearMeasurement-estimate}, $\hat x - x = Ly + (\mu_x - L\mu_y) - x$
    is the error of a linear estimator whose gain is $L = \Sigma_{xy}\Sigma_y^{-1}$
    (\cref{thm:linearMeasurement-gain}), and $\Sigma_y = C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$.
    By \cref{thm:covMat-affine-sub-eq-completed-square} its covariance is
    $\Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$, which is $\Lambda$ by
    \cref{thm:linearMeasurement-errorCov}. -/)]
theorem covMat_linearMeasurement_error [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    let L := covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹
    let Λ := covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x
    let xh : Ω → Fin n → ℝ := fun ω => meanVec x + L *ᵥ (y ω - C *ᵥ meanVec x - meanVec v)
    covMat (fun ω => xh ω - x ω) = Λ :=
  (linearMeasurement_estimator x v hx hv hxv C hpos).2.2.2.1

-- The linear measurement error covariance is at most the prior covariance
/-- If `x`, `v` are uncorrelated random vectors with finite second moments and
`CΣ_xCᵀ + Σ_v > 0`, then `Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x ≤ Σ_x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.2. -/
@[blueprint "thm:linearMeasurement-errorCov-le"
  (title := "The linear measurement error covariance is at most the prior covariance")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $v \in \mathbb{R}^m$ be random vectors with
    finite second moments (\cref{def:hasFiniteSecondMoments}) that are uncorrelated,
    $\Sigma_{xv} = 0$ (\cref{def:crossCovMat}), with covariances $\Sigma_x$, $\Sigma_v$
    (\cref{def:covMat}), and let $C \in \mathbb{R}^{m\times n}$ with
    $C\Sigma_xC^{\mathsf{T}} + \Sigma_v > 0$. Then
    \[
    \Lambda = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x
    \le \Sigma_x .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.2.
  -/)
  (proof := /-- As $\Sigma_x$ is symmetric,
    \[
    \Sigma_x - \Lambda
    = (C\Sigma_x)^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}(C\Sigma_x) ,
    \]
    and the inverse of a positive definite matrix is positive definite, so
    $\Sigma_x - \Lambda \ge 0$. -/)]
theorem linearMeasurement_errorCov_le [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (v : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hv : HasFiniteSecondMoments v) (hxv : crossCovMat x v = 0)
    (C : Matrix (Fin m) (Fin n) ℝ) (hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let Λ := covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x
    (covMat x - Λ).PosSemidef :=
  (linearMeasurement_estimator x v hx hv hxv C hpos).2.2.2.2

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

open Matrix Filter Topology
open scoped Matrix

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 24 results, one theorem per part (the information form, regularized least
squares, ridge regression, the least-squares limits, the Schur complement)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Proposition 24.3 (`linearMeasurement_information_form`, wrapped by
`information`), Theorem 24.3 (`regularizedLeastSquares_estimator`, wrapped by `regls`),
Corollary 24.1 (`ridge_estimator`, wrapped by `ridge`), Proposition 24.4
(`linearMeasurement_limit_uninformative` and `linearMeasurement_limit_noiseFree`, wrapped by
`limits_prior` and `limits_noisefree`) and Lemma 24.3 (`fromBlocks_schur_factorization`).

Parts that get no theorem here. Of Proposition 24.3, `Λ = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹` is the Woodbury
identity (Mathlib's `Matrix.add_mul_mul_inv_eq_sub`). Of Proposition 24.4, the two `Σ = I` cases
are ControlLib's least-squares and minimum-norm results: `(CᵀC)⁻¹Cᵀy` is the least-squares
solution (`Matrix.pseudoinverse_eq_inv_mul_transpose`,
`Matrix.isMinOn_norm_sub_mulVec_iff_eq_of_rank_eq_card_cols`) and `Cᵀ(CCᵀ)⁻¹y` the minimum-norm
solution (`Matrix.pseudoinverse_eq_transpose_mul_inv`, `LinearMap.apply_minNorm`,
`LinearMap.norm_minNorm_lt`). Of Lemma 24.3, the factorization, the determinant and the block
inverse are Mathlib's `Matrix.fromBlocks_eq_of_invertible₂₂`, `Matrix.det_fromBlocks₂₂` and
`Matrix.invOf_fromBlocks₂₂_eq`.

Conventions: `Σ > 0` is `PosDef`, which includes symmetry; the measured value of `y` is `η`; the
gain and error covariance are the formulas `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹` and
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x` of Theorem 24.2. -/

/-! ### The information form (Proposition 24.3) -/

-- The gain in information form
/-- For `Σ_x > 0` and `Σ_v > 0`, the gain `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹` of the linear-measurement
estimator is `L = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹CᵀΣ_v⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.3. -/
@[blueprint "thm:linearMeasurement-gain-eq-informationForm"
  (title := "The gain in information form")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$ and $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    and let $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$. Then
    \[
    L = \bigl(C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1}\bigr)^{-1}C^{\mathsf{T}}\Sigma_v^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.3.
  -/)
  (proof := /-- Write $S = C\Sigma_xC^{\mathsf{T}} + \Sigma_v$ and
    $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1}$. Both are positive definite
    ($S \ge \Sigma_v > 0$ and $G \ge \Sigma_x^{-1} > 0$, since $C\Sigma_xC^{\mathsf{T}} \ge 0$ and
    $C^{\mathsf{T}}\Sigma_v^{-1}C \ge 0$), hence invertible. The two expressions agree if
    $G\Sigma_xC^{\mathsf{T}} = C^{\mathsf{T}}\Sigma_v^{-1}S$ (multiply on the left by $G$ and on
    the right by $S$), and both sides expand to
    $C^{\mathsf{T}}\Sigma_v^{-1}C\Sigma_xC^{\mathsf{T}} + C^{\mathsf{T}}$. -/)]
theorem linearMeasurement_gain_eq_informationForm (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ :=
  (linearMeasurement_information_form Sx Sv C hSx hSv).1

-- The inverse error covariance is the information matrix
/-- For `Σ_x > 0` and `Σ_v > 0`, the error covariance `Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x` of
the linear-measurement estimator has inverse `Λ⁻¹ = Σ_x⁻¹ + CᵀΣ_v⁻¹C`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.3. -/
@[blueprint "thm:linearMeasurement-errorCov-inv-eq"
  (title := "The inverse error covariance in information form")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$ and $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    and let
    $\Lambda = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x$.
    Then
    \[
    \Lambda^{-1} = \Sigma_x^{-1} + C^{\mathsf{T}}\Sigma_v^{-1}C .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.3.
  -/)
  (proof := /-- Let $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1} > 0$ and
    $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$, so that
    $\Lambda = (I - LC)\Sigma_x$. By \cref{thm:linearMeasurement-gain-eq-informationForm},
    $L = G^{-1}C^{\mathsf{T}}\Sigma_v^{-1}$, so
    $I - LC = G^{-1}(G - C^{\mathsf{T}}\Sigma_v^{-1}C) = G^{-1}\Sigma_x^{-1}$ and
    $\Lambda = G^{-1}$ (the Woodbury identity). Hence
    $\Lambda^{-1} = G = \Sigma_x^{-1} + C^{\mathsf{T}}\Sigma_v^{-1}C$. -/)]
theorem linearMeasurement_errorCov_inv_eq (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) :
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C :=
  (linearMeasurement_information_form Sx Sv C hSx hSv).2.2.1

-- The gain from the error covariance
/-- For `Σ_x > 0` and `Σ_v > 0`, the gain `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹` and the error covariance
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x` of the linear-measurement estimator satisfy
`L = ΛCᵀΣ_v⁻¹`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.3. -/
@[blueprint "thm:linearMeasurement-gain-eq-errorCov-mul"
  (title := "The gain from the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$ and $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    and let $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$ and
    $\Lambda = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x$.
    Then
    \[
    L = \Lambda C^{\mathsf{T}}\Sigma_v^{-1} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.3.
  -/)
  (proof := /-- With $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1}$,
    \cref{thm:linearMeasurement-gain-eq-informationForm} gives
    $L = G^{-1}C^{\mathsf{T}}\Sigma_v^{-1}$ and the proof of
    \cref{thm:linearMeasurement-errorCov-inv-eq} gives $\Lambda = G^{-1}$, so
    $L = \Lambda C^{\mathsf{T}}\Sigma_v^{-1}$. -/)]
theorem linearMeasurement_gain_eq_errorCov_mul (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    L = Λ * Cᵀ * Sv⁻¹ :=
  (linearMeasurement_information_form Sx Sv C hSx hSv).2.2.2

/-! ### Regularized least squares (Theorem 24.3) -/

-- The estimate minimizes the regularized least-squares cost
/-- For `Σ_x > 0`, `Σ_v > 0`, any prior mean `μ_x`, noise mean `v̄` and measured value `η`, the
estimate `x̂ = μ_x + L(η - Cμ_x - v̄)`, `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, minimizes the regularized
least-squares cost `J(z) = (η - v̄ - Cz)ᵀΣ_v⁻¹(η - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` over all
`z ∈ ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.3. -/
@[blueprint "thm:regularizedLeastSquares-estimate-le"
  (title := "The estimate minimizes the regularized least-squares cost")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$, $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $\mu_x \in \mathbb{R}^n$ and $\bar v, \eta \in \mathbb{R}^m$. Let
    $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$,
    $\hat x = \mu_x + L(\eta - C\mu_x - \bar v)$ and
    \[
    J(z) = (\eta - \bar v - Cz)^{\mathsf{T}}\Sigma_v^{-1}(\eta - \bar v - Cz)
    + (z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(z - \mu_x) \qquad (z \in \mathbb{R}^n) .
    \]
    Then $J(\hat x) \le J(z)$ for every $z \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.3.
  -/)
  (proof := /-- Write $r = \eta - \bar v$ and $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1}$.
    Expanding, $J(z) = z^{\mathsf{T}} Gz + 2b^{\mathsf{T}} z + c$ with
    $b = -(C^{\mathsf{T}}\Sigma_v^{-1}r + \Sigma_x^{-1}\mu_x)$ and a constant $c$. By the
    information form (\cref{thm:linearMeasurement-gain-eq-informationForm},
    \cref{thm:linearMeasurement-errorCov-inv-eq}), $G^{-1}C^{\mathsf{T}}\Sigma_v^{-1} = L$ and
    $G^{-1}\Sigma_x^{-1} = I - LC$, so $G\hat x = -b$. Then for every $h$,
    \[
    J(\hat x + h) = J(\hat x) + 2(G\hat x + b)^{\mathsf{T}} h + h^{\mathsf{T}} Gh
    = J(\hat x) + h^{\mathsf{T}} Gh \ge J(\hat x) ,
    \]
    since $G > 0$. -/)]
theorem regularizedLeastSquares_estimate_le (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) (μx : Fin n → ℝ) (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    ∀ z, J xh ≤ J z :=
  (regularizedLeastSquares_estimator Sx Sv C hSx hSv μx vbar η).1

-- The estimate is the only minimizer of the regularized least-squares cost
/-- For `Σ_x > 0`, `Σ_v > 0`, any `μ_x`, `v̄` and measured value `η`: every `z` with
`J(z) = J(x̂)` is `x̂`, where `x̂ = μ_x + L(η - Cμ_x - v̄)`, `L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, and
`J(z) = (η - v̄ - Cz)ᵀΣ_v⁻¹(η - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)`. With
`regularizedLeastSquares_estimate_le`, `x̂` is the unique minimizer of `J`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.3. -/
@[blueprint "thm:regularizedLeastSquares-eq-estimate-of-cost-eq"
  (title := "The regularized least-squares minimizer is unique")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$, $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $\mu_x \in \mathbb{R}^n$ and $\bar v, \eta \in \mathbb{R}^m$. Let
    $L = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}$,
    $\hat x = \mu_x + L(\eta - C\mu_x - \bar v)$ and
    \[
    J(z) = (\eta - \bar v - Cz)^{\mathsf{T}}\Sigma_v^{-1}(\eta - \bar v - Cz)
    + (z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(z - \mu_x) \qquad (z \in \mathbb{R}^n) .
    \]
    If $z \in \mathbb{R}^n$ and $J(z) = J(\hat x)$, then $z = \hat x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.3.
  -/)
  (proof := /-- As in the proof of \cref{thm:regularizedLeastSquares-estimate-le},
    $J(z) = J(\hat x) + (z - \hat x)^{\mathsf{T}} G(z - \hat x)$ with
    $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1} > 0$. If $J(z) = J(\hat x)$, then
    $(z - \hat x)^{\mathsf{T}} G(z - \hat x) = 0$, and $G > 0$ forces $z = \hat x$. -/)]
theorem regularizedLeastSquares_eq_estimate_of_cost_eq (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) (μx : Fin n → ℝ) (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    ∀ z, J z = J xh → z = xh :=
  (regularizedLeastSquares_estimator Sx Sv C hSx hSv μx vbar η).2.1

-- The Hessian of the regularized least-squares cost
/-- For `Σ_x > 0`, `Σ_v > 0`, any `μ_x`, `v̄` and measured value `η`, the regularized
least-squares cost `J(z) = (η - v̄ - Cz)ᵀΣ_v⁻¹(η - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` has
Hessian `2Λ⁻¹`, `Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x`: its second difference is
`J(z + h) + J(z - h) - 2J(z) = hᵀ(2Λ⁻¹)h` for all `z`, `h`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.3. -/
@[blueprint "thm:regularizedLeastSquares-hessian"
  (title := "The Hessian of the regularized least-squares cost")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$, $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$,
    $\mu_x \in \mathbb{R}^n$ and $\bar v, \eta \in \mathbb{R}^m$. Let
    $\Lambda = \Sigma_x - \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}C\Sigma_x$
    and
    \[
    J(z) = (\eta - \bar v - Cz)^{\mathsf{T}}\Sigma_v^{-1}(\eta - \bar v - Cz)
    + (z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(z - \mu_x) \qquad (z \in \mathbb{R}^n) .
    \]
    Then the Hessian of $J$ is $2\Lambda^{-1}$: for all $z, h \in \mathbb{R}^n$,
    \[
    J(z + h) + J(z - h) - 2J(z) = h^{\mathsf{T}}\bigl(2\Lambda^{-1}\bigr)h .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.3.
  -/)
  (proof := /-- $J$ is the quadratic $z^{\mathsf{T}} Gz + 2b^{\mathsf{T}} z + c$ with
    $G = C^{\mathsf{T}}\Sigma_v^{-1}C + \Sigma_x^{-1}$, so the linear and constant terms cancel in
    the second difference and $J(z + h) + J(z - h) - 2J(z) = 2h^{\mathsf{T}} Gh$. By
    \cref{thm:linearMeasurement-errorCov-inv-eq}, $G = \Lambda^{-1}$. -/)]
theorem regularizedLeastSquares_hessian (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (hSx : Sx.PosDef)
    (hSv : Sv.PosDef) (μx : Fin n → ℝ) (vbar η : Fin m → ℝ) :
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    ∀ z h, J (z + h) + J (z - h) - 2 * J z = h ⬝ᵥ ((2 • Λ⁻¹) *ᵥ h) :=
  (regularizedLeastSquares_estimator Sx Sv C hSx hSv μx vbar η).2.2

/-! ### Ridge regression (Corollary 24.1) -/

-- The ridge estimate
/-- For `α, β > 0`, `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I` and `Σ_v = β²I`, the linear-measurement
estimate `x̂ = 0 + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - C0 - 0)` is the ridge estimate
`x̂ = (CᵀC + (β/α)²I)⁻¹Cᵀη`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.1. -/
@[blueprint "thm:ridge-estimate-eq"
  (title := "The ridge estimate")
  (latexEnv := "corollary")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\alpha, \beta > 0$ and
    $\eta \in \mathbb{R}^m$, and put $\Sigma_x = \alpha^2I_n$, $\Sigma_v = \beta^2I_m$,
    $\mu_x = 0$, $\bar v = 0$. The estimate
    $\hat x = \mu_x + \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}
    (\eta - C\mu_x - \bar v)$ is
    \[
    \hat x = \bigl(C^{\mathsf{T}} C + (\beta/\alpha)^2I\bigr)^{-1}C^{\mathsf{T}}\eta .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.1.
  -/)
  (proof := /-- By \cref{thm:linearMeasurement-gain-eq-informationForm} with
    $\Sigma_x^{-1} = \alpha^{-2}I$ and $\Sigma_v^{-1} = \beta^{-2}I$,
    $\hat x = (\beta^{-2}C^{\mathsf{T}} C + \alpha^{-2}I)^{-1}\beta^{-2}C^{\mathsf{T}}\eta$; pulling
    the factor $\beta^{-2}$ out of the inverse gives
    $\bigl(C^{\mathsf{T}} C + (\beta/\alpha)^2I\bigr)^{-1}C^{\mathsf{T}}\eta$. -/)]
theorem ridge_estimate_eq (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    xh = (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) :=
  (ridge_estimator C α β hα hβ η).1

-- The ridge estimate minimizes the ridge cost
/-- For `α, β > 0`, `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I` and `Σ_v = β²I`, the linear-measurement
estimate `x̂ = 0 + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - C0 - 0)` minimizes the ridge cost
`K(z) = ‖η - Cz‖₂² + (β/α)²‖z‖₂²` over all `z ∈ ℝⁿ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.1. -/
@[blueprint "thm:ridge-estimate-le"
  (title := "The ridge estimate minimizes the ridge cost")
  (latexEnv := "corollary")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\alpha, \beta > 0$ and
    $\eta \in \mathbb{R}^m$, and put $\Sigma_x = \alpha^2I_n$, $\Sigma_v = \beta^2I_m$,
    $\mu_x = 0$, $\bar v = 0$. Let
    $\hat x = \mu_x + \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}
    (\eta - C\mu_x - \bar v)$ and
    \[
    K(z) = \lVert \eta - Cz\rVert_2^2 + (\beta/\alpha)^2\lVert z\rVert_2^2
    \qquad (z \in \mathbb{R}^n) .
    \]
    Then $K(\hat x) \le K(z)$ for every $z \in \mathbb{R}^n$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.1.
  -/)
  (proof := /-- With these data the regularized least-squares cost of
    \cref{thm:regularizedLeastSquares-estimate-le} is
    $J(z) = \beta^{-2}\lVert \eta - Cz\rVert_2^2 + \alpha^{-2}\lVert z\rVert_2^2$, so
    $K = \beta^2J$. Since $\beta^2 > 0$ and $J(\hat x) \le J(z)$ for all $z$, also
    $K(\hat x) \le K(z)$. -/)]
theorem ridge_estimate_le (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    ∀ z, K xh ≤ K z :=
  (ridge_estimator C α β hα hβ η).2.1

-- The ridge estimate is the only minimizer of the ridge cost
/-- For `α, β > 0`, `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I` and `Σ_v = β²I`: every `z` with
`K(z) = K(x̂)` is `x̂`, where `x̂ = 0 + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - C0 - 0)` and
`K(z) = ‖η - Cz‖₂² + (β/α)²‖z‖₂²`. With `ridge_estimate_le`, `x̂` is the unique minimizer of `K`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.1. -/
@[blueprint "thm:ridge-eq-estimate-of-cost-eq"
  (title := "The ridge minimizer is unique")
  (latexEnv := "corollary")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$, $\alpha, \beta > 0$ and
    $\eta \in \mathbb{R}^m$, and put $\Sigma_x = \alpha^2I_n$, $\Sigma_v = \beta^2I_m$,
    $\mu_x = 0$, $\bar v = 0$. Let
    $\hat x = \mu_x + \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}} + \Sigma_v)^{-1}
    (\eta - C\mu_x - \bar v)$ and
    \[
    K(z) = \lVert \eta - Cz\rVert_2^2 + (\beta/\alpha)^2\lVert z\rVert_2^2
    \qquad (z \in \mathbb{R}^n) .
    \]
    If $z \in \mathbb{R}^n$ and $K(z) = K(\hat x)$, then $z = \hat x$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.1.
  -/)
  (proof := /-- As in the proof of \cref{thm:ridge-estimate-le}, $K = \beta^2J$ with $J$ the
    regularized least-squares cost and $\beta^2 > 0$, so $K(z) = K(\hat x)$ gives
    $J(z) = J(\hat x)$, and \cref{thm:regularizedLeastSquares-eq-estimate-of-cost-eq} gives
    $z = \hat x$. -/)]
theorem ridge_eq_estimate_of_cost_eq (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (hα : 0 < α)
    (hβ : 0 < β) (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    ∀ z, K z = K xh → z = xh :=
  (ridge_estimator C α β hα hβ η).2.2

/-! ### The least-squares limits (Proposition 24.4) -/

-- Uninformative prior: the estimate tends to the weighted least-squares solution
/-- With `v̄ = 0`, `Σ_v > 0`, `C` of full column rank `n` and prior covariance `Σ_x = α²Σ₀`,
`Σ₀ > 0`: as `α → ∞`, the estimate `x̂(α) = μ_x + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - Cμ_x)` tends to the
weighted least-squares solution `(CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹η`, for any prior mean `μ_x`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:tendsto-linearMeasurement-estimate-atTop"
  (title := "Uninformative prior: limit of the estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $n$, let
    $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and
    $\Sigma_0 = \Sigma_0^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$, and let
    $\mu_x \in \mathbb{R}^n$, $\eta \in \mathbb{R}^m$. For $\alpha \in \mathbb{R}$ put
    \[
    \hat x(\alpha) = \mu_x + (\alpha^2\Sigma_0)C^{\mathsf{T}}
    \bigl(C(\alpha^2\Sigma_0)C^{\mathsf{T}} + \Sigma_v\bigr)^{-1}(\eta - C\mu_x) .
    \]
    Then
    \[
    \hat x(\alpha) \to \bigl(C^{\mathsf{T}}\Sigma_v^{-1}C\bigr)^{-1}C^{\mathsf{T}}\Sigma_v^{-1}\eta
    \qquad (\alpha \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- Since $C$ has full column rank, $C^{\mathsf{T}}\Sigma_v^{-1}C$ is positive
    definite. For $\alpha \ne 0$, the information form
    (\cref{thm:linearMeasurement-gain-eq-informationForm}) gives
    $\hat x(\alpha) = \mu_x + \Lambda_\alpha C^{\mathsf{T}}\Sigma_v^{-1}(\eta - C\mu_x)$ with
    $\Lambda_\alpha = (C^{\mathsf{T}}\Sigma_v^{-1}C + \alpha^{-2}\Sigma_0^{-1})^{-1}$. As
    $\alpha \to \infty$, $\alpha^{-2} \to 0$, and inversion is continuous at the invertible
    matrix $C^{\mathsf{T}}\Sigma_v^{-1}C$, so
    $\Lambda_\alpha \to (C^{\mathsf{T}}\Sigma_v^{-1}C)^{-1}$ and
    $\hat x(\alpha) \to \mu_x + (C^{\mathsf{T}}\Sigma_v^{-1}C)^{-1}C^{\mathsf{T}}
    \Sigma_v^{-1}(\eta - C\mu_x)
    = (C^{\mathsf{T}}\Sigma_v^{-1}C)^{-1}C^{\mathsf{T}}\Sigma_v^{-1}\eta$. -/)]
theorem tendsto_linearMeasurement_estimate_atTop (C : Matrix (Fin m) (Fin n) ℝ)
    (hC : C.rank = n) (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ)
    (hSv : Sv.PosDef) (hS0 : S0.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun α =>
      μx + ((α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    Tendsto xh atTop (𝓝 zwls) :=
  (linearMeasurement_limit_uninformative C hC Sv S0 hSv hS0 μx η).1

-- Uninformative prior: the error covariance tends to (CᵀΣ_v⁻¹C)⁻¹
/-- With `v̄ = 0`, `Σ_v > 0`, `C` of full column rank `n` and prior covariance `Σ_x = α²Σ₀`,
`Σ₀ > 0`: as `α → ∞`, the error covariance `Λ(α) = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x` tends to
`(CᵀΣ_v⁻¹C)⁻¹`. The bundle's prior mean `μ_x` and measured value `η` do not enter and are dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:tendsto-linearMeasurement-errorCov-atTop"
  (title := "Uninformative prior: limit of the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $n$, let
    $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and
    $\Sigma_0 = \Sigma_0^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$. For $\alpha \in \mathbb{R}$
    put
    \[
    \Lambda(\alpha) = \alpha^2\Sigma_0 - (\alpha^2\Sigma_0)C^{\mathsf{T}}
    \bigl(C(\alpha^2\Sigma_0)C^{\mathsf{T}} + \Sigma_v\bigr)^{-1}C(\alpha^2\Sigma_0) .
    \]
    Then
    \[
    \Lambda(\alpha) \to \bigl(C^{\mathsf{T}}\Sigma_v^{-1}C\bigr)^{-1} \qquad (\alpha \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- For $\alpha \ne 0$, the information form (Woodbury) gives
    $\Lambda(\alpha) = (C^{\mathsf{T}}\Sigma_v^{-1}C + \alpha^{-2}\Sigma_0^{-1})^{-1}$. Since $C$
    has full column rank, $C^{\mathsf{T}}\Sigma_v^{-1}C$ is positive definite, hence invertible;
    as $\alpha \to \infty$, $\alpha^{-2}\Sigma_0^{-1} \to 0$, and inversion is continuous at an
    invertible matrix. -/)]
theorem tendsto_linearMeasurement_errorCov_atTop (C : Matrix (Fin m) (Fin n) ℝ)
    (hC : C.rank = n) (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ)
    (hSv : Sv.PosDef) (hS0 : S0.PosDef) :
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun α =>
      α ^ 2 • S0 - (α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹ * C * (α ^ 2 • S0)
    Tendsto Λ atTop (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) :=
  (linearMeasurement_limit_uninformative C hC Sv S0 hSv hS0 0 0).2.1

-- The weighted least-squares solution
/-- For `C` of full column rank `n` and a weight `Σ_v > 0`, the vector
`z_wls = (CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹η` minimizes the weighted residual `(η - Cz)ᵀΣ_v⁻¹(η - Cz)` over all
`z ∈ ℝⁿ`: it is the weighted least-squares solution.

The bundle also carries a prior covariance `Σ₀ > 0` and a prior mean `μ_x`; this part does not
use them and drops them.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:weightedLeastSquares-solution-le"
  (title := "The weighted least-squares solution")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $n$, let
    $\Sigma_v = \Sigma_v^{\mathsf{T}} > 0$ in $\mathbb{R}^{m\times m}$ and $\eta \in \mathbb{R}^m$,
    and put $z_{\mathrm{wls}} =
    \bigl(C^{\mathsf{T}}\Sigma_v^{-1}C\bigr)^{-1}C^{\mathsf{T}}\Sigma_v^{-1}\eta$. Then for every
    $z \in \mathbb{R}^n$,
    \[
    (\eta - Cz_{\mathrm{wls}})^{\mathsf{T}}\Sigma_v^{-1}(\eta - Cz_{\mathrm{wls}})
    \le (\eta - Cz)^{\mathsf{T}}\Sigma_v^{-1}(\eta - Cz) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- Write $G = C^{\mathsf{T}}\Sigma_v^{-1}C$, positive definite because $C$ has full
    column rank, and $r = \eta - Cz_{\mathrm{wls}}$. Then
    $C^{\mathsf{T}}\Sigma_v^{-1}r = C^{\mathsf{T}}\Sigma_v^{-1}\eta - GG^{-1}C^{\mathsf{T}}
    \Sigma_v^{-1}\eta = 0$. For $z = z_{\mathrm{wls}} + d$,
    \[
    (\eta - Cz)^{\mathsf{T}}\Sigma_v^{-1}(\eta - Cz)
    = r^{\mathsf{T}}\Sigma_v^{-1}r - 2d^{\mathsf{T}} C^{\mathsf{T}}\Sigma_v^{-1}r
    + (Cd)^{\mathsf{T}}\Sigma_v^{-1}(Cd) \ge r^{\mathsf{T}}\Sigma_v^{-1}r ,
    \]
    since the middle term vanishes and $\Sigma_v^{-1} > 0$. -/)]
theorem weightedLeastSquares_solution_le (C : Matrix (Fin m) (Fin n) ℝ) (hC : C.rank = n)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (hSv : Sv.PosDef) (η : Fin m → ℝ) :
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    ∀ z, (η - C *ᵥ zwls) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) ≤ (η - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ z)) :=
  (linearMeasurement_limit_uninformative C hC Sv 1 hSv Matrix.PosDef.one 0 η).2.2.1

-- Noise-free measurement: limit of the estimate
/-- With `v̄ = 0`, `C` of full row rank `m`, `Σ_x > 0` and `Σ_v = β²I`: as `β → 0⁺`, the estimate
`x̂(β) = μ_x + Σ_xCᵀ(CΣ_xCᵀ + β²I)⁻¹(η - Cμ_x)` tends to
`μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(η - Cμ_x)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:tendsto-linearMeasurement-estimate-nhdsGT-zero"
  (title := "Noise-free measurement: limit of the estimate")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $m$, let
    $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$, and let
    $\mu_x \in \mathbb{R}^n$, $\eta \in \mathbb{R}^m$. For $\beta \in \mathbb{R}$ put
    \[
    \hat x(\beta) = \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}
    + \beta^2I\bigr)^{-1}(\eta - C\mu_x) .
    \]
    Then
    \[
    \hat x(\beta) \to \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}\bigr)^{-1}
    (\eta - C\mu_x) \qquad (\beta \to 0^+) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- Since $C$ has full row rank, $C^{\mathsf{T}}$ is injective, so
    $w^{\mathsf{T}} C\Sigma_xC^{\mathsf{T}} w > 0$ for $w \ne 0$: $C\Sigma_xC^{\mathsf{T}}$ is
    positive definite, hence invertible. As $\beta \to 0$,
    $C\Sigma_xC^{\mathsf{T}} + \beta^2I \to C\Sigma_xC^{\mathsf{T}}$, and inversion is continuous
    at an invertible matrix, so the gain converges and so does $\hat x(\beta)$. -/)]
theorem tendsto_linearMeasurement_estimate_nhdsGT_zero (C : Matrix (Fin m) (Fin n) ℝ)
    (hC : C.rank = m) (Sx : Matrix (Fin n) (Fin n) ℝ) (hSx : Sx.PosDef) (μx : Fin n → ℝ)
    (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun β =>
      μx + (Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ (η - C *ᵥ μx)
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    Tendsto xh (𝓝[>] 0) (𝓝 zs) :=
  (linearMeasurement_limit_noiseFree C hC Sx hSx μx η).1

-- Noise-free measurement: limit of the error covariance
/-- With `v̄ = 0`, `C` of full row rank `m`, `Σ_x > 0` and `Σ_v = β²I`: as `β → 0⁺`, the error
covariance `Λ(β) = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + β²I)⁻¹CΣ_x` tends to `Σ_x - Σ_xCᵀ(CΣ_xCᵀ)⁻¹CΣ_x`.
The bundle's prior mean `μ_x` and measured value `η` do not enter and are dropped.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:tendsto-linearMeasurement-errorCov-nhdsGT-zero"
  (title := "Noise-free measurement: limit of the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $m$ and let
    $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$. For $\beta \in \mathbb{R}$
    put
    \[
    \Lambda(\beta) = \Sigma_x - \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}
    + \beta^2I\bigr)^{-1}C\Sigma_x .
    \]
    Then
    \[
    \Lambda(\beta) \to \Sigma_x - \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}\bigr)^{-1}
    C\Sigma_x \qquad (\beta \to 0^+) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- As in the proof of \cref{thm:tendsto-linearMeasurement-estimate-nhdsGT-zero},
    $C\Sigma_xC^{\mathsf{T}}$ is positive definite, hence invertible, and
    $C\Sigma_xC^{\mathsf{T}} + \beta^2I \to C\Sigma_xC^{\mathsf{T}}$ as $\beta \to 0$; inversion
    is continuous at an invertible matrix and matrix products are continuous. -/)]
theorem tendsto_linearMeasurement_errorCov_nhdsGT_zero (C : Matrix (Fin m) (Fin n) ℝ)
    (hC : C.rank = m) (Sx : Matrix (Fin n) (Fin n) ℝ) (hSx : Sx.PosDef) :
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun β =>
      Sx - Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * C * Sx
    Tendsto Λ (𝓝[>] 0) (𝓝 (Sx - Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹ * C * Sx)) :=
  (linearMeasurement_limit_noiseFree C hC Sx hSx 0 0).2.1

-- Noise-free measurement: the limit fits the measurement exactly
/-- For `C` of full row rank `m` and `Σ_x > 0`, the noise-free limit
`ẑ = μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(η - Cμ_x)` satisfies `Cẑ = η` exactly.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:mulVec-noiseFreeEstimate-eq"
  (title := "Noise-free measurement: the limit fits the data")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $m$, let
    $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$, and let
    $\mu_x \in \mathbb{R}^n$, $\eta \in \mathbb{R}^m$. Put
    $\hat z = \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}\bigr)^{-1}
    (\eta - C\mu_x)$.
    Then $C\hat z = \eta$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- $C\Sigma_xC^{\mathsf{T}}$ is invertible (see the proof of
    \cref{thm:tendsto-linearMeasurement-estimate-nhdsGT-zero}), so
    $L_0 = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}})^{-1}$ satisfies $CL_0 = I$ and
    $C\hat z = C\mu_x + (\eta - C\mu_x) = \eta$. -/)]
theorem mulVec_noiseFreeEstimate_eq (C : Matrix (Fin m) (Fin n) ℝ) (hC : C.rank = m)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (hSx : Sx.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    C *ᵥ zs = η :=
  (linearMeasurement_limit_noiseFree C hC Sx hSx μx η).2.2.1

-- Noise-free measurement: the limit is the Σ_x⁻¹-closest solution to the prior mean
/-- For `C` of full row rank `m` and `Σ_x > 0`, the noise-free limit
`ẑ = μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(η - Cμ_x)` minimizes `(z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` among all solutions
`z` of `Cz = η`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.4. -/
@[blueprint "thm:noiseFreeEstimate-weightedNorm-le"
  (title := "Noise-free measurement: the limit is the closest solution to the prior mean")
  (latexEnv := "lemma")
  (statement := /-- Let $C \in \mathbb{R}^{m\times n}$ have rank $m$, let
    $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$, and let
    $\mu_x \in \mathbb{R}^n$, $\eta \in \mathbb{R}^m$. Put
    $\hat z = \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}}\bigr)^{-1}
    (\eta - C\mu_x)$.
    Then for every $z \in \mathbb{R}^n$ with $Cz = \eta$,
    \[
    (\hat z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(\hat z - \mu_x)
    \le (z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(z - \mu_x) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.4.
  -/)
  (proof := /-- Let $L_0 = \Sigma_xC^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}})^{-1}$, so
    $\hat z - \mu_x = L_0(\eta - C\mu_x)$ and $\Sigma_x^{-1}L_0 =
    C^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}})^{-1}$. If $Cz = \eta$, then $d = z - \hat z$ satisfies
    $Cd = 0$ (\cref{thm:mulVec-noiseFreeEstimate-eq}), and
    \[
    (z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(z - \mu_x)
    = (\hat z - \mu_x)^{\mathsf{T}}\Sigma_x^{-1}(\hat z - \mu_x)
    + 2d^{\mathsf{T}}\Sigma_x^{-1}L_0(\eta - C\mu_x) + d^{\mathsf{T}}\Sigma_x^{-1}d ,
    \]
    where the cross term is $2(Cd)^{\mathsf{T}}(C\Sigma_xC^{\mathsf{T}})^{-1}(\eta - C\mu_x) = 0$
    and $d^{\mathsf{T}}\Sigma_x^{-1}d \ge 0$. -/)]
theorem noiseFreeEstimate_weightedNorm_le (C : Matrix (Fin m) (Fin n) ℝ) (hC : C.rank = m)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (hSx : Sx.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    ∀ z, C *ᵥ z = η → (zs - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) ≤ (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx)) :=
  (linearMeasurement_limit_noiseFree C hC Sx hSx μx η).2.2.2.1

/-! ### The Schur complement (Lemma 24.3) -/

-- The Schur complement of a positive definite block matrix is positive definite
/-- If the symmetric block matrix `Σ = [Σ_x, Σ_xy; Σ_xyᵀ, Σ_y]` is positive definite, then so is
the Schur complement `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`. (Mathlib's `Matrix.PosDef.fromBlocks₂₂` is the
semidefinite version.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.3. -/
@[blueprint "thm:posDef-schurComplement-of-fromBlocks"
  (title := "The Schur complement is positive definite")
  (latexEnv := "lemma")
  (statement := /-- Let $\Sigma_x \in \mathbb{R}^{n\times n}$,
    $\Sigma_{xy} \in \mathbb{R}^{n\times m}$ and $\Sigma_y \in \mathbb{R}^{m\times m}$, and suppose
    \[
    \Sigma = \begin{bmatrix}\Sigma_x & \Sigma_{xy}\\ \Sigma_{xy}^{\mathsf{T}} &
    \Sigma_y\end{bmatrix}
    \]
    is symmetric positive definite. Then
    $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$ is symmetric positive
    definite.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.3.
  -/)
  (proof := /-- $\Sigma_y > 0$ as a principal submatrix of $\Sigma > 0$, so
    $L = \Sigma_{xy}\Sigma_y^{-1}$ is defined, and
    $\Sigma = \left[\begin{smallmatrix}I & L\\ 0 & I\end{smallmatrix}\right]
    \left[\begin{smallmatrix}\Lambda & 0\\ 0 & \Sigma_y\end{smallmatrix}\right]
    \left[\begin{smallmatrix}I & 0\\ L^{\mathsf{T}} & I\end{smallmatrix}\right]$. For $a \ne 0$
    put $c = -L^{\mathsf{T}} a$; then
    $\left[\begin{smallmatrix}I & 0\\ L^{\mathsf{T}} & I\end{smallmatrix}\right](a, c) = (a, 0)$
    and
    \[
    0 < (a, c)^{\mathsf{T}}\,\Sigma\,(a, c) = (a, 0)^{\mathsf{T}}
    \begin{bmatrix}\Lambda & 0\\ 0 & \Sigma_y\end{bmatrix}(a, 0) = a^{\mathsf{T}}\Lambda a ,
    \]
    so $\Lambda > 0$. Symmetry of $\Lambda$ follows from that of $\Sigma_x$ and $\Sigma_y$. -/)]
theorem posDef_schurComplement_of_fromBlocks (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    (Sx - Sxy * Sy⁻¹ * Sxyᵀ).PosDef :=
  (fromBlocks_schur_factorization Sx Sxy Sy hS).2.1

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

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

variable {n m p : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 24 results, one theorem per part (Gaussian random vectors)

Each theorem below is one part of one of George's results above (standardization, Lemma 24.2,
`isGaussianVec_standard`; confidence ellipsoids, Proposition 24.6,
`gaussian_confidence_ellipsoid`; the degenerate law, the remark after Theorem 24.4,
`isGaussianVecPSD_law`), stated as he states it and proved from it. Some parts get no theorem
here:
- Definition 24.2 (`isGaussianVec_spec`) is the unfolding of `IsGaussianVec` and `gaussianPdf`
  (`Iff.rfl`, and `gaussianPdf` with `Fintype.card (Fin n) = n`); the definitions are tagged in
  `attrs_C.lean`;
- Lemma 24.2(ii), `x ~ 𝒩(μ, GGᵀ) ↔ G⁻¹(x - μ) ~ 𝒩(0, I)`, is George's helper
  `isGaussianVec_affine_iff`, without the probability-space hypothesis (tagged in `attrs_C.lean`);
- for `Σ > 0` the extended law is the density law (second half of the remark after Theorem 24.4)
  is George's helper `gaussianMeasurePSD_eq_gaussianMeasure`, without the probability-space
  hypothesis (tagged in `attrs_C.lean`);
- Proposition 24.5 (`isGaussianVec_moments`) is Mathlib's, for the law and for every `Σ ≥ 0`:
  `ProbabilityTheory.IsGaussian.memLp_two_id`, `ProbabilityTheory.integral_id_multivariateGaussian`,
  `ProbabilityTheory.covariance_eval_multivariateGaussian`;
- Proposition 24.7 (`indepFun_of_gaussian_uncorrelated`) is Mathlib's
  `ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_eval`, with no `Σ > 0`.

Conventions: the probability space is `(Ω, volume)`; `x ~ 𝒩(μ, Σ)` is `IsGaussianVec x μ Σ`
(`Σ = Σᵀ > 0`, `x` measurable, law `gaussianMeasure μ Σ`); standard is `IsGaussianVec w 0 1`.
In Proposition 24.6 "`λ_min` along its eigenvector" is: the variance of `cᵀx` over unit vectors
`c` has least value `λᵢ` for any `λᵢ` below all others, attained at `uᵢ` (`IsLeast`); likewise for
`λ_max` (`IsGreatest`). The parts of Proposition 24.6 that do not involve `α` are proved from the
bundle at `α = 1` and drop `α`; the variance formula drops the spectral data and the unit length
of `c`, which it never uses. -/

/-! ### Standardization (Lemma 24.2) -/

-- The standard Gaussian has independent standard normal components
/-- A measurable `w : Ω → ℝⁿ` is standard, `w ~ 𝒩(0, Iₙ)`, if and only if its components
`w₁, …, wₙ` are independent and each has law `𝒩(0, 1)` (Mathlib's `gaussianReal 0 1`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.2. -/
@[blueprint "thm:isGaussianVec-zero-one-iff-iIndepFun"
  (title := "Standard Gaussian vectors have independent standard normal components")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and let
    $w : \Omega \to \mathbb{R}^n$ be measurable. Then $w \sim \mathcal{N}(0, I_n)$
    (\cref{def:isGaussianVec}) if and only if its components $w_1, \dots, w_n$ are (mutually)
    independent random variables and each $w_i$ has law $\mathcal{N}(0, 1)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.2.
  -/)
  (proof := /-- With $\mu = 0$ and $\Sigma = I$ the density (\cref{def:gaussianPdf}) is
    $(2\pi)^{-n/2}\exp(-\tfrac12\lVert v\rVert_2^2) = \prod_{i=1}^n (2\pi)^{-1/2}e^{-v_i^2/2}$,
    the product of $n$ standard normal densities in the separate variables, so
    $\mathcal{N}(0, I_n)$ (\cref{def:gaussianMeasure}) is the product of $n$ copies of
    $\mathcal{N}(0, 1)$. The law of $w$ is the product of the laws of its components exactly
    when the components are independent. Hence the law of $w$ is $\mathcal{N}(0,1)^{\otimes n}$
    if and only if the components are independent and each has law $\mathcal{N}(0,1)$ (the
    marginals of the product measure). -/)]
theorem isGaussianVec_zero_one_iff_iIndepFun [IsProbabilityMeasure (volume : Measure Ω)]
    (w : Ω → Fin n → ℝ) (hw : Measurable w) :
    IsGaussianVec w 0 1 ↔ iIndepFun (fun i ω => w ω i) ∧
      ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1 :=
  (isGaussianVec_standard (Ω := Ω) (n := n)).1 w hw

-- Standardizing by the square root of the covariance
/-- Let `R = Rᵀ > 0` with `R² = Σ` (`R = Σ^{1/2}`) and `x : Ω → ℝⁿ` measurable. Then
`x ~ 𝒩(μ, Σ)` if and only if `Σ^{-1/2}(x - μ) = R⁻¹(x - μ)` is standard.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 24.2. -/
@[blueprint "thm:isGaussianVec-iff-inv-sqrt-standard"
  (title := "Standardizing by the square root of the covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\mu \in \mathbb{R}^n$,
    $\Sigma \in \mathbb{R}^{n\times n}$, and let $R = R^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{n\times n}$ with $R^2 = \Sigma$, so that $R = \Sigma^{1/2}$. Let
    $x : \Omega \to \mathbb{R}^n$ be measurable. Then $x \sim \mathcal{N}(\mu, \Sigma)$
    (\cref{def:isGaussianVec}) if and only if
    $\Sigma^{-1/2}(x - \mu) = R^{-1}(x - \mu) \sim \mathcal{N}(0, I)$, that is,
    $\Sigma^{-1/2}(x - \mu)$ is standard.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~24.2.
  -/)
  (proof := /-- $R > 0$ is invertible, and $R = R^{\mathsf{T}}$ gives
    $RR^{\mathsf{T}} = R^2 = \Sigma$. Apply \cref{thm:isGaussianVec-affine-iff} with $G = R$. -/)]
theorem isGaussianVec_iff_inv_sqrt_standard [IsProbabilityMeasure (volume : Measure Ω)]
    (S R : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ) (hRt : Rᵀ = R)
    (hR : R.PosDef) (hRS : R * R = S) (hx : Measurable x) :
    IsGaussianVec x μ S ↔ IsGaussianVec (fun ω => R⁻¹ *ᵥ (x ω - μ)) 0 1 :=
  (isGaussianVec_standard (Ω := Ω) (n := n)).2.2 S R μ x hRt hR hRS hx

/-! ### Confidence ellipsoids (Proposition 24.6) -/

-- The confidence set is an ellipsoid
/-- Let `x ~ 𝒩(μ, Σ)` with spectral decomposition `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal `uᵢ`, `λᵢ > 0`)
and `α > 0`. The confidence set `E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}` is the ellipsoid with
center `μ` and semi-axes `√(αλᵢ)` along `uᵢ`: `E_α = {μ + ∑ sᵢuᵢ : ∑ (sᵢ/√(αλᵢ))² ≤ 1}`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:gaussian-confidence-set-eq-ellipsoid"
  (title := "The Gaussian confidence set is an ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $u_1, \dots, u_n \in \mathbb{R}^n$ be orthonormal ($u_i^{\mathsf{T}} u_j = \delta_{ij}$) and
    $\lambda_1, \dots, \lambda_n > 0$ with
    $\Sigma = \sum_{i=1}^n \lambda_i u_i u_i^{\mathsf{T}}$, and let $\alpha > 0$. Then
    \[
    E_\alpha = \{v \in \mathbb{R}^n : (v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu) \le \alpha\}
    = \Bigl\{\mu + \sum_{i=1}^n s_iu_i : s \in \mathbb{R}^n,\
    \sum_{i=1}^n \Bigl(\frac{s_i}{\sqrt{\alpha\lambda_i}}\Bigr)^2 \le 1\Bigr\},
    \]
    the ellipsoid with center $\mu$ and semi-axes $\sqrt{\alpha\lambda_i}$ along the directions
    $u_i$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- Let $Q = [u_1 \;\cdots\; u_n]$, so $Q^{\mathsf{T}} Q = QQ^{\mathsf{T}} = I$,
    $\Sigma = Q\operatorname{diag}(\lambda)Q^{\mathsf{T}}$ and
    $\Sigma^{-1} = Q\operatorname{diag}(\lambda)^{-1}Q^{\mathsf{T}}$. In the coordinates
    $s = Q^{\mathsf{T}}(v - \mu)$, i.e.\ $v = \mu + \sum_i s_iu_i$, the quadratic form is
    $(v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu) = \sum_i s_i^2/\lambda_i$, and
    $\sum_i s_i^2/\lambda_i \le \alpha$ is $\sum_i (s_i/\sqrt{\alpha\lambda_i})^2 \le 1$. -/)]
theorem gaussian_confidence_set_eq_ellipsoid [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (hlam : ∀ i, 0 < lam i) (α : ℝ)
    (hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} :=
  (gaussian_confidence_ellipsoid x μ S hx lam u hu hS hlam α hα).1

-- The variance of a linear functional of a Gaussian vector
/-- If `x ~ 𝒩(μ, Σ)`, then for every `c ∈ ℝⁿ` the scalar `cᵀx` has variance `cᵀΣc`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:variance-dotProduct-of-isGaussianVec"
  (title := "Variance of a linear functional of a Gaussian vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Then for
    every $c \in \mathbb{R}^n$,
    \[
    \operatorname{var}(c^{\mathsf{T}} x) = c^{\mathsf{T}}\Sigma c .
    \]
    The book states this for unit vectors $c$; it holds for every $c$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- By Proposition~24.5, $x$ has finite second moments
    (\cref{def:hasFiniteSecondMoments}) and covariance $\Sigma$ (\cref{def:covMat}). The
    variance of $c^{\mathsf{T}} x$ is $\mathbb{E}[(c^{\mathsf{T}} x - \mathbb{E}c^{\mathsf{T}} x)^2]
    = c^{\mathsf{T}}\Sigma_xc$ (Proposition~23.1(ii)), and $\Sigma_x = \Sigma$. -/)]
theorem variance_dotProduct_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (c : Fin n → ℝ) :
    variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c) := by
  obtain ⟨hfm, -, hcov⟩ := isGaussianVec_moments x μ S hx
  rw [variance_eq_integral (X := fun ω => c ⬝ᵥ x ω)
    (((continuous_const.dotProduct continuous_id).measurable).comp hx.2.2.1).aemeasurable,
    ← hcov, dotProduct_covMat_mulVec hfm]

-- The smallest variance is the smallest eigenvalue
/-- Let `x ~ 𝒩(μ, Σ)` with `Σ = ∑ λⱼuⱼuⱼᵀ` (orthonormal `uⱼ`, `λⱼ > 0`), and let `λᵢ` be the
smallest eigenvalue (`λᵢ ≤ λⱼ` for all `j`). Over unit vectors `c`, the variance of `cᵀx` has
least value `λᵢ = λ_min`, attained along the eigenvector `uᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:isLeast-variance-dotProduct-unit"
  (title := "The smallest variance of a Gaussian vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $u_1, \dots, u_n \in \mathbb{R}^n$ be orthonormal and $\lambda_1, \dots, \lambda_n > 0$ with
    $\Sigma = \sum_{j=1}^n \lambda_j u_j u_j^{\mathsf{T}}$, and let $i$ be such that
    $\lambda_i \le \lambda_j$ for all $j$, so $\lambda_i = \lambda_{\min}$. Then $\lambda_i$ is
    the least element of
    $\{\operatorname{var}(c^{\mathsf{T}} x) : c \in \mathbb{R}^n,\ c^{\mathsf{T}} c = 1\}$, attained
    at $c = u_i$: $\operatorname{var}(u_i^{\mathsf{T}} x) = \lambda_{\min}$ and
    $\lambda_{\min} \le \operatorname{var}(c^{\mathsf{T}} x)$ for every unit vector $c$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- By \cref{thm:variance-dotProduct-of-isGaussianVec},
    $\operatorname{var}(c^{\mathsf{T}} x) = c^{\mathsf{T}}\Sigma c$. With
    $Q = [u_1 \;\cdots\; u_n]$ orthogonal and $t = Q^{\mathsf{T}} c$, a unit vector when $c$ is,
    $c^{\mathsf{T}}\Sigma c = \sum_j \lambda_j t_j^2 \ge \lambda_i\sum_j t_j^2 = \lambda_i$.
    For $c = u_i$, $t$ is the $i$-th unit vector and $u_i^{\mathsf{T}}\Sigma u_i = \lambda_i$. -/)]
theorem isLeast_variance_dotProduct_unit [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (hlam : ∀ i, 0 < lam i) (i : Fin n)
    (hi : ∀ j, lam i ≤ lam j) :
    IsLeast ((fun c : Fin n → ℝ => variance (fun ω => c ⬝ᵥ x ω) volume) ''
      {c : Fin n → ℝ | c ⬝ᵥ c = 1}) (lam i) := by
  obtain ⟨hle, heq⟩ :=
    (gaussian_confidence_ellipsoid x μ S hx lam u hu hS hlam 1 one_pos).2.2.1 i hi
  have hu1 : u i ⬝ᵥ u i = 1 := (hu i i).trans (by simp)
  refine ⟨⟨u i, hu1, ?_⟩, ?_⟩
  · change variance (fun ω => u i ⬝ᵥ x ω) volume = lam i
    rw [variance_dotProduct_of_isGaussianVec x μ S hx (u i), heq]
  · rintro _ ⟨c, hc, rfl⟩
    change lam i ≤ variance (fun ω => c ⬝ᵥ x ω) volume
    rw [variance_dotProduct_of_isGaussianVec x μ S hx c]
    exact hle c hc

-- The largest variance is the largest eigenvalue
/-- Let `x ~ 𝒩(μ, Σ)` with `Σ = ∑ λⱼuⱼuⱼᵀ` (orthonormal `uⱼ`, `λⱼ > 0`), and let `λᵢ` be the
largest eigenvalue (`λⱼ ≤ λᵢ` for all `j`). Over unit vectors `c`, the variance of `cᵀx` has
greatest value `λᵢ = λ_max`, attained along the eigenvector `uᵢ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:isGreatest-variance-dotProduct-unit"
  (title := "The largest variance of a Gaussian vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $u_1, \dots, u_n \in \mathbb{R}^n$ be orthonormal and $\lambda_1, \dots, \lambda_n > 0$ with
    $\Sigma = \sum_{j=1}^n \lambda_j u_j u_j^{\mathsf{T}}$, and let $i$ be such that
    $\lambda_j \le \lambda_i$ for all $j$, so $\lambda_i = \lambda_{\max}$. Then $\lambda_i$ is
    the greatest element of
    $\{\operatorname{var}(c^{\mathsf{T}} x) : c \in \mathbb{R}^n,\ c^{\mathsf{T}} c = 1\}$, attained
    at $c = u_i$: $\operatorname{var}(u_i^{\mathsf{T}} x) = \lambda_{\max}$ and
    $\operatorname{var}(c^{\mathsf{T}} x) \le \lambda_{\max}$ for every unit vector $c$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- By \cref{thm:variance-dotProduct-of-isGaussianVec},
    $\operatorname{var}(c^{\mathsf{T}} x) = c^{\mathsf{T}}\Sigma c$. With
    $Q = [u_1 \;\cdots\; u_n]$ orthogonal and $t = Q^{\mathsf{T}} c$, a unit vector when $c$ is,
    $c^{\mathsf{T}}\Sigma c = \sum_j \lambda_j t_j^2 \le \lambda_i\sum_j t_j^2 = \lambda_i$.
    For $c = u_i$, $t$ is the $i$-th unit vector and $u_i^{\mathsf{T}}\Sigma u_i = \lambda_i$. -/)]
theorem isGreatest_variance_dotProduct_unit [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (hlam : ∀ i, 0 < lam i) (i : Fin n)
    (hi : ∀ j, lam j ≤ lam i) :
    IsGreatest ((fun c : Fin n → ℝ => variance (fun ω => c ⬝ᵥ x ω) volume) ''
      {c : Fin n → ℝ | c ⬝ᵥ c = 1}) (lam i) := by
  obtain ⟨hle, heq⟩ :=
    (gaussian_confidence_ellipsoid x μ S hx lam u hu hS hlam 1 one_pos).2.2.2.1 i hi
  have hu1 : u i ⬝ᵥ u i = 1 := (hu i i).trans (by simp)
  refine ⟨⟨u i, hu1, ?_⟩, ?_⟩
  · change variance (fun ω => u i ⬝ᵥ x ω) volume = lam i
    rw [variance_dotProduct_of_isGaussianVec x μ S hx (u i), heq]
  · rintro _ ⟨c, hc, rfl⟩
    change variance (fun ω => c ⬝ᵥ x ω) volume ≤ lam i
    rw [variance_dotProduct_of_isGaussianVec x μ S hx c]
    exact hle c hc

-- The probability of the confidence ellipsoid is a chi-square value
/-- Let `x ~ 𝒩(μ, Σ)` with `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal `uᵢ`, `λᵢ > 0`), `α > 0` and
`E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`. Then `Pr(x ∈ E_α)` is the `𝒩(0, I)` measure
(`gaussianMeasure 0 1`) of the ball `{v : vᵀv ≤ α}`, the chi-square distribution function with
`n` degrees of freedom at `α`; it does not depend on `μ` or `Σ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:measure-preimage-confidence-set-eq-gaussianMeasure"
  (title := "The probability of a confidence ellipsoid")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $u_1, \dots, u_n \in \mathbb{R}^n$ be orthonormal and $\lambda_1, \dots, \lambda_n > 0$ with
    $\Sigma = \sum_{i=1}^n \lambda_i u_i u_i^{\mathsf{T}}$, let $\alpha > 0$ and
    $E_\alpha = \{v \in \mathbb{R}^n : (v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu) \le \alpha\}$.
    Then
    \[
    P(x \in E_\alpha) = \mathcal{N}(0, I_n)\bigl(\{v \in \mathbb{R}^n : v^{\mathsf{T}} v \le
    \alpha\}\bigr),
    \]
    with $\mathcal{N}(0, I_n)$ the law of \cref{def:gaussianMeasure}: the distribution function
    of a chi-square random variable with $n$ degrees of freedom, evaluated at $\alpha$. It does
    not depend on $\mu$ or $\Sigma$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- Let $R = \Sigma^{1/2}$, symmetric and invertible with $RR^{\mathsf{T}} = \Sigma$.
    By \cref{thm:isGaussianVec-affine-iff}, $w = R^{-1}(x - \mu)$ is standard, and
    $(x - \mu)^{\mathsf{T}}\Sigma^{-1}(x - \mu) = w^{\mathsf{T}} w$, so $x \in E_\alpha$ exactly
    when
    $w^{\mathsf{T}} w \le \alpha$. Since the law of $w$ is $\mathcal{N}(0, I_n)$, the probability of
    this event is the $\mathcal{N}(0, I_n)$ measure of the ball
    $\{v : v^{\mathsf{T}} v \le \alpha\}$. -/)]
theorem measure_preimage_confidence_set_eq_gaussianMeasure
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (hlam : ∀ i, 0 < lam i) (α : ℝ)
    (hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    volume (x ⁻¹' E) = gaussianMeasure (0 : Fin n → ℝ) 1 {v | v ⬝ᵥ v ≤ α} :=
  (gaussian_confidence_ellipsoid x μ S hx lam u hu hS hlam α hα).2.2.2.2.1

-- The probability of the confidence ellipsoid, through any standard vector
/-- Let `x ~ 𝒩(μ, Σ)` with `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal `uᵢ`, `λᵢ > 0`), `α > 0` and
`E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`. Then `Pr(x ∈ E_α) = Pr(‖w‖₂² ≤ α)` for every standard
`w ~ 𝒩(0, I)` on the same probability space.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 24.6. -/
@[blueprint "thm:measure-preimage-confidence-set-eq-measure-standard"
  (title := "The probability of a confidence ellipsoid through a standard vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space and
    $x \sim \mathcal{N}(\mu, \Sigma)$ in $\mathbb{R}^n$ (\cref{def:isGaussianVec}). Let
    $u_1, \dots, u_n \in \mathbb{R}^n$ be orthonormal and $\lambda_1, \dots, \lambda_n > 0$ with
    $\Sigma = \sum_{i=1}^n \lambda_i u_i u_i^{\mathsf{T}}$, let $\alpha > 0$ and
    $E_\alpha = \{v \in \mathbb{R}^n : (v - \mu)^{\mathsf{T}}\Sigma^{-1}(v - \mu) \le \alpha\}$.
    Then for every standard $w : \Omega \to \mathbb{R}^n$, $w \sim \mathcal{N}(0, I_n)$,
    \[
    P(x \in E_\alpha) = P\bigl(\lVert w\rVert_2^2 \le \alpha\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~24.6.
  -/)
  (proof := /-- The left side is
    $\mathcal{N}(0, I_n)(\{v : v^{\mathsf{T}} v \le \alpha\})$ by
    \cref{thm:measure-preimage-confidence-set-eq-gaussianMeasure}, and so is the right side,
    since the law of $w$ is $\mathcal{N}(0, I_n)$ (\cref{def:gaussianMeasure}). -/)]
theorem measure_preimage_confidence_set_eq_measure_standard
    [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsGaussianVec x μ S) (lam : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (hlam : ∀ i, 0 < lam i) (α : ℝ)
    (hα : 0 < α) (w : Ω → Fin n → ℝ) (hw : IsGaussianVec w 0 1) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    volume (x ⁻¹' E) = volume {ω | w ω ⬝ᵥ w ω ≤ α} :=
  (gaussian_confidence_ellipsoid x μ S hx lam u hu hS hlam α hα).2.2.2.2.2 w hw

/-! ### The degenerate Gaussian law (the remark after Theorem 24.4) -/

-- A degenerate Gaussian vector is measurable
/-- If `x ~ 𝒩(μ, Σ)` in the extended sense (`IsGaussianVecPSD`: `x = μ + Gw` with `GGᵀ = Σ ≥ 0`
and `w` standard), then `x` is measurable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "thm:isGaussianVecPSD-measurable"
  (title := "A degenerate Gaussian vector is measurable")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\mu \in \mathbb{R}^n$ and
    $\Sigma \in \mathbb{R}^{n\times n}$, and let $x : \Omega \to \mathbb{R}^n$ satisfy
    $x \sim \mathcal{N}(\mu, \Sigma)$ in the extended sense (\cref{def:isGaussianVecPSD}). Then
    $x$ is measurable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)
  (proof := /-- $x = \mu + Gw$ with $w$ measurable (\cref{def:isGaussianVec}) and
    $v \mapsto \mu + Gv$ continuous. -/)]
theorem IsGaussianVecPSD.measurable [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGaussianVecPSD x μ S) :
    Measurable x :=
  ((isGaussianVecPSD_law x μ S).1 h).1

-- The law of a degenerate Gaussian vector
/-- If `x ~ 𝒩(μ, Σ)` in the extended sense (`IsGaussianVecPSD`: `x = μ + Gw` with `GGᵀ = Σ ≥ 0`
and `w` standard), then the law of `x` is `𝒩(μ, Σ)` (`gaussianMeasurePSD μ Σ`, Mathlib's
`multivariateGaussian`). So the law of `μ + Gw` depends on `G` only through `Σ`: the convention
is well posed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), remark after Theorem 24.4. -/
@[blueprint "thm:isGaussianVecPSD-map-eq-gaussianMeasurePSD"
  (title := "The law of a degenerate Gaussian vector")
  (latexEnv := "lemma")
  (statement := /-- Let $(\Omega, P)$ be a probability space, $\mu \in \mathbb{R}^n$ and
    $\Sigma \in \mathbb{R}^{n\times n}$, and let $x : \Omega \to \mathbb{R}^n$ satisfy
    $x \sim \mathcal{N}(\mu, \Sigma)$ in the extended sense (\cref{def:isGaussianVecPSD}):
    $x = \mu + Gw$ with $GG^{\mathsf{T}} = \Sigma \ge 0$ and $w$ standard. Then the law of $x$
    is the possibly degenerate Gaussian law $\mathcal{N}(\mu, \Sigma)$
    (\cref{def:gaussianMeasurePSD}):
    \[
    P \circ x^{-1} = \mathcal{N}(\mu, \Sigma) .
    \]
    In particular the law of $\mu + Gw$ depends on $G$ only through $\Sigma = GG^{\mathsf{T}}$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    remark after Theorem~24.4.
  -/)
  (proof := /-- Let $w \in \mathbb{R}^k$. The law of $w$ is $\mathcal{N}(0, I_k)$
    (\cref{def:gaussianMeasure}), which is the standard Gaussian measure on $\mathbb{R}^k$ by
    \cref{thm:gaussianMeasurePSD-eq-gaussianMeasure}. So the law of $x = \mu + Gw$ is the image
    of the standard Gaussian measure under $v \mapsto \mu + Gv$. That image is a Gaussian measure
    with mean $\mu$ and covariance $GG^{\mathsf{T}} = \Sigma$, and a Gaussian measure is determined
    by its mean and covariance, so it is $\mathcal{N}(\mu, \Sigma)$. -/)]
theorem IsGaussianVecPSD.map_eq_gaussianMeasurePSD [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h : IsGaussianVecPSD x μ S) :
    volume.map x = gaussianMeasurePSD μ S :=
  ((isGaussianVecPSD_law x μ S).1 h).2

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

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix

variable {n m : ℕ}
variable {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## The chapter 24 results, one theorem per part (MMSE estimation, Gaussian conditioning,
sequential processing)

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it: Theorem 24.5 (`condExp_isMMSEEstimator`, wrapped by `condmean`), Theorem 24.6
(`gaussian_conditioning`, wrapped by `conditioning`), Corollary 24.2 (`gaussian_mmse_affine`,
wrapped by `gaussmmse`) and Theorem 24.7 (`sequential_estimator` and
`sequential_estimator_general`, wrapped by `sequential` and `sequential_general`).

Parts that get no theorem here:
- Definition 24.3 (`isMMSEEstimator_spec`, wrapped by `mmse_spec`) is the unfolding of
  `IsMMSEEstimator` (`Iff.rfl`); the definition is tagged in `attrs_D.lean`.
- Lemma 24.4 (`condDistrib_add_indep_density`, wrapped by `conddens`) has a single conclusion;
  George's theorem is tagged in `attrs_D.lean`.
- In Theorem 24.5, `J(φ⋆) ≤ J(φ)` for every estimator `φ` is part of `IsMMSEEstimator φ⋆`
  (`exists_isMMSEEstimator_ae_eq_condExp`), and the measurability of `φ⋆` is the first clause of
  `IsMMSEEstimator`.
- In Theorem 24.6, `Λ = Λᵀ > 0` for `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ` is
  `posDef_schurComplement_of_fromBlocks` (Lemma 24.3) applied to the positive definite joint
  covariance that `IsGaussianVec` includes (`PosDef` includes the symmetry).
- In Theorem 24.7, the two forms `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁ = (Λᵢ₋₁⁻¹ + CᵢᵀVᵢ⁻¹Cᵢ)⁻¹` of the
  recursion are the information form of Proposition 24.3 (the Woodbury identity, Mathlib's
  `Matrix.add_mul_mul_inv_eq_sub`; equivalently `linearMeasurement_errorCov_inv_eq`), applied with
  prior covariance `Σ_x` and then `Λ₁` (which is positive definite as the inverse of
  `Σ_x⁻¹ + C₁ᵀV₁⁻¹C₁ > 0`).

Conventions: random vectors are functions `Ω → ℝⁿ` on the probability space `(Ω, volume)`;
`E[x | y]` is `condExp` given the σ-algebra generated by `y`; "every estimator" ranges over Borel
`φ` with finite mean-square error, as in `IsMMSEEstimator`; the conditional distribution of `x`
given `y = η` is `condDistrib x y volume η`, for almost every `η` (law of `y`). In Theorem 24.7
the batch estimate and error covariance are the formulas of Theorem 24.2 for the stacked
measurement, with the measured values `η`; the two-measurement error covariance drops `μ_x`,
`η₁`, `η₂`, which it does not involve. -/

/-! ### The conditional mean is the MMSE estimator (Theorem 24.5) -/

-- The conditional mean is an MMSE estimator
/-- For measurable random vectors `x`, `y` with finite second moments there is a Borel function
`φ⋆` with `φ⋆(y) = E[x | y]` almost surely, and `φ⋆` is an MMSE estimator of `x` from `y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.5. -/
@[blueprint "thm:exists-isMMSEEstimator-ae-eq-condExp"
  (title := "The conditional mean is an MMSE estimator")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be measurable random
    vectors with finite second moments (\cref{def:hasFiniteSecondMoments}), and let
    $\mathbb{E}[x \mid y]$ be the conditional expectation of $x$ given the $\sigma$-algebra
    generated by $y$. Then there is a function $\varphi^\star : \mathbb{R}^m \to \mathbb{R}^n$
    with
    \[
    \varphi^\star(y) = \mathbb{E}[x \mid y] \quad \text{almost surely}
    \]
    that is an MMSE estimator of $x$ from $y$ (\cref{def:isMMSEEstimator}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.5.
  -/)
  (proof := /-- $\mathbb{E}[x \mid y]$ is measurable with respect to the $\sigma$-algebra of
    $y$, so it is $\varphi^\star(y)$ for a Borel function $\varphi^\star$ (Doob--Dynkin), and it
    has finite second moments, so $J(\varphi^\star) = \mathbb{E}\bigl[\lVert\mathbb{E}[x \mid y]
    - x\rVert_2^2\bigr]$ is finite. For every Borel $\varphi$ with $J(\varphi)$ finite,
    \cref{thm:mse-eq-integral-sub-condExp-add-integral} gives $J(\varphi) \ge
    \mathbb{E}\bigl[\lVert\mathbb{E}[x \mid y] - x\rVert_2^2\bigr] = J(\varphi^\star)$. -/)]
theorem exists_isMMSEEstimator_ae_eq_condExp [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hxm : Measurable x) (hym : Measurable y) :
    let ce := condExp (MeasurableSpace.comap y inferInstance) volume x
    ∃ φs : (Fin m → ℝ) → Fin n → ℝ, (fun ω => φs (y ω)) =ᵐ[volume] ce ∧
      IsMMSEEstimator φs x y := by
  intro ce
  obtain ⟨φs, -, hce, hmmse, -⟩ := condExp_isMMSEEstimator x y hx hy hxm hym
  exact ⟨φs, hce, hmmse⟩

-- The mean-square error splits at the conditional mean
/-- For measurable random vectors `x`, `y` with finite second moments and every Borel estimator
`φ` with finite mean-square error,
`J(φ) = E[‖φ(y) - E[x | y]‖₂²] + E[‖E[x | y] - x‖₂²]`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.5. -/
@[blueprint "thm:mse-eq-integral-sub-condExp-add-integral"
  (title := "The mean-square error splits at the conditional mean")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be measurable random
    vectors with finite second moments (\cref{def:hasFiniteSecondMoments}), let
    $\mathbb{E}[x \mid y]$ be the conditional expectation of $x$ given the $\sigma$-algebra
    generated by $y$, and let $\varphi : \mathbb{R}^m \to \mathbb{R}^n$ be a Borel function such
    that $\lVert\varphi(y) - x\rVert_2^2$ is integrable. Then the mean-square error
    (\cref{def:mse}) is
    \[
    J(\varphi) = \mathbb{E}\bigl[\lVert\varphi(y) - \mathbb{E}[x \mid y]\rVert_2^2\bigr]
    + \mathbb{E}\bigl[\lVert\mathbb{E}[x \mid y] - x\rVert_2^2\bigr] .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.5.
  -/)
  (proof := /-- Write $\varphi(y) - x = \bigl(\varphi(y) - \mathbb{E}[x \mid y]\bigr) +
    \bigl(\mathbb{E}[x \mid y] - x\bigr)$ and expand the squared norm; all three terms are
    integrable since every vector involved has finite second moments. The cross term is
    $2\sum_i \mathbb{E}\bigl[\psi_i(y)\,(\mathbb{E}[x_i \mid y] - x_i)\bigr]$ with
    $\psi(y) = \varphi(y) - \mathbb{E}[x \mid y]$ square integrable and measurable with respect
    to the $\sigma$-algebra of $y$, and each summand vanishes: pulling $\psi_i(y)$ out of the
    conditional expectation gives $\mathbb{E}[\psi_i(y)\,\mathbb{E}[x_i \mid y]] =
    \mathbb{E}[\psi_i(y)\,x_i]$. -/)]
theorem mse_eq_integral_sub_condExp_add_integral [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hxm : Measurable x) (hym : Measurable y)
    (φ : (Fin m → ℝ) → Fin n → ℝ) (hφ : Measurable φ)
    (hφx : Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω))) :
    let ce := condExp (MeasurableSpace.comap y inferInstance) volume x
    mse φ x y = (∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) +
      (∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := by
  intro ce
  obtain ⟨_, -, -, -, h⟩ := condExp_isMMSEEstimator x y hx hy hxm hym
  exact (h φ hφ hφx).1

-- An estimator attains the least mean-square error iff it is the conditional mean
/-- For measurable random vectors `x`, `y` with finite second moments there is an MMSE estimator
`φ⋆` of `x` from `y` such that every Borel estimator `φ` with finite mean-square error has
`J(φ) = J(φ⋆)` if and only if `φ(y) = E[x | y]` almost surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.5. -/
@[blueprint "thm:exists-mse-eq-iff-ae-eq-condExp"
  (title := "The least mean-square error is attained only at the conditional mean")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be measurable random
    vectors with finite second moments (\cref{def:hasFiniteSecondMoments}), and let
    $\mathbb{E}[x \mid y]$ be the conditional expectation of $x$ given the $\sigma$-algebra
    generated by $y$. Then there is an MMSE estimator $\varphi^\star$ of $x$ from $y$
    (\cref{def:isMMSEEstimator}) such that, for every Borel function
    $\varphi : \mathbb{R}^m \to \mathbb{R}^n$ with $\lVert\varphi(y) - x\rVert_2^2$ integrable,
    \[
    J(\varphi) = J(\varphi^\star) \iff \varphi(y) = \mathbb{E}[x \mid y] \quad
    \text{almost surely}
    \]
    ($J$ the mean-square error, \cref{def:mse}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.5.
  -/)
  (proof := /-- Take $\varphi^\star$ of \cref{thm:exists-isMMSEEstimator-ae-eq-condExp}, so that
    $J(\varphi^\star) = \mathbb{E}\bigl[\lVert\mathbb{E}[x \mid y] - x\rVert_2^2\bigr]$. By
    \cref{thm:mse-eq-integral-sub-condExp-add-integral}, $J(\varphi) = J(\varphi^\star)$ if and
    only if $\mathbb{E}\bigl[\lVert\varphi(y) - \mathbb{E}[x \mid y]\rVert_2^2\bigr] = 0$, that
    is, since the integrand is nonnegative, if and only if $\varphi(y) = \mathbb{E}[x \mid y]$
    almost surely. -/)]
theorem exists_mse_eq_iff_ae_eq_condExp [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hxm : Measurable x) (hym : Measurable y) :
    let ce := condExp (MeasurableSpace.comap y inferInstance) volume x
    ∃ φs : (Fin m → ℝ) → Fin n → ℝ, IsMMSEEstimator φs x y ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) →
        (mse φ x y = mse φs x y ↔ (fun ω => φ (y ω)) =ᵐ[volume] ce) := by
  intro ce
  obtain ⟨φs, -, -, hmmse, h⟩ := condExp_isMMSEEstimator x y hx hy hxm hym
  exact ⟨φs, hmmse, fun φ hφ hφx => (h φ hφ hφx).2.2⟩

/-! ### Gaussian conditioning (Theorem 24.6) -/

-- The conditional distribution of a jointly Gaussian vector
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then for almost every `η` the conditional distribution of `x`
given `y = η` is `𝒩(μ_x + Σ_xyΣ_y⁻¹(η - μ_y), Λ)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.6. -/
@[blueprint "thm:condDistrib-ae-eq-gaussianMeasure"
  (title := "Gaussian conditioning")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    and let $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$. Then for
    almost every $\eta$ (with respect to the law of $y$) the conditional distribution of $x$
    given $y = \eta$ is the Gaussian law (\cref{def:gaussianMeasure})
    \[
    x \mid (y = \eta) \;\sim\;
    \mathcal{N}\bigl(\mu_x + \Sigma_{xy}\Sigma_y^{-1}(\eta - \mu_y),\; \Lambda\bigr) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.6.
  -/)
  (proof := /-- Let $L = \Sigma_{xy}\Sigma_y^{-1}$ and $\tilde e = x - \mu_x - L(y - \mu_y)$.
    The pair $(\tilde e, y)$ is a linear image of $(x, y)$ plus a constant, so it is jointly
    Gaussian; its cross-covariance is $\Sigma_{xy} - L\Sigma_y = 0$, so $\tilde e$ and $y$ are
    independent. The mean of $\tilde e$ is $0$ and its covariance is $\Lambda$, which is positive
    definite by \cref{thm:posDef-schurComplement-of-fromBlocks}, so
    $\tilde e \sim \mathcal{N}(0, \Lambda)$, and $y \sim \mathcal{N}(\mu_y, \Sigma_y)$. Now
    $x = g(y) + \tilde e$ with $g(\eta) = \mu_x + L(\eta - \mu_y)$, and
    \cref{thm:condDistrib-add-indep-density} gives the conditional density
    $p_{\tilde e}(v - g(\eta))$, the density of $\mathcal{N}(g(\eta), \Lambda)$. -/)]
theorem condDistrib_ae_eq_gaussianMeasure [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    ∀ᵐ η ∂(volume.map y),
      condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ :=
  (gaussian_conditioning x y μx μy Sx Sxy Sy hxy).2.2

/-! ### The Gaussian MMSE estimator is linear (Corollary 24.2) -/

-- For Gaussian vectors the conditional mean is the linear estimator
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then `E[x | y] = x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)` almost surely.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:condExp-ae-eq-of-isGaussianVec"
  (title := "For Gaussian vectors the conditional mean is the linear estimator")
  (latexEnv := "corollary")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    and let $\mathbb{E}[x \mid y]$ be the conditional expectation of $x$ given the
    $\sigma$-algebra generated by $y$. Then, almost surely,
    \[
    \mathbb{E}[x \mid y] = \hat x = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(y - \mu_y) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- Write $x = \hat x + \tilde e$ with $\tilde e = x - \hat x$. As $\hat x$ is a
    function of $y$, $\mathbb{E}[\hat x \mid y] = \hat x$; as $\tilde e$ is independent of $y$
    with mean $0$ (proof of \cref{thm:condDistrib-ae-eq-gaussianMeasure}),
    $\mathbb{E}[\tilde e \mid y] = \mathbb{E}[\tilde e] = 0$. -/)]
theorem condExp_ae_eq_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).1

-- For Gaussian vectors the linear estimator is an MMSE estimator
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then the linear estimator `φ⋆(η) = μ_x + Σ_xyΣ_y⁻¹(η - μ_y)` is an
MMSE estimator of `x` from `y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:isMMSEEstimator-of-isGaussianVec"
  (title := "For Gaussian vectors the MMSE estimator is linear")
  (latexEnv := "corollary")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) .
    \]
    Then the linear estimator
    $\varphi^\star(\eta) = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(\eta - \mu_y)$ is an MMSE estimator
    of $x$ from $y$ (\cref{def:isMMSEEstimator}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- $\varphi^\star$ is affine, hence Borel, and its squared error
    $\lVert x - \hat x\rVert_2^2$ is integrable as $x$ and $y$ have finite second moments. By
    \cref{thm:condExp-ae-eq-of-isGaussianVec}, $\varphi^\star(y) = \mathbb{E}[x \mid y]$ almost
    surely, so it agrees almost surely with the MMSE estimator of
    \cref{thm:exists-isMMSEEstimator-ae-eq-condExp}, and the two have the same mean-square
    error. -/)]
theorem isMMSEEstimator_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    IsMMSEEstimator φs x y :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.1

-- The Gaussian MMSE is tr Λ
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, the linear estimator `φ⋆(η) = μ_x + Σ_xyΣ_y⁻¹(η - μ_y)` has
mean-square error `J(φ⋆) = tr Λ`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:mse-eq-trace-of-isGaussianVec"
  (title := "The Gaussian MMSE is the trace of the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    let $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$ and
    $\varphi^\star(\eta) = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(\eta - \mu_y)$. Then the mean-square
    error (\cref{def:mse}) of $\varphi^\star$ is
    \[
    J(\varphi^\star) = \operatorname{tr}\Lambda .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- The error $e = x - \hat x$ has mean $0$ and covariance $\Lambda$ (proof of
    \cref{thm:condDistrib-ae-eq-gaussianMeasure}), so
    $J(\varphi^\star) = \mathbb{E}[e^{\mathsf{T}}e] = \operatorname{tr}\mathbb{E}[ee^{\mathsf{T}}]
    = \operatorname{tr}\Lambda$. -/)]
theorem mse_eq_trace_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    mse φs x y = trace Λ :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.1

-- No estimator beats tr Λ for Gaussian vectors
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then every Borel estimator `φ` with finite mean-square error has
`tr Λ ≤ J(φ)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:trace-le-mse-of-isGaussianVec"
  (title := "No estimator beats the trace of the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    let $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$, and let
    $\varphi : \mathbb{R}^m \to \mathbb{R}^n$ be a Borel function such that
    $\lVert\varphi(y) - x\rVert_2^2$ is integrable. Then its mean-square error
    (\cref{def:mse}) satisfies
    \[
    \operatorname{tr}\Lambda \le J(\varphi) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- By \cref{thm:isMMSEEstimator-of-isGaussianVec} and
    \cref{thm:mse-eq-trace-of-isGaussianVec},
    $\operatorname{tr}\Lambda = J(\varphi^\star) \le J(\varphi)$. -/)]
theorem trace_le_mse_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy))
    (φ : (Fin m → ℝ) → Fin n → ℝ) (hφ : Measurable φ)
    (hφx : Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω))) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    trace Λ ≤ mse φ x y :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.2.1 φ hφ hφx

-- The Gaussian estimation error is 𝒩(0, Λ)
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, the error `x - x̂` of `x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)` is
`𝒩(0, Λ)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:isGaussianVec-error-of-isGaussianVec"
  (title := "The Gaussian estimation error is Gaussian")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    let $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$ and
    $\hat x = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(y - \mu_y)$. Then
    \[
    x - \hat x \sim \mathcal{N}(0, \Lambda) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- $x - \hat x$ is a linear image of $(x, y)$ plus a constant, so it has a Gaussian
    law; its mean is $0$ and its covariance $\Lambda$, which is positive definite by
    \cref{thm:posDef-schurComplement-of-fromBlocks}, and a Gaussian law with positive definite
    covariance is determined by its mean and covariance. -/)]
theorem isGaussianVec_error_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    IsGaussianVec (fun ω => x ω - xh ω) 0 Λ :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.2.2.1

-- The Gaussian estimation error is independent of the measurement
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, the error `x - x̂` of `x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)` is
independent of `y`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:indepFun-error-of-isGaussianVec"
  (title := "The Gaussian estimation error is independent of the measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    and let $\hat x = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(y - \mu_y)$. Then the error $x - \hat x$
    is independent of $y$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- The pair $(x - \hat x, y)$ is a linear image of $(x, y)$ plus a constant, so it
    is jointly Gaussian, and its cross-covariance is
    $\Sigma_{xy} - \Sigma_{xy}\Sigma_y^{-1}\Sigma_y = 0$; uncorrelated jointly Gaussian vectors
    are independent. -/)]
theorem indepFun_error_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    IndepFun (fun ω => x ω - xh ω) y :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.2.2.2.1

-- The Gaussian conditional mean
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then for almost every `η` the conditional distribution of `x`
given `y = η` has mean `φ⋆(η) = μ_x + Σ_xyΣ_y⁻¹(η - μ_y)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:integral-condDistrib-of-isGaussianVec"
  (title := "The Gaussian conditional mean")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    and let $\varphi^\star(\eta) = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(\eta - \mu_y)$. Then for
    almost every $\eta$ (with respect to the law of $y$) the conditional distribution of $x$
    given $y = \eta$ has mean $\varphi^\star(\eta)$: for every $i$,
    \[
    \int v_i \, \mathrm{d}P_{x \mid y = \eta}(v) = \varphi^\star(\eta)_i .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- By \cref{thm:condDistrib-ae-eq-gaussianMeasure} the conditional distribution is
    $\mathcal{N}(\varphi^\star(\eta), \Lambda)$ for almost every $\eta$, and the Gaussian law
    $\mathcal{N}(\mu, \Sigma)$ with $\Sigma > 0$ has mean $\mu$. -/)]
theorem integral_condDistrib_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    ∀ᵐ η ∂(volume.map y), ∀ i, ∫ v, v i ∂(condDistrib x y volume η) = φs η i :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.2.2.2.2.mono fun _ h => h.1

-- The Gaussian conditional covariance is Λ
/-- If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and covariance
`[Σ_x, Σ_xy; Σ_xyᵀ, Σ_y] > 0`, then for almost every `η` the conditional distribution of `x`
given `y = η` has covariance `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ`, whatever the value `η`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Corollary 24.2. -/
@[blueprint "thm:covariance-condDistrib-of-isGaussianVec"
  (title := "The Gaussian conditional covariance does not depend on the measurement")
  (latexEnv := "lemma")
  (statement := /-- Let $x \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ be random vectors on a
    probability space such that $(x, y)$ is Gaussian (\cref{def:isGaussianVec}),
    \[
    \begin{bmatrix} x \\ y \end{bmatrix} \sim \mathcal{N}\left(
    \begin{bmatrix} \mu_x \\ \mu_y \end{bmatrix},
    \begin{bmatrix} \Sigma_x & \Sigma_{xy} \\ \Sigma_{xy}^{\mathsf{T}} & \Sigma_y \end{bmatrix}
    \right) ,
    \]
    let $\Lambda = \Sigma_x - \Sigma_{xy}\Sigma_y^{-1}\Sigma_{xy}^{\mathsf{T}}$ and
    $\varphi^\star(\eta) = \mu_x + \Sigma_{xy}\Sigma_y^{-1}(\eta - \mu_y)$. Then for almost every
    $\eta$ (with respect to the law of $y$) the conditional distribution of $x$ given $y = \eta$
    has covariance $\Lambda$: for every $i$, $j$,
    \[
    \int (v_i - \varphi^\star(\eta)_i)(v_j - \varphi^\star(\eta)_j) \,
    \mathrm{d}P_{x \mid y = \eta}(v) = \Lambda_{ij} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Corollary~24.2.
  -/)
  (proof := /-- By \cref{thm:condDistrib-ae-eq-gaussianMeasure} the conditional distribution is
    $\mathcal{N}(\varphi^\star(\eta), \Lambda)$ for almost every $\eta$, and the Gaussian law
    $\mathcal{N}(\mu, \Sigma)$ with $\Sigma > 0$ has covariance $\Sigma$. -/)]
theorem covariance_condDistrib_of_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ)
    (hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    ∀ᵐ η ∂(volume.map y), ∀ i j,
      ∫ v, (v i - φs η i) * (v j - φs η j) ∂(condDistrib x y volume η) = Λ i j :=
  (gaussian_mmse_affine x y μx μy Sx Sxy Sy hxy).2.2.2.2.2.2.mono fun _ h => h.2

/-! ### Sequential processing (Theorem 24.7) -/

-- Two measurements processed in sequence give the batch estimate
/-- For `Σ_x > 0`, `V₁, V₂ > 0` and measured values `η₁`, `η₂`, the recursion `x̂₀ = μ_x`,
`Λ₀ = Σ_x`, `Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`, `x̂ᵢ = x̂ᵢ₋₁ + Lᵢ(ηᵢ - Cᵢx̂ᵢ₋₁)`,
`Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁` gives `x̂₂ = μ_x + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - Cμ_x)`, the batch estimate
for `C = [C₁; C₂]`, `Σ_v = diag(V₁, V₂)`, `η = (η₁, η₂)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.7. -/
@[blueprint "thm:sequential-estimate-eq-batch-two"
  (title := "Sequential processing of two measurements: the estimate")
  (statement := /-- Let $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$,
    $\mu_x \in \mathbb{R}^n$, $C_i \in \mathbb{R}^{m_i\times n}$,
    $V_i = V_i^{\mathsf{T}} > 0$ in $\mathbb{R}^{m_i\times m_i}$ and $\eta_i \in \mathbb{R}^{m_i}$
    for $i = 1, 2$. Define
    \[
    \begin{aligned}
    \hat x_0 &= \mu_x, \qquad \Lambda_0 = \Sigma_x, \\
    L_i &= \Lambda_{i-1}C_i^{\mathsf{T}}\bigl(C_i\Lambda_{i-1}C_i^{\mathsf{T}} + V_i\bigr)^{-1}, \\
    \hat x_i &= \hat x_{i-1} + L_i\bigl(\eta_i - C_i\hat x_{i-1}\bigr), \qquad
    \Lambda_i = \Lambda_{i-1} - L_iC_i\Lambda_{i-1}, \qquad i = 1, 2 ,
    \end{aligned}
    \]
    and the stacked
    $C = \left[\begin{smallmatrix} C_1 \\ C_2 \end{smallmatrix}\right]$,
    $\Sigma_v = \operatorname{Diag}(V_1, V_2)$,
    $\eta = \left[\begin{smallmatrix} \eta_1 \\ \eta_2 \end{smallmatrix}\right]$. Then
    \[
    \hat x_2 = \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}} + \Sigma_v\bigr)^{-1}
    (\eta - C\mu_x) ,
    \]
    the minimum-variance linear estimate of \cref{thm:linearMeasurement-estimate} for the
    stacked measurement with zero-mean noise.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.7.
  -/)
  (proof := /-- Each step is a measurement update in information form: for $P > 0$, $V > 0$ and
    $L = PC^{\mathsf{T}}(CPC^{\mathsf{T}} + V)^{-1}$, the matrix $P' = P - LCP$ is positive
    definite with $P'^{-1} = P^{-1} + C^{\mathsf{T}}V^{-1}C$ and
    $P'^{-1}(\mu + L(\eta - C\mu)) = P^{-1}\mu + C^{\mathsf{T}}V^{-1}\eta$
    (\cref{thm:linearMeasurement-errorCov-inv-eq}, and $L = P'C^{\mathsf{T}}V^{-1}$ by
    \cref{thm:linearMeasurement-gain-eq-errorCov-mul}). Two steps give
    $\Lambda_2^{-1} = \Sigma_x^{-1} + \sum_i C_i^{\mathsf{T}}V_i^{-1}C_i$ and
    $\Lambda_2^{-1}\hat x_2 = \Sigma_x^{-1}\mu_x + \sum_i C_i^{\mathsf{T}}V_i^{-1}\eta_i$. One
    batch step with $C$ and $\Sigma_v$ gives the same two right-hand sides, since
    $\Sigma_v^{-1} = \operatorname{Diag}(V_1^{-1}, V_2^{-1})$ splits
    $C^{\mathsf{T}}\Sigma_v^{-1}C$ and $C^{\mathsf{T}}\Sigma_v^{-1}\eta$ into the two sums.
    Multiplying by $\Lambda_2$ gives the claim. -/)]
theorem sequential_estimate_eq_batch_two {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ)
    (hSx : Sx.PosDef) (μx : Fin n → ℝ)
    (C₁ : Matrix (Fin m₁) (Fin n) ℝ) (C₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (hV₁ : V₁.PosDef)
    (hV₂ : V₂.PosDef) (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) :
    let L₁ := Sx * C₁ᵀ * (C₁ * Sx * C₁ᵀ + V₁)⁻¹
    let x₁ := μx + L₁ *ᵥ (η₁ - C₁ *ᵥ μx)
    let Λ₁ := Sx - L₁ * C₁ * Sx
    let L₂ := Λ₁ * C₂ᵀ * (C₂ * Λ₁ * C₂ᵀ + V₂)⁻¹
    let x₂ := x₁ + L₂ *ᵥ (η₂ - C₂ *ᵥ x₁)
    let C : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.fromRows C₁ C₂
    let Sv : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks V₁ 0 0 V₂
    x₂ = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx) :=
  (sequential_estimator Sx hSx μx C₁ C₂ V₁ V₂ hV₁ hV₂ η₁ η₂).2.2.1

-- Two measurements processed in sequence give the batch error covariance
/-- For `Σ_x > 0` and `V₁, V₂ > 0`, the recursion `Λ₀ = Σ_x`,
`Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`, `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁` gives
`Λ₂ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x`, the batch error covariance for `C = [C₁; C₂]`,
`Σ_v = diag(V₁, V₂)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.7. -/
@[blueprint "thm:sequential-errorCov-eq-batch-two"
  (title := "Sequential processing of two measurements: the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$,
    $C_i \in \mathbb{R}^{m_i\times n}$ and $V_i = V_i^{\mathsf{T}} > 0$ in
    $\mathbb{R}^{m_i\times m_i}$ for $i = 1, 2$. Define
    \[
    \Lambda_0 = \Sigma_x, \qquad
    L_i = \Lambda_{i-1}C_i^{\mathsf{T}}\bigl(C_i\Lambda_{i-1}C_i^{\mathsf{T}} + V_i\bigr)^{-1},
    \qquad \Lambda_i = \Lambda_{i-1} - L_iC_i\Lambda_{i-1}, \qquad i = 1, 2 ,
    \]
    and the stacked
    $C = \left[\begin{smallmatrix} C_1 \\ C_2 \end{smallmatrix}\right]$,
    $\Sigma_v = \operatorname{Diag}(V_1, V_2)$. Then
    \[
    \Lambda_2 = \Sigma_x - \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}} + \Sigma_v\bigr)^{-1}
    C\Sigma_x ,
    \]
    the error covariance of \cref{thm:covMat-linearMeasurement-error} for the stacked
    measurement.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.7.
  -/)
  (proof := /-- By \cref{thm:linearMeasurement-errorCov-inv-eq} at each step,
    $\Lambda_2^{-1} = \Sigma_x^{-1} + C_1^{\mathsf{T}}V_1^{-1}C_1 + C_2^{\mathsf{T}}V_2^{-1}C_2$,
    and the batch error covariance $\Lambda$ has
    $\Lambda^{-1} = \Sigma_x^{-1} + C^{\mathsf{T}}\Sigma_v^{-1}C$, the same matrix since
    $\Sigma_v^{-1} = \operatorname{Diag}(V_1^{-1}, V_2^{-1})$. Both are positive definite, so
    equal inverses give $\Lambda_2 = \Lambda$. -/)]
theorem sequential_errorCov_eq_batch_two {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ)
    (hSx : Sx.PosDef)
    (C₁ : Matrix (Fin m₁) (Fin n) ℝ) (C₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (hV₁ : V₁.PosDef)
    (hV₂ : V₂.PosDef) :
    let L₁ := Sx * C₁ᵀ * (C₁ * Sx * C₁ᵀ + V₁)⁻¹
    let Λ₁ := Sx - L₁ * C₁ * Sx
    let L₂ := Λ₁ * C₂ᵀ * (C₂ * Λ₁ * C₂ᵀ + V₂)⁻¹
    let Λ₂ := Λ₁ - L₂ * C₂ * Λ₁
    let C : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.fromRows C₁ C₂
    let Sv : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks V₁ 0 0 V₂
    Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  (sequential_estimator Sx hSx 0 C₁ C₂ V₁ V₂ hV₁ hV₂ 0 0).2.2.2

-- Any number of measurements, in any order, give the batch estimate
/-- For `Σ_x > 0`, `Vᵢ > 0` and measured values `ηᵢ` of `N` measurements processed in the order
`σ`, any sequence `(x̂ₖ, Λₖ)` with `x̂₀ = μ_x`, `Λ₀ = Σ_x` and the update of Theorem 24.7 for the
measurement `σ(k)` at step `k + 1` has `x̂_N = μ_x + Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹(η - Cμ_x)`, the batch
estimate for the stacked `C`, `Σ_v = diag(V₁, …, V_N)` and `η`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.7. -/
@[blueprint "thm:sequential-estimate-eq-batch"
  (title := "Sequential processing in any order: the estimate")
  (statement := /-- Let $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$ and
    $\mu_x \in \mathbb{R}^n$, and for $i = 1, \dots, N$ let $C_i \in \mathbb{R}^{m_i\times n}$,
    $V_i = V_i^{\mathsf{T}} > 0$ in $\mathbb{R}^{m_i\times m_i}$ and
    $\eta_i \in \mathbb{R}^{m_i}$. Let $\sigma$ be a permutation of $\{1, \dots, N\}$ and let
    $(\hat x_k)$, $(\Lambda_k)$ satisfy $\hat x_0 = \mu_x$, $\Lambda_0 = \Sigma_x$ and, for
    $k < N$ with $i = \sigma(k + 1)$,
    \[
    L_k = \Lambda_kC_i^{\mathsf{T}}\bigl(C_i\Lambda_kC_i^{\mathsf{T}} + V_i\bigr)^{-1}, \qquad
    \hat x_{k+1} = \hat x_k + L_k(\eta_i - C_i\hat x_k), \qquad
    \Lambda_{k+1} = \Lambda_k - L_kC_i\Lambda_k .
    \]
    Let $C$ be the stacked matrix with blocks $C_1, \dots, C_N$,
    $\Sigma_v = \operatorname{Diag}(V_1, \dots, V_N)$ and $\eta$ the stacked vector with
    blocks $\eta_1, \dots, \eta_N$. Then
    \[
    \hat x_N = \mu_x + \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}} + \Sigma_v\bigr)^{-1}
    (\eta - C\mu_x) ,
    \]
    the minimum-variance linear estimate of \cref{thm:linearMeasurement-estimate} for the
    stacked measurement with zero-mean noise.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.7.
  -/)
  (proof := /-- By induction on $k \le N$ with the information-form update of
    \cref{thm:sequential-estimate-eq-batch-two}: $\Lambda_k > 0$,
    $\Lambda_k^{-1} = \Sigma_x^{-1} + \sum C_i^{\mathsf{T}}V_i^{-1}C_i$ and
    $\Lambda_k^{-1}\hat x_k = \Sigma_x^{-1}\mu_x + \sum C_i^{\mathsf{T}}V_i^{-1}\eta_i$, the sums
    over the measurements $i$ processed in the first $k$ steps. At $k = N$ every measurement
    has been processed, and the sums are $C^{\mathsf{T}}\Sigma_v^{-1}C$ and
    $C^{\mathsf{T}}\Sigma_v^{-1}\eta$ as $\Sigma_v^{-1} =
    \operatorname{Diag}(V_1^{-1}, \dots, V_N^{-1})$; one batch update gives the same, and
    multiplying by $\Lambda_N$ gives the claim. -/)]
theorem sequential_estimate_eq_batch (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (hSx : Sx.PosDef) (μx : Fin n → ℝ) (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ)
    (Vi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (hV : ∀ i, (Vi i).PosDef)
    (ηi : ∀ i, Fin (mi i) → ℝ) (σ : Equiv.Perm (Fin N)) (xh : ℕ → Fin n → ℝ)
    (Λ : ℕ → Matrix (Fin n) (Fin n) ℝ) (h0 : xh 0 = μx) (hΛ0 : Λ 0 = Sx)
    (hstep : ∀ (k : ℕ) (hk : k < N),
      let i := σ ⟨k, hk⟩
      let Lk := Λ k * (Ci i)ᵀ * (Ci i * Λ k * (Ci i)ᵀ + Vi i)⁻¹
      xh (k + 1) = xh k + Lk *ᵥ (ηi i - Ci i *ᵥ xh k) ∧ Λ (k + 1) = Λ k - Lk * Ci i * Λ k) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let Sv : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Vi
    let η : (Σ i, Fin (mi i)) → ℝ := fun p => ηi p.1 p.2
    xh N = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx) :=
  (sequential_estimator_general N mi Sx hSx μx Ci Vi hV ηi σ xh Λ h0 hΛ0 hstep).1

-- Any number of measurements, in any order, give the batch error covariance
/-- For `Σ_x > 0`, `Vᵢ > 0` and measured values `ηᵢ` of `N` measurements processed in the order
`σ`, any sequence `(x̂ₖ, Λₖ)` with `x̂₀ = μ_x`, `Λ₀ = Σ_x` and the update of Theorem 24.7 for the
measurement `σ(k)` at step `k + 1` has `Λ_N = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x`, the batch error
covariance for the stacked `C` and `Σ_v = diag(V₁, …, V_N)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 24.7. -/
@[blueprint "thm:sequential-errorCov-eq-batch"
  (title := "Sequential processing in any order: the error covariance")
  (latexEnv := "lemma")
  (statement := /-- Let $\Sigma_x = \Sigma_x^{\mathsf{T}} > 0$ in $\mathbb{R}^{n\times n}$ and
    $\mu_x \in \mathbb{R}^n$, and for $i = 1, \dots, N$ let $C_i \in \mathbb{R}^{m_i\times n}$,
    $V_i = V_i^{\mathsf{T}} > 0$ in $\mathbb{R}^{m_i\times m_i}$ and
    $\eta_i \in \mathbb{R}^{m_i}$. Let $\sigma$ be a permutation of $\{1, \dots, N\}$ and let
    $(\hat x_k)$, $(\Lambda_k)$ satisfy $\hat x_0 = \mu_x$, $\Lambda_0 = \Sigma_x$ and, for
    $k < N$ with $i = \sigma(k + 1)$,
    \[
    L_k = \Lambda_kC_i^{\mathsf{T}}\bigl(C_i\Lambda_kC_i^{\mathsf{T}} + V_i\bigr)^{-1}, \qquad
    \hat x_{k+1} = \hat x_k + L_k(\eta_i - C_i\hat x_k), \qquad
    \Lambda_{k+1} = \Lambda_k - L_kC_i\Lambda_k .
    \]
    Let $C$ be the stacked matrix with blocks $C_1, \dots, C_N$ and
    $\Sigma_v = \operatorname{Diag}(V_1, \dots, V_N)$. Then
    \[
    \Lambda_N = \Sigma_x - \Sigma_xC^{\mathsf{T}}\bigl(C\Sigma_xC^{\mathsf{T}} + \Sigma_v\bigr)^{-1}
    C\Sigma_x ,
    \]
    the error covariance of \cref{thm:covMat-linearMeasurement-error} for the stacked
    measurement.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~24.7.
  -/)
  (proof := /-- The induction in the proof of \cref{thm:sequential-estimate-eq-batch} gives
    $\Lambda_N^{-1} = \Sigma_x^{-1} + C^{\mathsf{T}}\Sigma_v^{-1}C$, which is the inverse of the
    batch error covariance by \cref{thm:linearMeasurement-errorCov-inv-eq}. Both matrices are
    positive definite, so equal inverses give equal matrices. -/)]
theorem sequential_errorCov_eq_batch (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (hSx : Sx.PosDef) (μx : Fin n → ℝ) (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ)
    (Vi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (hV : ∀ i, (Vi i).PosDef)
    (ηi : ∀ i, Fin (mi i) → ℝ) (σ : Equiv.Perm (Fin N)) (xh : ℕ → Fin n → ℝ)
    (Λ : ℕ → Matrix (Fin n) (Fin n) ℝ) (h0 : xh 0 = μx) (hΛ0 : Λ 0 = Sx)
    (hstep : ∀ (k : ℕ) (hk : k < N),
      let i := σ ⟨k, hk⟩
      let Lk := Λ k * (Ci i)ᵀ * (Ci i * Λ k * (Ci i)ᵀ + Vi i)⁻¹
      xh (k + 1) = xh k + Lk *ᵥ (ηi i - Ci i *ᵥ xh k) ∧ Λ (k + 1) = Λ k - Lk * Ci i * Λ k) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let Sv : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Vi
    Λ N = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  (sequential_estimator_general N mi Sx hSx μx Ci Vi hV ηi σ xh Λ h0 hΛ0 hstep).2

end PartsD

end PartsD

end LinearSystems
