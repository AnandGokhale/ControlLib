/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas, Anand Gokhale
-/
module

public import ControlLib.LinearSystems.LyapunovStability
public import ControlLib.Contraction.Norms.WeightedNorm
public import ControlLib.LinearSystems.Stability.Continuous.Hurwitz
public import ControlLib.LinearSystems.Stability.Continuous.LyapunovEquation
public import ControlLib.LinearSystems.Stability.DefsStability
public import ControlLib.LinearSystems.Stability.Discrete.LyapunovEquation
public import ControlLib.LinearSystems.Stability.Discrete.LyapunovLTI
public import ControlLib.MatrixAlgebra.Jordan
public import ControlLib.MatrixAlgebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Architect

/-!
# Stability of linear time-invariant systems

Chapter 10 of Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*: stability
of `ẋ = Ax` and `x(t+1) = Ax(t)`; the eigenvalue classification and the growth bound for `e^{At}`;
the Lyapunov equation (integral formula, the Lyapunov operator and its spectrum, instability, the
quadratic cost); LaSalle's principle for linear systems; marginal stability in discrete time; and
Lyapunov's indirect method.

George Pappas's statements and proofs, for the results where `LinearSystems/Stability/` is weaker or
silent. Everything is stated on a system `sys` (`ContinuousLTI`, `DiscreteLTI`) under zero input,
with the library's stability notions at the origin; Hurwitz and Schur matrices are `IsHurwitz` and
`IsSchur`, with George's spectrum form proved as `isHurwitz_iff_forall_mem_spectrum` and
`isSchur_iff_forall_mem_spectrum`. The eigenvalue test for asymptotic stability is
`ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz`.
-/

@[expose] public section

namespace LinearSystems

/-! ## From `Foundations/Matrix.lean` -/

section S0

open Matrix intervalIntegral Filter Topology ProbabilityTheory VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (abs_mul_apply_le). -/
lemma abs_mul_apply_le {k l p : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin p) ℝ)
    {a b : ℝ} (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i : Fin k) (j : Fin p) :
    |(X * Y) i j| ≤ l * (a * b) := by
  rw [Matrix.mul_apply]
  calc |∑ r, X i r * Y r j| ≤ ∑ r, |X i r * Y r j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin l, a * b := Finset.sum_le_sum fun r _ => by
        rw [abs_mul]
        exact mul_le_mul (hX i r) (hY r j) (abs_nonneg _) ((abs_nonneg _).trans (hX i r))
    _ = l * (a * b) := by simp

end S0

/-! ## From `Foundations/MatrixExp.lean` -/

section S1

open Matrix intervalIntegral Filter Topology ProbabilityTheory VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: The continuous linear map `X ↦ Xᵀ`. -/
noncomputable def transposeCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

/-- Helper: The continuous linear map `X ↦ X i j`. -/
noncomputable def entryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Helper (hasDerivAt_conj). -/
lemma hasDerivAt_conj (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s => NormedSpace.exp ((s : ℝ) • A) * Y * (NormedSpace.exp ((s : ℝ) • A))ᵀ)
      (NormedSpace.exp ((t : ℝ) • A) * (A * Y + Y * Aᵀ) * (NormedSpace.exp ((t : ℝ) • A))ᵀ) t := by
  have hE := hasDerivAt_expm A t
  have hET : HasDerivAt (fun s => (NormedSpace.exp ((s : ℝ) • A))ᵀ) ((NormedSpace.exp ((t : ℝ) • A)
      * A)ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hE
  have := (hE.mul_const Y).mul hET
  convert this using 1
  all_goals first
    | rfl
    | (rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc])

/-- Helper (no book label): `(e^{At})ᵀ = e^{Aᵀt}`. -/
lemma expm_transpose (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : (NormedSpace.exp ((t : ℝ) • A))ᵀ =
    NormedSpace.exp ((t : ℝ) • Aᵀ) := by
  rw [← Matrix.exp_transpose, transpose_smul]

end S1

/-! ## From `Foundations/Spectrum.lean` -/

section S2

open Matrix intervalIntegral Filter Topology ProbabilityTheory VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `IsHurwitz` in spectrum form, the book's definition of a Hurwitz matrix: every eigenvalue `λ`
of `A`, read over `ℂ` (`λ ∈ σ(A)`), has `Re λ < 0`. ControlLib's `IsHurwitz` is stated through
eigenpairs of the complexification.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 10.2. -/
@[blueprint "thm:isHurwitz-iff-forall-mem-spectrum"
  (title := "Hurwitz matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of its
    complexification (\cref{def:matrix-complexify}). Then $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}) if and only if $\operatorname{Re}\lambda < 0$ for every
    $\lambda \in \sigma(A)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~10.2.
  -/)
  (proof := /-- A complex number lies in the spectrum of a square matrix exactly when it has an
    eigenvector $v \ne 0$, which is the eigenpair form of the definition. -/)]
theorem isHurwitz_iff_forall_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitz A ↔ ∀ μ ∈ spectrum ℂ (complexify A), μ.re < 0 := by
  simp only [IsHurwitz, Matrix.mem_spectrum_iff_exists_eigenpair]
  exact ⟨fun h μ ⟨v, hv, hAv⟩ => h μ v hv hAv, fun h μ v hv hAv => h μ ⟨v, hv, hAv⟩⟩

/-- `IsSchur` in spectrum form, the book's definition of a Schur (Schur stable) matrix: every
eigenvalue `λ` of `A`, read over `ℂ` (`λ ∈ σ(A)`), has `|λ| < 1`. ControlLib's `IsSchur` is
stated through eigenpairs of the complexification.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 10.2. -/
@[blueprint "thm:isSchur-iff-forall-mem-spectrum"
  (title := "Schur matrices")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of its
    complexification (\cref{def:matrix-complexify}). Then $A$ is Schur
    (\cref{def:stability-isSchur}) if and only if $\lvert\lambda\rvert < 1$ for every
    $\lambda \in \sigma(A)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~10.2.
  -/)
  (proof := /-- A complex number lies in the spectrum of a square matrix exactly when it has an
    eigenvector $v \ne 0$, which is the eigenpair form of the definition. -/)]
theorem isSchur_iff_forall_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) :
    IsSchur A ↔ ∀ μ ∈ spectrum ℂ (complexify A), ‖μ‖ < 1 := by
  simp only [IsSchur, Matrix.mem_spectrum_iff_exists_eigenpair]
  exact ⟨fun h μ ⟨v, hv, hAv⟩ => h μ v hv hAv, fun h μ v hv hAv => h μ ⟨v, hv, hAv⟩⟩

/-- Helper: For Hurwitz `A`, the entries of `e^{At}` decay exponentially, uniformly. -/
lemma expm_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃ C β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ C * Real.exp (-β *
        t) := by
  obtain ⟨C, -, β, hβ, h⟩ := hA.exists_norm_toEuclideanCLM_exp_le
  exact ⟨C, β, hβ, fun t ht i j => (norm_apply_le_opNorm_toEuclideanCLM _ i j).trans (h t ht)⟩

/-- Helper: Entries of `e^{At} Y e^{Aᵀt}` decay exponentially when `A` is Hurwitz. -/
lemma conj_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j,
      |(NormedSpace.exp ((t : ℝ) • A) * Y * (NormedSpace.exp ((t : ℝ) • A))ᵀ) i j| ≤ K * Real.exp
          (-β * t) := by
  obtain ⟨C, β, hβ, hE⟩ := expm_decay A hA
  set cY := ∑ p : Fin n × Fin n, |Y p.1 p.2|
  have hY : ∀ i j, |Y i j| ≤ cY := fun i j =>
    Finset.single_le_sum (f := fun p : Fin n × Fin n => |Y p.1 p.2|) (fun p _ => abs_nonneg _)
      (Finset.mem_univ (i, j))
  refine ⟨n * (n * (C * cY) * C), 2 * β, by linarith, fun t ht i j => ?_⟩
  have h1 := abs_mul_apply_le (NormedSpace.exp ((t : ℝ) • A)) Y (hE t ht) hY
  have h2 := abs_mul_apply_le (NormedSpace.exp ((t : ℝ) • A) * Y) (NormedSpace.exp ((t : ℝ) • A))ᵀ
      h1 (fun i j => hE t ht j i) i j
  calc _ ≤ _ := h2
    _ = n * (n * (C * cY) * C) * (Real.exp (-β * t) * Real.exp (-β * t)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Helper (no book label): `σ(Aᵀ) = σ(A)` (over `ℂ`). -/
lemma spectrum_complexify_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (complexify Aᵀ) = spectrum ℂ (complexify A) := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, complexify_transpose]
  rw [show algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (complexify A)ᵀ =
      (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - complexify A)ᵀ by
    rw [transpose_sub, algebraMap_eq_diagonal, diagonal_transpose], det_transpose]

/-- Helper (no book label): `A` is Hurwitz iff `Aᵀ` is. -/
lemma isHurwitz_transpose (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) : IsHurwitz Aᵀ := by
  rw [isHurwitz_iff_forall_mem_spectrum]
  rw [spectrum_complexify_transpose]
  exact (isHurwitz_iff_forall_mem_spectrum A).1 hA

/-- Helper (no book label, l04:pro:charpoly): `Ax = μx` for some `x ≠ 0` iff
`det(μI - A) = 0`, over any field. -/
theorem exists_mulVec_eq_smul_iff_det {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (∃ x : Fin n → K, x ≠ 0 ∧ A *ᵥ x = μ • x) ↔
      (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- Helper (no book label, l04:def:eig): `μ ∈ σ(A)` iff `det(μI - A) = 0`, over any field. -/
theorem mem_spectrum_iff_det {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    μ ∈ spectrum K A ↔ (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- `l04:pro:charpoly` `λ` is an eigenvalue iff `χ_A(λ) = det(λI - A) = 0`; `χ_A` is a monic
polynomial of degree `n` (Mathlib `charpoly`, evaluating to `det(λI - A)`), with real
coefficients when `A` is real.
DECISION: "real coefficients" is `χ_{complexify A'} = χ_{A'}` mapped from `ℝ[X]` to `ℂ[X]`. -/
theorem charpoly_spec (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ μ : ℂ, (∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = μ • x) ↔
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0) ∧
    (∀ μ : ℂ, A.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det) ∧
    A.charpoly.Monic ∧ A.charpoly.natDegree = n ∧
    ∀ A' : Matrix (Fin n) (Fin n) ℝ, A = complexify A' →
      A.charpoly = A'.charpoly.map (algebraMap ℝ ℂ) := by
  refine ⟨fun μ => exists_mulVec_eq_smul_iff_det A μ, fun μ => ?_, A.charpoly_monic, ?_,
    fun A' hA => ?_⟩
  · rw [eval_charpoly, smul_one_eq_diagonal, scalar_apply]
  · simp
  · subst hA
    exact charpoly_map A' (algebraMap ℝ ℂ)

/-- `l09:pro:quadratic` (part: matrix core) Rayleigh–Ritz bounds: for a symmetric `P` with
eigenvalues `λ₁, …, λₙ` listed with repetition (`χ_P = ∏ᵢ (X - λᵢ)`),
`λ_min ‖x‖₂² ≤ xᵀPx ≤ λ_max ‖x‖₂²` for every `x`, with `λ_min = ⨅ᵢ λᵢ`, `λ_max = ⨆ᵢ λᵢ`.
The book states the bounds when `P > 0`; they hold for every symmetric `P`. -/
theorem quadForm_bounds_of_charpoly_eq_prod (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (lam : Fin n → ℝ) (hlam : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∀ x : Fin n → ℝ, (⨅ i, lam i) * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) ∧
      x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lam i) * lpNorm ℝ 2 x ^ 2 := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm P hP
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hPM : P = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose P q e hqo heig
  have hPc : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    rw [hPM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  have hr := exists_eq_iff_of_prod_X_sub_C_eq lam e (hlam.symm.trans hPc)
  have he : ∀ j, (⨅ i, lam i) ≤ e j ∧ e j ≤ ⨆ i, lam i := fun j => by
    obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩
    rw [← hi]
    exact ⟨ciInf_le (Set.finite_range lam).bddBelow i,
      le_ciSup (Set.finite_range lam).bddAbove i⟩
  have hform := dotProduct_mulVec_eq_sum_eigen P q e hqo heig
  have hnorm := dotProduct_mulVec_eq_sum_eigen 1 q (fun _ => 1) hqo (fun i => by simp)
  intro x
  have hn : lpNorm ℝ 2 x ^ 2 = ∑ i, (q i ⬝ᵥ x) ^ 2 := by
    rw [lpNorm_two_sq_eq_dotProduct_self]
    simpa using hnorm x
  rw [hform, hn, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j).2 (sq_nonneg _)⟩

/-- Helper (no book label, l10:pro:operator): every complex square matrix is triangularizable,
`MS = ST` with `S` invertible and `T` upper triangular. -/
lemma exists_upperTri_conj_lyapOp (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ S T : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ T.IsUpperTriangular ∧ M * S = S * T := by
  induction n with
  | zero => exact ⟨1, M, by simp, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hMv : M *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv.2
    let S₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (v r) (fun i => if r = j.succAbove i then 1 else 0) c
    have hS₀v : S₀ *ᵥ Pi.single 0 1 = v := by
      ext r; simp [S₀, mulVec, dotProduct, Fin.sum_univ_succ]
    have hS₀ : IsUnit S₀.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro y z hyz
      rw [← sub_eq_zero]
      set x := y - z
      have hx : S₀ *ᵥ x = 0 := by simp only [x, mulVec_sub, hyz, sub_self]
      clear_value x
      have happ : ∀ r, (S₀ *ᵥ x) r = v r * x 0 +
          ∑ i : Fin n, (if r = j.succAbove i then 1 else 0) * x i.succ := by
        intro r; simp [S₀, mulVec, dotProduct, Fin.sum_univ_succ]
      have h0 : x 0 = 0 := by
        have := congrFun hx j
        rw [happ] at this
        have hne : ∀ i, (j = j.succAbove i) = False := fun i => eq_false (Fin.succAbove_ne j i).symm
        simp only [hne, ite_false, zero_mul, Finset.sum_const_zero, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hj
      ext r
      refine Fin.cases h0 (fun k => ?_) r
      have := congrFun hx (j.succAbove k)
      rw [happ, h0, mul_zero, zero_add] at this
      simpa [Fin.succAbove_right_inj] using this
    set B := S₀⁻¹ * M * S₀ with hB
    have hBcol : ∀ i : Fin n, B i.succ 0 = 0 := by
      intro i
      have hBe : B *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        rw [hB, ← mulVec_mulVec, hS₀v, ← mulVec_mulVec, hMv, mulVec_smul, ← hS₀v, mulVec_mulVec,
          nonsing_inv_mul _ hS₀, one_mulVec]
      have := congrFun hBe i.succ
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨S₁, T₁, hS₁, hT₁, hBS₁⟩ := ih (B.submatrix Fin.succ Fin.succ)
    let S₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (Fin.cases 1 (fun _ => 0) c) (fun r' => Fin.cases 0 (fun c' => S₁ r' c') c) r
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (Fin.cases (B 0 0) (fun c' => ∑ k, B 0 k.succ * S₁ k c') c)
        (fun r' => Fin.cases 0 (fun c' => T₁ r' c') c) r
    have hS₂ : IsUnit S₂.det := by
      have hsub : S₂.submatrix Fin.succ Fin.succ = S₁ := by ext i k; simp [S₂]
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simpa [S₂, hsub] using hS₁
    refine ⟨S₀ * S₂, T, by rw [det_mul]; exact hS₀.mul hS₂, ?_, ?_⟩
    · intro r c hrc
      induction r using Fin.cases with
      | zero => exact absurd hrc (Fin.not_lt_zero _)
      | succ r' =>
        induction c using Fin.cases with
        | zero => simp [T]
        | succ c' => simpa [T] using hT₁ (Fin.succ_lt_succ_iff.1 hrc)
    · have hBS₂ : B * S₂ = S₂ * T := by
        ext r c
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        induction r using Fin.cases with
        | zero =>
          induction c using Fin.cases with
          | zero => simp [S₂, T]
          | succ c' => simp [S₂, T]
        | succ r' =>
          induction c using Fin.cases with
          | zero => simp [S₂, T, hBcol]
          | succ c' =>
            have := congrFun (congrFun hBS₁ r') c'
            simp only [Matrix.mul_apply, submatrix_apply] at this
            simpa [S₂, T, hBcol] using this
      calc M * (S₀ * S₂) = S₀ * (B * S₂) := by
            rw [hB]; simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hS₀, Matrix.one_mul]
        _ = S₀ * S₂ * T := by rw [hBS₂, Matrix.mul_assoc]

/-- Helper (no book label, l10:pro:operator): the matrix of `P ↦ TᵀP + PT` in the standard basis
of matrix units. -/
lemma toMatrix_lyapOp_apply (T : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    LinearMap.toMatrix (stdBasis ℂ (Fin n) (Fin n)) (stdBasis ℂ (Fin n) (Fin n))
      (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) (c, d) (a, b) =
      (if b = d then T a c else 0) + (if a = c then T b d else 0) := by
  rw [LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis, Matrix.mul_apply, Matrix.single_apply]
  by_cases h1 : b = d <;> by_cases h2 : a = c <;> simp [h1, h2]

open Polynomial (X C) in
/-- Helper (no book label, l10:pro:operator): for upper triangular `T`, the characteristic
polynomial of `P ↦ TᵀP + PT` is `∏_{(a,b)} (X - (T_aa + T_bb))`. -/
lemma charpoly_lyapOp_of_upperTri (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) :
    (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T).charpoly =
      ∏ p : Fin n × Fin n, (X - C (T p.1 p.1 + T p.2 p.2)) := by
  rw [← LinearMap.charpoly_toMatrix _ (stdBasis ℂ (Fin n) (Fin n))]
  set K := LinearMap.toMatrix (stdBasis ℂ (Fin n) (Fin n)) (stdBasis ℂ (Fin n) (Fin n))
    (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) with hK
  let e : Fin n × Fin n ≃ (Lex (Fin n × Fin n))ᵒᵈ := toLex.trans OrderDual.toDual
  rw [← Matrix.charpoly_reindex e, charpoly_of_isUpperTriangular]
  · rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨a, b⟩ := p
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hK,
      toMatrix_lyapOp_apply]
    simp
  · intro i j hij
    obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hK,
      toMatrix_lyapOp_apply]
    have h : toLex (c, d) < toLex (a, b) := hij
    rcases (Prod.Lex.toLex_lt_toLex).1 h with h1 | ⟨rfl, h2⟩
    · simp only at h1
      simp [hT h1, ne_of_gt h1]
    · simp only at h2
      simp [hT h2, ne_of_gt h2]

open Polynomial (X C) in
/-- Helper (no book label, l10:pro:operator): if `χ_M = ∏ (X - λᵢ)`, the characteristic
polynomial of `P ↦ MᵀP + PM` is `∏_{(i,j)} (X - (λᵢ + λⱼ))`. -/
lemma charpoly_lyapOp_eq_prod (M : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : M.charpoly = ∏ i, (X - C (lam i))) :
    (LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M).charpoly =
      ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) := by
  obtain ⟨S, T, hS, hT, hMS⟩ := exists_upperTri_conj_lyapOp M
  have hTeq : T = S⁻¹ * M * S := by
    rw [Matrix.mul_assoc, hMS, ← Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.one_mul]
  have hcT : T.charpoly = M.charpoly := by
    rw [hTeq, charpoly_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.one_mul]
  have hprod : ∀ d : Fin n → ℂ, ∏ i, (X - C (d i)) =
      ((Finset.univ.val.map d).map fun a => X - C a).prod := by
    intro d; rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hdiag : Finset.univ.val.map (fun i => T i i) = Finset.univ.val.map lam := by
    have h1 := charpoly_of_isUpperTriangular T hT
    rw [hcT, hlam, hprod, hprod] at h1
    have h2 := congrArg Polynomial.roots h1
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C,
      eq_comm] at h2
  have key : ∀ d : Fin n → ℂ, ∏ p : Fin n × Fin n, (X - C (d p.1 + d p.2)) =
      ((Finset.univ.val.map d).map fun x =>
        ((Finset.univ.val.map d).map fun y => X - C (x + y)).prod).prod := by
    intro d
    rw [Fintype.prod_prod_type, Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp, Finset.prod_eq_multiset_prod, Multiset.map_map]
  -- the congruence `Ψ(X) = SᵀXS`
  have hSt : IsUnit Sᵀ.det := by rwa [det_transpose]
  let Ψ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℂ Sᵀ ∘ₗ LinearMap.mulRight ℂ S)
      (LinearMap.mulLeft ℂ S⁻¹ᵀ ∘ₗ LinearMap.mulRight ℂ S⁻¹)
      (LinearMap.ext fun X => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, transpose_nonsing_inv, Matrix.mul_assoc,
          nonsing_inv_mul _ hS, Matrix.mul_one]
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hSt, Matrix.one_mul])
      (LinearMap.ext fun X => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, transpose_nonsing_inv, Matrix.mul_assoc,
          mul_nonsing_inv _ hS, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSt, Matrix.one_mul])
  have hΨ : ∀ Y, Ψ ((LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M) Y) =
      (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) (Ψ Y) := by
    intro Y
    simp only [Ψ, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have hMSt : Sᵀ * Mᵀ = Tᵀ * Sᵀ := by rw [← transpose_mul, hMS, transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hMSt]
    rw [Matrix.mul_assoc (Sᵀ * Y) M S, hMS, ← Matrix.mul_assoc]
  have hconj : Ψ.conj (LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M) =
      LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T := by
    refine LinearMap.ext fun X => ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hΨ, LinearEquiv.apply_symm_apply]
  have hkT := key (fun i => T i i)
  rw [← LinearEquiv.charpoly_conj Ψ, hconj, charpoly_lyapOp_of_upperTri T hT, hkT, key, hdiag]

open Polynomial (X C) in
/-- `l10:pro:operator` Let `A ∈ ℝⁿˣⁿ` have eigenvalues `λ₁, …, λₙ` (with repetition) and
`ℒ(P) = AᵀP + PA` on `ℂⁿˣⁿ`. The eigenvalues of `ℒ`, with repetition, are the `n²` numbers
`λᵢ + λⱼ`. Consequently `ℒ` is invertible, so that `AᵀP + PA = -Q` has exactly one solution for
every `Q ∈ ℂⁿˣⁿ`, iff `λᵢ + λⱼ ≠ 0` for all `i, j`.
DECISION: `ℒ` is the `ℂ`-linear map `P ↦ (complexify A)ᵀP + P(complexify A)` (`LinearMap.mulLeft` +
`LinearMap.mulRight`); its eigenvalues with repetition are the roots of `LinearMap.charpoly ℒ`
(approved `conv-eigenvalue-lists`), indexed by `(i, j) ∈ Fin n × Fin n`; "invertible" is
`IsUnit ℒ`. -/
private theorem charpoly_lyapunovOperator (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (complexify A).charpoly = ∏ i, (X - C (lam i))) :
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.mulLeft ℂ (complexify A)ᵀ + LinearMap.mulRight ℂ (complexify A)
    (∀ P, L P = (complexify A)ᵀ * P + P * complexify A) ∧
    L.charpoly = ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) ∧
    (IsUnit L ↔ ∀ i j, lam i + lam j ≠ 0) ∧
    ((∀ Q : Matrix (Fin n) (Fin n) ℂ, ∃! P : Matrix (Fin n) (Fin n) ℂ,
      (complexify A)ᵀ * P + P * complexify A = -Q) ↔ ∀ i j, lam i + lam j ≠ 0) := by
  intro L
  have hL : ∀ P, L P = (complexify A)ᵀ * P + P * complexify A := fun P => rfl
  have hchar : L.charpoly = ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) :=
    charpoly_lyapOp_eq_prod (complexify A) lam hlam
  have hunit : IsUnit L ↔ ∀ i j, lam i + lam j ≠ 0 := by
    rw [← not_iff_not, ← spectrum.zero_mem_iff ℂ, Module.End.mem_spectrum_iff_isRoot_charpoly,
      hchar, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub, neg_eq_zero, Prod.exists, not_forall, not_not]
  refine ⟨hL, hchar, hunit, ?_⟩
  rw [← hunit, Module.End.isUnit_iff, Function.bijective_iff_existsUnique]
  constructor
  · intro h Q
    have := h (-Q)
    rw [neg_neg] at this
    exact this
  · intro h Q
    exact h (-Q)

/-- `l10:def:semisimple` An eigenvalue of `A ∈ ℂⁿˣⁿ` is semisimple if its geometric multiplicity
equals its algebraic multiplicity, and defective otherwise.
DECISION: `IsSemisimpleEigenvalue`; "defective" is its negation. -/
private theorem isSemisimpleEigenvalue_iff (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (h : lam ∈ spectrum ℂ A) :
    (IsSemisimpleEigenvalue A lam ↔ geoMult A lam = algMult A lam) ∧
    (¬ IsSemisimpleEigenvalue A lam ↔ geoMult A lam ≠ algMult A lam) := by
  have _ := h
  have e : IsSemisimpleEigenvalue A lam ↔ geoMult A lam = algMult A lam := by
    rw [Matrix.IsSemisimpleEigenvalue, geoMult, ker_sub_smul_one_eq_eigenspace]; rfl
  exact ⟨e, not_congr e⟩

end S2

/-! ## From `Foundations/SVD.lean` -/

section S3

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l10:lem:growth): `e^{tM}v` grows at most like `p(t)e^{αt}`, `p` a
polynomial with nonnegative coefficients and degree `< n`, when every eigenvalue of `M` has
real part `≤ α`. -/
lemma norm_exp_smul_mulVec_le_poly (M : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (hα : ∀ μ ∈ spectrum ℂ M, μ.re ≤ α) (v : Fin n → ℂ) :
    ∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t) := by
  refine Matrix.forall_of_genEigenvector M (fun v => ∃ p : Polynomial ℝ,
    (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t))
    ⟨0, fun k => by simp, by simp, fun t _ => by simp⟩ ?_ ?_ v
  · rintro x y ⟨p, hp0, hpd, hp⟩ ⟨q, hq0, hqd, hq⟩
    refine ⟨p + q, fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hp0 k) (hq0 k),
      (Polynomial.degree_add_le _ _).trans_lt (max_lt hpd hqd), fun t ht => ?_⟩
    rw [mulVec_add, Polynomial.eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))
  · intro μ hspec w hw
    rw [Fintype.card_fin] at hw
    set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)
    refine ⟨∑ i ∈ Finset.range n, Polynomial.C (‖N ^ i *ᵥ w‖ / i.factorial) * Polynomial.X ^ i,
      fun k => ?_, ?_, fun t ht => ?_⟩
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> positivity
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; simp only [Finset.mem_range] at hi; omega
      · rfl
    · rw [Matrix.exp_smul_mulVec_of_pow_mulVec_eq_zero M μ n w hw, ← Complex.exp_eq_exp_ℂ,
        norm_smul, Complex.norm_exp]
      have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
      rw [hre, Polynomial.eval_finsetSum, mul_comm _ (Real.exp (α * t))]
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hα μ hspec]))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg ht]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      apply le_of_eq; ring

/-- Helper (no book label, l10:lem:growth): a polynomial with nonnegative coefficients is
nonnegative on `[0, ∞)`. -/
lemma eval_nonneg_of_coeff_nonneg (p : Polynomial ℝ) (hp : ∀ k, 0 ≤ p.coeff k) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ p.eval t := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg ht i)

/-- Helper (no book label, l10:lem:growth): `p(t)e^{αt} ≤ Me^{βt}` on `[0, ∞)` for `β > α` and
`p` with nonnegative coefficients. -/
lemma exists_eval_mul_exp_le (p : Polynomial ℝ) (hp : ∀ k, 0 ≤ p.coeff k) (α β : ℝ)
    (h : α < β) : ∃ M : ℝ, ∀ t, 0 ≤ t → p.eval t * Real.exp (α * t) ≤ M * Real.exp (β * t) := by
  set ε := β - α
  have hε : 0 < ε := sub_pos.2 h
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (i.factorial / ε ^ i),
    fun t ht => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hβ : Real.exp (β * t) = Real.exp (ε * t) * Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; simp only [ε]; ring
  rw [hβ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  have hfac := Real.pow_div_factorial_le_exp (x := ε * t) (mul_nonneg hε.le ht) i
  have hpos : 0 < ε ^ i := pow_pos hε i
  have hf : (0 : ℝ) < i.factorial := by positivity
  rw [mul_pow, div_le_iff₀ hf] at hfac
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- `l10:lem:growth` Let `A ∈ ℝⁿˣⁿ` and `α = maxᵢ Re λᵢ` over its distinct eigenvalues. There is a
polynomial `p` with nonnegative coefficients and degree less than `n` such that
`‖e^{At}‖₂ ≤ p(t)e^{αt}` for all `t ≥ 0`. In particular, for every `β > α` there is `M_β` with
`‖e^{At}‖₂ ≤ M_β e^{βt}` for all `t ≥ 0`.
DECISION: `α` is the greatest real part over `spectrum ℂ (complexify A)` (`IsGreatest`; the book's
`n ≥ 1`
makes it exist); "degree less than `n`" is `p.degree < n` (the zero polynomial allowed). -/
private theorem opNorm_two_expm_le_poly_mul_exp (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify A)) α) :
    (∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧ ∀ t, 0 ≤ t →
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ p.eval t * Real.exp (α * t)) ∧
    ∀ β : ℝ, α < β → ∃ M : ℝ, ∀ t, 0 ≤ t →
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp (β * t) := by
  have hα' : ∀ μ ∈ spectrum ℂ (complexify A), μ.re ≤ α := fun μ hμ => hα.2 ⟨μ, hμ, rfl⟩
  choose p hp0 hpd hp using fun j : Fin n =>
    norm_exp_smul_mulVec_le_poly (complexify A) α hα' (Pi.single j 1)
  set q := Polynomial.C (n : ℝ) * ∑ j, p j
  have hs0 : ∀ k, 0 ≤ (∑ j, p j).coeff k := fun k => by
    rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun j _ => hp0 j k
  have hq0 : ∀ k, 0 ≤ q.coeff k := fun k => by
    rw [Polynomial.coeff_C_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hs0 k)
  have hqd : q.degree < n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun j _ =>
      (Polynomial.degree_lt_iff_coeff_zero _ _).1 (hpd j) m hm, mul_zero]
  have hbound : ∀ t, 0 ≤ t →
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ q.eval t * Real.exp (α * t) := by
    intro t ht
    have hent : ∀ i j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ (∑ j, p j).eval t * Real.exp (α * t)
        := by
      intro i j
      have h1 : |NormedSpace.exp ((t : ℝ) • A) i j| = ‖(NormedSpace.exp ((t : ℂ) • complexify A) *ᵥ
          Pi.single j 1) i‖ := by
        rw [← Matrix.complexify_smul, ← Matrix.complexification_exp]
        simp [complexify, mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      refine (norm_le_pi_norm _ i).trans ((hp j t ht).trans ?_)
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      exact Finset.single_le_sum (f := fun j => (p j).eval t * Real.exp (α * t))
        (fun k _ => mul_nonneg (eval_nonneg_of_coeff_nonneg _ (hp0 k) ht) (Real.exp_pos _).le)
        (Finset.mem_univ j)
    refine (opNorm_lpNorm_two_le_card_mul hent).trans (le_of_eq ?_)
    simp only [Fintype.card_fin, q, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  refine ⟨⟨q, hq0, hqd, hbound⟩, fun β hβ => ?_⟩
  obtain ⟨M, hM⟩ := exists_eval_mul_exp_le q hq0 α β hβ
  exact ⟨M, fun t ht => (hbound t ht).trans (hM t ht)⟩

end S3

/-! ## From `Model/Linearization.lean` -/

section S4

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The Jacobian `∂f/∂x (x̄, ū)` of `f(x, u)` with respect to `x`: the matrix whose `(i, j)` entry
is `∂fᵢ/∂xⱼ (x̄, ū)`, i.e. the Fréchet derivative of `x ↦ f(x, ū)` at `x̄` applied to the `j`-th
unit vector, read in coordinate `i`. It is the zero matrix when `x ↦ f(x, ū)` is not
differentiable at `x̄`. ControlLib's analogue is the predicate `HasJacobianAt`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 5.2. -/
@[blueprint "def:jacX"
  (title := "Jacobian with respect to the state")
  (statement := /-- Let $f : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}^p$ and
    $(\bar x, \bar u) \in \mathbb{R}^n \times \mathbb{R}^m$. The \emph{Jacobian}
    $\frac{\partial f}{\partial x}(\bar x, \bar u) \in \mathbb{R}^{p\times n}$ is the matrix with
    entries
    \[
    \Bigl(\frac{\partial f}{\partial x}(\bar x, \bar u)\Bigr)_{ij}
      = \frac{\partial f_i}{\partial x_j}(\bar x, \bar u),
    \]
    the $i$-th component of the derivative of $x \mapsto f(x, \bar u)$ at $\bar x$ applied to the
    $j$-th unit vector $e_j$. If $x \mapsto f(x, \bar u)$ is not differentiable at $\bar x$, it is
    taken to be the zero matrix.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~5.2.
  -/)]
noncomputable def jacX {ι κ : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → κ → ℝ)
    (xbar : Fin n → ℝ) (ubar : ι → ℝ) : Matrix κ (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun x => f x ubar) xbar (Pi.single j 1) i

/-- Helper (no book label, l05:thm:linearization): `∂f/∂x` acts as the Fréchet derivative. -/
theorem jacX_mulVec_eq_fderiv {ι : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → Fin p → ℝ)
    (xbar : Fin n → ℝ) (ubar : ι → ℝ) (v : Fin n → ℝ) :
    jacX f xbar ubar *ᵥ v = fderiv ℝ (fun x => f x ubar) xbar v := by
  have : jacX f xbar ubar = LinearMap.toMatrix'
      (fderiv ℝ (fun x => f x ubar) xbar : (Fin n → ℝ) →ₗ[ℝ] Fin p → ℝ) := by
    ext i j
    simp only [jacX, of_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  rw [this, LinearMap.toMatrix'_mulVec]
  rfl

end S4

/-! ## From `Stability/Lyapunov.lean` -/

section S6

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper: the quadratic form `y ↦ yᵀPy` is differentiable. -/
lemma differentiable_quadForm (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- The quadratic form `y ↦ yᵀPy` is `C¹`. -/
private lemma contDiff_quadForm (P : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- Helper: the derivative of `yᵀPy` at `x` in the direction `v` is `vᵀPx + xᵀPv`. -/
lemma fderiv_quadForm_apply (P : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) x v = v ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ v) := by
  set c := v ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ v)
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := ((differentiable_quadForm P) (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  have heq : ((fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) ∘ fun s : ℝ => x + s • v) =
      fun s => x ⬝ᵥ (P *ᵥ x) + s * c + s ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
    ext s
    simp only [Function.comp_apply, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    ring
  rw [heq] at h1
  have h2 : HasDerivAt (fun s : ℝ => x ⬝ᵥ (P *ᵥ x) + s * c + s ^ 2 * (v ⬝ᵥ (P *ᵥ v))) c 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (x ⬝ᵥ (P *ᵥ x))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ⬝ᵥ (P *ᵥ v)))
    convert this using 1
    · funext s; simp
    · simp
  exact h1.unique h2

/-- Helper: the derivative of `V(x) = xᵀPx` along `ẋ = f(x)` is `f(x)ᵀPx + xᵀPf(x)`. -/
lemma lieDeriv_quadForm (P : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x = f x ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ f x) :=
  fderiv_quadForm_apply P x (f x)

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

/-- Helper: `t ↦ e^{At}x₀` is a trajectory of `ẋ = Ax` on `[0, ∞)`. -/
lemma isTrajectoryOn_expm_mulVec (sys : ContinuousLTI (Fin n) U Y ℝ) (x₀ : Fin n → ℝ) :
    sys.IsTrajectoryOn 0
      (fun t => NormedSpace.exp ((t : ℝ) • sys.A) *ᵥ x₀) (Set.Ici 0) :=
  (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt (u := 0) continuousOn_const
    Set.ordConnected_Ici).2 fun t _ => by simpa using
      (((expm_deriv sys.A).2.2.2.2 x₀).1 t).hasDerivWithinAt

/-- A trajectory of `ẋ = Ax` on `[0, ∞)` has derivative `Ax(t)` at every `t ≥ 0`. -/
private lemma hasDerivWithinAt_of_isTrajectoryOn_zero {sys : ContinuousLTI (Fin n) U Y ℝ}
    {x : ℝ → Fin n → ℝ} (hx : sys.IsTrajectoryOn 0 x (Set.Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt x (sys.A *ᵥ x t) (Set.Ici 0) t := by
  simpa using (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt (u := 0) continuousOn_const
    Set.ordConnected_Ici).1 hx t ht

/-- Helper (no book label, l10:thm:quadratic): along a solution of `ẋ = Ax`,
`d/dt x(t)ᵀPx(t) = x(t)ᵀ(AᵀP + PA)x(t)` for `P = Pᵀ`. -/
lemma hasDerivWithinAt_quadForm_linear (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    {x : ℝ → Fin n → ℝ} {I : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (A *ᵥ x t) I t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t)) I t := by
  have h := ((differentiable_quadForm P) (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  rw [← (lieDeriv_quadForm_linear A P hP).1 (x t)]
  exact h

/-- Helper (no book label, l10:thm:quadratic): a real positive semidefinite matrix is symmetric. -/
lemma transpose_eq_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    Pᵀ = P := by
  have := hP.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- Helper (no book label, l10:thm:quadratic): the least entry of a positive list is positive. -/
lemma ciInf_pos_of_forall_pos (hn : 0 < n) (lam : Fin n → ℝ) (h : ∀ i, 0 < lam i) :
    0 < ⨅ i, lam i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := lam)
  rw [← hi]; exact h i

/-- Helper (no book label, l10:thm:quadratic): `minᵢ λᵢ ≤ maxᵢ λᵢ` for a nonempty list. -/
lemma ciInf_le_ciSup_fin (hn : 0 < n) (lam : Fin n → ℝ) : (⨅ i, lam i) ≤ ⨆ i, lam i :=
  (ciInf_le (Set.finite_range lam).bddBelow ⟨0, hn⟩).trans
    (le_ciSup (Set.finite_range lam).bddAbove ⟨0, hn⟩)

open Polynomial (X C) in
/-- `l10:thm:quadratic` Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `yᵀQy ≥ c‖y‖₂²`, `c ≥ 0`. Then
every trajectory of `ẋ = Ax` satisfies `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-ct/(2λ_max(P))} ‖x(0)‖₂`.
Part (i) is `c = 0`, part (ii) is `c = λ_min(Q)`.
DECISION: `λ_min(P)`, `λ_max(P)` through an eigenvalue list of `P` with repetition. -/
private theorem lpNorm_two_le_exp_of_lyapunov_eq (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ y : Fin n → ℝ, c * lpNorm ℝ 2 y ^ 2 ≤ y ⬝ᵥ (Q *ᵥ y)) {x : ℝ → Fin n → ℝ}
    (hx : sys.IsTrajectoryOn 0 x (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    lpNorm ℝ 2 (x t) ≤ √((⨆ i, lamP i) / (⨅ i, lamP i)) *
      Real.exp (-(c / (2 * ⨆ i, lamP i)) * t) * lpNorm ℝ 2 (x 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (x t) 0, map_zero]
    positivity
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hmin := ciInf_pos_of_forall_pos hn lamP ((definite_eigenvalue_test P hPs lamP hlamP).1.1 hP)
  have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
  simpa only [sub_zero] using
    lpNorm_two_le_of_lyapunov_decay (f := fun y => sys.A *ᵥ y) (V := fun y => y ⬝ᵥ (P *ᵥ y))
      (s := sys.toContinuousSystem.zeroInput) (fun t x => by simp)
      isOpen_univ (contDiff_quadForm P).contDiffOn hmin hmax hc
      (fun y _ => quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP y)
      (fun y _ => by
        rw [(lieDeriv_quadForm_linear sys.A P hPs).1, hPQ, neg_mulVec, dotProduct_neg, neg_mul]
        exact neg_le_neg (hQ y))
      (ContinuousSystem.IsTrajectoryOn.mono hx Set.Icc_subset_Ici_self)
      (fun _ _ => Set.mem_univ _) t ⟨ht, le_rfl⟩

/-- Helper (no book label, l10:thm:lyapunov): `d/dt e^{Aᵀt}Ye^{At} = e^{Aᵀt}(AᵀY + YA)e^{At}`. -/
lemma hasDerivAt_expm_transpose_conj (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s => NormedSpace.exp ((s : ℝ) • Aᵀ) * Y * NormedSpace.exp ((s : ℝ) • A))
      (NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * Y + Y * A) * NormedSpace.exp ((t : ℝ) • A)) t := by
  have h := hasDerivAt_conj Aᵀ Y t
  simp only [expm_transpose, transpose_transpose] at h
  exact h

/-- Helper (no book label, l10:thm:lyapunov): `Aᵀ(e^{Aᵀt}Ye^{At}) + (e^{Aᵀt}Ye^{At})A =
e^{Aᵀt}(AᵀY + YA)e^{At}`. -/
lemma expm_transpose_conj_lyap (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Aᵀ * (NormedSpace.exp ((t : ℝ) • Aᵀ) * Y * NormedSpace.exp ((t : ℝ) • A)) + NormedSpace.exp ((t
        : ℝ) • Aᵀ) * Y * NormedSpace.exp ((t : ℝ) • A) * A =
      NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * Y + Y * A) * NormedSpace.exp ((t : ℝ) • A) := by
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    expm_commute Aᵀ t, Matrix.mul_assoc (NormedSpace.exp ((t : ℝ) • Aᵀ) * Y) (NormedSpace.exp ((t :
        ℝ) • A)) A, ← expm_commute A t]
  simp only [Matrix.mul_assoc]

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A`, the entries of `e^{Aᵀt}Ye^{At}`
decay exponentially. -/
lemma expm_transpose_conj_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) : ∃ K β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j,
      |(NormedSpace.exp ((t : ℝ) • Aᵀ) * Y * NormedSpace.exp ((t : ℝ) • A)) i j| ≤ K * Real.exp (-β
          * t) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay Aᵀ (isHurwitz_transpose A hA) Y
  refine ⟨K, β, hβ, fun t ht i j => ?_⟩
  have := h t ht i j
  rwa [expm_transpose, transpose_transpose] at this

/-- Helper (no book label, l10:thm:lyapunov): a continuous function bounded by `Ke^{-βt}`
(`β > 0`) on `[0, ∞)` is integrable on `(0, ∞)` and tends to `0`. -/
lemma integrableOn_tendsto_of_decay {f : ℝ → ℝ} (hf : Continuous f) (K β : ℝ) (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) :
    IntegrableOn f (Set.Ioi 0) ∧ Tendsto f atTop (𝓝 0) := by
  refine ⟨Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).const_mul K)
    hf.aestronglyMeasurable ?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact h t (le_of_lt ht)
  · have h1 : Tendsto (fun t : ℝ => K * Real.exp (-β * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -β < 0))).const_mul K
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]; exact h t ht

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A`, every entry of
`e^{Aᵀt}(AᵀY + YA)e^{At}` is integrable on `(0, ∞)` with integral `-yᵢⱼ`. -/
lemma integral_expm_transpose_conj_lyap (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * Y + Y * A) * NormedSpace.exp ((t
        : ℝ) • A)) i j) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * Y + Y * A) * NormedSpace.exp ((t : ℝ)
        • A)) i j = -Y i j := by
  have hc : ∀ Z : Matrix (Fin n) (Fin n) ℝ, Continuous fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Z
      * NormedSpace.exp ((t : ℝ) • A)) i j :=
    fun Z => (continuous_apply_apply i j).comp
      (((continuous_expm Aᵀ).matrix_mul continuous_const).matrix_mul (continuous_expm A))
  obtain ⟨K, β, hβ, hK⟩ := expm_transpose_conj_decay A hA (Aᵀ * Y + Y * A)
  obtain ⟨K', β', hβ', hK'⟩ := expm_transpose_conj_decay A hA Y
  have hint := (integrableOn_tendsto_of_decay (hc _) K β hβ fun t ht => hK t ht i j).1
  have hlim := (integrableOn_tendsto_of_decay (hc Y) K' β' hβ' fun t ht => hK' t ht i j).2
  refine ⟨hint, ?_⟩
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => (NormedSpace.exp ((s : ℝ) • Aᵀ) * Y *
      NormedSpace.exp ((s : ℝ) • A)) i j)
      ((NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * Y + Y * A) * NormedSpace.exp ((t : ℝ) • A)) i j) t
          := fun t _ =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm_transpose_conj A Y t)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hc Y).continuousWithinAt hd hint hlim]
  simp

/-- Helper (no book label, l10:thm:lyapunov): `(e^{At}x)ᵀY(e^{At}x) = xᵀ(e^{Aᵀt}Ye^{At})x`. -/
lemma quadForm_expm_mulVec (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (NormedSpace.exp ((t : ℝ) • A) *ᵥ x) ⬝ᵥ (Y *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x)) = x ⬝ᵥ
        ((NormedSpace.exp ((t : ℝ) • Aᵀ) * Y * NormedSpace.exp ((t : ℝ) • A)) *ᵥ x) := by
  conv_rhs => rw [← expm_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- Helper (no book label, l10:thm:lyapunov): for `M(t)` with entries integrable on `(0, ∞)`,
`∫ xᵀM(t)x dt = xᵀ(∫ M)x`, with integrability. -/
lemma integral_dotProduct_mulVec (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) (Set.Ioi 0)) (x : Fin n → ℝ) :
    IntegrableOn (fun t => x ⬝ᵥ (M t *ᵥ x)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, x ⬝ᵥ (M t *ᵥ x) =
      x ⬝ᵥ ((Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) *ᵥ x) := by
  have he : (fun t => x ⬝ᵥ (M t *ᵥ x)) = fun t => ∑ i, ∑ j, x i * x j * M t i j := by
    funext t
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, IntegrableOn (fun t => x i * x j * M t i j) (Set.Ioi 0) := fun i j =>
    (hM i j).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul]; ring

/-- Helper (no book label, l10:thm:lyapunov): constant factors pass through an entrywise
integral, `B(∫M)C = ∫ BM(t)C`. -/
lemma mul_of_integral_mul (B C : Matrix (Fin n) (Fin n) ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) (Set.Ioi 0)) :
    B * (Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (B * M t) i j) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) * C =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (M t * C) i j) := by
  constructor <;> ext i j <;> simp only [Matrix.mul_apply, Matrix.of_apply]
  · rw [integral_finsetSum _ fun k _ => (hM k j).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_const_mul _ _).symm
  · rw [integral_finsetSum _ fun k _ => (hM i k).mul_const _]
    exact Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_mul_const _ _).symm

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q = Qᵀ`,
`P = ∫_0^∞ e^{Aᵀt}Qe^{At} dt` (entrywise) exists and is a symmetric solution of
`AᵀP + PA = -Q`. -/
lemma lyapunov_integral_aux (A Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Qᵀ = Q) :
    (∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) •
        A)) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
        ((t : ℝ) • A)) i j)ᵀ =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
          ((t : ℝ) • A)) i j) ∧
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
        NormedSpace.exp ((t : ℝ) • A)) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
          ((t : ℝ) • A)) i j) * A = -Q := by
  have hint : ∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
      ((t : ℝ) • A)) i j) (Set.Ioi 0) := by
    intro i j
    obtain ⟨K, β, hβ, hK⟩ := expm_transpose_conj_decay A hA Q
    exact (integrableOn_tendsto_of_decay ((continuous_apply_apply i j).comp
      (((continuous_expm Aᵀ).matrix_mul continuous_const).matrix_mul (continuous_expm A)))
      K β hβ fun t ht => hK t ht i j).1
  refine ⟨hint, ?_, ?_⟩
  · ext i j
    have hs : ∀ t, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) j i =
        (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j := by
      intro t
      rw [← Matrix.transpose_apply (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) •
          A)) i j, transpose_mul, transpose_mul, hQ,
        expm_transpose, expm_transpose, transpose_transpose, Matrix.mul_assoc]
    simp only [Matrix.transpose_apply, Matrix.of_apply, hs]
  · obtain ⟨h1, -⟩ := mul_of_integral_mul Aᵀ A _ hint
    obtain ⟨-, h2⟩ := mul_of_integral_mul Aᵀ A _ hint
    rw [h1, h2]
    ext i j
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.neg_apply]
    have hl : ∀ k l, IntegrableOn (fun t => (Aᵀ * (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
        NormedSpace.exp ((t : ℝ) • A))) k l) (Set.Ioi 0) :=
      fun k l => by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hint m l).const_mul _
    have hr : ∀ k l, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
        ((t : ℝ) • A) * A) k l) (Set.Ioi 0) :=
      fun k l => by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hint k m).mul_const _
    rw [← MeasureTheory.integral_add (hl i j) (hr i j)]
    rw [← (integral_expm_transpose_conj_lyap A hA Q i j).2]
    congr 1; funext t
    rw [← expm_transpose_conj_lyap A Q t, Matrix.add_apply]

/-- Helper (no book label, l10:pro:cost): for Hurwitz `A`, `Q = Qᵀ` and any `P` with
`AᵀP + PA = -Q`, `∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀` along `x(t) = e^{At}x₀`. -/
lemma quadForm_integral_aux (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q) (hPQ : Aᵀ * P + P * A = -Q) (x₀ : Fin n → ℝ) :
    IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((t : ℝ)
        • A) *ᵥ x₀))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ (Q *ᵥ (NormedSpace.exp ((t : ℝ) •
        A) *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
  set S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (P + Pᵀ) with hS
  have hT : Aᵀ * Pᵀ + Pᵀ * A = -Q := by
    have := congrArg Matrix.transpose hPQ
    rwa [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_neg, hQ,
      add_comm] at this
  have hSQ : Aᵀ * S + S * A = -Q := by
    calc Aᵀ * S + S * A = (1 / 2 : ℝ) • ((Aᵀ * P + P * A) + (Aᵀ * Pᵀ + Pᵀ * A)) := by
          simp only [hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            smul_add]
          abel
      _ = -Q := by
          rw [hPQ, hT]; ext i j; simp; ring
  have hent : ∀ t, NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A) =
      -(NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * S + S * A) * NormedSpace.exp ((t : ℝ) • A)) := by
    intro t; rw [hSQ, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hentij : ∀ i j t, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j =
      -(NormedSpace.exp ((t : ℝ) • Aᵀ) * (Aᵀ * S + S * A) * NormedSpace.exp ((t : ℝ) • A)) i j :=
          fun i j t => by rw [hent, Matrix.neg_apply]
  have hint : ∀ i j, IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp
      ((t : ℝ) • A)) i j) (Set.Ioi 0) := by
    intro i j
    simp only [hentij]
    exact (integral_expm_transpose_conj_lyap A hA S i j).1.neg
  have hP : (Matrix.of fun i j => ∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
      NormedSpace.exp ((t : ℝ) • A)) i j) = S := by
    ext i j
    simp only [Matrix.of_apply, hentij]
    rw [MeasureTheory.integral_neg, (integral_expm_transpose_conj_lyap A hA S i j).2, neg_neg]
  have hSP : x₀ ⬝ᵥ (S *ᵥ x₀) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
    have h1 : x₀ ⬝ᵥ (Pᵀ *ᵥ x₀) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hS, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, smul_eq_mul]; ring
  obtain ⟨h1, h2⟩ := integral_dotProduct_mulVec (fun t => NormedSpace.exp ((t : ℝ) • Aᵀ) * Q *
      NormedSpace.exp ((t : ℝ) • A)) hint x₀
  simp only [quadForm_expm_mulVec]
  exact ⟨h1, by rw [h2, hP, hSP]⟩

/-- Helper (no book label, l10:pro:instability): a symmetric real matrix has an eigenvalue
list `χ_P = ∏ᵢ (X - eᵢ)`. -/
lemma exists_charpoly_eq_prod_of_symm (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    ∃ e : Fin n → ℝ, P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm P hP
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hPM : P = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose P q e hqo heig
  refine ⟨e, ?_⟩
  rw [hPM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]

/-- Helper (no book label, l10:pro:instability): a real eigenvalue of `toℂ P` has a
real eigenvector. -/
lemma exists_eigvec_of_ofReal_mem_spectrum (P : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (h : (μ : ℂ) ∈ spectrum ℂ (complexify P)) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ P *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_charpoly_eval, (charpoly_spec (complexify P)).2.2.2.2 P rfl,
    show (μ : ℂ) = algebraMap ℝ ℂ μ from rfl, Polynomial.eval_map,
    Polynomial.eval₂_at_apply] at h
  have h0 : P.charpoly.eval μ = 0 := by simpa using h
  exact (exists_mulVec_eq_smul_iff_det P μ).2
    ((mem_spectrum_iff_det P μ).1 ((mem_spectrum_iff_charpoly_eval P μ).2 h0))

/-- `l10:pro:instability` (growth) Suppose `P = Pᵀ` satisfies `AᵀP + PA = -Q` with `Q > 0`. Every
trajectory of `ẋ = Ax` with `x(0)ᵀPx(0) < 0` satisfies `‖x(t)‖₂ → ∞`. -/
private theorem tendsto_lpNorm_two_atTop_of_lyapunov_eq {sys : ContinuousLTI (Fin n) U Y ℝ}
    {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : Pᵀ = P) (hQ : Q.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) {x : ℝ → Fin n → ℝ}
    (hx : sys.IsTrajectoryOn 0 x (Set.Ici 0))
    (hV0 : x 0 ⬝ᵥ (P *ᵥ x 0) < 0) : Tendsto (fun t => lpNorm ℝ 2 (x t)) atTop atTop := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hV0
    · exact h
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P hP
  obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q hQs
  have hbP := quadForm_bounds_of_charpoly_eq_prod P hP eP heP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs eQ heQ
  have hqmin := ciInf_pos_of_forall_pos hn eQ ((definite_eigenvalue_test Q hQs eQ heQ).1.1 hQ)
  set K := |⨅ i, eP i| + 1
  have hK : 0 < K := by positivity
  have hVK : ∀ y : Fin n → ℝ, -(y ⬝ᵥ (P *ᵥ y)) ≤ K * lpNorm ℝ 2 y ^ 2 := fun y => by
    have h1 := (hbP y).1
    have h2 := sq_nonneg (lpNorm ℝ 2 y)
    have h3 := neg_abs_le (⨅ i, eP i)
    nlinarith
  set c := (⨅ i, eQ i) / K
  have hc : 0 < c := div_pos hqmin hK
  have hV : ∀ t, 0 ≤ t → x t ⬝ᵥ (P *ᵥ x t) ≤ Real.exp (-(-c) * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
    refine le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
      (fun s => x s ⬝ᵥ ((sys.Aᵀ * P + P * sys.A) *ᵥ x s)) (-c)
      (fun s hs => hasDerivWithinAt_quadForm_linear sys.A P hP
        (hasDerivWithinAt_of_isTrajectoryOn_zero hx hs)) (fun s _ => ?_)
    simp only [hPQ, neg_mulVec, dotProduct_neg, neg_neg]
    have hq := (hbQ (x s)).1
    have hk := hVK (x s)
    have : c * (K * lpNorm ℝ 2 (x s) ^ 2) = (⨅ i, eQ i) * lpNorm ℝ 2 (x s) ^ 2 := by
      simp only [c]; field_simp
    nlinarith
  have hlow : Tendsto (fun t => Real.exp (c * t) * (-(x 0 ⬝ᵥ (P *ᵥ x 0))) / K) atTop atTop :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
      (by linarith)).atTop_div_const hK
  suffices h : Tendsto (fun t => lpNorm ℝ 2 (x t) ^ 2) atTop atTop by
    simpa only [Function.comp_def, Real.sqrt_sq (apply_nonneg (lpNorm ℝ 2) _)] using
      Real.tendsto_sqrt_atTop.comp h
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h1 := hV t ht
  have h2 := hVK (x t)
  rw [neg_neg] at h1
  rw [div_le_iff₀ hK]
  nlinarith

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

/-- Helper (no book label, l10:thm:indirect): `|aᵀPb| ≤ (∑ᵢⱼ |Pᵢⱼ|) α β` when every `|aᵢ| ≤ α` and
every `|bⱼ| ≤ β`. -/
lemma abs_dotProduct_mulVec_le (P : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (α β : ℝ)
    (ha : ∀ i, |a i| ≤ α) (hb : ∀ j, |b j| ≤ β) :
    |a ⬝ᵥ (P *ᵥ b)| ≤ (∑ i, ∑ j, |P i j|) * α * β := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul]
  have h1 : |a i| * |b j| ≤ α * β :=
    mul_le_mul (ha i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  nlinarith [abs_nonneg (P i j), abs_nonneg (a i), abs_nonneg (b j)]

/-- Helper (no book label, l10:thm:indirect): if `AᵀP + PA = -I` for the Jacobian `A` of a `C¹`
vector field `f` with `f(0) = 0`, then near the origin `V(x) = xᵀPx` satisfies
`V̇(x) ≤ -½‖x‖₂²`. -/
lemma exists_lieDeriv_quadForm_le_of_linearization {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {A P : Matrix (Fin n) (Fin n) ℝ} (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hP : Pᵀ = P)
    (hPA : Aᵀ * P + P * A = -1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, lpNorm ℝ 2 x < η →
      x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * lpNorm ℝ 2 x ^ 2 := by
  have hdiff : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (((hf 0 h0).contDiffAt (hD.mem_nhds h0)).differentiableAt one_ne_zero).hasFDerivAt
  have hAv : ∀ v, A *ᵥ v = fderiv ℝ f 0 v := fun v => by
    rw [hA, jacX_mulVec_eq_fderiv]
  set C := ∑ i, ∑ j, |P i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set ε := 1 / (4 * (C + 1))
  have hε : 0 < ε := by positivity
  have hev := (hdiff.isLittleO.def hε).and (hD.mem_nhds h0)
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun x hx => ?_⟩
  have hxr : dist x 0 < r := by
    rw [dist_zero_right]; exact (norm_le_lpNorm 2 x).trans_lt hx
  obtain ⟨hgx, hxD⟩ := hrP hxr
  refine ⟨hxD, ?_⟩
  set g := f x - A *ᵥ x
  have hg : ‖g‖ ≤ ε * lpNorm ℝ 2 x := by
    have : g = f x - f 0 - fderiv ℝ f 0 (x - 0) := by
      simp only [g, hf0, sub_zero, hAv]
    rw [this]
    refine hgx.trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_le_lpNorm 2 x) hε.le
  have hfx : f x = A *ᵥ x + g := by simp [g]
  set e := lpNorm ℝ 2 x
  have hge : ∀ i, |g i| ≤ ε * e := fun i => (norm_le_pi_norm g i).trans hg
  have hxe : ∀ i, |x i| ≤ e := norm_apply_le_lpNorm 2 x
  have h1 := abs_dotProduct_mulVec_le P g x (ε * e) e hge hxe
  have h2 := abs_dotProduct_mulVec_le P x g e (ε * e) hxe hge
  have hlin : (A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = -e ^ 2 := by
    have := (lieDeriv_quadForm_linear A P hP).1 x
    rw [lieDeriv_quadForm, hPA] at this
    rw [this, neg_mulVec, one_mulVec, dotProduct_neg, ← lpNorm_two_sq_eq_dotProduct_self]
  rw [lieDeriv_quadForm, hfx, add_dotProduct, mulVec_add, dotProduct_add]
  have hCε : C * ε ≤ 1 / 4 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsum : g ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ g) ≤ 1 / 2 * e ^ 2 := by
    have e1 := (le_abs_self _).trans h1
    have e2 := (le_abs_self _).trans h2
    have : C * (ε * e) * e + C * e * (ε * e) = 2 * (C * ε) * (e * e) := by ring
    have hee : 0 ≤ e * e := mul_self_nonneg e
    nlinarith
  linarith

end S6

/-! ## From `Stability/LaSalle.lean` -/

section S7

open Set Filter Topology Matrix intervalIntegral VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Helper (no book label, l10:thm:lasalle): `xᵀ(AᵀP + PA)x = 2(Ax)ᵀPx` for `P = Pᵀ`. -/
lemma dotProduct_lyap_mulVec (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 2 * ((A *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ,
    vecMul_transpose, dotProduct_mulVec x P (A *ᵥ x), ← mulVec_transpose, hP,
    dotProduct_comm (P *ᵥ x)]
  ring

/-- Helper (no book label, l10:thm:lasalle): `t ↦ cos(bt)u - sin(bt)v` solves `ẋ = Ax` when
`Au = -bv` and `Av = bu`. -/
lemma isTrajectoryOn_eigen_rotation (sys : ContinuousLTI (Fin n) U Y ℝ) (b : ℝ) (u v : Fin n → ℝ)
    (hu : sys.A *ᵥ u = -(b • v)) (hv : sys.A *ᵥ v = b • u) :
    sys.IsTrajectoryOn 0
      (fun t => Real.cos (b * t) • u - Real.sin (b * t) • v) (Set.Ici 0) := by
  refine (ContinuousLTI.isTrajectoryOn_iff_hasDerivWithinAt (u := 0) continuousOn_const
    ordConnected_Ici).2 fun t _ => HasDerivAt.hasDerivWithinAt ?_
  have hb : HasDerivAt (fun s : ℝ => b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have h := (hb.cos.smul_const u).sub (hb.sin.smul_const v)
  convert h using 1
  rw [Pi.zero_apply, Matrix.mulVec_zero, add_zero, mulVec_sub, mulVec_smul, mulVec_smul, hu, hv]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- Every trajectory of `ẋ = Ax` on `[0, ∞)` tends to `0` when `A` is Hurwitz. -/
private lemma tendsto_zero_of_isTrajectoryOn_of_isHurwitz {sys : ContinuousLTI (Fin n) U Y ℝ}
    (hA : IsHurwitz sys.A) {x : ℝ → Fin n → ℝ}
    (hx : sys.IsTrajectoryOn 0 x (Set.Ici 0)) :
    Tendsto x atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => NormedSpace.exp (t • sys.A) *ᵥ x 0) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_id.matrix_mulVec continuous_const).tendsto
      (0 : Matrix (Fin n) (Fin n) ℝ)).comp ((isHurwitz_iff_tendsto_exp sys.A).1 hA)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa using (ContinuousLTI.eq_exp_of_isTrajectoryOn _ Set.ordConnected_Ici hx
    Set.self_mem_Ici ht).symm

/-- LaSalle's principle for `ẋ = Ax`: let `P = Pᵀ > 0` and `Q = Qᵀ ≥ 0` satisfy
`AᵀP + PA = -Q`. The origin of `ẋ = Ax` is asymptotically stable iff
the only solution on `[0, ∞)` with `Qx(t) = 0` for all `t ≥ 0` is `x ≡ 0`.
`ContinuousLinearMap.isHurwitz_toMatrix_of_lyapunov_nonpos` gives only the "if" direction, in
Krylov-kernel form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.6. -/
@[blueprint "thm:locallyAsymptoticallyStable-linear-iff-lasalle"
  (title := "LaSalle's principle for linear systems")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}} > 0$,
    $Q = Q^{\mathsf{T}} \ge 0$ and
    \[
    A^{\mathsf{T}} P + PA = -Q .
    \]
    Then the origin of $\dot x = Ax$ (\cref{def:continuousLTI-toContinuousSystem}) is asymptotically
    stable (\cref{def:continuousSystem-locallyAsymptoticallyStable}) if and only if every solution
    $x$ of $\dot x = Ax$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) with
    $Qx(t) = 0$ for all $t \ge 0$ is $x(t) = 0$ for all $t \ge 0$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.6.
  -/)
  (proof := /-- ($\Leftarrow$) Let $Av = \lambda v$ with $v \in \mathbb{C}^n$, $v \ne 0$, and
    suppose $\operatorname{Re}\lambda \ge 0$. Multiplying the Lyapunov equation by $v^*$ on the
    left and $v$ on the right gives $2\operatorname{Re}(\lambda)\,v^*Pv = -v^*Qv \le 0$; as
    $v^*Pv > 0$, this forces $\operatorname{Re}\lambda = 0$ and $v^*Qv = 0$. Writing
    $v = u + iw$ with $u, w \in \mathbb{R}^n$, both $u^{\mathsf{T}} Qu$ and $w^{\mathsf{T}} Qw$
    vanish, so $Qu = Qw = 0$ since $Q \ge 0$. The real solutions $e^{At}u$ and $e^{At}w$ are the
    real and imaginary parts of $e^{\lambda t}v$, so both satisfy $Qx(t) = 0$ for all $t$, and
    one of them is nonzero, contradicting the hypothesis. Hence $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}), and the origin is asymptotically stable
    (\cref{thm:continuousLTI-locallyAsymptoticallyStable-iff-isHurwitz}).

    ($\Rightarrow$) Let $x$ be a solution with $Qx(t) = 0$ for all $t \ge 0$. Along it,
    $\frac{d}{dt}\bigl(x(t)^{\mathsf{T}} Px(t)\bigr) = -x(t)^{\mathsf{T}} Qx(t) = 0$, so
    $x(t)^{\mathsf{T}} Px(t) = x(0)^{\mathsf{T}} Px(0)$ for all $t \ge 0$. Asymptotic stability
    makes $A$ Hurwitz, so $x(t) = e^{At}x(0) \to 0$ and the constant $x(0)^{\mathsf{T}} Px(0)$ is
    $0$. Since $P > 0$, $x(t) = 0$ for all $t \ge 0$. -/)]
theorem locallyAsymptoticallyStable_linear_iff_lasalle (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hPQ : sys.Aᵀ * P + P * sys.A = -Q) :
    sys.toContinuousSystem.zeroInput.LocallyAsymptoticallyStable 0 ↔
      ∀ x : ℝ → Fin n → ℝ, sys.IsTrajectoryOn 0 x (Set.Ici 0) →
        (∀ t, 0 ≤ t → Q *ᵥ x t = 0) → ∀ t, 0 ≤ t → x t = 0 := by
  have hPs := transpose_eq_of_posSemidef hP.posSemidef
  have hPpos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (P *ᵥ y) := fun y hy => by
    simpa using (posDef_iff_dotProduct_mulVec.1 hP).2 hy
  have hPnn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (P *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hP.posSemidef).2 y
  have hQnn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y
  have hQz : ∀ y : Fin n → ℝ, y ⬝ᵥ (Q *ᵥ y) = 0 → Q *ᵥ y = 0 := fun y hy =>
    hQ.dotProduct_mulVec_zero_iff.1 (by simpa using hy)
  rw [ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz]
  constructor
  · intro hA x hx hQx t ht
    have hd' : ∀ s, 0 ≤ s → HasDerivWithinAt x (sys.A *ᵥ x s) (Set.Ici 0) s := fun s hs =>
      hasDerivWithinAt_of_isTrajectoryOn_zero hx hs
    have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) 0 (Set.Ici s) s := by
      intro s hs
      have := hasDerivWithinAt_quadForm_linear sys.A P hPs
        ((hd' s hs).mono (Set.Ici_subset_Ici.2 hs))
      rwa [hPQ, neg_mulVec, hQx s hs, neg_zero, dotProduct_zero] at this
    have hc : ContinuousOn (fun s => x s ⬝ᵥ (P *ᵥ x s)) (Set.Ici 0) := fun s hs =>
      (hasDerivWithinAt_quadForm_linear sys.A P hPs (hd' s hs)).continuousWithinAt
    have hconst : ∀ s, 0 ≤ s → x s ⬝ᵥ (P *ᵥ x s) = x 0 ⬝ᵥ (P *ᵥ x 0) := fun s hs =>
      constant_of_has_deriv_right_zero (hc.mono Set.Icc_subset_Ici_self)
        (fun r hr => hd r hr.1) s ⟨hs, le_rfl⟩
    have hlim : Tendsto (fun s => x s ⬝ᵥ (P *ᵥ x s)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ((contDiff_quadForm P).continuous.tendsto 0).comp
        (tendsto_zero_of_isTrajectoryOn_of_isHurwitz hA hx)
    have hV0 : x 0 ⬝ᵥ (P *ᵥ x 0) = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact (hconst s hs).symm
    by_contra hxt
    exact (hPpos _ hxt).ne' ((hconst t ht).trans hV0)
  · intro hzero
    rw [isHurwitz_iff_forall_mem_spectrum]
    intro μ hμ
    obtain ⟨w, hw0, hw⟩ :=
      (exists_mulVec_eq_smul_iff_det (complexify sys.A) μ).2
      ((mem_spectrum_iff_det (complexify sys.A) μ).1
          hμ)
    set u : Fin n → ℝ := fun j => (w j).re
    set v : Fin n → ℝ := fun j => (w j).im
    have hAu : sys.A *ᵥ u = μ.re • u - μ.im • v := by
      ext j
      have := congrArg (fun z => (z j).re) hw
      simpa [u, v, complexify, mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using this
    have hAv : sys.A *ᵥ v = μ.im • u + μ.re • v := by
      ext j
      have := congrArg (fun z => (z j).im) hw
      simp only [complexify, mulVec, dotProduct, map_apply, Complex.im_sum, Complex.mul_im,
        Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Pi.smul_apply,
        smul_eq_mul] at this
      simp only [v, u, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
      ring
    have hsym : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPs, dotProduct_comm]
    have hku := dotProduct_lyap_mulVec sys.A P hPs u
    have hkv := dotProduct_lyap_mulVec sys.A P hPs v
    rw [hPQ, neg_mulVec, dotProduct_neg, hAu] at hku
    rw [hPQ, neg_mulVec, dotProduct_neg, hAv] at hkv
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at hku hkv
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0
      funext j
      exact Complex.ext (congrFun h.1 j) (congrFun h.2 j)
    have hpos : 0 < u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) := by
      rcases huv with h | h
      · exact add_pos_of_pos_of_nonneg (hPpos u h) (hPnn v)
      · exact add_pos_of_nonneg_of_pos (hPnn u) (hPpos v h)
    have hqu := hQnn u
    have hqv := hQnn v
    have hsum : 2 * (μ.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v))) =
        -(u ⬝ᵥ (Q *ᵥ u) + v ⬝ᵥ (Q *ᵥ v)) := by
      linear_combination -hku - hkv + 2 * μ.im * hsym
    have hre : μ.re ≤ 0 := by
      by_contra h
      nlinarith [mul_pos (not_le.1 h) hpos]
    rcases hre.lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    rw [heq, zero_mul, mul_zero] at hsum
    rw [heq] at hAu hAv
    have hQu : Q *ᵥ u = 0 := hQz u (by linarith)
    have hQv : Q *ᵥ v = 0 := hQz v (by linarith)
    have hAu' : sys.A *ᵥ u = -(μ.im • v) := by rw [hAu, zero_smul, zero_sub]
    have hAv' : sys.A *ᵥ v = μ.im • u := by rw [hAv, zero_smul, add_zero]
    have h1 := hzero _ (isTrajectoryOn_eigen_rotation sys μ.im u v hAu' hAv')
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, hQu, hQv]; simp) 0 le_rfl
    have h2 := hzero _ (isTrajectoryOn_eigen_rotation sys μ.im v (-u) (by rw [hAv']; simp)
      (by rw [mulVec_neg, hAu']; simp))
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_neg, hQu, hQv]; simp)
      0 le_rfl
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at h1 h2
    rcases huv with h | h
    · exact h h1
    · exact h h2

end S7

/-! ## From `Stability/LTI.lean` -/

section S11

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm
open scoped Matrix
variable {n m p : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l10:pro:exponential): `‖e^{As}‖₂` is bounded on `[0, T]`. -/
lemma opNorm_two_expm_bddOn (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s ∈ Set.Icc 0 T,
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((s : ℝ) • A)) ≤ B := by
  have hc : Continuous fun s : ℝ => (lpNorm ℝ 2).opNorm (NormedSpace.exp (s • A)) :=
    (lpNorm ℝ 2).continuous_opNorm.comp (continuous_expm A)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun s hs =>
    (hB ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩

/-- `A` is Hurwitz if `‖e^{At}‖₂ → 0`. -/
private lemma isHurwitz_of_tendsto_opNorm_two_expm (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0)) :
    IsHurwitz A :=
  isHurwitz_of_tendsto_exp A <| tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    squeeze_zero_norm (fun _ => norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j) h

/-- Helper (no book label, l10:pro:exponential): if `‖e^{At}‖₂ → 0` then
`‖e^{At}‖₂ ≤ Me^{-μt}` for some `M ≥ 1`, `μ > 0`. -/
lemma opNorm_two_expm_exp_bound_of_tendsto (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A))) atTop (𝓝 0)) :
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t →
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ M * Real.exp (-μ * t) := by
  obtain ⟨C, β, hβ, hC⟩ := expm_decay A (isHurwitz_of_tendsto_opNorm_two_expm A h)
  refine ⟨max 1 (n * |C|), β, le_max_left _ _, hβ, fun t ht => ?_⟩
  have hent : ∀ i j, |NormedSpace.exp ((t : ℝ) • A) i j| ≤ |C| * Real.exp (-β * t) := fun i j =>
    (hC t ht i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  refine (opNorm_lpNorm_two_le_card_mul hent).trans ?_
  rw [Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Helper (no book label, l10:pro:exponential): a bound `‖e^{At}‖₂ ≤ g(t)` gives
`‖e^{At}x₀‖₂ ≤ g(t)‖x₀‖₂`. -/
lemma lpNorm_two_expm_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ g t) (x₀ : Fin n → ℝ)
    (t : ℝ) (ht : 0 ≤ t) :
    lpNorm ℝ 2 (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ≤ g t * lpNorm ℝ 2 x₀ :=
  (le_opNorm _ _ _).trans (mul_le_mul_of_nonneg_right (hg t ht) (apply_nonneg _ _))

/-- Helper (no book label, l10:pro:exponential): asymptotic stability of
`ẋ = Ax` gives `‖e^{At}‖₂ → 0`. -/
lemma tendsto_opNorm_two_expm_of_locallyAsymptoticallyStable (sys : ContinuousLTI (Fin n) U Y ℝ)
    (h : sys.toContinuousSystem.zeroInput.LocallyAsymptoticallyStable 0) :
    Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • sys.A))) atTop (𝓝 0) := by
  have hA : IsHurwitz sys.A := (ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz _).1 h
  simpa only [Function.comp_def, opNorm_zero] using
    ((lpNorm ℝ 2).continuous_opNorm.tendsto 0).comp ((isHurwitz_iff_tendsto_exp sys.A).1 hA)

/-- If `‖Bx‖ ≤ C‖x‖` for every `x`, the entries of `B` are at most `C`. -/
private lemma abs_apply_le_of_norm_mulVec_le {B : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (h : ∀ x : Fin n → ℝ, ‖B *ᵥ x‖ ≤ C * ‖x‖) (i j : Fin n) : |B i j| ≤ C := by
  simpa [Pi.norm_single] using (norm_le_pi_norm _ i).trans (h (Pi.single j 1))

/-- If the entries of `B` are at most `C`, then `‖Bx‖ ≤ nC‖x‖` for every `x`. -/
private lemma norm_mulVec_le_of_abs_apply_le {B : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (h : ∀ i j, |B i j| ≤ C) (x : Fin n → ℝ) : ‖B *ᵥ x‖ ≤ n * |C| * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖∑ j, B i j * x j‖ ≤ ∑ _j : Fin n, |C| * ‖x‖ :=
        norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans
          (mul_le_mul ((h i j).trans (le_abs_self C)) (norm_le_pi_norm x j) (norm_nonneg _)
            (abs_nonneg C))
    _ = n * |C| * ‖x‖ := by simp [mul_assoc]

/-- `l10:pro:exponential` (part: (i)) The origin of `ẋ = Ax` is stable iff `‖e^{At}‖₂ ≤ M` for
some constant `M` and all `t ≥ 0`. In that case `‖x(t)‖₂ ≤ M‖x₀‖₂` for every `x₀`, by
`lpNorm_two_expm_mulVec_le`. -/
private theorem stable_linear_iff_opNorm_two_expm_bounded (sys : ContinuousLTI (Fin n) U Y ℝ) :
    sys.toContinuousSystem.zeroInput.Stable 0 ↔
      ∃ M : ℝ, ∀ t, 0 ≤ t → (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • sys.A)) ≤ M := by
  rw [stable_iff_boundedStateTransition _ (locallyIntegrableOn_const _)]
  simp only [ContinuousLTI.stateTransition_toLTV, toCLM_apply]
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := h 0 le_rfl
    exact ⟨_, fun t ht => opNorm_lpNorm_two_le_card_mul
      (abs_apply_le_of_norm_mulVec_le fun x => by simpa using hC t ht x)⟩
  · rintro ⟨M, hM⟩ t₀ -
    exact ⟨n * |M|, by positivity, fun t ht => norm_mulVec_le_of_abs_apply_le fun i j =>
      (norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j).trans (hM _ (sub_nonneg.2 ht))⟩

omit [Fintype Y] [DecidableEq U] in
/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is stable iff the
entries of the powers `Aᵗ` are bounded. -/
lemma DiscreteLTI.stable_linear_iff_pow_bounded (sys : DiscreteLTI (Fin n) U Y ℝ) :
    sys.toDiscreteSystem.zeroInput.Stable 0 ↔
      ∃ B : ℝ, ∀ t : ℕ, ∀ i j, |(sys.A ^ t) i j| ≤ B := by
  have hΦ : ∀ t t₀ : ℕ, discStateTransitionMatrix sys.toLTV.A t t₀ =
      sys.A ^ (t - t₀) := discStateTransitionMatrix_const sys.A
  rw [DiscreteLTV.stable_iff_boundedStateTransition]
  simp only [hΦ]
  constructor
  · intro h
    obtain ⟨C, -, hC⟩ := h 0
    exact ⟨C, fun t => abs_apply_le_of_norm_mulVec_le (hC t (Nat.zero_le t))⟩
  · rintro ⟨B, hB⟩ t₀
    exact ⟨n * |B|, by positivity, fun t _ => norm_mulVec_le_of_abs_apply_le (hB _)⟩

/-- Helper (no book label, l10:thm:dtmain): if every eigenvalue has `|λ| < 1`, then
`‖Aᵗ‖₂ ≤ Mρᵗ` for some `M ≥ 1`, `ρ ∈ (0, 1)`. -/
lemma opNorm_two_pow_le_of_spectrum_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ < 1) :
    ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, (lpNorm ℝ 2).opNorm (A ^ t) ≤ M * ρ ^ t := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, hb⟩ :=
    ((isSchur_iff_forall_mem_spectrum A).2 h).exists_norm_pow_mulVec_le
  refine ⟨max 1 (n * C), max ρ (1 / 2), le_max_left _ _, by positivity,
    max_lt hρ1 (by norm_num), fun t => ?_⟩
  have hent : ∀ i j, |(A ^ t) i j| ≤ C * max ρ (1 / 2) ^ t := fun i j => by
    have h1 : |(A ^ t) i j| ≤ C * ρ ^ t := by
      simpa [Pi.norm_single] using (norm_le_pi_norm _ i).trans (hb t (Pi.single j 1))
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 (le_max_left _ _) t) hC.le)
  refine (opNorm_lpNorm_two_le_card_mul hent).trans ?_
  rw [Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Helper (no book label, l10:thm:dtmain): `‖Aᵗ‖₂ → 0` forces every eigenvalue to have
`|λ| < 1`. -/
lemma spectrum_lt_one_of_tendsto_opNorm_two_pow (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t : ℕ => (lpNorm ℝ 2).opNorm (A ^ t)) atTop (𝓝 0)) :
    ∀ lam ∈ spectrum ℂ (complexify A), ‖lam‖ < 1 := by
  rw [← isSchur_iff_forall_mem_spectrum, isSchur_iff_tendsto_pow]
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    squeeze_zero_norm (fun t => norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j) h

omit [Fintype Y] [DecidableEq U] in
/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is asymptotically
stable iff `‖Aᵗ‖₂ → 0`. -/
lemma DiscreteLTI.locallyAsymptoticallyStable_linear_iff_tendsto_opNorm_two_pow
    (sys : DiscreteLTI (Fin n) U Y ℝ) :
    sys.toDiscreteSystem.zeroInput.LocallyAsymptoticallyStable 0 ↔
      Tendsto (fun t : ℕ => (lpNorm ℝ 2).opNorm (sys.A ^ t)) atTop (𝓝 0) := by
  rw [DiscreteLTI.locallyAsymptoticallyStable_iff_isSchur]
  refine ⟨fun hA => ?_, fun h => (isSchur_iff_forall_mem_spectrum sys.A).2
    (spectrum_lt_one_of_tendsto_opNorm_two_pow sys.A h)⟩
  simpa only [Function.comp_def, opNorm_zero] using
    ((lpNorm ℝ 2).continuous_opNorm.tendsto 0).comp ((isSchur_iff_tendsto_pow sys.A).1 hA)

omit [Fintype Y] [DecidableEq U] in
/-- Marginal stability in discrete time: the origin of `x(t+1) = Ax(t)` is stable iff every
eigenvalue of `A` has `|λ| ≤ 1` and every eigenvalue with `|λ| = 1` is semisimple. The spectral
condition is equivalent to bounded powers `Aᵗ` by `Matrix.exists_bound_pow_iff`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.7. -/
@[blueprint "thm:discreteLTI-stable-linear-iff-norm-le-one-semisimple"
  (title := "Marginal stability of discrete-time LTI systems")
  (statement := /-- For $A \in \mathbb{R}^{n\times n}$, the origin of $x(t+1) = Ax(t)$
    (\cref{def:discreteLTI-toDiscreteSystem}) is stable (\cref{def:discreteSystem-stable}) if and
    only if every eigenvalue
    $\lambda \in \sigma(A)$, with $A$ read over $\mathbb{C}$ (\cref{def:matrix-complexify}),
    satisfies $\lvert\lambda\rvert \le 1$, and every eigenvalue with $\lvert\lambda\rvert = 1$ is
    semisimple (\cref{def:isSemisimpleEigenvalue}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.7.
  -/)
  (proof := /-- Stability is equivalent to the entries of $A^t$ being bounded in $t$, by
    linearity and the equivalence of norms. If $\lvert\lambda\rvert > 1$ with eigenvector $w$,
    then $A^t w = \lambda^t w$ is unbounded. If $\lvert\lambda\rvert = 1$ is not semisimple, there
    is $w$ with $(A - \lambda I)^2 w = 0$ and $u = (A - \lambda I)w \ne 0$, and
    $A^{t+1} w = \lambda^{t+1} w + (t+1)\lambda^t u$ grows linearly in $t$. Conversely, under the
    spectral condition each generalized eigenvector has bounded orbit $A^t v$, and these span
    $\mathbb{C}^n$. -/)]
theorem DiscreteLTI.stable_linear_iff_norm_le_one_semisimple (sys : DiscreteLTI (Fin n) U Y ℝ) :
    sys.toDiscreteSystem.zeroInput.Stable 0 ↔
      (∀ lam ∈ spectrum ℂ (complexify sys.A), ‖lam‖ ≤ 1) ∧
      ∀ lam ∈ spectrum ℂ (complexify sys.A), ‖lam‖ = 1 → IsSemisimpleEigenvalue (complexify sys.A)
        lam :=
  (DiscreteLTI.stable_linear_iff_pow_bounded sys).trans (Matrix.exists_bound_pow_iff sys.A)

end S11

section PartsA

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm

variable {n : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ## The chapter 10 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

-- Decay of the exponential gives asymptotic stability
/-- If `‖e^{At}‖₂ → 0` as `t → ∞`, the origin of `ẋ = Ax` is asymptotically stable. The converse
is `tendsto_opNorm_two_expm_of_locallyAsymptoticallyStable`. -/
@[blueprint "lem:locallyAsymptoticallyStable-linear-of-tendsto-opNorm-two-expm"
  (title := "Decay of the matrix exponential gives asymptotic stability")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$. If $\lVert e^{At}\rVert_2 \to 0$
    (\cref{def:vectorNorm-opNorm}) as $t \to \infty$, then the origin of $\dot x = Ax$
    (\cref{def:continuousLTI-toContinuousSystem}) is asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}). -/)
  (proof := /-- The entries of $e^{At}$ are bounded by $\lVert e^{At}\rVert_2$, so $e^{At} \to 0$
    and $A$ is Hurwitz (\cref{def:stability-isHurwitz}); conclude by
    \cref{thm:continuousLTI-locallyAsymptoticallyStable-iff-isHurwitz}. -/)]
theorem locallyAsymptoticallyStable_linear_of_tendsto_opNorm_two_expm
    (sys : ContinuousLTI (Fin n) U Y ℝ)
    (h : Tendsto (fun t => (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • sys.A))) atTop (𝓝 0)) :
    sys.toContinuousSystem.zeroInput.LocallyAsymptoticallyStable 0 :=
  (ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz _).2
    (isHurwitz_of_tendsto_opNorm_two_expm sys.A h)

-- Asymptotic stability of ẋ = Ax is global
/-- If the origin of `ẋ = Ax` is asymptotically stable, it is globally asymptotically stable:
every trajectory converges to the origin.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.1. -/
@[blueprint "thm:globallyAsymptoticallyStable-linear-of-locallyAsymptoticallyStable"
  (title := "Asymptotic stability of a linear system is global")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$. If the origin of $\dot x = Ax$
    (\cref{def:continuousLTI-toContinuousSystem}) is asymptotically stable
    (\cref{def:continuousSystem-locallyAsymptoticallyStable}), it is globally asymptotically stable
    (\cref{def:continuousSystem-globallyAsymptoticallyStable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.1(ii).
  -/)
  (proof := /-- Asymptotic stability makes $A$ Hurwitz
    (\cref{thm:continuousLTI-locallyAsymptoticallyStable-iff-isHurwitz}), so the origin is
    exponentially stable (\cref{thm:continuousLTI-locallyExponentiallyStable-iff-isHurwitz}), and
    for a linear system exponential stability is global: $\lVert e^{A(t-t_0)}\rVert \le
    ke^{-\gamma(t-t_0)}$ bounds every solution, whatever its initial state. Every solution of a
    linear system extends to $[t_0, \infty)$. -/)]
theorem globallyAsymptoticallyStable_linear_of_locallyAsymptoticallyStable
    (sys : ContinuousLTI (Fin n) U Y ℝ)
    (h : sys.toContinuousSystem.zeroInput.LocallyAsymptoticallyStable 0) :
    sys.toContinuousSystem.zeroInput.GloballyAsymptoticallyStable 0 := by
  have hGES :
      sys.toContinuousSystem.zeroInput.GloballyExponentiallyStable 0 :=
    (locallyExponentiallyStable_iff_globallyExponentiallyStable _ (locallyIntegrableOn_const _)).1
      ((ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz _).2
        ((ContinuousLTI.locallyAsymptoticallyStable_iff_isHurwitz _).1 h))
  exact hGES.globallyUniformlyAsymptoticallyStable.globallyAsymptoticallyStable fun _ =>
    ContinuousLTV.isForwardCompleteOn _ (u := 0) (locallyIntegrableOn_const _)
      (by simpa using locallyIntegrableOn_zero) _

-- Quadratic Lyapunov function: stability
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ ≥ 0`. Then the origin of `ẋ = Ax` is stable.
Solutions exist for all time by `ContinuousLTV.isForwardCompleteOn`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:stable-linear-of-lyapunov-posSemidef"
  (title := "Quadratic Lyapunov function: stability")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ positive
    definite, $Q = Q^{\mathsf T}$ positive semidefinite and
    \[
    A^{\mathsf T}P + PA = -Q .
    \]
    Then the origin of $\dot x = Ax$ (\cref{def:continuousLTI-toContinuousSystem}) is stable
    (\cref{def:continuousSystem-stable}). Solutions exist for all time
    (\cref{thm:continuousLTV-isForwardCompleteOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.1(i).
  -/)
  (proof := /-- $V(x) = x^{\mathsf T}Px$ is positive definite and $\dot V(x) =
    x^{\mathsf T}(A^{\mathsf T}P + PA)x = -x^{\mathsf T}Qx \le 0$; apply
    \cref{thm:stable-of-lieDeriv-nonpos}. -/)]
theorem stable_linear_of_lyapunov_posSemidef (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (hQ : Q.PosSemidef) :
    sys.toContinuousSystem.zeroInput.Stable 0 := by
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  refine stable_of_lieDeriv_nonpos (f := fun y => sys.A *ᵥ y) (V := fun y => y ⬝ᵥ (P *ᵥ y))
    (fun t x => by simp) isOpen_univ (Set.mem_univ _)
    (Matrix.toCLM sys.A).lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (contDiff_quadForm P).contDiffOn (by simp) (fun y _ hy => ?_) fun y _ => ?_
  · simpa using (posDef_iff_dotProduct_mulVec.1 hP).2 hy
  · rw [(lieDeriv_quadForm_linear sys.A P hPs).1, hPQ, neg_mulVec, dotProduct_neg, neg_nonpos]
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y

-- Quadratic Lyapunov function: the bound on trajectories
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ ≥ 0`. Every solution of `ẋ = Ax` on
`[0, ∞)` satisfies `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) ‖x(0)‖₂` for all `t ≥ 0`, where `λ_max(P)` and
`λ_min(P)` are the largest and smallest entries of an eigenvalue list `λᵢ` of `P`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:lpNorm-two-le-of-lyapunov-posSemidef"
  (title := "Quadratic Lyapunov function: bound on trajectories")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ positive
    definite, $Q = Q^{\mathsf T}$ positive semidefinite and $A^{\mathsf T}P + PA = -Q$. Let
    $\lambda_1, \dots, \lambda_n$ be the eigenvalues of $P$ listed with repetition,
    $\chi_P(s) = \prod_i (s - \lambda_i)$, and put $\lambda_{\max}(P) = \max_i \lambda_i$ and
    $\lambda_{\min}(P) = \min_i \lambda_i$. Then every solution $x$ of $\dot x = Ax$ on
    $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn}) satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\;
    \lVert x(0)\rVert_2 \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.1(i).
  -/)
  (proof := /-- Let $V(x) = x^{\mathsf T}Px$. Along a solution,
    $\frac{d}{dt}V(x(t)) = x(t)^{\mathsf T}(A^{\mathsf T}P + PA)x(t) = -x(t)^{\mathsf T}Qx(t) \le
    0$, so $V(x(t)) \le V(x(0))$ for $t \ge 0$. The eigenvalue bounds
    $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le \lambda_{\max}(P)\lVert x\rVert_2^2$, with
    $\lambda_{\min}(P) > 0$, give $\lambda_{\min}(P)\lVert x(t)\rVert_2^2 \le
    \lambda_{\max}(P)\lVert x(0)\rVert_2^2$; take square roots. -/)]
theorem lpNorm_two_le_of_lyapunov_posSemidef (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i))) (hQ : Q.PosSemidef) :
    ∀ x : ℝ → Fin n → ℝ, sys.IsTrajectoryOn 0 x (Set.Ici 0) →
      ∀ t, 0 ≤ t → lpNorm ℝ 2 (x t) ≤
        √((⨆ i, lamP i) / (⨅ i, lamP i)) * lpNorm ℝ 2 (x 0) := fun x hx t ht => by
  simpa using lpNorm_two_le_exp_of_lyapunov_eq sys P Q hP hPQ lamP hlamP le_rfl
    (fun y => by simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y) hx ht

-- Quadratic Lyapunov function: the exponential bound
/-- Let `P = Pᵀ > 0` and `AᵀP + PA = -Q` with `Q = Qᵀ > 0`. Every solution of `ẋ = Ax` on
`[0, ∞)` satisfies `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-μt} ‖x(0)‖₂` for all `t ≥ 0`, with
`μ = λ_min(Q)/(2λ_max(P))`, the extreme eigenvalues read off eigenvalue lists of `P` and `Q`.
Global exponential stability itself is `isHurwitz_of_posDef_neg_lyapunovResidual` with
`ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz` and
`ContinuousLTV.locallyExponentiallyStable_iff_globallyExponentiallyStable`; this part adds the
explicit constants.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.1. -/
@[blueprint "thm:lpNorm-two-le-exp-of-lyapunov-posDef"
  (title := "Quadratic Lyapunov function: exponential bound on trajectories")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf T}$ and
    $Q = Q^{\mathsf T}$ positive definite and $A^{\mathsf T}P + PA = -Q$. Let
    $\lambda_1, \dots, \lambda_n$ and $\nu_1, \dots, \nu_n$ be the eigenvalues of $P$ and of $Q$
    listed with repetition, $\chi_P(s) = \prod_i (s - \lambda_i)$ and
    $\chi_Q(s) = \prod_i (s - \nu_i)$, and put $\lambda_{\max}(P) = \max_i \lambda_i$,
    $\lambda_{\min}(P) = \min_i \lambda_i$ and $\lambda_{\min}(Q) = \min_i \nu_i$. Then every
    solution $x$ of $\dot x = Ax$ on $[0, \infty)$ (\cref{def:continuousLTV-isTrajectoryOn})
    satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\;
    e^{-\mu t}\lVert x(0)\rVert_2 \quad (t \ge 0),
    \qquad
    \mu = \frac{\lambda_{\min}(Q)}{2\lambda_{\max}(P)} .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.1(ii).
  -/)
  (proof := /-- Let $V(x) = x^{\mathsf T}Px$. The eigenvalue bounds give
    $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le \lambda_{\max}(P)\lVert x\rVert_2^2$ and
    $x^{\mathsf T}Qx \ge \lambda_{\min}(Q)\lVert x\rVert_2^2$, all three constants positive. Along
    a solution $\frac{d}{dt}V(x(t)) = -x(t)^{\mathsf T}Qx(t) \le
    -\frac{\lambda_{\min}(Q)}{\lambda_{\max}(P)}V(x(t))$, so
    $V(x(t)) \le e^{-2\mu t}V(x(0))$, and the two quadratic bounds turn this into the stated
    estimate on taking square roots. -/)]
theorem lpNorm_two_le_exp_of_lyapunov_posDef (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) (hQ : Q.PosDef) :
    ∀ x : ℝ → Fin n → ℝ, sys.IsTrajectoryOn 0 x (Set.Ici 0) →
      ∀ t, 0 ≤ t → lpNorm ℝ 2 (x t) ≤
        √((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * lpNorm ℝ 2 (x 0) := fun _ hx _ ht =>
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  lpNorm_two_le_exp_of_lyapunov_eq sys P Q hP hPQ lamP hlamP
    (Real.iInf_nonneg fun i => ((definite_eigenvalue_test Q hQs lamQ hlamQ).1.1 hQ i).le)
    (fun y => (quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ y).1) hx ht

-- Polynomial-times-exponential growth bound on e^{At}
/-- Let `α` be the largest real part of an eigenvalue of `A ∈ ℝⁿˣⁿ`. There is a polynomial `p`
with nonnegative coefficients and degree less than `n` such that `‖e^{At}‖₂ ≤ p(t)e^{αt}` for all
`t ≥ 0`. (The weaker bound `‖e^{At}‖₂ ≤ M_β e^{βt}` for `β > α` is ControlLib's
`IsHurwitzWithRate.exists_norm_toEuclideanCLM_exp_le`.)

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Lemma 10.1. -/
@[blueprint "thm:exists-poly-opNorm-two-exp-smul-le"
  (title := "Growth bound on the exponential")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\alpha$ be the largest real part
    of an eigenvalue of $A$: $\alpha = \operatorname{Re}\lambda$ for some $\lambda \in \sigma(A)$,
    and $\operatorname{Re}\lambda \le \alpha$ for every $\lambda \in \sigma(A)$, the spectrum of
    the complexification of $A$ (\cref{def:matrix-complexify}). Then there is a real polynomial
    $p$ with nonnegative coefficients and degree less than $n$ (the zero polynomial allowed) such
    that (\cref{def:vectorNorm-opNorm})
    \[
    \lVert e^{At}\rVert_2 \le p(t)\,e^{\alpha t} \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Lemma~10.1.
  -/)
  (proof := /-- Every vector of $\mathbb{C}^n$ is a sum of generalized eigenvectors of $A$. On the
    generalized eigenspace of $\lambda$, $e^{At}v = e^{\lambda t}\sum_{j<n}
    \frac{t^j}{j!}(A - \lambda I)^jv$, a polynomial in $t$ of degree less than $n$ times
    $e^{\lambda t}$, with $\lvert e^{\lambda t}\rvert \le e^{\alpha t}$ for $t \ge 0$. So for
    each standard basis vector $e_j$ there is a polynomial $p_j$ with nonnegative coefficients and
    degree less than $n$ with $\lVert e^{At}e_j\rVert \le p_j(t)e^{\alpha t}$. Every entry of
    $e^{At}$ is then at most $\sum_j p_j(t)e^{\alpha t}$ in absolute value, and the induced
    $2$-norm is at most $n$ times a bound on the entries, so
    $p = n\sum_j p_j$ works. -/)]
theorem exists_poly_opNorm_two_exp_smul_le (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (complexify A)) α) :
    ∃ p ∈ Polynomial.degreeLT ℝ n, (∀ k, 0 ≤ p.coeff k) ∧ ∀ t, 0 ≤ t →
      (lpNorm ℝ 2).opNorm (NormedSpace.exp ((t : ℝ) • A)) ≤ p.eval t * Real.exp (α * t) := by
  obtain ⟨p, hc, hd, hb⟩ := (opNorm_two_expm_le_poly_mul_exp A α hα).1
  exact ⟨p, Polynomial.mem_degreeLT.2 hd, hc, hb⟩

-- Semisimple eigenvalues: geometric multiplicity equals algebraic multiplicity
/-- An eigenvalue `λ` of `A ∈ ℂⁿˣⁿ` is semisimple (ControlLib's `IsSemisimpleEigenvalue`) exactly
when its geometric multiplicity equals its algebraic multiplicity, in the chapter 4 notions
`geoMult` and `algMult`. Defective is the negation (`not_congr` of this).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Definition 10.1. -/
@[blueprint "thm:isSemisimpleEigenvalue-iff-geoMult-eq-algMult"
  (title := "Semisimple and defective eigenvalues")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{C}^{n\times n}$ and let $\lambda$ be an eigenvalue of $A$.
    Then $\lambda$ is semisimple (\cref{def:isSemisimpleEigenvalue}) if and only if its geometric
    multiplicity (\cref{def:geoMult}) equals its algebraic multiplicity (\cref{def:algMult}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Definition~10.1.
  -/)
  (proof := /-- Both sides compare the algebraic multiplicity with the dimension of the same
    space: the eigenspace of $\lambda$ is the null space $\mathcal{N}(A - \lambda I)$. -/)]
theorem isSemisimpleEigenvalue_iff_geoMult_eq_algMult (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (h : lam ∈ spectrum ℂ A) :
    IsSemisimpleEigenvalue A lam ↔ geoMult A lam = algMult A lam :=
  (isSemisimpleEigenvalue_iff A lam h).1

-- Stability of ẋ = Ax from the eigenvalues
/-- The origin of `ẋ = Ax` is stable iff every eigenvalue of `A` has `Re λ ≤ 0` and every
eigenvalue with `Re λ = 0` is semisimple. Solutions exist for all time, stable or not, by
`ContinuousLTV.isForwardCompleteOn`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.4. -/
@[blueprint "thm:stable-linear-iff-re-nonpos-semisimple"
  (title := "Stability from the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of
    its complexification (\cref{def:matrix-complexify}). The origin of $\dot x = Ax$
    (\cref{def:continuousLTI-toContinuousSystem}) is stable (\cref{def:continuousSystem-stable}) if
    and only if $\operatorname{Re}\lambda \le 0$ for every $\lambda \in \sigma(A)$ and every
    $\lambda \in \sigma(A)$ with $\operatorname{Re}\lambda = 0$ is a semisimple eigenvalue of the
    complexification (\cref{def:isSemisimpleEigenvalue}). Solutions exist for all time, stable or
    not (\cref{thm:continuousLTV-isForwardCompleteOn}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.4(ii).
  -/)
  (proof := /-- Stability is equivalent to a bound $\lVert e^{At}\rVert_2 \le M$ for all
    $t \ge 0$ (Proposition~10.1(i)). ($\Leftarrow$) On the generalized eigenspace of an
    eigenvalue with $\operatorname{Re}\lambda < 0$, $e^{At}v$ is a polynomial times
    $e^{\lambda t}$ and tends to zero; on the eigenspace of a semisimple $\lambda$ with
    $\operatorname{Re}\lambda = 0$, $e^{At}v = e^{\lambda t}v$ has constant norm. So every entry
    of $e^{At}$ is bounded on $[0, \infty)$. ($\Rightarrow$) An eigenvalue with
    $\operatorname{Re}\lambda > 0$ and eigenvector $v$ gives $e^{At}v = e^{\lambda t}v$, which is
    unbounded. A defective $\lambda$ with $\operatorname{Re}\lambda = 0$ gives $w$ with
    $(A - \lambda I)^2w = 0 \ne (A - \lambda I)w$, and then
    $e^{At}w = e^{\lambda t}(w + t(A - \lambda I)w)$ is unbounded. An unbounded complex trajectory
    has an unbounded real or imaginary part, contradicting the bound on $e^{At}$. -/)]
theorem stable_linear_iff_re_nonpos_semisimple (sys : ContinuousLTI (Fin n) U Y ℝ) :
    sys.toContinuousSystem.zeroInput.Stable 0 ↔
      (∀ lam ∈ spectrum ℂ (complexify sys.A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (complexify sys.A), lam.re = 0 → IsSemisimpleEigenvalue (complexify sys.A)
        lam :=
  ((stable_linear_iff_opNorm_two_expm_bounded sys).trans
    ⟨fun ⟨M, hM⟩ => ⟨M, fun t ht i j =>
      (norm_apply_le_opNormFromTo_lpNorm 2 2 _ i j).trans (hM t ht)⟩,
    fun ⟨_, hB⟩ => ⟨_, fun t ht => opNorm_lpNorm_two_le_card_mul (hB t ht)⟩⟩).trans
      (Matrix.exists_bound_exp_smul_iff sys.A)

-- Instability of ẋ = Ax from the eigenvalues
/-- The origin of `ẋ = Ax` is unstable iff some eigenvalue of `A` has `Re λ > 0` or some
eigenvalue with `Re λ = 0` is not semisimple.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.4. -/
@[blueprint "thm:not-stable-linear-iff-re-pos-or-defective"
  (title := "Instability from the eigenvalues")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and let $\sigma(A)$ be the spectrum of
    its complexification (\cref{def:matrix-complexify}). The origin of $\dot x = Ax$
    (\cref{def:continuousLTI-toContinuousSystem}) is not stable (\cref{def:continuousSystem-stable})
    if and only if some $\lambda \in \sigma(A)$ has $\operatorname{Re}\lambda > 0$, or some
    $\lambda \in \sigma(A)$ with $\operatorname{Re}\lambda = 0$ is not a semisimple
    eigenvalue of the complexification (\cref{def:isSemisimpleEigenvalue}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.4(iii).
  -/)
  (proof := /-- Negate both sides of
    \cref{thm:stable-linear-iff-re-nonpos-semisimple}. -/)]
theorem not_stable_linear_iff_re_pos_or_defective (sys : ContinuousLTI (Fin n) U Y ℝ) :
    ¬ sys.toContinuousSystem.zeroInput.Stable 0 ↔
      (∃ lam ∈ spectrum ℂ (complexify sys.A), 0 < lam.re) ∨
      ∃ lam ∈ spectrum ℂ (complexify sys.A), lam.re = 0 ∧
        ¬ IsSemisimpleEigenvalue (complexify sys.A) lam := by
  rw [stable_linear_iff_re_nonpos_semisimple]
  simp only [not_and_or, not_forall, not_le, exists_prop]

end PartsA

section PartsB

open Matrix intervalIntegral Filter Topology VectorNorm
open MeasureTheory hiding lpNorm

variable {n : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-! ## The chapter 10 results, one theorem per part

Each theorem below is one part of one of George's results above, proved from it. The four parts
of the integral formula (Theorem 10.2) are stated in the generality of the helper
`lyapunov_integral_aux`: `A` Hurwitz instead of the origin of `ẋ = Ax` asymptotically stable
(equivalent, Theorem 10.3), and `Q` symmetric instead of positive definite. -/

-- The Lyapunov integral converges
/-- For a Hurwitz `A` and a symmetric `Q`, every entry of `t ↦ e^{Aᵀt} Q e^{At}` is integrable on
`(0, ∞)`: the Lyapunov integral `∫_0^∞ e^{Aᵀt} Q e^{At} dt` converges entrywise. The book assumes
the origin of `ẋ = Ax` asymptotically stable (equivalent to `A` Hurwitz, Theorem 10.3) and `Q > 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.2. -/
@[blueprint "thm:integrableOn-exp-transpose-mul-mul-exp-apply"
  (title := "The Lyapunov integral converges")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. Then for all $i, j$ the entry
    \[
    t \mapsto \bigl(e^{A^{\mathsf{T}} t}\,Q\,e^{At}\bigr)_{ij}
    \]
    is integrable on $(0, \infty)$, so the integral
    $\int_0^\infty e^{A^{\mathsf{T}} t}Qe^{At}\,dt$ converges entry by entry. By Theorem~10.3,
    $A$ is Hurwitz exactly when the origin of $\dot x = Ax$ is asymptotically stable.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.2.
  -/)
  (proof := /-- Since $A$ is Hurwitz there are $K \ge 0$ and $\beta > 0$ with
    $\bigl|\bigl(e^{A^{\mathsf{T}} t}Qe^{At}\bigr)_{ij}\bigr| \le Ke^{-\beta t}$ for all
    $t \ge 0$ (the bound $\lVert e^{At}\rVert \le Me^{-\mu t}$ and
    $e^{A^{\mathsf{T}} t} = (e^{At})^{\mathsf{T}}$). Each entry is continuous in $t$ and dominated
    by the integrable function $Ke^{-\beta t}$ on $(0, \infty)$. -/)]
theorem integrableOn_exp_transpose_mul_mul_exp_apply (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) (i j : Fin n) :
    IntegrableOn
      (fun t => (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j)
      (Set.Ioi 0) :=
  (lyapunov_integral_aux A Q hA hQ).1 i j

-- The Lyapunov integral is symmetric
/-- For a Hurwitz `A` and a symmetric `Q`, the Lyapunov integral
`P = ∫_0^∞ e^{Aᵀt} Q e^{At} dt` (entrywise over `(0, ∞)`) is a symmetric matrix.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.2. -/
@[blueprint "thm:transpose-integral-exp-transpose-mul-mul-exp"
  (title := "The Lyapunov integral is symmetric")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. Then the matrix
    \[
    P = \int_0^\infty e^{A^{\mathsf{T}} t}\,Q\,e^{At}\,dt ,
    \]
    the integral taken entry by entry over $(0, \infty)$, is symmetric: $P^{\mathsf{T}} = P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.2.
  -/)
  (proof := /-- The integrand is symmetric for every $t$:
    $\bigl(e^{A^{\mathsf{T}} t}Qe^{At}\bigr)^{\mathsf{T}} = (e^{At})^{\mathsf{T}}Q^{\mathsf{T}}
    (e^{A^{\mathsf{T}} t})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}Qe^{At}$, using
    $(e^{At})^{\mathsf{T}} = e^{A^{\mathsf{T}} t}$ and $Q^{\mathsf{T}} = Q$. So the $(j, i)$ and
    $(i, j)$ entries of $P$ are integrals of the same function. -/)]
theorem transpose_integral_exp_transpose_mul_mul_exp (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) :
    (Matrix.of fun i j => ∫ t in Set.Ioi 0,
      (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j).IsSymm :=
  (lyapunov_integral_aux A Q hA hQ).2.1

-- The Lyapunov integral solves the Lyapunov equation
/-- For a Hurwitz `A` and a symmetric `Q`, the Lyapunov integral
`P = ∫_0^∞ e^{Aᵀt} Q e^{At} dt` (entrywise over `(0, ∞)`) solves `AᵀP + PA = -Q`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.2. -/
@[blueprint "thm:integral-exp-transpose-mul-mul-exp-solves-lyapunov"
  (title := "The Lyapunov integral solves the Lyapunov equation")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. Then the matrix
    \[
    P = \int_0^\infty e^{A^{\mathsf{T}} t}\,Q\,e^{At}\,dt ,
    \]
    the integral taken entry by entry over $(0, \infty)$
    (\cref{thm:integrableOn-exp-transpose-mul-mul-exp-apply}), satisfies
    \[
    A^{\mathsf{T}} P + PA = -Q .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.2.
  -/)
  (proof := /-- By the product rule,
    $\frac{d}{dt}\bigl(e^{A^{\mathsf{T}} t}Qe^{At}\bigr)
    = A^{\mathsf{T}} e^{A^{\mathsf{T}} t}Qe^{At} + e^{A^{\mathsf{T}} t}Qe^{At}A$. Multiplication
    by $A^{\mathsf{T}}$ on the left and by $A$ on the right commutes with the entrywise integral,
    so
    \[
    A^{\mathsf{T}} P + PA = \int_0^\infty \frac{d}{dt}\bigl(e^{A^{\mathsf{T}} t}Qe^{At}\bigr)\,dt
    = \Bigl[e^{A^{\mathsf{T}} t}Qe^{At}\Bigr]_{t=0}^{t\to\infty} = 0 - Q ,
    \]
    the bracket tending to zero at infinity by the exponential bound of
    \cref{thm:integrableOn-exp-transpose-mul-mul-exp-apply}. -/)]
theorem integral_exp_transpose_mul_mul_exp_solves_lyapunov (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) :
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0,
        (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0,
        (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j) * A = -Q :=
  (lyapunov_integral_aux A Q hA hQ).2.2

-- Every solution of the Lyapunov equation is the Lyapunov integral
/-- For a Hurwitz `A` and a symmetric `Q`, every solution `P` of `AᵀP + PA = -Q` equals the
Lyapunov integral `∫_0^∞ e^{Aᵀt} Q e^{At} dt` (entrywise over `(0, ∞)`). No symmetry of `P` is
assumed.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.2. -/
@[blueprint "thm:eq-integral-exp-transpose-mul-mul-exp-of-lyapunov-eq"
  (title := "The Lyapunov integral formula")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$. If
    $P \in \mathbb{R}^{n\times n}$ satisfies $A^{\mathsf{T}} P + PA = -Q$, then
    \[
    P = \int_0^\infty e^{A^{\mathsf{T}} t}\,Q\,e^{At}\,dt ,
    \]
    the integral taken entry by entry over $(0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.2.
  -/)
  (proof := /-- The integral is a solution
    (\cref{thm:integral-exp-transpose-mul-mul-exp-solves-lyapunov}), and for a Hurwitz $A$ the
    equation has exactly one solution
    (\cref{lem:isHurwitz-existsUnique-continuousLyapunovEquation}). -/)]
theorem eq_integral_exp_transpose_mul_mul_exp_of_lyapunov_eq (A Q P : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) (hPQ : Aᵀ * P + P * A = -Q) :
    P = Matrix.of fun i j => ∫ t in Set.Ioi 0,
      (NormedSpace.exp ((t : ℝ) • Aᵀ) * Q * NormedSpace.exp ((t : ℝ) • A)) i j :=
  (hA.existsUnique_continuousLyapunovEquation Q).unique ((add_comm _ _).trans hPQ)
    ((add_comm _ _).trans (lyapunov_integral_aux A Q hA hQ).2.2)

-- The eigenvalues of the Lyapunov operator
open Polynomial (X C) in
/-- Let `λ₁, …, λₙ` be the eigenvalues of `A ∈ ℝⁿˣⁿ` listed with repetition, that is
`χ_A(s) = ∏ᵢ (s - λᵢ)` for the complexification of `A`. The Lyapunov operator
`ℒ(P) = AᵀP + PA` on `ℂⁿˣⁿ` has characteristic polynomial `∏ᵢⱼ (s - (λᵢ + λⱼ))`: its eigenvalues,
listed with repetition, are the `n²` numbers `λᵢ + λⱼ`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.3. -/
@[blueprint "thm:charpoly-lyapunovOperator-eq-prod"
  (title := "The eigenvalues of the Lyapunov operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $\lambda_1, \dots, \lambda_n \in
    \mathbb{C}$ with
    \[
    \chi_{A}(s) = \prod_{i=1}^n (s - \lambda_i) ,
    \]
    the characteristic polynomial of $A$ viewed as a complex matrix
    (\cref{def:matrix-complexify}); that is, $\lambda_1, \dots, \lambda_n$ are the eigenvalues of
    $A$ listed with repetition. Let
    $\mathcal{L} : \mathbb{C}^{n\times n} \to \mathbb{C}^{n\times n}$,
    $\mathcal{L}(P) = A^{\mathsf{T}} P + PA$. Then
    \[
    \chi_{\mathcal{L}}(s) = \prod_{i=1}^n \prod_{j=1}^n \bigl(s - (\lambda_i + \lambda_j)\bigr) ,
    \]
    so the eigenvalues of $\mathcal{L}$, listed with repetition, are the $n^2$ numbers
    $\lambda_i + \lambda_j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.3.
  -/)
  (proof := /-- Triangularize $A = STS^{-1}$ over $\mathbb{C}$ with $T$ upper triangular; the
    diagonal of $T$ is a rearrangement of $\lambda_1, \dots, \lambda_n$. The invertible linear map
    $X \mapsto S^{\mathsf{T}} XS$ conjugates $\mathcal{L}$ to
    $\mathcal{M}(X) = T^{\mathsf{T}} X + XT$, so the two have the same characteristic
    polynomial. The entry $\mathcal{M}(X)_{ij}$ involves only entries $X_{kl}$ with $k \le i$,
    $l \le j$, and the coefficient of $X_{ij}$ is $T_{ii} + T_{jj}$; in the lexicographic order
    of the basis $E_{ij}$ the matrix of $\mathcal{M}$ is triangular with diagonal entries
    $T_{ii} + T_{jj}$. Its characteristic polynomial is $\prod_{i,j}(s - (T_{ii} + T_{jj}))$,
    which is $\prod_{i,j}(s - (\lambda_i + \lambda_j))$. -/)]
theorem charpoly_lyapunovOperator_eq_prod (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (complexify A).charpoly = ∏ i, (X - C (lam i))) :
    (LinearMap.mulLeft ℂ (complexify A)ᵀ + LinearMap.mulRight ℂ (complexify A)).charpoly =
      ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) :=
  (charpoly_lyapunovOperator A lam hlam).2.1

-- The Lyapunov operator is invertible iff no two eigenvalues sum to zero
open Polynomial (X C) in
/-- Let `λ₁, …, λₙ` be the eigenvalues of `A ∈ ℝⁿˣⁿ` listed with repetition. The Lyapunov
operator `ℒ(P) = AᵀP + PA` on `ℂⁿˣⁿ` is invertible iff `λᵢ + λⱼ ≠ 0` for all `i, j`. ControlLib's
`MatrixAlgebra.bilinear_eq_zero_of_no_resonance` gives only injectivity, in bilinear-form form.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.3. -/
@[blueprint "thm:isUnit-lyapunovOperator-iff"
  (title := "Invertibility of the Lyapunov operator")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $\lambda_1, \dots, \lambda_n \in
    \mathbb{C}$ with $\chi_{A}(s) = \prod_{i=1}^n (s - \lambda_i)$, the characteristic
    polynomial of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}). Then the linear
    map
    \[
    \mathcal{L} : \mathbb{C}^{n\times n} \to \mathbb{C}^{n\times n}, \qquad
    \mathcal{L}(P) = A^{\mathsf{T}} P + PA ,
    \]
    is invertible if and only if $\lambda_i + \lambda_j \ne 0$ for all $i, j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.3.
  -/)
  (proof := /-- A linear map on a finite-dimensional space is invertible if and only if $0$ is
    not a root of its characteristic polynomial. By
    \cref{thm:charpoly-lyapunovOperator-eq-prod} the roots are the numbers
    $\lambda_i + \lambda_j$. -/)]
theorem isUnit_lyapunovOperator_iff (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (complexify A).charpoly = ∏ i, (X - C (lam i))) :
    IsUnit (LinearMap.mulLeft ℂ (complexify A)ᵀ + LinearMap.mulRight ℂ (complexify A)) ↔
      ∀ i j, lam i + lam j ≠ 0 :=
  (charpoly_lyapunovOperator A lam hlam).2.2.1

-- Unique solvability of the Lyapunov equation
open Polynomial (X C) in
/-- Let `λ₁, …, λₙ` be the eigenvalues of `A ∈ ℝⁿˣⁿ` listed with repetition. The Lyapunov
equation `AᵀP + PA = -Q` has exactly one solution `P ∈ ℂⁿˣⁿ` for every `Q ∈ ℂⁿˣⁿ` iff
`λᵢ + λⱼ ≠ 0` for all `i, j`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.3. -/
@[blueprint "thm:forall-existsUnique-lyapunov-eq-iff"
  (title := "Unique solvability of the Lyapunov equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ and $\lambda_1, \dots, \lambda_n \in
    \mathbb{C}$ with $\chi_{A}(s) = \prod_{i=1}^n (s - \lambda_i)$, the characteristic
    polynomial of $A$ viewed as a complex matrix (\cref{def:matrix-complexify}). Then for every
    $Q \in \mathbb{C}^{n\times n}$ the equation
    \[
    A^{\mathsf{T}} P + PA = -Q
    \]
    has exactly one solution $P \in \mathbb{C}^{n\times n}$ if and only if
    $\lambda_i + \lambda_j \ne 0$ for all $i, j$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.3.
  -/)
  (proof := /-- Exactly one solution for every right-hand side $-Q$ says that
    $\mathcal{L}(P) = A^{\mathsf{T}} P + PA$ is bijective, that is, invertible; conclude by
    \cref{thm:isUnit-lyapunovOperator-iff}. -/)]
theorem forall_existsUnique_lyapunov_eq_iff (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (complexify A).charpoly = ∏ i, (X - C (lam i))) :
    (∀ Q : Matrix (Fin n) (Fin n) ℂ, ∃! P : Matrix (Fin n) (Fin n) ℂ,
      (complexify A)ᵀ * P + P * complexify A = -Q) ↔ ∀ i j, lam i + lam j ≠ 0 :=
  (charpoly_lyapunovOperator A lam hlam).2.2.2

-- Trajectories escape to infinity from arbitrarily close to the origin
/-- Let `P = Pᵀ` solve `AᵀP + PA = -Q` with `Q > 0`, and let `P` have a negative eigenvalue
`μ`. Then in every ball `‖x₀‖₂ < δ` there is an initial state from which every solution of
`ẋ = Ax` on `[0, ∞)` has `‖x(t)‖₂ → ∞`. A solution from every `x₀` exists, `x(t) = e^{At}x₀`
(`isTrajectoryOn_expm_mulVec`).

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.4. -/
@[blueprint "thm:exists-near-zero-tendsto-atTop-of-lyapunov-eq"
  (title := "Trajectories escaping to infinity")
  (latexEnv := "lemma")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}}$,
    $Q = Q^{\mathsf{T}} > 0$ and $A^{\mathsf{T}} P + PA = -Q$, and let $\mu < 0$ be an eigenvalue
    of $P$ (an eigenvalue of $P$ viewed as a complex matrix, \cref{def:matrix-complexify}). Then
    for every $\delta > 0$ there is $x_0 \in \mathbb{R}^n$ with $\lVert x_0\rVert_2 < \delta$ such
    that every solution $x$ of $\dot x = Ax$ on $[0, \infty)$
    (\cref{def:continuousLTV-isTrajectoryOn}) with $x(0) = x_0$ satisfies
    \[
    \lVert x(t)\rVert_2 \to \infty \qquad (t \to \infty) .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.4.
  -/)
  (proof := /-- Let $Pv = \mu v$ with $v \in \mathbb{R}^n$, $v \ne 0$, and take $x_0 = \eta v$
    with $\eta > 0$ small enough that $\lVert x_0\rVert_2 < \delta$; then
    $V(x_0) = x_0^{\mathsf{T}} Px_0 = \mu\eta^2\lVert v\rVert_2^2 < 0$. Along a solution,
    $\frac{d}{dt}V(x(t)) = -x(t)^{\mathsf{T}} Qx(t) \le -\lambda_{\min}(Q)\lVert x(t)\rVert_2^2$,
    and $-V(x) \le K\lVert x\rVert_2^2$ with $K = |\lambda_{\min}(P)| + 1$. With
    $c = \lambda_{\min}(Q)/K > 0$ this gives $\frac{d}{dt}V(x(t)) \le cV(x(t))$, so
    $V(x(t)) \le e^{ct}V(x_0)$, and
    $\lVert x(t)\rVert_2^2 \ge -V(x(t))/K \ge e^{ct}(-V(x_0))/K \to \infty$. -/)]
theorem exists_near_zero_tendsto_atTop_of_lyapunov_eq (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (μ : ℝ) (hμ : μ < 0)
    (hμP : (μ : ℂ) ∈ spectrum ℂ (complexify P)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x₀ : Fin n → ℝ, lpNorm ℝ 2 x₀ < δ ∧
      ∀ x, sys.IsTrajectoryOn 0 x (Set.Ici 0) → x 0 = x₀ →
        Tendsto (fun t => lpNorm ℝ 2 (x t)) atTop atTop := by
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_ofReal_mem_spectrum P μ hμP
  have hvv : 0 < v ⬝ᵥ v :=
    (dotProduct_self_nonneg_real v).lt_of_ne fun h => hv0 (dotProduct_self_eq_zero.1 h.symm)
  have hr : 0 < lpNorm ℝ 2 v := map_pos_of_ne_zero _ hv0
  set s := δ / (2 * lpNorm ℝ 2 v)
  have hs : 0 < s := by positivity
  refine ⟨s • v, ?_, fun x hx h0 => tendsto_lpNorm_two_atTop_of_lyapunov_eq hP hQ hPQ hx ?_⟩
  · rw [map_smul_eq_mul, Real.norm_of_nonneg hs.le]
    have : s * lpNorm ℝ 2 v = δ / 2 := by simp only [s]; field_simp
    linarith
  · calc x 0 ⬝ᵥ (P *ᵥ x 0) = s * (s * (μ * (v ⬝ᵥ v))) := by
          rw [h0, mulVec_smul, hv]
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
          ring
      _ < 0 := mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos hμ hvv))

-- Instability from the Lyapunov equation
/-- Let `P = Pᵀ` solve `AᵀP + PA = -Q` with `Q > 0`, and let `P` have a negative eigenvalue
`μ`. Then the origin of `ẋ = Ax` is not stable.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.4. -/
@[blueprint "thm:not-stable-of-lyapunov-eq-of-neg-eigenvalue"
  (title := "Instability from the Lyapunov equation")
  (latexEnv := "lemma")
  (statement := /-- Let $A, P, Q \in \mathbb{R}^{n\times n}$ with $P = P^{\mathsf{T}}$,
    $Q = Q^{\mathsf{T}} > 0$ and
    \[
    A^{\mathsf{T}} P + PA = -Q ,
    \]
    and let $\mu < 0$ be an eigenvalue of $P$ (an eigenvalue of $P$ viewed as a complex matrix,
    \cref{def:matrix-complexify}). Then the origin of $\dot x = Ax$
    (\cref{def:continuousLTI-toContinuousSystem}) is not stable
    (\cref{def:continuousSystem-stable}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.4.
  -/)
  (proof := /-- If the origin were stable, $\lVert e^{At}\rVert_2 \le M$ for all $t \ge 0$, so
    $\lVert x(t)\rVert_2 \le M\lVert x(0)\rVert_2$ along every solution. By
    \cref{thm:exists-near-zero-tendsto-atTop-of-lyapunov-eq} some solution
    $x(t) = e^{At}x_0$ has $\lVert x(t)\rVert_2 \to \infty$. -/)]
theorem not_stable_of_lyapunov_eq_of_neg_eigenvalue (sys : ContinuousLTI (Fin n) U Y ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (hPQ : sys.Aᵀ * P + P * sys.A = -Q) (μ : ℝ) (hμ : μ < 0)
    (hμP : (μ : ℂ) ∈ spectrum ℂ (complexify P)) :
    ¬ sys.toContinuousSystem.zeroInput.Stable 0 := by
  intro hst
  obtain ⟨M, hM⟩ := (stable_linear_iff_opNorm_two_expm_bounded sys).1 hst
  obtain ⟨x₀, -, hesc⟩ := exists_near_zero_tendsto_atTop_of_lyapunov_eq sys P Q hP hQ hPQ μ hμ hμP
    1 one_pos
  obtain ⟨t, htM, ht⟩ := ((hesc _ (isTrajectoryOn_expm_mulVec sys x₀) (by simp)).eventually
    (eventually_gt_atTop (M * lpNorm ℝ 2 x₀)) |>.and (eventually_ge_atTop 0)).exists
  exact htM.not_ge (lpNorm_two_expm_mulVec_le sys.A (fun _ => M) hM x₀ t ht)

-- The quadratic cost along trajectories is integrable
/-- For a Hurwitz `A` and a symmetric `Q`, along `x(t) = e^{At}x₀` the cost `x(t)ᵀQx(t)` is
integrable on `(0, ∞)`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.5. -/
@[blueprint "thm:integrableOn-quadForm-exp-smul-mulVec"
  (title := "The quadratic cost is finite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz}),
    let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$ and $x_0 \in \mathbb{R}^n$, and let
    $x(t) = e^{At}x_0$. Then
    \[
    t \mapsto x(t)^{\mathsf{T}} Q\,x(t)
    \]
    is integrable on $(0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.5.
  -/)
  (proof := /-- The Lyapunov integral $P$ solves $A^{\mathsf{T}} P + PA = -Q$
    (\cref{thm:integral-exp-transpose-mul-mul-exp-solves-lyapunov}). For this solution,
    $\frac{d}{dt}\bigl(x(t)^{\mathsf{T}} Px(t)\bigr) = -x(t)^{\mathsf{T}} Qx(t)$, and the integrand
    is continuous and bounded by a multiple of $e^{-\beta t}$, $\beta > 0$, since $A$ is
    Hurwitz. -/)]
theorem integrableOn_quadForm_exp_smul_mulVec (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) (x₀ : Fin n → ℝ) :
    IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
      (Q *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀))) (Set.Ioi 0) :=
  ((integral_quadForm_expm_eq A _ Q hA hQ (lyapunov_integral_aux A Q hA hQ).2.2).1 x₀).1

-- The Lyapunov solution as a cost
/-- Let `A` be Hurwitz, `Q = Qᵀ`, and let `P` be any solution of `AᵀP + PA = -Q` (it is unique,
and need not be assumed symmetric). Then along `x(t) = e^{At}x₀`,
`∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀`. More general than ControlLib's
`ContinuousLTV.inner_lyapunovIntegral`, which is stated only for `P` the Lyapunov integral.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.5. -/
@[blueprint "thm:integral-quadForm-exp-smul-mulVec-eq"
  (title := "The Lyapunov solution as a cost")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz}),
    let $Q = Q^{\mathsf{T}} \in \mathbb{R}^{n\times n}$, and let $P \in \mathbb{R}^{n\times n}$
    satisfy $A^{\mathsf{T}} P + PA = -Q$. Then for every $x_0 \in \mathbb{R}^n$ the solution
    $x(t) = e^{At}x_0$ satisfies
    \[
    \int_0^\infty x(t)^{\mathsf{T}} Q\,x(t)\,dt = x_0^{\mathsf{T}} Px_0 ,
    \]
    the integrand being integrable on $(0, \infty)$
    (\cref{thm:integrableOn-quadForm-exp-smul-mulVec}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.5.
  -/)
  (proof := /-- Along the trajectory,
    $\frac{d}{dt}\bigl(x(t)^{\mathsf{T}} Px(t)\bigr) = x(t)^{\mathsf{T}}(A^{\mathsf{T}} P + PA)x(t)
    = -x(t)^{\mathsf{T}} Qx(t)$. Integrating from $0$ to $T$,
    \[
    \int_0^T x(t)^{\mathsf{T}} Qx(t)\,dt = x_0^{\mathsf{T}} Px_0 - x(T)^{\mathsf{T}} Px(T) ,
    \]
    and $x(T) \to 0$ as $T \to \infty$ because $A$ is Hurwitz, so the last term tends to
    zero. -/)]
theorem integral_quadForm_exp_smul_mulVec_eq (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hQ : Qᵀ = Q) (hPQ : Aᵀ * P + P * A = -Q) (x₀ : Fin n → ℝ) :
    (∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
      (Q *ᵥ (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀) :=
  ((integral_quadForm_expm_eq A P Q hA hQ hPQ).1 x₀).2

-- The energy of the zero-input response is finite
/-- For a Hurwitz `A`, the energy `‖x(t)‖₂² = x(t)ᵀx(t)` of `x(t) = e^{At}x₀` is integrable on
`(0, ∞)`. The case `Q = I` of `integrableOn_quadForm_exp_smul_mulVec`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.5. -/
@[blueprint "thm:integrableOn-dotProduct-self-exp-smul-mulVec"
  (title := "The energy of the zero-input response is finite")
  (latexEnv := "lemma")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and $x_0 \in \mathbb{R}^n$, and let $x(t) = e^{At}x_0$. Then
    $t \mapsto \lVert x(t)\rVert_2^2 = x(t)^{\mathsf{T}} x(t)$ is integrable on $(0, \infty)$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.5.
  -/)
  (proof := /-- The case $Q = I$ of \cref{thm:integrableOn-quadForm-exp-smul-mulVec}. -/)]
theorem integrableOn_dotProduct_self_exp_smul_mulVec (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (x₀ : Fin n → ℝ) :
    IntegrableOn (fun t => (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
      (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) (Set.Ioi 0) :=
  ((integral_quadForm_expm_eq A _ 1 hA Matrix.transpose_one
    (lyapunov_integral_aux A 1 hA Matrix.transpose_one).2.2).2 rfl x₀).1

-- The energy of the zero-input response
/-- Let `A` be Hurwitz and let `P` solve `AᵀP + PA = -I`. Then the energy of the zero-input
response `x(t) = e^{At}x₀` is the quadratic form of `P`: `∫_0^∞ ‖x(t)‖₂² dt = x₀ᵀPx₀`. The case
`Q = I` of `integral_quadForm_exp_smul_mulVec_eq`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Proposition 10.5. -/
@[blueprint "thm:integral-dotProduct-self-exp-smul-mulVec-eq"
  (title := "The energy of the zero-input response")
  (latexEnv := "corollary")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Hurwitz (\cref{def:stability-isHurwitz})
    and let $P \in \mathbb{R}^{n\times n}$ satisfy $A^{\mathsf{T}} P + PA = -I$. Then for every
    $x_0 \in \mathbb{R}^n$ the solution $x(t) = e^{At}x_0$ satisfies
    \[
    \int_0^\infty \lVert x(t)\rVert_2^2\,dt = x_0^{\mathsf{T}} Px_0 ,
    \]
    where $\lVert x(t)\rVert_2^2 = x(t)^{\mathsf{T}} x(t)$, the integrand being integrable on
    $(0, \infty)$ (\cref{thm:integrableOn-dotProduct-self-exp-smul-mulVec}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Proposition~10.5.
  -/)
  (proof := /-- The case $Q = I$ of \cref{thm:integral-quadForm-exp-smul-mulVec-eq}. -/)]
theorem integral_dotProduct_self_exp_smul_mulVec_eq (A P : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) (hPQ : Aᵀ * P + P * A = -1) (x₀ : Fin n → ℝ) :
    (∫ t in Set.Ioi 0, (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀) ⬝ᵥ
      (NormedSpace.exp ((t : ℝ) • A) *ᵥ x₀)) = x₀ ⬝ᵥ (P *ᵥ x₀) :=
  ((integral_quadForm_expm_eq A P 1 hA Matrix.transpose_one hPQ).2 rfl x₀).2

end PartsB

/-! ## The chapter 10 results, one theorem per part

Each theorem below is one part of one of George's results above, stated as he states it and
proved from it. -/

section PartsC

open Matrix Filter Topology VectorNorm

variable {n : ℕ}
variable {U Y : Type*} [Fintype U] [Fintype Y] [DecidableEq U]
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

-- The discrete Lyapunov solution as a series
/-- If `A` is Schur, every solution `P` of the discrete Lyapunov equation `AᵀPA - P = -Q` is the
sum of the series `∑_{k ≥ 0} (Aᵀ)ᵏ Q Aᵏ`; neither `Q` nor `P` need be symmetric. For `Q > 0` the
existence, uniqueness and positive definiteness of `P` are ControlLib's
`isSchur_iff_forall_posDef_exists_discrete_solution`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.7. -/
@[blueprint "thm:hasSum-transpose-pow-mul-mul-pow-of-isSchur"
  (title := "The discrete Lyapunov solution as a series")
  (statement := /-- Let $A \in \mathbb{R}^{n\times n}$ be Schur (\cref{def:stability-isSchur}) and
    let $P, Q \in \mathbb{R}^{n\times n}$ satisfy $A^{\mathsf{T}} P A - P = -Q$. Then
    \[
    P = \sum_{k=0}^\infty (A^{\mathsf{T}})^k Q A^k ,
    \]
    the series converging (unconditionally) to $P$.

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.7.
  -/)
  (proof := /-- Every eigenvalue has $\lvert\lambda\rvert < 1$, so $\lVert A^k\rVert_2 \le M\rho^k$
    with $\rho < 1$, and the series converges absolutely, its $k$th term having norm at most
    $M^2\lVert Q\rVert_2\rho^{2k}$. Its sum $S$ satisfies $A^{\mathsf{T}} S A - S = -Q$ by
    telescoping. If $D = P - S$ then $A^{\mathsf{T}} D A = D$, so
    $D = (A^{\mathsf{T}})^t D A^t \to 0$ and $P = S$. -/)]
theorem hasSum_transpose_pow_mul_mul_pow_of_isSchur (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsSchur A) (Q P : Matrix (Fin n) (Fin n) ℝ) (hP : Aᵀ * P * A - P = -Q) :
    HasSum (fun k : ℕ => Aᵀ ^ k * Q * A ^ k) P :=
  hA.transpose.hasSum_stein hA (by rw [sub_eq_iff_eq_add.1 hP]; abel)

-- The Lyapunov decrease near the origin
/-- In Lyapunov's indirect method, if `P > 0` solves `AᵀP + PA = -I`, then `V(x) = xᵀPx` satisfies
`V̇(x) ≤ -½‖x‖₂²` on a ball `B_η` contained in `D`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:exists-ball-lieDeriv-quadForm-le-of-lyapunov-jacX"
  (title := "The Lyapunov decrease near the origin")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be continuously differentiable on $D$ with $f(0) = 0$, and
    let $A = \frac{\partial f}{\partial x}(0)$ (\cref{def:jacX}).  Let
    $P = P^{\mathsf{T}} > 0$ satisfy $A^{\mathsf{T}} P + PA = -I$, and let
    $V(x) = x^{\mathsf{T}} P x$.
    Then there is $\eta > 0$ such that every $x$ with $\lVert x\rVert_2 < \eta$ lies in $D$ and
    satisfies (\cref{def:lieDeriv})
    \[
    \dot V(x) \le -\tfrac12\lVert x\rVert_2^2 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.8.
  -/)
  (proof := /-- Write $f(x) = Ax + r(x)$ with $\lVert r(x)\rVert_2 / \lVert x\rVert_2 \to 0$.
    Then $\dot V(x) = 2x^{\mathsf{T}} P f(x) = x^{\mathsf{T}}(A^{\mathsf{T}} P + PA)x +
    2x^{\mathsf{T}} P r(x) = -\lVert x\rVert_2^2 + 2x^{\mathsf{T}} P r(x)$, and
    $\lvert 2x^{\mathsf{T}} P r(x)\rvert \le 2\lVert x\rVert_2\lVert P\rVert_2\lVert
    r(x)\rVert_2$. Choose $\eta$ with $B_\eta \subseteq D$ and $\lVert r(x)\rVert_2 \le
    \lVert x\rVert_2 / (4\lVert P\rVert_2)$ on $B_\eta$. -/)]
theorem exists_ball_lieDeriv_quadForm_le_of_lyapunov_jacX {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPA : Aᵀ * P + P * A = -1) :
    ∃ η > (0 : ℝ), ∀ x : Fin n → ℝ, lpNorm ℝ 2 x < η →
      x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * lpNorm ℝ 2 x ^ 2 :=
  exists_lieDeriv_quadForm_le_of_linearization hD h0 hf hf0 hA
    (transpose_eq_of_posSemidef hP.posSemidef) hPA

open Polynomial (X C) in
/-- The eigenvalue bounds on `xᵀPx` and the decrease `V̇(x) ≤ -½‖x‖₂²` hold together on an open
neighbourhood of the origin: the hypotheses of the exponential stability theorem. -/
private theorem exists_isOpen_quadForm_bounds_of_lyapunov_jacX {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPA : Aᵀ * P + P * A = -1) (lamP : Fin n → ℝ)
    (hlam : P.charpoly = ∏ i, (X - C (lamP i))) :
    ∃ B : Set (Fin n → ℝ), IsOpen B ∧ 0 ∈ B ∧
      (∀ x ∈ B, (⨅ i, lamP i) * lpNorm ℝ 2 x ^ 2 ≤ x ⬝ᵥ (P *ᵥ x) ∧
        x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lamP i) * lpNorm ℝ 2 x ^ 2) ∧
      ∀ x ∈ B, lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * lpNorm ℝ 2 x ^ 2 := by
  obtain ⟨η, hη, hdec⟩ :=
    exists_ball_lieDeriv_quadForm_le_of_lyapunov_jacX A hD h0 hf hf0 hA P hP hPA
  exact ⟨{x | lpNorm ℝ 2 x < η},
    isOpen_lt (lpNorm ℝ 2 : VectorNorm ℝ (Fin n → ℝ)).continuous continuous_const, by simpa,
    fun x _ => quadForm_bounds_of_charpoly_eq_prod P (transpose_eq_of_posSemidef hP.posSemidef)
      lamP hlam x, fun x hx => (hdec x hx).2⟩

-- Lyapunov's indirect method
/-- Lyapunov's indirect method: if `f` is `C¹` on an open `D ∋ 0` with `f(0) = 0` and its Jacobian
`A = ∂f/∂x(0)` is Hurwitz, the origin of `ẋ = f(x)` is locally exponentially stable. Here `f` need
only be `C¹` on `D`; `hurwitz_linearization_locally_exponentially_stable` is the case `D = ℝⁿ`, at
any equilibrium. Solutions from near the origin exist for all future time by
`ContinuousSystem.Stable.exists_isForwardCompleteOn_ball`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:locallyExponentiallyStable-of-isHurwitz-jacX"
  (title := "Lyapunov's indirect method")
  (statement := /-- Let $D \subseteq \mathbb{R}^n$ be open with $0 \in D$, let
    $f : \mathbb{R}^n \to \mathbb{R}^n$ be continuously differentiable on $D$ with $f(0) = 0$, and
    let $A = \frac{\partial f}{\partial x}(0)$ (\cref{def:jacX}). If $A$ is Hurwitz
    (\cref{def:stability-isHurwitz}), the origin of $\dot x = f(x)$ is locally exponentially
    stable (\cref{def:continuousSystem-locallyExponentiallyStable}). Solutions from initial states
    near the origin exist for all $t \ge 0$
    (\cref{thm:continuousSystem-stable-exists-isForwardCompleteOn-ball}).

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.8.
  -/)
  (proof := /-- Take the solution $P > 0$ of $A^{\mathsf{T}} P + PA = -I$ and $V(x) =
    x^{\mathsf{T}} P x$. Writing $f(x) = Ax + r(x)$ with $\lVert r(x)\rVert_2 / \lVert x\rVert_2
    \to 0$, one gets $\dot V(x) = -\lVert x\rVert_2^2 + 2x^{\mathsf{T}} P r(x) \le
    -\tfrac12\lVert x\rVert_2^2$ on a small ball $B_\eta \subseteq D$
    (\cref{thm:exists-ball-lieDeriv-quadForm-le-of-lyapunov-jacX}). With
    $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le \lambda_{\max}(P)\lVert x\rVert_2^2$,
    \cref{thm:locallyExponentiallyStable-of-quadratic-bounds} on $B_\eta$ gives exponential
    stability. -/)]
theorem locallyExponentiallyStable_of_isHurwitz_jacX {Y : Type*}
    {s : ContinuousSystem (Fin n → ℝ) Unit Y} {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ t x, s.F t x () = f x) (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hHur : IsHurwitz A) :
    s.LocallyExponentiallyStable 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun t₀ _ t₁ x _ _ _ t _ => by
      rw [Subsingleton.elim (x t) 0, sub_zero, norm_zero]; positivity⟩
  obtain ⟨P, hP, hPA, -⟩ :=
    hHur.exists_posDef_unique_solution_continuous_lyapunov 1 Matrix.PosDef.one
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  obtain ⟨lamP, hlam⟩ := exists_charpoly_eq_prod_of_symm P hPs
  have hmin := ciInf_pos_of_forall_pos hn lamP ((definite_eigenvalue_test P hPs lamP hlam).1.1 hP)
  obtain ⟨B, hB, h0B, hbounds, hdecay⟩ := exists_isOpen_quadForm_bounds_of_lyapunov_jacX A hD h0
    hf hf0 hA P hP ((add_comm _ _).trans hPA) lamP hlam
  exact locallyExponentiallyStable_of_quadratic_bounds hF hB h0B (contDiff_quadForm P).contDiffOn
    hmin (hmin.trans_le (ciInf_le_ciSup_fin hn lamP)) one_half_pos hbounds hdecay

-- The explicit exponential bound of the indirect method
open Polynomial (X C) in
/-- In Lyapunov's indirect method, if `P > 0` solves `AᵀP + PA = -I` and has eigenvalues `lamP`,
every solution starting in some neighbourhood of the origin obeys
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-t/(4λ_max(P))} ‖x(0)‖₂` for all `t ≥ 0`.

Reference: Pappas, *Linear Systems Theory: From Linear Algebra to the Kalman Filter*
(1st ed.), Theorem 10.8. -/
@[blueprint "thm:exists-nhds-lpNorm-two-le-of-lyapunov-jacX"
  (title := "The explicit exponential bound of the indirect method")
  (statement := /-- Under the hypotheses of
    \cref{thm:exists-ball-lieDeriv-quadForm-le-of-lyapunov-jacX}, let $P$ have characteristic
    polynomial $\chi_P(s) = \prod_{i=1}^n (s - \lambda_i)$, and put
    $\lambda_{\max}(P) = \max_i \lambda_i$, $\lambda_{\min}(P) = \min_i \lambda_i$. Then there is a
    neighbourhood $U$ of the origin such that every solution $x$ of $\dot x = f(x)$ on $[0, \infty)$
    (\cref{def:continuousSystem-isTrajectoryOn}) with $x(0) \in U$ satisfies
    \[
    \lVert x(t)\rVert_2 \le \sqrt{\frac{\lambda_{\max}(P)}{\lambda_{\min}(P)}}\;
    e^{-t/(4\lambda_{\max}(P))}\lVert x(0)\rVert_2
    \qquad \text{for all } t \ge 0 .
    \]

    Pappas, \emph{Linear Systems Theory: From Linear Algebra to the Kalman Filter} (1st ed.),
    Theorem~10.8.
  -/)
  (proof := /-- On the ball of \cref{thm:exists-ball-lieDeriv-quadForm-le-of-lyapunov-jacX},
    $V(x) = x^{\mathsf{T}} P x$ satisfies $\lambda_{\min}(P)\lVert x\rVert_2^2 \le V(x) \le
    \lambda_{\max}(P)\lVert x\rVert_2^2$ and $\dot V(x) \le -\tfrac12\lVert x\rVert_2^2$, so
    \cref{thm:exists-nhds-lpNorm-two-le-of-quadratic-bounds} applies with
    $c_1 = \lambda_{\min}(P)$, $c_2 = \lambda_{\max}(P)$, $c_3 = \tfrac12$, giving the rate
    $c_3/(2c_2) = 1/(4\lambda_{\max}(P))$. -/)]
theorem exists_nhds_lpNorm_two_le_of_lyapunov_jacX {Y : Type*}
    {s : ContinuousSystem (Fin n → ℝ) Unit Y} {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hF : ∀ t x, s.F t x () = f x) (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ) (hP : P.PosDef)
    (hPA : Aᵀ * P + P * A = -1) (hlam : P.charpoly = ∏ i, (X - C (lamP i))) :
    ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x, s.IsTrajectoryOn (fun _ => ()) x (Set.Ici 0) → x 0 ∈ U →
      ∀ t, 0 ≤ t → lpNorm ℝ 2 (x t) ≤ √((⨆ i, lamP i) / (⨅ i, lamP i)) *
        Real.exp (-(t / (4 * ⨆ i, lamP i))) * lpNorm ℝ 2 (x 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Set.univ, univ_mem, fun x _ _ t _ => ?_⟩
    rw [Subsingleton.elim (x t) 0, map_zero]
    positivity
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hmin := ciInf_pos_of_forall_pos hn lamP ((definite_eigenvalue_test P hPs lamP hlam).1.1 hP)
  have hmax := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
  obtain ⟨B, hB, h0B, hbounds, hdecay⟩ :=
    exists_isOpen_quadForm_bounds_of_lyapunov_jacX A hD h0 hf hf0 hA P hP hPA lamP hlam
  have hrate : ∀ t : ℝ, -(1 / 2 / (2 * ⨆ i, lamP i)) * t = -(t / (4 * ⨆ i, lamP i)) :=
    fun t => by field_simp; ring
  simpa only [hrate] using exists_nhds_lpNorm_two_le_of_quadratic_bounds hF hB h0B
    (contDiff_quadForm P).contDiffOn hmin hmax one_half_pos hbounds hdecay

end PartsC

end LinearSystems
